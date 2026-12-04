import CoverAudit.DivisorBlockCentral
import CoverAudit.RootRowTrials

/-! Extract a minimal finite set of root copies in the same expanded
row trial. Each deletion has a real solution inside the predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)} {p : Y → X}
  {U : Restriction D} {z : X} {δ : Congruence (w z)} {J : Instance Y (D ∘ p)}

def copyDivisor {x : X} (e : x = z) (δ : Congruence (w z)) : Congruence (w x) := e.symm ▸ δ

private theorem copyReads {x : X} (e : x = z) (v : D x) (b : D z) :
    (copyDivisor e δ).r v (e.symm ▸ b) ↔ δ.r b (e ▸ v) := by
  subst z
  exact ⟨δ.symm,δ.symm⟩

theorem copyDivides {x : X} (e : x = z) (d : Divides (w z) (U z) δ) :
    Divides (w x) (U x) (copyDivisor e δ) := by cases e; exact d

def pinsSurvive (J : Instance Y (D ∘ p)) (U : Restriction D) (z : X) (δ : Congruence (w z))
    (b : D z) (S : Finset Y) : Prop :=
  ∃ f ∈ J.Sol, (∀ y, f y ∈ U (p y)) ∧ ∀ y ∈ S, ∀ e : p y = z, δ.r b (e ▸ f y)

structure RootPinConflict (J : Instance Y (D ∘ p)) (U : Restriction D) (z : X)
    (δ : Congruence (w z)) (b : D z) where
  sites : Finset Y
  owned : ∀ i : sites, p i.val = z
  nonempty : sites.Nonempty
  dead : ¬ ∃ f ∈ J.Sol, (∀ y, f y ∈ U (p y)) ∧ ∀ i : sites,
    (copyDivisor (owned i) δ).r (f i.val) ((owned i).symm ▸ b)
  repairs : ∀ k : sites, ∃ f ∈ J.Sol, (∀ y, f y ∈ U (p y)) ∧ ∀ i : sites, i ≠ k →
    (copyDivisor (owned i) δ).r (f i.val) ((owned i).symm ▸ b)

theorem minimalRootPins [Finite Y] (b : D z) (live : TrialSol J (fun y => U (p y)))
    (blocked : ¬ TrialSol J (fun y => inClass z δ.toSetoid U b (p y))) : Nonempty (RootPinConflict J U z δ b) := by
  classical
  let _ := Fintype.ofFinite Y
  let F := Finset.univ.filter (fun y => p y = z)
  let bad (S : Finset Y) := S ⊆ F ∧ ¬ pinsSurvive J U z δ b S
  have initial : bad F := by
    refine ⟨le_rfl,?_⟩
    rintro ⟨f,ok,inside,hits⟩
    exact blocked ⟨f,ok,fun y => ⟨inside y,fun e => hits y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩) e⟩⟩
  obtain ⟨S,minimal⟩ := exists_minimalFor_of_wellFoundedLT bad id ⟨F,initial⟩
  obtain ⟨below,dead⟩ := minimal.prop
  have own (i : S) : p i.val = z := (Finset.mem_filter.mp (below i.property)).2
  have ne : S.Nonempty := by
    by_contra! none
    obtain ⟨g,h,gu⟩ := live
    exact dead ⟨g,h,gu,fun y m => (Finset.notMem_empty y (none ▸ m)).elim⟩
  refine ⟨⟨S,own,ne,?_,?_⟩⟩
  · rintro ⟨f,ok,inside,hits⟩
    exact dead ⟨f,ok,inside,fun y m e => (copyReads e (f y) b).mp (hits ⟨y,m⟩)⟩
  · intro k
    have yes : pinsSurvive J U z δ b (S.erase k.val) := by
      by_contra no
      have le := minimal.le_of_le (show bad (S.erase k.val) from ⟨(Finset.erase_subset ..).trans below,no⟩)
        (Finset.erase_subset ..)
      exact Finset.notMem_erase k.val S (le k.property)
    obtain ⟨f,hf,fu,hit⟩ := yes
    exact ⟨f,hf,fu,fun i diff => (copyReads _ _ _).mpr
      (hit i.val (Finset.mem_erase.mpr ⟨fun e => diff (Subtype.ext e),i.property⟩) (own i))⟩

theorem RootPinConflict.bridges [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    {b : D z} (K : RootPinConflict J U z δ b) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (strong : ∀ x, Strong (w x) (U x)) (div : Divides (w z) (U z) δ)
    (poly : Preserves J (fun y => w (p y))) (sd : SolutionSubdirect J) {i j : K.sites} (ne : i ≠ j) :
    ∃ T : Bridge (copyDivisor (K.owned i) δ) (copyDivisor (K.owned j) δ), ∀ a c, T.trace a c ↔
      ∃ f ∈ J.Sol, (copyDivisor (K.owned i) δ).r (f i.val) a ∧ (copyDivisor (K.owned j) δ).r (f j.val) c := by
  let finiteD (y : Y) : Finite ((D ∘ p) y) := inferInstanceAs (Finite (D (p y)))
  exact bridgesOfMinimalPins (fun y => hw (p y)) (fun y => sp (p y)) J.Sol
    (fun f h c => poly c (fun n => proj _ (f n)) (fun n => h n c)) sd (fun y => U (p y))
    (fun y => strong (p y)) K.sites _ _ (fun t => copyDivides (K.owned t) div) K.dead K.repairs ne

private theorem centralAtRoot {x : X} (e : x = z) (closed : ∀ t, Closed (w t) (U t))
    (h : BlockCentral (w x) (U x) (closed x) (copyDivisor e δ)) :
    BlockCentral (w z) (U z) (closed z) δ := by
  cases e
  exact @h

theorem RootPinConflict.centralOfThree [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    {b : D z} (K : RootPinConflict J U z δ b) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (strong : ∀ x, Strong (w x) (U x)) (div : Divides (w z) (U z) δ)
    (poly : Preserves J (fun y => w (p y))) (sd : SolutionSubdirect J)
    {i j k : K.sites} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    BlockCentral (w z) (U z) ((strong z).closed (hw z)) δ := by
  let finiteD (y : Y) : Finite ((D ∘ p) y) := inferInstanceAs (Finite (D (p y)))
  apply centralAtRoot (K.owned i) (fun t => (strong t).closed (hw t))
  intro a a' b₀ b₁ q eq
  exact threePinsCentral (fun y => hw (p y)) (fun y => sp (p y)) J.Sol
    (fun f h c => poly c (fun n => proj _ (f n)) (fun n => h n c)) sd (fun y => U (p y))
    (fun y => strong (p y)) K.sites _ _ (fun t => copyDivides (K.owned t) div) K.dead K.repairs i j k ij ik jk q eq

end
end Question13.Geometry.LinearDescent.Fibres
