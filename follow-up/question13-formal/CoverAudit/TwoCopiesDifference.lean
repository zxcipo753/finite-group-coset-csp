import CoverAudit.ReflexiveTraceBlocks
import CoverAudit.RootPinSelection

/-! A root-class obstruction involving at least two indispensable
copies has a proper blockwise difference layer whenever every two root
copies admit a common prescribed value on an unrestricted solution. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {p : Y → X} {J : Instance Y (D ∘ p)} {U : Restriction D} {z : X} {δ : Congruence (w z)} {b : D z}

private def rebase {x y : X} (e : x=z) (h : y=z) (B : Bridge (copyDivisor e δ) (copyDivisor h δ)) : Bridge δ δ := by
  cases e; cases h; exact B

private theorem rebaseTrace {x y : X} (e : x=z) (h : y=z) (B : Bridge (copyDivisor e δ) (copyDivisor h δ))
    (a : D x) (b : D y) : (rebase e h B).trace (e ▸ a) (h ▸ b) ↔ B.trace a b := by
  cases e; cases h; rfl

private theorem readCopy {x : X} (e : x=z) (a : D x) (b : D z) :
    (copyDivisor e δ).r a (e.symm ▸ b) ↔ δ.r (e ▸ a) b := by cases e; rfl

theorem RootPinConflict.differenceOfTwoCopies [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    (K : RootPinConflict J U z δ b) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (strong : ∀ x, Strong (w x) (U x)) (div : Divides (w z) (U z) δ)
    (poly : Preserves J (fun y => w (p y))) (sd : SolutionSubdirect J)
    (one : ∀ t : K.sites, ∃ f ∈ J.Sol, (∀ j, f j ∈ U (p j)) ∧ (K.owned t ▸ f t.val) = b)
    (two : ∀ k j : K.sites, ∀ a : D z, ∃ f ∈ J.Sol, (K.owned k ▸ f k.val) = a ∧ (K.owned j ▸ f j.val) = a) :
    ∃ L : DifferenceLayer (w z), L.lower = δ ∧ ∃ a b, L.upper.r a b ∧ ¬ δ.r a b := by
  classical
  obtain ⟨u,hu⟩ := K.nonempty
  let k : K.sites := ⟨u,hu⟩
  obtain ⟨j,ne⟩ : ∃ j : K.sites, j ≠ k := by
    by_contra! unique
    obtain ⟨f,row,inU,atK⟩ := one k
    apply K.dead
    refine ⟨f,row,inU,fun t => ?_⟩
    rw [unique t]
    apply (readCopy (K.owned k) _ _).mpr
    rw [atK]
  obtain ⟨T,trace⟩ := K.bridges hw sp strong div poly sd ne.symm
  let S := rebase (K.owned k) (K.owned j) T
  have proj (f : Assign (D ∘ p)) (row : f ∈ J.Sol) :
      S.trace (K.owned k ▸ f k.val) (K.owned j ▸ f j.val) :=
    (rebaseTrace _ _ T _ _).mpr ((trace _ _).mpr ⟨f,row,(copyDivisor (K.owned k) δ).refl _,(copyDivisor (K.owned j) δ).refl _⟩)
  obtain ⟨g,sol,within,all⟩ := K.repairs k
  have off : ¬ δ.r (K.owned k ▸ g k.val) (K.owned j ▸ g j.val) := by
    intro eq
    apply K.dead
    refine ⟨g,sol,within,fun t => ?_⟩
    by_cases same : t=k
    · subst t; exact (readCopy (K.owned k) _ _).mpr (δ.trans eq ((readCopy _ _ _).mp (all j ne)))
    · exact all t same
  apply differenceOfStrictSelfTrace (hw z) (sp z) div.irreducible S _ ⟨_,_,proj g sol,off⟩
  intro a
  obtain ⟨f,row,e,h⟩ := two k j a
  simpa only [e,h] using proj f row

end
end Question13.Geometry.LinearDescent.Fibres
