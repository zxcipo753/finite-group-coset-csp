import CoverAudit.PrimeDividingSort
import CoverAudit.IndependentDivisorRestrictions
import CoverAudit.RootPathObstruction

/-! A critical row with faithful global prime labels cannot be the
source of a noncentral root-class conflict, even over a proper nested
predecessor. Splitting the occurrence makes its defect one coordinate
in a subdirect compatible relation. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s p : ℕ} {w : Operation D (Fin s)} [Fact p.Prime]
  {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)} {c : P.C}

private theorem copyHit {x : X} (e : x = z) (u : D x) (b : D z) :
    (copyDivisor e δ).r u (e.symm ▸ b) ↔ δ.r b (e ▸ u) := by
  subst x; exact ⟨δ.symm,δ.symm⟩

private theorem copyNC {x : X} (e : x = z) (cl : ∀ y, Closed (w y) (U y))
    (nc : ¬ BlockCentral (w z) (U z) (cl z) δ) :
    ¬ BlockCentral (w x) (U x) (cl x) (copyDivisor e δ) := by cases e; exact nc

theorem noPrimeLabelledChild [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (strong : ∀ x, Strong (w x) (U x)) (d : Divides (w z) (U z) δ)
    (nc : ¬ BlockCentral (w z) (U z) ((strong z).closed (hw z)) δ) (A : RootRowTrial P w U z δ c)
    (k : A.J.C) (i : A.J.scope k) (θ : Congruence (w (A.parent i.val)))
    (rect : Rectangular (A.J.rel k) i) (fork : ∀ a b, Fork (A.J.rel k) i a b ↔ θ.r a b)
    (arity : (s : ZMod p) = 1) (L : FaithfulLabels (w (A.parent i.val)) θ (primeSum p s) 0) : False := by
  classical
  let _ := Fintype.ofFinite A.Y
  let v := primeSum p s
  obtain ⟨wv,sv⟩ := primeSumLaws (hw z).1 arity
  let S := Option A.Y
  let E : S → Type | none => ZMod p | some y => D (A.parent y)
  let ops : Operation E (Fin s) | none => v | some y => w (A.parent y)
  let box : Restriction E | none => Set.univ | some y => U (A.parent y)
  let finiteE (y : S) : Finite (E y) := by cases y with
    | none => exact inferInstanceAs (Finite (ZMod p))
    | some u => exact inferInstanceAs (Finite (D (A.parent u)))
  let pack (f : Assign (D ∘ A.parent)) (label : ZMod p) : Assign E
    | none => label | some y => f y
  let rows (t : Assign E) := fun y : A.Y => t (some y)
  let R : Set (Assign E) := {t | ∃ b, SplitAt k i (rows t) b ∧ L.rel (rows t i.val) b (t none)}
  have stable : GloballyClosed ops R := by
    intro t h
    choose b split label using h
    exact ⟨_,splitMix k i _ A.compatible (fun n => rows (t n)) b split,L.closed _ _ _ label⟩
  have real (f : Assign (D ∘ A.parent)) (sol : f ∈ A.J.Sol) : pack f 0 ∈ R := by
    refine ⟨f i.val,⟨fun j _ => sol j,?_⟩,L.diagonal _⟩
    simpa [pack,rows,proj] using sol k
  let layer := traceLayer L.properTrace (hw _) (sp _)
  have restored (t : Assign E) (ok : t ∈ R) (zero : t none = 0) : rows t ∈ A.J.Sol := by
    obtain ⟨b,split,lb⟩ := ok
    exact closeSplit (w := fun y => w (A.parent y)) k i layer rect (fun a b h => (fork a b).mpr h) split ((L.detects lb).mpr zero)
  obtain ⟨K⟩ := minimalRootPins A.value A.large A.blocked
  obtain ⟨f,replacement,inV,other,atRow,anchor⟩ := commonCriticalSplit k i A.compatible (fun a => by
    obtain ⟨g,h,rfl⟩ := A.subdirect i.val a
    exact ⟨proj _ g,h k,rfl⟩) fork (A.critical k)
  let support : AnchorRelation θ := {
    rel a b := ∃ l, L.rel a b l
    closed a b h := by choose l hl using h; exact ⟨_,L.closed a b l hl⟩
    saturated := fun ⟨l,h⟩ a b => ⟨l,L.saturate h a b⟩
    diagonal := fun a => ⟨0,L.diagonal a⟩
    off := by obtain ⟨a,b,l,h,ne⟩ := L.nonzero; exact ⟨a,b,⟨l,h⟩,fun e => ne ((L.detects h).mp e)⟩ }
  obtain ⟨lab,labOk⟩ := anchor support
  have atLab : pack f lab ∈ R := ⟨_,⟨other,atRow⟩,labOk⟩
  have nz : lab ≠ 0 := fun e => A.blocked ⟨f,restored _ atLab e,inV⟩
  obtain ⟨g,good,within⟩ := A.large
  have full (j : S) (b : E j) : ∃ t ∈ R, t j = b := by
    cases j with
    | some y =>
      obtain ⟨h,sol,eq⟩ := A.subdirect y b
      exact ⟨pack h 0,real h sol,eq⟩
    | none =>
      let Z : Set (ZMod p) := (fun t : Assign E => t none) '' R
      have cl : Closed v Z := by
        intro u h
        choose t ok eq using h
        exact ⟨_,stable t ok,congrArg v (funext eq)⟩
      have z0 : (0 : ZMod p) ∈ Z := ⟨pack g 0,real g good,rfl⟩
      have zl : lab ∈ Z := ⟨_,atLab,rfl⟩
      have all := (primeSumSubset (by have := (hw z).1; omega) arity cl).resolve_left (fun one => nz (one zl z0))
      exact (show b ∈ Z from all.ge trivial)
  let J := Option K.sites
  let pos : J → S | none => none | some t => some t.val
  let γ : ∀ j : J, Congruence (ops (pos j)) | none => Congruence.equality v | some t => copyDivisor (w := w) (K.owned t) δ
  let target : ∀ j : J, E (pos j) | none => 0 | some t => (show D (A.parent t.val) from (K.owned t).symm ▸ A.value)
  have pri (y : S) : Strong (ops y) (box y) := by cases y with
    | none => exact .refl
    | some y => exact strong _
  have wn (y : S) : WNU (ops y) := by cases y with | none => exact wv | some y => exact hw _
  have spec (y : S) : Special.IsSpecial (ops y) := by cases y with | none => exact sv | some y => exact sp _
  have div (j : J) : Divides (ops (pos j)) (box (pos j)) (γ j) := by
    cases j with | none => exact primeSumDivisor (hw z).1 arity | some t => exact copyDivides (w := w) (U := U) (K.owned t) d
  have inside (t : Assign (D ∘ A.parent)) (h : ∀ y, t y ∈ U (A.parent y)) (b : ZMod p) :
      Inside box (pack t b) := by rintro (_ | y); exacts [trivial,h y]
  obtain ⟨t,ok,bounds,pins⟩ := jointNoncentralLinearPins wn spec R stable full box pri pos γ div target
    (fun j => j.isSome = true)
    (by rintro (_ | t) hit; · cases hit
        · exact copyNC (w := w) (U := U) (K.owned t) (fun y => (strong y).closed (hw y)) nc)
    (by rintro (_ | t) hit
        · exact ⟨primeDifference p s,fun _ _ => Iff.rfl,0,1,trivial,zero_ne_one⟩
        · exact (hit rfl).elim)
    (by refine ⟨pack f lab,atLab,inside f (fun y => (inV y).1) lab,?_⟩
        rintro (_ | t) h
        · cases h
        · exact (copyHit (w := w) (δ := δ) (K.owned t) _ _).mpr ((inV t.val).2 (K.owned t)))
    (by refine ⟨pack g 0,real g good,inside g within 0,?_⟩
        rintro (_ | t) h; exacts [rfl,(h rfl).elim])
  exact K.dead ⟨rows t,restored t ok (pins none),fun y => bounds (some y),fun i => pins (some i)⟩

end
end Question13.Geometry.LinearDescent.Fibres
