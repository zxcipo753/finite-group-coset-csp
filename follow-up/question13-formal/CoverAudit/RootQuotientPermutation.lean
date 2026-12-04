import CoverAudit.DivisorTraceMaps
import CoverAudit.DivisorPrimeCoordinates
import CoverAudit.RootPinSelection

/-! In a full predecessor, a minimal conflict on a noncentral root has
exactly two copies. Its unrestricted two-copy projection is the graph
of an automorphism of the whole dividing quotient, after saturation. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D} {z : X}
  {δ : Congruence (w z)} {c : P.C}

def MovingRootPair (A : RootRowTrial P w U z δ c) : Prop :=
  ∃ (i j : A.Y) (_ : i ≠ j) (hi : A.parent i = z) (hj : A.parent j = z)
    (e : Quotient δ.toSetoid ≃ Quotient δ.toSetoid),
    OpHom e (classOperation δ) (classOperation δ) ∧ e (classMap δ A.value) ≠ classMap δ A.value ∧
      ∀ a b : D z, e (classMap δ a) = classMap δ b ↔
        ∃ f ∈ A.J.Sol, δ.r (hi ▸ f i) a ∧ δ.r (hj ▸ f j) b

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem equalCopies {x y : X} (ex : x = z) (ey : y = z) {S : Set (D z)}
    (cl : Closed (w z) S) (d : Divides (w z) S δ) (nc : ¬ BlockCentral (w z) S cl δ)
    (T : Bridge (copyDivisor ex δ) (copyDivisor ey δ)) :
    ∃ e : Quotient δ.toSetoid ≃ Quotient δ.toSetoid, OpHom e (classOperation δ) (classOperation δ) ∧
      ∀ a b : D z, T.trace (ex.symm ▸ a) (ey.symm ▸ b) ↔ e (classMap δ a) = classMap δ b := by
  subst x; subst y
  exact quotientIsoOfBridge cl cl d d nc nc T

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem atCopy {x : X} (ex : x = z) (v : D x) (a : D z) :
    (copyDivisor ex δ).r v (ex.symm ▸ a) ↔ δ.r (ex ▸ v) a := by cases ex; rfl

omit [Fintype X] [DecidableEq X] in
theorem movingPairOfConflict {Y : Type} [Finite Y] [DecidableEq Y] {p : Y → X}
    {J : Instance Y (D ∘ p)} {b₀ : D z} (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (d : Divides (w z) Set.univ δ) (nc : ¬ BlockCentral (w z) Set.univ (fun _ _ => trivial) δ)
    (poly : Preserves J (fun y => w (p y))) (sd : SolutionSubdirect J)
    (K : RootPinConflict J (fun _ => Set.univ) z δ b₀) :
    ∃ (i j : Y) (_ : i ≠ j) (hi : p i = z) (hj : p j = z)
      (e : Quotient δ.toSetoid ≃ Quotient δ.toSetoid),
      OpHom e (classOperation δ) (classOperation δ) ∧ e (classMap δ b₀) ≠ classMap δ b₀ ∧
        ∀ a b : D z, e (classMap δ a) = classMap δ b ↔
          ∃ f ∈ J.Sol, δ.r (hi ▸ f i) a ∧ δ.r (hj ▸ f j) b := by
  classical
  let U : Restriction D := fun _ => Set.univ
  have strong (x : X) : Strong (w x) (U x) := .refl
  obtain ⟨u,mem⟩ := K.nonempty
  let i : K.sites := ⟨u,mem⟩
  have next : ∃ j : K.sites, i ≠ j := by
    by_contra! no
    let base : D (p i.val) := (K.owned i).symm ▸ b₀
    obtain ⟨f,ok,eq⟩ := sd i.val base
    apply K.dead
    exact ⟨f,ok,fun _ => trivial,fun k => by
      rw [← no k,eq]⟩
  obtain ⟨j,ij⟩ := next
  have only (k : K.sites) : k = i ∨ k = j := by
    by_contra! other
    exact nc (K.centralOfThree hw sp strong d poly sd ij (Ne.symm other.1) (Ne.symm other.2))
  obtain ⟨T,trace⟩ := K.bridges hw sp strong d poly sd ij
  obtain ⟨e,hom,read⟩ := equalCopies (δ := δ) (S := Set.univ) (K.owned i) (K.owned j) (fun _ _ => trivial) d nc T
  have graph (a b : D z) : e (classMap δ a) = classMap δ b ↔
      ∃ f ∈ J.Sol, δ.r (K.owned i ▸ f i.val) a ∧ δ.r (K.owned j ▸ f j.val) b := by
    rw [← read,trace]
    exact ⟨fun ⟨f,h,atI,atJ⟩ => ⟨f,h,(atCopy _ _ _).mp atI,(atCopy _ _ _).mp atJ⟩,
      fun ⟨f,h,atI,atJ⟩ => ⟨f,h,(atCopy _ _ _).mpr atI,(atCopy _ _ _).mpr atJ⟩⟩
  refine ⟨i.val,j.val,fun h => ij (Subtype.ext h),K.owned i,K.owned j,e,hom,?_,graph⟩
  intro fixed
  obtain ⟨f,ok,atI,atJ⟩ := (graph _ _).mp fixed
  apply K.dead
  refine ⟨f,ok,fun _ => trivial,fun k => ?_⟩
  rcases only k with rfl | rfl
  · exact (atCopy _ _ _).mpr atI
  · exact (atCopy _ _ _).mpr atJ

omit [Fintype X] [DecidableEq X] in
theorem movingPairAtFull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (d : Divides (w z) Set.univ δ) (nc : ¬ BlockCentral (w z) Set.univ (fun _ _ => trivial) δ)
    (A : RootRowTrial P w (fun _ => Set.univ) z δ c) : MovingRootPair A := by
  obtain ⟨K⟩ := minimalRootPins A.value A.large A.blocked
  exact movingPairOfConflict hw sp d nc A.compatible A.subdirect K

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
/-- A splitting central dividing root on a full predecessor delivers
exactly the prime-field data consumed by the existing cover theorem. -/
theorem fullPrimeOfBlockCentral (hw : WNU (w z)) (sp : Special.IsSpecial (w z))
    (d : Divides (w z) Set.univ δ) (split : ∃ a b, ¬ δ.r a b)
    (central : BlockCentral (w z) Set.univ (fun _ _ => trivial) δ) :
    FullPrimeDivisor w (fun _ => Set.univ) := by
  obtain ⟨a,b,off⟩ := split
  exact ⟨rfl,z,δ,d,⟨a,trivial,b,trivial,off⟩,primeCoordinatesAtFull hw sp d central ⟨a,b,off⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres
