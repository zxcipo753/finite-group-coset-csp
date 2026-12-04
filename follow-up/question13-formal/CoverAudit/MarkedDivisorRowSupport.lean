import CoverAudit.DivisorRowAlgebra
import CoverAudit.ProjectedDivisorFamily
import CoverAudit.MarkedDividingTrial

/-! A nonempty row in the box marked by all dividing classes supports
each of its allowed coordinate values (the dividing case of Zhuk's
Lemma 31). The representative constructed below is an actual row tuple. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction TreeReduction
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

/-- A description on the original sort, with a prescribed marked point. -/
def MarkedByDivisors (w : (Fin s → I) → I) (U V : Set I) (a : I) : Prop :=
  ∃ F : Set (Congruence w), (∀ δ ∈ F, Divides w U δ) ∧ V = markedClass U F a

theorem markedClass_recenter {A : Type} {v : (Fin s → A) → A} {V : Set A} {F : Set (Congruence v)}
    {a b : A} (member : b ∈ markedClass V F a) : markedClass V F b = markedClass V F a := by
  ext x
  exact ⟨fun h => ⟨h.1,fun δ m => δ.trans (h.2 δ m) (member.2 δ m)⟩,
    fun h => ⟨h.1,fun δ m => δ.trans (h.2 δ m) (δ.symm (member.2 δ m))⟩⟩

theorem rowDivisorProjection [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) {U V : Restriction D} (strong : ∀ i, Strong (w i) (U i))
    (i : I) (free : Free (w i) (U i)) (one : ∀ b ∈ U i, ∃ t ∈ R, t i = b ∧ Inside U t)
    {a : Assign D} (ar : a ∈ R) (au : Inside U a) (desc : ∀ j, MarkedByDivisors (w j) (U j) (V j) (a j)) :
    MarkedByDivisors (w i) (U i) ((fun t => t i) '' {t | t ∈ R ∧ Inside V t}) (a i) := by
  classical
  choose G good mask using desc
  let E := ↥R
  let op := DivisorRows.operation closed
  let f := DivisorRows.port (R := R)
  have hom (x : I) : OpHom (f x) op (w x) := DivisorRows.portHom closed x
  have sur (x : I) : Function.Surjective (f x) := DivisorRows.portOnto onto x
  obtain ⟨wn,spec⟩ := DivisorRows.laws closed hw sp i
  let T (x : I) := f x ⁻¹' U x
  let H : Set E := ⋂ x, T x
  let z : E := ⟨a,ar⟩
  have hz : z ∈ H := Set.mem_iInter.mpr au
  have prior (x : I) : Strong op (T x) := (strong x).preimage (hom x) (sur x) wn (hw x)
  have hs := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn spec T prior ⟨z,hz⟩
  have image : f i '' H = U i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact Set.mem_iInter.mp hu i
    · intro y hy
      obtain ⟨r,hr,eq,inside⟩ := one y hy
      exact ⟨⟨r,hr⟩,Set.mem_iInter.mpr inside,eq⟩
  let F : Set (Congruence op) := {θ | ∃ x, ∃ δ ∈ G x, θ = pullCongr (hom x) δ}
  have divisors (θ) (hθ : θ ∈ F) : Divides op H θ := by
    obtain ⟨x,δ,m,rfl⟩ := hθ
    exact dividesOnStrongSubset wn spec (prior x) hs (Set.iInter_subset T x) ⟨z,hz⟩
      ((good x δ m).preimage (hom x) (sur x) wn ((strong x).closed (hw x)))
  have eq : (fun t : Assign D => t i) '' {t | t ∈ R ∧ Inside V t} = f i '' markedClass H F z := by
    ext b
    constructor
    · rintro ⟨r,⟨hr,rv⟩,rfl⟩
      have tests (j : I) : r j ∈ markedClass (U j) (G j) (a j) := mask j ▸ rv j
      refine ⟨⟨r,hr⟩,⟨Set.mem_iInter.mpr (fun j => (tests j).1),?_⟩,rfl⟩
      rintro _ ⟨j,δ,m,rfl⟩
      exact (tests j).2 δ m
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u.val,⟨u.property,fun j => ?_⟩,rfl⟩
      rw [mask j]
      exact ⟨Set.mem_iInter.mp hu.1 j,fun δ m => hu.2 _ ⟨j,δ,m,rfl⟩⟩
  obtain ⟨G',good',projection⟩ := imageMarkedDivisorFamily (hom i) (sur i) wn spec (hw i) (sp i)
    hs (strong i) free image F divisors hz
  exact ⟨G',good',eq.trans projection⟩

theorem markedDivisorRowSupport [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) {U : Restriction D} (strong : ∀ i, Strong (w i) (U i))
    (free : ∀ i, Free (w i) (U i))
    (one : ∀ i b, b ∈ U i → ∃ t ∈ R, t i = b ∧ Inside U t) {a : Assign D}
    (live : ∃ t ∈ R, Inside (divisorBox w U a) t) (i : I) {b : D i} (hb : b ∈ divisorBox w U a i) :
    ∃ t ∈ R, t i = b ∧ Inside (divisorBox w U a) t := by
  obtain ⟨t,ht,inside⟩ := live
  have desc (j) : MarkedByDivisors (w j) (U j) (divisorBox w U a j) (t j) :=
    ⟨_,fun δ d => d,(markedClass_recenter (inside j)).symm⟩
  obtain ⟨G,good,eq⟩ := rowDivisorProjection hw sp R closed onto strong i (free i) (one i) ht
    (fun j => (inside j).1) desc
  have mem : b ∈ markedClass (U i) G (t i) := ⟨hb.1,fun δ m =>
    δ.trans (hb.2 δ (good δ m)) (δ.symm ((inside i).2 δ (good δ m)))⟩
  obtain ⟨r,⟨hr,rv⟩,value⟩ := eq.symm ▸ mem
  exact ⟨r,hr,value,rv⟩

theorem oneConsistentMarkedDivisorBox [Finite I] [∀ i, Finite (D i)] {P : Instance I D}
    (hw : ∀ i, WNU (w i)) (sp : ∀ i, Special.IsSpecial (w i)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    {U : Restriction D} (strong : ∀ i, Strong (w i) (U i)) (free : ∀ i, Free (w i) (U i))
    (one : OneConsistent P U) {a : Assign D} (live : ∀ c, ∃ t ∈ P.rel c, ∀ j, t j ∈ divisorBox w U a j.val) :
    OneConsistent P (divisorBox w U a) := by
  intro c i b hb
  exact markedDivisorRowSupport (w := fun j : P.scope c => w j.val) (fun j => hw j.val) (fun j => sp j.val)
    (P.rel c) (poly c) (sd c) (U := fun j => U j.val) (fun j => strong j.val) (fun j => free j.val)
    (one c) (a := fun j => a j.val) (live c) i hb

end
end Question13.Geometry.LinearDescent.Fibres
