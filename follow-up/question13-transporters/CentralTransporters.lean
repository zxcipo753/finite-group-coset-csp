import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Abel

/-! Algebraic components of the central-transporter proof.
The quotient decision theorem, the chart existence theorem and the group coset
decision theorem are mathematical inputs in the accompanying paper. -/

namespace CentralTransporters

section MinimumRank
variable {A : Type*} [Fintype A] [DecidableEq A]
def imageSet (f : A → A) : Finset A := Finset.univ.image f

/-- Minimum rank is attained by a word; the collection need not be finite. -/
theorem hasMinimumWord {W : Type*} [Nonempty W] (act : W → A → A) :
    ∃ w : W, ∀ t : W, (imageSet (act w)).card ≤ (imageSet (act t)).card := by
  classical
  let P : Nat → Prop := fun k => ∃ t : W, (imageSet (act t)).card = k
  have hex : ∃ k, P k := ⟨_, Classical.choice (inferInstance : Nonempty W), rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  refine ⟨w, fun t => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨t, rfl⟩

/-- The minimum-rank sandwich maps the entire core onto itself. -/
theorem sandwich_image (e t : A → A)
    (minimal : (imageSet e).card ≤ (imageSet (fun a => e (t (e a)))).card) :
    (imageSet e).image (fun u => e (t u)) = imageSet e := by
  have hset : (imageSet e).image (fun u => e (t u)) =
      imageSet (fun a => e (t (e a))) := by
    simp [imageSet, Finset.image_image, Function.comp_def]
  rw [hset]
  apply Finset.eq_of_subset_of_card_le _ minimal
  intro u hu
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨t (e a), Finset.mem_univ _, ha⟩

/-- Every coordinate action which factors a surjection of the core is a
permutation of the finite coordinate projection. -/
theorem coordinate_bijective {E D : Type*} [Finite D] (p : E → D)
    (f : E → E) (g : D → D) (hp : Function.Surjective p) (hf : Function.Surjective f)
    (commutes : ∀ u, p (f u) = g (p u)) : Function.Bijective g := by
  apply Finite.surjective_iff_bijective.mp
  intro d
  obtain ⟨u, rfl⟩ := hp d
  obtain ⟨w, rfl⟩ := hf u
  exact ⟨p w, (commutes w).symm⟩
end MinimumRank

section Rows
variable {Q V W : Type*} [AddCommGroup V] [AddCommGroup W]
variable (m : Q → Q → Q → Q) (twist : Q → Q → Q → V)
variable (b : Q → W) (row : V →+ W)

def wordAction : List (Q × Q) → Q → Q
  | [], q => q
  | (a,c) :: w, q => wordAction w (m q a c)

def wordTwist : List (Q × Q) → Q → V
  | [], _ => 0
  | (a,c) :: w, q => twist q a c + wordTwist w (m q a c)

def wordConstant : List (Q × Q) → W
  | [] => 0
  | (a,c) :: w => - b a + b c + wordConstant w

variable (chart : ∀ u a c, b (m u a c) = b u - b a + b c + row (twist u a c))

include chart in
theorem word_law (w : List (Q × Q)) (u : Q) :
    b (wordAction m w u) = b u + wordConstant b w + row (wordTwist m twist w u) := by
  induction w generalizing u with
  | nil => simp [wordAction, wordConstant, wordTwist]
  | cons ac w ih =>
    obtain ⟨a,c⟩ := ac
    simp only [wordAction, wordConstant, wordTwist, map_add]
    rw [ih, chart]
    abel

include chart in
/-- A single anchor cancels every scope constant, even when the minimum word
does not fix the anchor. This statement uses an actual word in actual translations. -/
theorem anchor_law (w : List (Q × Q)) (u v q : Q) :
    let j := wordAction m w v
    let t := m u j q
    b (wordAction m w t) = b u - b v + b q +
      row (twist u j q + wordTwist m twist w t - wordTwist m twist w v) := by
  dsimp only
  rw [word_law m twist b row chart w (m u (wordAction m w v) q), chart,
    word_law m twist b row chart w v]
  simp only [map_add, map_sub]
  abel

/-- A point in the normalized source fibre goes to the original fibre, and
the converse holds for its preimage under the coordinate permutation. -/
theorem row_transport_iff (row : V →+ W) (weight z correction : V)
    (bu bv bq bg : W) (hz : row z = bq)
    (hg : bg = bu - bv + bq + row correction) :
    row (weight + z + correction) = bg ↔ row weight = bu - bv := by
  rw [map_add, map_add, hz, hg]
  exact ⟨fun h => add_right_cancel (add_right_cancel h),
    fun h => by rw [h]⟩
end Rows

section Permutations
/-- A label permutation and label-dependent translations acting on the common
fibre give a bijection of the whole coordinate carrier. -/
def skewPerm {D V : Type*} [AddGroup V] (g : Equiv.Perm D) (h : D → V) :
    Equiv.Perm (D × V) where
  toFun uv := (g uv.1, uv.2 + h uv.1)
  invFun uv := (g.symm uv.1, uv.2 - h (g.symm uv.1))
  left_inv := by rintro ⟨u,v⟩; simp
  right_inv := by rintro ⟨u,v⟩; simp

/-- The coordinatewise image of a source is exactly its target when membership
transports in both directions on a permutation-invariant label set. -/
theorem exact_image {A : Type*} (g : Equiv.Perm A) (source target : Set A)
    (membership : ∀ a, g a ∈ target ↔ a ∈ source) : g '' source = target := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (membership a).mpr ha
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    apply (membership _).mp
    simpa using hy

/-- The primitive CSP relation as an exact transporter. The same functions
for each coordinate act on every tuple in the source relation. The hypothesis
on the row is precisely the word identity specialized to a true primitive
projection. The ambient product may contain label tuples outside that projection. -/
theorem encoded_transporter {I : Type*} {D V : I → Type*}
    [∀ i, AddCommGroup (V i)] {W : Type*} [AddCommGroup W]
    (support : ((i : I) → D i) → Prop) (b : ((i : I) → D i) → W)
    (row : ((i : I) → V i) →+ W) (v : (i : I) → D i)
    (g : (i : I) → Equiv.Perm (D i)) (z : (i : I) → V i)
    (h : (i : I) → D i → V i) (bq : W)
    (label_iff : ∀ u, support (fun i => g i (u i)) ↔ support u)
    (legal : row z = bq)
    (normalized : ∀ u, support u →
      b (fun i => g i (u i)) = b u - b v + bq + row (fun i => h i (u i))) :
    let F := Equiv.piCongrRight (fun i => skewPerm (g i) (fun u => z i + h i u))
    F '' {a : (i : I) → D i × V i | support (fun i => (a i).1) ∧
          row (fun i => (a i).2) = b (fun i => (a i).1) - b v} =
         {a : (i : I) → D i × V i | support (fun i => (a i).1) ∧
          row (fun i => (a i).2) = b (fun i => (a i).1)} := by
  dsimp only
  apply exact_image
  intro a
  let u : (i : I) → D i := fun i => (a i).1
  let weight : (i : I) → V i := fun i => (a i).2
  let correction : (i : I) → V i := fun i => h i (u i)
  change (support (fun i => g i (u i)) ∧ row (weight + (z + correction)) =
    b (fun i => g i (u i))) ↔ support u ∧ row weight = b u - b v
  rw [label_iff, ← add_assoc]
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨hs, (row_transport_iff row weight z correction _ _ _ _ legal (normalized u hs)).mp hv⟩
  · rintro ⟨hs, hv⟩
    exact ⟨hs, (row_transport_iff row weight z correction _ _ _ _ legal (normalized u hs)).mpr hv⟩


/-- Applied to the action on subsets of a product, a nonempty transporter
is the left coset of the stabilizer of its source. -/
theorem transporter_coset {G A : Type*} [Group G] [MulAction G A]
    (source target : A) (g₀ : G) (hg₀ : g₀ • source = target) :
    {g : G | g • source = target} =
      (fun h : G => g₀ * h) '' (MulAction.stabilizer G source : Set G) := by
  ext g
  constructor
  · intro hg
    change g • source = target at hg
    refine ⟨g₀⁻¹ * g, ?_, by simp⟩
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, hg, ← hg₀, inv_smul_smul]
  · rintro ⟨h, hh, rfl⟩
    change (g₀ * h) • source = target
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp hh, hg₀]

/-- A single global family of transporters gives a single global assignment.
The same anchor is used at every occurrence of each variable. -/
theorem decode_global {X C : Type*} (A : X → Type*) (R : C → Type*)
    (restrict : (c : C) → ((x : X) → A x) → R c)
    (src dst : (c : C) → Set (R c)) (anchor : (x : X) → A x)
    (g : (x : X) → Equiv.Perm (A x)) (onScope : (c : C) → Equiv.Perm (R c))
    (naturality : ∀ c a, restrict c (fun x => g x (a x)) = onScope c (restrict c a))
    (inSource : ∀ c, restrict c anchor ∈ src c)
    (transports : ∀ c, (onScope c) '' (src c) = dst c) :
    ∃ a : (x : X) → A x, ∀ c, restrict c a ∈ dst c := by
  refine ⟨fun x => g x (anchor x), fun c => ?_⟩
  rw [naturality, ← transports c]
  exact ⟨restrict c anchor, inSource c, rfl⟩
end Permutations

#print axioms hasMinimumWord
#print axioms sandwich_image
#print axioms coordinate_bijective
#print axioms word_law
#print axioms anchor_law
#print axioms row_transport_iff
#print axioms skewPerm
#print axioms exact_image
#print axioms encoded_transporter
#print axioms transporter_coset
#print axioms decode_global

end CentralTransporters
