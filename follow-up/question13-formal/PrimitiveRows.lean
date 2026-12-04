import CentralCoordinates
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Simultaneous affine rows of a primitive relation in central Mal'tsev coordinates. -/
namespace Question13
namespace Central
noncomputable section

namespace Affine
variable {Q V : Type*} [AddCommGroup V]

/-- Translations that stabilize every fibre of the same relation. -/
def direction (P : Q → V → Prop) : AddSubgroup V where
  carrier := {d | ∀ q z, P q (z + d) ↔ P q z}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb q z
    rw [← add_assoc]
    exact (hb q (z + a)).trans (ha q z)
  neg_mem' := by
    intro a ha q z
    simpa using (ha q (z + -a)).symm

abbrev Supported (P : Q → V → Prop) (q : Q) := ∃ v, P q v
abbrev row (P : Q → V → Prop) : V →+ V ⧸ direction P := QuotientAddGroup.mk' _

def offset (P : Q → V → Prop) (q : Q) : V ⧸ direction P := by
  classical
  exact if h : Supported P q then row P (Classical.choose h) else 0

theorem sameDirection (P : Q → V → Prop)
    (shift : ∀ {r s x y z}, P r x → P s y → P s z → P r (x + (z - y)))
    {s : Q} {y z : V} (hy : P s y) (hz : P s z) : z - y ∈ direction P := by
  intro r x
  constructor
  · intro h
    have k := shift h hz hy
    convert k using 1
    abel
  · exact fun h => shift h hy hz

/-- Exactly one coset of the same subgroup above every supported label. -/
theorem row_iff (P : Q → V → Prop)
    (shift : ∀ {r s x y z}, P r x → P s y → P s z → P r (x + (z - y)))
    (q : Q) (z : V) : P q z ↔ Supported P q ∧ row P z = offset P q := by
  classical
  constructor
  · intro hz
    have h : Supported P q := ⟨z,hz⟩
    refine ⟨h, ?_⟩
    rw [offset, dif_pos h]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      (sameDirection P shift (Classical.choose_spec h) hz)
  · rintro ⟨h, eq⟩
    rw [offset, dif_pos h] at eq
    have hdir : z - Classical.choose h ∈ direction P := QuotientAddGroup.eq_iff_sub_mem.mp eq
    have hz := (hdir q (Classical.choose h)).mpr (Classical.choose_spec h)
    convert hz using 1
    abel
end Affine

namespace Rows
variable {I : Type*} {A : I → Type*} (S : (i : I) → Algebra (A i)) (o : ∀ i, A i)

abbrev Labels := ∀ i, (S i).Label
abbrev Vectors := ∀ i, (S i).Fiber (o i)
def readTuple (q : Labels S) (v : Vectors S o) : ∀ i, A i :=
  fun i => ((S i).chart (o i)).symm (q i, v i)
def labelM (q r s : Labels S) : Labels S :=
  fun i => (S i).labelOp (q i) (r i) (s i)
def defect (q r s : Labels S) : Vectors S o :=
  fun i => (S i).twist (o i) (q i) (r i) (s i)
def holds (R : Set (∀ i, A i)) (q : Labels S) (v : Vectors S o) : Prop :=
  readTuple S o q v ∈ R
def Compatible (R : Set (∀ i, A i)) : Prop :=
  ∀ ⦃x y z⦄, x ∈ R → y ∈ R → z ∈ R → (fun i => (S i).m (x i) (y i) (z i)) ∈ R

@[simp] theorem read_label (q : Labels S) (v : Vectors S o) (i : I) :
    (S i).label (readTuple S o q v i) = q i :=
  congrArg Prod.fst (((S i).chart (o i)).apply_symm_apply (q i,v i))
@[simp] theorem read_coord (q : Labels S) (v : Vectors S o) (i : I) :
    (S i).coord (o i) (readTuple S o q v i) = v i :=
  congrArg Prod.snd (((S i).chart (o i)).apply_symm_apply (q i,v i))

theorem closed_coords (R : Set (∀ i, A i)) (hc : Compatible S R)
    {q r s : Labels S} {u v w : Vectors S o}
    (hu : holds S o R q u) (hv : holds S o R r v) (hw : holds S o R s w) :
    holds S o R (labelM S q r s) (u - v + w + defect S o q r s) := by
  have eq : (fun i => (S i).m (readTuple S o q u i) (readTuple S o r v i)
      (readTuple S o s w i)) = readTuple S o (labelM S q r s) (u - v + w + defect S o q r s) := by
    funext i
    apply ((S i).chart (o i)).injective
    apply Prod.ext
    · change (S i).label _ = (S i).label _
      rw [(S i).label_m, read_label, read_label, read_label, read_label]
      rfl
    · change (S i).coord (o i) _ = (S i).coord (o i) _
      rw [(S i).coord_m]
      simp
      rfl
  unfold holds
  rw [← eq]
  exact hc hu hv hw

theorem shift (R : Set (∀ i, A i)) (hc : Compatible S R)
    {q r : Labels S} {u v w : Vectors S o}
    (hu : holds S o R q u) (hv : holds S o R r v) (hw : holds S o R r w) :
    holds S o R q (u + (w - v)) := by
  have h := closed_coords S o R hc hu hv hw
  have hq : labelM S q r r = q := by
    funext i
    simp [labelM, Algebra.labelOp, (S i).diagRight]
  have hd : defect S o q r r = 0 := by
    funext i
    simp [defect, Algebra.twist, (S i).diagRight]
  rw [hq, hd, add_zero] at h
  convert h using 1
  abel

theorem primitiveRow (R : Set (∀ i, A i)) (hc : Compatible S R)
    (q : Labels S) (v : Vectors S o) :
    holds S o R q v ↔ Affine.Supported (holds S o R) q ∧
      Affine.row (holds S o R) v = Affine.offset (holds S o R) q :=
  Affine.row_iff (holds S o R) (fun hu hv hw => shift S o R hc hu hv hw) q v

/-- The affine row identity, derived on all supported labels from closure of
the original relation under the actual operation. -/
theorem primitiveLaw (R : Set (∀ i, A i)) (hc : Compatible S R)
    {q r s : Labels S} (hq : Affine.Supported (holds S o R) q)
    (hr : Affine.Supported (holds S o R) r) (hs : Affine.Supported (holds S o R) s) :
    let P := holds S o R
    Affine.offset P (labelM S q r s) = Affine.offset P q - Affine.offset P r +
      Affine.offset P s + Affine.row P (defect S o q r s) := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := hr
  obtain ⟨w, hw⟩ := hs
  have h := ((primitiveRow S o R hc _ _).mp (closed_coords S o R hc hu hv hw)).2.symm
  rw [map_add, map_add, map_sub, ((primitiveRow S o R hc _ _).mp hu).2,
    ((primitiveRow S o R hc _ _).mp hv).2, ((primitiveRow S o R hc _ _).mp hw).2] at h
  exact h
end Rows
end
end Central
end Question13
