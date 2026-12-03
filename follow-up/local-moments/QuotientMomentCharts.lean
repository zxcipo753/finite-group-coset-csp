import Mathlib.Algebra.Group.Subgroup.Map

namespace QuotientMomentCharts

/-- Subtracting the locally readable representative loses no information. -/
theorem localChart_injective {A I : Type*} [Group A] (readout : A → I) (rep : I → A) :
    Function.Injective (fun a : A => (readout a, (rep (readout a))⁻¹ * a)) := by
  intro a b h
  have hLabel : readout a = readout b := congrArg Prod.fst h
  have hRest : (rep (readout a))⁻¹ * a = (rep (readout b))⁻¹ * b := congrArg Prod.snd h
  rw [hLabel] at hRest
  exact mul_left_cancel hRest

/-- The exact local image of the flag chart at an arbitrary context. Visibility,
local choice of representatives, and the global stabilizer identities are explicit. -/
theorem localChart_range {H A L I : Type*} [Group H] [Group A]
    (proj : H →* A) (stabilizer : Subgroup H)
    (flag : H → L) (lift : L → H) (visible : L → I)
    (readout : A → I) (rep : I → A)
    (onto : Function.Surjective visible)
    (read_flag : ∀ h, readout (proj h) = visible (flag h))
    (local_lift : ∀ v, proj (lift v) = rep (visible v))
    (stabilizes : ∀ h, (lift (flag h))⁻¹ * h ∈ stabilizer)
    (label_lift : ∀ v b, b ∈ stabilizer → flag (lift v * b) = v) (u : I × A) :
    (∃ h : H, (readout (proj h), (rep (readout (proj h)))⁻¹ * proj h) = u) ↔
      u.2 ∈ stabilizer.map proj := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(lift (flag h))⁻¹ * h, stabilizes h, ?_⟩
    change proj ((lift (flag h))⁻¹ * h) = (rep (readout (proj h)))⁻¹ * proj h
    rw [map_mul, map_inv, local_lift, read_flag]
  · rcases u with ⟨i, a⟩
    rintro ⟨b, hb, eq_a⟩
    obtain ⟨v, hv⟩ := onto i
    have hr : readout (proj (lift v * b)) = i := by
      rw [read_flag, label_lift v b hb, hv]
    refine ⟨lift v * b, Prod.ext hr ?_⟩
    change (rep (readout (proj (lift v * b))))⁻¹ * proj (lift v * b) = a
    rw [hr, map_mul, local_lift, hv, inv_mul_cancel_left]
    exact eq_a

section ConditionalHeap

variable {K G : Type*} [Group K] [Group G] [DecidableEq K]

def masked (x y z : K × G) : K × G :=
  (x.1 * y.1⁻¹ * z.1, if x.1 = y.1 then x.2 * y.2⁻¹ * z.2 else x.2)

def transfer (x y : K × G) : K × G := masked x y (masked y x y)

theorem transfer_eq (x y : K × G) :
    transfer x y = (y.1, if x.1 = y.1 then y.2 else x.2) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  by_cases h : a = b
  · subst b
    simp [transfer, masked, mul_assoc]
  · simp [transfer, masked, h, Ne.symm h, mul_assoc]

theorem productHeap_term (x y z : K × G) :
    transfer (masked x (transfer y x) z) (masked x y z) =
      (x.1 * y.1⁻¹ * z.1, x.2 * y.2⁻¹ * z.2) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  by_cases h : a = b
  · subst b
    simp [transfer_eq, masked]
  · have different : c ≠ (a * b⁻¹) * c := by
      intro equality
      have hmul : (1 : K) * c = (a * b⁻¹) * c := by simpa only [one_mul] using equality
      exact h (mul_inv_eq_one.mp (mul_right_cancel hmul).symm)
    simp [transfer_eq, masked, h, Ne.symm h, different]

end ConditionalHeap

#print axioms localChart_injective
#print axioms localChart_range
#print axioms productHeap_term

end QuotientMomentCharts
