/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.SectionInduction

/-!
# Corollary 4.3 for permutation wreath products

For a non-abelian simple group `S`, a group `B` with `Inn(S) ≤ B ≤ Aut(S)` and a group `P` of
permutations of `m ≥ 1` points, the wreath product `B ≀ P` has no abelian normal subgroup other
than the trivial one: such a subgroup commutes with the base `Inn(S)^m`, whose centralizer is
trivial. So the general form of Corollary 4.3 applies.
-/

namespace CosetCSP

namespace WreathAux

variable {S : Type} [Group S] {B : Subgroup (MulAut S)} {m : ℕ} {P : Subgroup (Equiv.Perm (Fin m))}

/-- The inner automorphisms, as elements of `B`. -/
def inner (hB : (MulAut.conj : S →* MulAut S).range ≤ B) : S →* B :=
  (MulAut.conj : S →* MulAut S).codRestrict B fun s => hB ⟨s, rfl⟩

/-- The base `Inn(S)^m` inside the wreath product. -/
def base (hB : (MulAut.conj : S →* MulAut S).range ≤ B) : (Fin m → S) →* Wreath B P :=
  (SemidirectProduct.inl : (Fin m → B) →* Wreath B P).comp ((inner hB).compLeft (Fin m))

theorem inner_injective [IsSimpleGroup S] (hS : ¬ ∀ a b : S, a * b = b * a)
    (hB : (MulAut.conj : S →* MulAut S).range ≤ B) : Function.Injective (inner hB) := by
  refine (injective_iff_map_eq_one _).mpr fun s hs => ?_
  have hconj : MulAut.conj s = 1 := congrArg Subtype.val hs
  have hc : s ∈ Subgroup.center S := by
    refine Subgroup.mem_center_iff.mpr fun x => ?_
    have h : s * x * s⁻¹ = x := by
      have := congrArg (fun f : MulAut S => f x) hconj
      simpa [MulAut.conj_apply] using this
    calc x * s = s * x * s⁻¹ * s := by rw [h]
      _ = s * x := by group
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · rwa [h, Subgroup.mem_bot] at hc
  · refine absurd (fun a b => ?_) hS
    have : a ∈ Subgroup.center S := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp this b).symm

theorem base_injective [IsSimpleGroup S] (hS : ¬ ∀ a b : S, a * b = b * a)
    (hB : (MulAut.conj : S →* MulAut S).range ≤ B) :
    Function.Injective (base (P := P) hB) := by
  intro f g h
  have h' := SemidirectProduct.inl_injective h
  exact funext fun ω => inner_injective hS hB (congrFun h' ω)

/-- Conjugation of the base by an element of the wreath product. -/
theorem conj_base (hB : (MulAut.conj : S →* MulAut S).range ≤ B) (w : Wreath B P)
    (f : Fin m → S) :
    w * base hB f * w⁻¹ =
      base hB fun ω => (w.left ω : MulAut S) (f ((w.right : Equiv.Perm (Fin m))⁻¹ ω)) := by
  have haut : ∀ (α : MulAut S) (s : S), α * MulAut.conj s * α⁻¹ = MulAut.conj (α s) := by
    intro α s
    refine MulEquiv.ext fun x => ?_
    change α (s * α.symm x * s⁻¹) = α s * x * (α s)⁻¹
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  have hinl : ∀ h : Fin m → B, w * (SemidirectProduct.inl h : Wreath B P) * w⁻¹ =
      SemidirectProduct.inl
        (w.left * (permAut (Fin m) B).comp P.subtype w.right h * w.left⁻¹) := by
    intro h
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right w]
    rw [map_mul, map_mul, map_inv, SemidirectProduct.inl_aut, map_inv, mul_inv_rev]
    group
  change w * SemidirectProduct.inl ((inner hB).compLeft (Fin m) f) * w⁻¹ = _
  rw [hinl]
  refine congrArg SemidirectProduct.inl (funext fun ω => Subtype.ext ?_)
  exact haut (w.left ω : MulAut S) (f ((w.right : Equiv.Perm (Fin m))⁻¹ ω))

/-- The wreath product has no abelian normal subgroup other than the trivial one. -/
theorem eq_bot_of_abelian [IsSimpleGroup S] (hS : ¬ ∀ a b : S, a * b = b * a)
    (hB : (MulAut.conj : S →* MulAut S).range ≤ B) (A : Subgroup (Wreath B P)) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : A = ⊥ := by
  -- `A` meets the base trivially
  have hbase : ∀ f : Fin m → S, base hB f ∈ A → f = 1 := by
    intro f hf
    funext ω
    set H : Subgroup (Fin m → S) := A.comap (base hB) with hH
    have hn : (H.map (Pi.evalMonoidHom (fun _ : Fin m => S) ω)).Normal :=
      Subgroup.Normal.map inferInstance _ fun s => ⟨fun _ => s, rfl⟩
    have := hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (H.map (Pi.evalMonoidHom (fun _ : Fin m => S) ω)) with h | h
    · have : f ω ∈ H.map (Pi.evalMonoidHom (fun _ : Fin m => S) ω) := ⟨f, hf, rfl⟩
      rwa [h, Subgroup.mem_bot] at this
    · refine absurd (fun a b => ?_) hS
      obtain ⟨u, hu, rfl⟩ : a ∈ H.map (Pi.evalMonoidHom (fun _ : Fin m => S) ω) :=
        h ▸ Subgroup.mem_top _
      obtain ⟨v, hv, rfl⟩ : b ∈ H.map (Pi.evalMonoidHom (fun _ : Fin m => S) ω) :=
        h ▸ Subgroup.mem_top _
      have huv : u * v = v * u := by
        refine base_injective (P := P) hS hB ?_
        rw [map_mul, map_mul]
        exact hA _ hu _ hv
      rw [← map_mul, ← map_mul, huv]
  refine (Subgroup.eq_bot_iff_forall A).mpr fun w hw => ?_
  -- so every element of `A` centralizes the base
  have hfix : ∀ f : Fin m → S,
      (fun ω => (w.left ω : MulAut S) (f ((w.right : Equiv.Perm (Fin m))⁻¹ ω))) = f := by
    intro f
    set f' : Fin m → S :=
      fun ω => (w.left ω : MulAut S) (f ((w.right : Equiv.Perm (Fin m))⁻¹ ω)) with hf'
    have hc : base (P := P) hB (f' * f⁻¹) ∈ A := by
      have h1 : base hB (f' * f⁻¹) = w * (base hB f * w⁻¹ * (base hB f)⁻¹) := by
        rw [map_mul, map_inv, hf', ← conj_base]
        group
      rw [h1]
      exact mul_mem hw (Subgroup.Normal.conj_mem inferInstance _ (inv_mem hw) _)
    exact mul_inv_eq_one.mp (hbase _ hc)
  have hσ : ∀ ω, (w.right : Equiv.Perm (Fin m))⁻¹ ω = ω := by
    intro ω
    by_contra hne
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    have h := congrFun (hfix (Pi.mulSingle ((w.right : Equiv.Perm (Fin m))⁻¹ ω) s)) ω
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne)] at h
    exact hs ((w.left ω : MulAut S).injective (h.trans (map_one _).symm))
  refine SemidirectProduct.ext ?_ ?_
  · funext ω
    refine Subtype.ext (MulEquiv.ext fun s => ?_)
    have h := congrFun (hfix fun _ => s) ω
    exact h
  · refine Subtype.ext ?_
    have h : (w.right : Equiv.Perm (Fin m))⁻¹ = 1 := Equiv.ext hσ
    exact inv_eq_one.mp h

end WreathAux

open WreathAux in
/-- Corollary 4.3 for the permutation wreath product `B ≀ P`, from the class form of
Theorem 4.2. -/
theorem cor_4_3_of (hadj : AdjoinsMonolith) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (_hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hS : ¬ ∀ a b : S, a * b = b * a)
    (B : Subgroup (MulAut S)) (hB : (MulAut.conj : S →* MulAut S).range ≤ B)
    (m : ℕ) (hm : 0 < m) (P : Subgroup (Equiv.Perm (Fin m)))
    (hquot : ∀ (N : Subgroup (Wreath B P)) [N.Normal], N ≠ ⊥ →
      ∃ i, Nonempty (Wreath B P ⧸ N ≃* G i))
    (hproper : ∀ H : Subgroup (Wreath B P), H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Wreath B P)) r k := by
  have : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) DFunLike.coe_injective
  have : Finite (Wreath B P) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have : Nontrivial (Wreath B P) := by
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    refine ⟨base hB (Pi.mulSingle ⟨0, hm⟩ s), 1, fun h => hs ?_⟩
    have h1 := congrFun (base_injective (P := P) hS hB (h.trans (map_one _).symm)) ⟨0, hm⟩
    rwa [Pi.mulSingle_eq_same] at h1
  refine cor_4_3_general_of hadj G hsolve (Wreath B P) (fun M hM hab => ?_) hquot hproper r hr
  have := hM.1
  exact hM.2.1 (eq_bot_of_abelian hS hB M hab)

end CosetCSP
