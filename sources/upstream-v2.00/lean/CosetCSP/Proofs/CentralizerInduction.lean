/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.SectionInduction
import CosetCSP.Proofs.LiftGroups

/-!
# Induction steps with a solvable normal subgroup centralized by the derived limit

Both results take the class form of the lifting theorem as a hypothesis, `CentralizerLifts`.

* `thm_4_4_of`: Theorem 4.4.
* `solves_sections_central_of`: a finite family closed under subgroups and quotients, in which the
  minimal normal subgroup of every non-solvable monolithic member is non-abelian or is centralized
  by the derived limit, is solved at every arity (with the class form of Theorem 4.2).
-/

namespace CosetCSP

open ClassInductionAux SectionInductionAux

/-- The class form of the lifting theorem: if `Coh_k₀` solves the instances of arity `r` over a
class `𝒬` which is closed under isomorphism and subgroups, and `Coh_ks` solves those over the
finite solvable groups of order at most `n`, then `Coh_{max (k₀ + r) ks}` solves the instances over
the finite groups of order at most `n` with a solvable normal subgroup `N` which the derived limit
centralizes and whose quotient lies in `𝒬`. -/
def CentralizerLifts : Prop :=
  ∀ (𝒬 : GroupClass),
    (∀ (K K' : Type) [Group K] [Group K'], 𝒬 K → Nonempty (K ≃* K') → 𝒬 K') →
    (∀ (K : Type) [Group K], 𝒬 K → ∀ H : Subgroup K, 𝒬 H) →
    ∀ (n r k₀ ks : ℕ), 1 ≤ r → CohSolves 𝒬 r k₀ →
      CohSolves (fun (K : Type) [Group K] => Finite K ∧ Group.IsSolvable K ∧ Nat.card K ≤ n)
        r ks →
      CohSolves (fun (K : Type) [Group K] => Finite K ∧ Nat.card K ≤ n ∧
          ∃ (N : Subgroup K) (_ : N.Normal), Group.IsSolvable N ∧ ⁅derivedLimit K, N⁆ = ⊥ ∧
            𝒬 (K ⧸ N))
        r (max (k₀ + r) ks)

/-- One step: a finite group `Γ` with a solvable normal subgroup which the derived limit
centralizes and whose quotient lies in the class can be added to the class. -/
theorem solves_adjoin_central (h : CentralizerLifts) (𝒬 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒬 K → Nonempty (K ≃* K') → 𝒬 K')
    (hsub : ∀ (K : Type) [Group K], 𝒬 K → ∀ H : Subgroup K, 𝒬 H) (n : ℕ)
    (hfin : ∀ (K : Type) [Group K], 𝒬 K → Finite K ∧ Nat.card K ≤ n)
    (Γ : Type) [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal] (hN : Group.IsSolvable N)
    (hcen : ⁅derivedLimit Γ, N⁆ = ⊥) (hq : 𝒬 (Γ ⧸ N)) (r : ℕ) (hr : 1 ≤ r)
    (hQ : ∃ k₀ : ℕ, CohSolves 𝒬 r k₀) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => 𝒬 K ∨ Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k₀, hk₀⟩ := hQ
  obtain ⟨ks, hks⟩ := solves_solvable_of_card_le (max n (Nat.card Γ)) r hr
  refine ⟨_, cohSolves_mono (fun K _ hK => ?_)
    (h 𝒬 hiso hsub (max n (Nat.card Γ)) r k₀ ks hr hk₀ hks)⟩
  rcases hK with hK | ⟨⟨e⟩⟩
  · obtain ⟨hf, hc⟩ := hfin K hK
    refine ⟨hf, hc.trans (le_max_left _ _), ⊥, inferInstance, inferInstance,
      Subgroup.commutator_bot_right _, ?_⟩
    exact hiso K _ hK ⟨(QuotientGroup.quotientBot (G := K)).symm⟩
  · have : Finite K := Finite.of_equiv _ e.symm.toEquiv
    have hn : (N.map e.symm.toMonoidHom).Normal :=
      Subgroup.Normal.map inferInstance _ e.symm.surjective
    refine ⟨this, (Nat.card_congr e.toEquiv).trans_le (le_max_right _ _),
      N.map e.symm.toMonoidHom, hn, ?_, ?_, ?_⟩
    · have := hN
      exact Group.isSolvable_of_surjective
        (f := e.symm.toMonoidHom.subgroupMap N) (e.symm.toMonoidHom.subgroupMap_surjective N)
    · rw [← LiftAux.map_derivedLimit e.symm.toMonoidHom e.symm.surjective,
        ← Subgroup.map_commutator, hcen, Subgroup.map_bot]
    · exact hiso _ _ hq ⟨QuotientGroup.congr N (N.map e.symm.toMonoidHom) e.symm rfl⟩

/-- The class of a family closed under subgroups is closed under subgroups. -/
theorem familyClass_subgroup {ι : Type} (G : ι → Type) [∀ i, Group (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j)) (K : Type) [Group K]
    (hK : familyClass G K) (H : Subgroup K) : familyClass G H := by
  obtain ⟨i, ⟨e⟩⟩ := hK
  obtain ⟨j, ⟨f⟩⟩ := hsub i (H.map e.toMonoidHom)
  exact ⟨j, ⟨(e.subgroupMap H).trans f⟩⟩

namespace SectionInductionAux

variable {ι : Type} (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]

theorem partClass_subgroup (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (s : Finset ι) (hc : Closed G s) (K : Type) [Group K] (hK : partClass G s K)
    (H : Subgroup K) : partClass G s H := by
  obtain ⟨hf, hs⟩ := hK
  refine ⟨familyClass_subgroup G hsub K hf H, ?_⟩
  rcases hs with h | ⟨i, hi, ⟨e⟩⟩
  · exact Or.inl inferInstance
  by_cases hHs : Group.IsSolvable H
  · exact Or.inl hHs
  have : Finite K := Finite.of_equiv _ e.symm.toEquiv
  obtain ⟨j, ⟨f⟩⟩ := familyClass_subgroup G hsub K hf H
  by_cases htop : H = ⊤
  · exact Or.inr ⟨i, hi, ⟨(MulEquiv.subgroupCongr htop).trans (Subgroup.topEquiv.trans e)⟩⟩
  have hj : ¬ Group.IsSolvable (G j) := fun h =>
    hHs (Group.isSolvable_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective)
  have hlt : Nat.card (G j) < Nat.card (G i) := by
    rw [← Nat.card_congr f.toEquiv, ← Nat.card_congr e.toEquiv]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h =>
      htop (Subgroup.eq_top_of_card_eq H h)
  obtain ⟨i', hi', ⟨g⟩⟩ := hc i hi j hj hlt
  exact Or.inr ⟨i', hi', ⟨f.trans g⟩⟩

theorem partClass_finite [Finite ι] [Fintype ι] (s : Finset ι) (K : Type) [Group K]
    (hK : partClass G s K) : Finite K ∧ Nat.card K ≤ ∑ i, Nat.card (G i) := by
  obtain ⟨i, ⟨e⟩⟩ := hK.1
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans_le
    (Finset.single_le_sum (f := fun j => Nat.card (G j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))⟩

end SectionInductionAux

/-- Theorem 4.4, from the class form of the lifting theorem. The two Phase-A hypotheses of the
printed statement are not used. -/
theorem thm_4_4_of (h : CentralizerLifts) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (_hA : ∀ i, IsPhaseA (G i))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (_hΓ : IsPhaseA Γ) (N : Subgroup Γ) [N.Normal]
    (hN : Group.IsSolvable N) (hquot : ∃ i, Nonempty (Γ ⧸ N ≃* G i))
    (hcomm : ⁅derivedLimit Γ, N⁆ = ⊥) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  refine solves_adjoin_central h (familyClass G) (fun K K' _ _ => familyClass_iso G K K')
    (fun K _ => familyClass_subgroup G hsub K) (∑ i, Nat.card (G i)) (fun K _ hK => ?_) Γ N hN
    hcomm hquot r hr (hsolve r hr)
  obtain ⟨i, ⟨e⟩⟩ := hK
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans_le
    (Finset.single_le_sum (f := fun j => Nat.card (G j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))⟩

/-- A finite family closed under subgroups and quotients, in which the minimal normal subgroup of
every non-solvable monolithic member is non-abelian or is centralized by the derived limit, is
solved at every arity. From the class forms of Theorem 4.2 and of the lifting theorem. -/
theorem solves_sections_central_of (hadj : AdjoinsMonolith) (h : CentralizerLifts)
    {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hmono : ∀ i, ¬ Group.IsSolvable (G i) → ∀ M : Subgroup (G i), IsMinimalNormal M →
      (∀ N : Subgroup (G i), IsMinimalNormal N → N = M) →
        (¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∨ ⁅derivedLimit (G i), M⁆ = ⊥)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (familyClass G) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  refine familyClass_solved G hsub hquot
    (fun a s hsol hc ih hproper hquot' r' hr' => ?_) r hr
  have := nontrivial_of_not_isSolvable hsol
  by_cases hab : ∃ M : Subgroup (G a), IsMinimalNormal M ∧
      (∀ N : Subgroup (G a), IsMinimalNormal N → N = M) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y = y * x
  · -- the minimal normal subgroup is abelian, hence centralized by the derived limit
    obtain ⟨M, hM, huniq, hcomm⟩ := hab
    have : M.Normal := hM.1
    have hMs : Group.IsSolvable M := by
      have : IsMulCommutative M := ⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩
      infer_instance
    exact solves_adjoin_central h (partClass G s) (fun K K' _ _ => partClass_iso G s K K')
      (fun K _ => partClass_subgroup G hsub s hc K) (∑ i, Nat.card (G i))
      (fun K _ => partClass_finite G s K) (G a) M hMs
      ((hmono a hsol M hM huniq).resolve_left fun hn => hn hcomm) (hquot' M hM.2.1) r' hr'
      (ih r' hr')
  · exact solves_adjoin_of hadj (partClass G s) (fun K K' _ _ => partClass_iso G s K K') ih
      (G a) (fun M hM huniq hcomm => hab ⟨M, hM, huniq, hcomm⟩) hquot' hproper r' hr'

end CosetCSP
