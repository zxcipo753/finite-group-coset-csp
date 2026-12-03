/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.Fixpoint
import CosetCSP.Proofs.GroupRows

/-! # Consequences of soundness, subdirect reduction, alignment and kernel stabilization -/

open scoped Pointwise

namespace CosetCSP

/-- On a class solved by the algorithm, acceptance is equivalent to satisfiability. -/
theorem def_2_2_solves_accepts_iff_proved {𝒦 : GroupClass} {r k : ℕ} (h : CohSolves 𝒦 r k)
    (J : Instance) (hJ : J.IsCoset) (hK : J.Over 𝒦) (hr : J.Arity r) :
    J.Accepts k ↔ J.Sol.Nonempty :=
  ⟨h.2 J hJ hK hr, def_2_2_sound_proved J k⟩

/-- A nontrivial finite group without a unique minimal normal subgroup has two nontrivial
normal subgroups with trivial intersection. -/
theorem prop_2_5_1_nonmonolithic_proved (Γ : Type*) [Group Γ] [Finite Γ] [Nontrivial Γ]
    (h : ¬ ∃! N : Subgroup Γ, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup Γ, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ N₁ N₂ : Subgroup Γ, N₁.Normal ∧ N₂.Normal ∧ N₁ ≠ ⊥ ∧ N₂ ≠ ⊥ ∧ N₁ ⊓ N₂ = ⊥ := by
  classical
  let P (N : Subgroup Γ) := N.Normal ∧ N ≠ ⊥ ∧
    ∀ M : Subgroup Γ, M.Normal → M ≤ N → M = ⊥ ∨ M = N
  obtain ⟨N, ⟨hn, hne⟩, hmin⟩ := (wellFounded_lt (α := Subgroup Γ)).has_min
    {M : Subgroup Γ | M.Normal ∧ M ≠ ⊥} ⟨⊤, inferInstance, top_ne_bot⟩
  have hN : P N := by
    refine ⟨hn, hne, fun M hm hle => ?_⟩
    by_cases hem : M = ⊥
    · exact Or.inl hem
    · exact Or.inr (by_contra fun hmn => hmin M ⟨hm, hem⟩ (lt_of_le_of_ne hle hmn))
  obtain ⟨M, hM, hMN⟩ : ∃ M, P M ∧ M ≠ N := by
    by_contra! hall
    exact h ⟨N, hN, fun M hm => hall M hm⟩
  have hnM := hM.1
  have hnI : (N ⊓ M).Normal := inferInstance
  refine ⟨N, M, hn, hnM, hne, hM.2.1, ?_⟩
  rcases hN.2.2 _ hnI inf_le_left with hbot | heq
  · exact hbot
  · exact (hM.2.2 _ hnI inf_le_right).resolve_right (fun he => hMN (he.symm.trans heq))

/-- A Sylow subgroup times a complementary Hall subgroup covers the whole finite group. -/
theorem lem_3_1_factorization_proved (p : ℕ) [Fact p.Prime] {L : Type*} [Group L] [Finite L]
    (Q R : Subgroup L) (hQ : IsSylowIn p Q ⊤) (hR : IsHallPrimeIn p R ⊤) :
    (Q : Set L) * (R : Set L) = Set.univ := by
  have hp : p.Prime := Fact.out
  have idx (S : Subgroup L) (n : ℕ) (hn : Nat.card (⊤ : Subgroup L) = n * Nat.card S) :
      S.index = n := by
    have hS := S.card_mul_index
    rw [← Subgroup.card_top (G := L), hn, mul_comm n] at hS
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hS
  obtain ⟨_, hpQ, m, hm, hcop⟩ := hQ
  obtain ⟨_, hRcop, n, hn⟩ := hR
  have hi : ¬ p ∣ Q.index := (idx Q m hm).symm ▸ hp.coprime_iff_not_dvd.mp hcop.symm
  have hHall : IsHallPrime p R := ⟨hp.coprime_iff_not_dvd.mp hRcop.symm, n, idx R _ hn⟩
  exact Set.eq_univ_of_forall fun x => exists_mul_eq_of_sylow_hall p (hpQ.toSylow hi) hHall x

/-- At every index of the cocycle filtration the kernel of the induced action is normal. -/
theorem lem_3_4_normal_proved {H V : Type*} [Group H] [AddCommGroup V] [DistribMulAction H V]
    (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    ∃ N : Subgroup H, (N : Set H) = actionKernelMod H (kernelChain Φ r) ∧ N.Normal := by
  obtain ⟨U, hU, hst, _, _⟩ := kernelChain_step (isCocycle_of_isCocycle₁ hΦ) r
  exact ⟨actKer H U, by rw [← hU]; rfl, actKer_normal U hst⟩

/-- Both kinds of scopes in the refined quotient impose the image of the surviving relation. -/
theorem thm_2_3_3_scopes_proved (J : Instance) (K' : J.X → Type) [∀ x, Group (K' x)]
    [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x)
    (S : J.Family) (r : ℕ) :
    (∀ c : J.C, (J.quotInst K' π S r).rel (.inl c) =
      J.mapLocal (fun x => π x) (J.scope c) '' S (J.scope c)) ∧
    (∀ (U : Finset J.X) (hU : U.card ≤ r), (J.quotInst K' π S r).rel (.inr ⟨U, hU⟩) =
      J.mapLocal (fun x => π x) U '' S U) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

end CosetCSP
