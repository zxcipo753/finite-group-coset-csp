/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic
import CosetCSP.Defs.Coh
import CosetCSP.Proofs.Lifting
import CosetCSP.Proofs.MinimalNormal
import CosetCSP.Proofs.SolvableNoncentral
import CosetCSP.Proofs.Fixpoint
import CosetCSP.Proofs.Subdirect

/-!
# The induction on the group orders

Adjoining one solvable group to a solved family, then induction on the order: cohomological
`k`-consistency of constant width solves the coset instances over the finite solvable groups of
bounded order, and hence over every finite family of finite solvable groups.
-/

open scoped Pointwise

namespace CosetCSP

/-- Adjoining one group: let a finite family of finite solvable groups, closed under subgroups up to
isomorphism, be solved at every arity, and let `Γ` be a non-trivial finite solvable group whose
proper subgroups and whose quotients by non-trivial normal subgroups lie in the family. Then
`Coh_k` of some width solves the `r`-ary coset instances over the family together with `Γ`. -/
theorem solves_adjoin {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ] [Nontrivial Γ]
    (hsubΓ : ∀ H : Subgroup Γ, H ≠ ⊤ → familyClass G H)
    (hquotΓ : ∀ (N : Subgroup Γ) [N.Normal], N ≠ ⊥ → familyClass G (Γ ⧸ N)) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  obtain ⟨p, hp, N, hNn, hN, hcomm, hpow, hmin⟩ := exists_minimal_normal_elementary Γ
  by_cases hc : N ≤ Subgroup.center Γ
  · exact prop_3_2_proved G hsub hsolve p Γ N hc hpow (hquotΓ N hN) r hr
  · exact solves_adjoin_noncentral G hsub hsolve p Γ hsubΓ N hN hcomm hpow hmin hc
      (hquotΓ N hN) r hr

namespace ClassInductionAux

/-- The class of the finite solvable groups of order at most `n`. -/
abbrev solvableLE (n : ℕ) : GroupClass :=
  fun (K : Type) [Group K] => Finite K ∧ Group.IsSolvable K ∧ Nat.card K ≤ n

/-- If `Coh_k` solves the instances over a class, it solves the instances over every smaller
class. -/
theorem cohSolves_mono {𝒦 𝒦' : GroupClass} {r k : ℕ} (h : ∀ (K : Type) [Group K], 𝒦' K → 𝒦 K)
    (hs : CohSolves 𝒦 r k) : CohSolves 𝒦' r k :=
  ⟨hs.1, fun J hJ hover har hacc => hs.2 J hJ (fun x => h (J.K x) (hover x)) har hacc⟩

/-- The index set of a finite family listing the finite solvable groups of order at most `n`: the
solvable subgroups of order at most `n` of the symmetric group on `n` letters. -/
abbrev Idx (n : ℕ) : Type :=
  {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable H ∧ Nat.card H ≤ n}

/-- The finite family listing the finite solvable groups of order at most `n`. -/
abbrev Fam (n : ℕ) (i : Idx n) : Type := i.1

instance (n : ℕ) (i : Idx n) : Group.IsSolvable (Fam n i) := i.2.1

/-- A group is a finite solvable group of order at most `n` exactly when it is isomorphic to a
member of the family `Fam n`. -/
theorem solvableLE_iff (n : ℕ) (K : Type) [Group K] :
    solvableLE n K ↔ familyClass (Fam n) K := by
  constructor
  · rintro ⟨hfin, hsol, hcard⟩
    let e : K ↪ Fin n := (Finite.equivFin K).toEmbedding.trans (Fin.castLEEmb hcard)
    let f : K →* Equiv.Perm (Fin n) :=
      (Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom K K)
    have hf : Function.Injective f :=
      (Equiv.Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective
    let φ : K ≃* f.range := MonoidHom.ofInjective hf
    have h1 : Group.IsSolvable f.range :=
      Group.isSolvable_of_surjective (f := φ.toMonoidHom) φ.surjective
    have h2 : Nat.card f.range ≤ n := (Nat.card_congr φ.toEquiv).symm.trans_le hcard
    exact ⟨⟨f.range, h1, h2⟩, ⟨φ⟩⟩
  · rintro ⟨i, ⟨e⟩⟩
    refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_, ?_⟩
    · exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    · exact (Nat.card_congr e.toEquiv).trans_le i.2.2

/-- A coset instance all of whose domain groups have one element has a solution. -/
theorem sol_nonempty_of_subsingleton (J : Instance) (hJ : J.IsCoset)
    (h : ∀ x, Subsingleton (J.K x)) : J.Sol.Nonempty := by
  refine ⟨1, fun c => ?_⟩
  obtain ⟨H, g, hg⟩ := hJ c
  have h1 : J.proj (J.scope c) 1 = g := funext fun x => (h x.1).elim _ _
  rw [h1, hg]
  exact ⟨1, H.one_mem, by simp⟩

/-- Over the groups of order at most `1`, width `r` solves the `r`-ary coset instances. -/
theorem cohSolves_solvableLE_one (r : ℕ) : CohSolves (solvableLE 1) r r := by
  refine ⟨le_rfl, fun J hJ hover _ _ => sol_nonempty_of_subsingleton J hJ (fun x => ?_)⟩
  obtain ⟨_, _, hcard⟩ := hover x
  exact Finite.card_le_one_iff_subsingleton.mp hcard

/-- The members of the family `Fam (n + 1)` that have order at most `n` or lie in `s`. -/
abbrev PartIdx (n : ℕ) (s : Finset (Idx (n + 1))) : Type :=
  {i : Idx (n + 1) // Nat.card (Fam (n + 1) i) ≤ n ∨ i ∈ s}

/-- The finite family of the finite solvable groups of order at most `n` together with the members
of `s`. -/
abbrev PartFam (n : ℕ) (s : Finset (Idx (n + 1))) (j : PartIdx n s) : Type := Fam (n + 1) j.1

/-- Every finite solvable group of order at most `n` is isomorphic to a member of the family
`PartFam n s`. -/
theorem partFam_of_le (n : ℕ) (s : Finset (Idx (n + 1))) (K : Type) [Group K]
    (hK : solvableLE n K) : familyClass (PartFam n s) K := by
  obtain ⟨hfin, hsol, hcard⟩ := hK
  obtain ⟨i, ⟨e⟩⟩ := (solvableLE_iff (n + 1) K).mp ⟨hfin, hsol, hcard.trans n.le_succ⟩
  have hi : Nat.card (Fam (n + 1) i) ≤ n := (Nat.card_congr e.toEquiv).symm.trans_le hcard
  exact ⟨⟨i, Or.inl hi⟩, ⟨e⟩⟩

/-- The family `PartFam n s` is closed under subgroups up to isomorphism. -/
theorem partFam_subgroup (n : ℕ) (s : Finset (Idx (n + 1))) (i : PartIdx n s)
    (H : Subgroup (PartFam n s i)) : ∃ j, Nonempty (H ≃* PartFam n s j) := by
  by_cases hH : Nat.card H ≤ n
  · exact partFam_of_le n s H ⟨inferInstance, inferInstance, hH⟩
  · have hle : Nat.card H ≤ Nat.card (PartFam n s i) := Subgroup.card_le_card_group H
    have hi : Nat.card (PartFam n s i) ≤ n + 1 := i.1.2.2
    have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by omega)
    exact ⟨i, ⟨(MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv⟩⟩

/-- One step of the induction: if the finite solvable groups of order at most `n ≥ 1` are solved at
every arity, then so is every family `PartFam n s`. -/
theorem partFam_solved (n : ℕ) (hn : 1 ≤ n)
    (ih : ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves (solvableLE n) r k)
    (s : Finset (Idx (n + 1))) :
    ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves (familyClass (PartFam n s)) r k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r hr
    obtain ⟨k, hk⟩ := ih r hr
    refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
    obtain ⟨j, ⟨e⟩⟩ := hK
    have hj : Nat.card (Fam (n + 1) j.1) ≤ n :=
      j.2.resolve_right (Finset.notMem_empty _)
    exact (solvableLE_iff n K).mpr
      (by
        have hmem : solvableLE n (Fam (n + 1) j.1) := ⟨inferInstance, inferInstance, hj⟩
        obtain ⟨i, ⟨e'⟩⟩ := (solvableLE_iff n _).mp hmem
        exact ⟨i, ⟨e.trans e'⟩⟩)
  | insert a s _ ihs =>
    intro r hr
    by_cases ha : Nat.card (Fam (n + 1) a) ≤ n
    · obtain ⟨k, hk⟩ := ihs r hr
      refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
      obtain ⟨⟨j, hj⟩, ⟨e⟩⟩ := hK
      refine ⟨⟨j, ?_⟩, ⟨e⟩⟩
      rcases hj with hj | hj
      · exact Or.inl hj
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl ha
        · exact Or.inr hj
    · have hcard : Nat.card (Fam (n + 1) a) = n + 1 := by
        have : Nat.card (Fam (n + 1) a) ≤ n + 1 := a.2.2
        omega
      have : Nontrivial (Fam (n + 1) a) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hsubΓ : ∀ H : Subgroup (Fam (n + 1) a), H ≠ ⊤ → familyClass (PartFam n s) H := by
        intro H hH
        refine partFam_of_le n s H ⟨inferInstance, inferInstance, ?_⟩
        have hle : Nat.card H ≤ Nat.card (Fam (n + 1) a) := Subgroup.card_le_card_group H
        have hne : Nat.card H ≠ Nat.card (Fam (n + 1) a) :=
          fun h => hH (Subgroup.eq_top_of_card_eq H h)
        omega
      have hquotΓ : ∀ (N : Subgroup (Fam (n + 1) a)) [N.Normal], N ≠ ⊥ →
          familyClass (PartFam n s) (Fam (n + 1) a ⧸ N) := by
        intro N _ hN
        refine partFam_of_le n s _ ⟨inferInstance, inferInstance, ?_⟩
        have h1 : Nat.card (Fam (n + 1) a) =
            Nat.card (Fam (n + 1) a ⧸ N) * Nat.card N :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have h2 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hN
        have h3 : Nat.card (Fam (n + 1) a ⧸ N) * 2 ≤ n + 1 := by
          calc Nat.card (Fam (n + 1) a ⧸ N) * 2
              ≤ Nat.card (Fam (n + 1) a ⧸ N) * Nat.card N := Nat.mul_le_mul_left _ h2
            _ = n + 1 := by rw [← h1, hcard]
        omega
      obtain ⟨k, hk⟩ := solves_adjoin (PartFam n s) (partFam_subgroup n s) ihs
        (Fam (n + 1) a) hsubΓ hquotΓ r hr
      refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
      obtain ⟨⟨j, hj⟩, ⟨e⟩⟩ := hK
      rcases hj with hj | hj
      · exact Or.inl ⟨⟨j, Or.inl hj⟩, ⟨e⟩⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr ⟨e⟩
        · exact Or.inl ⟨⟨j, Or.inr hj⟩, ⟨e⟩⟩

/-- The finite solvable groups of order at most `m + 1` are solved at every arity. -/
theorem solvableLE_succ_solved (m : ℕ) :
    ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves (solvableLE (m + 1)) r k := by
  induction m with
  | zero => exact fun r _ => ⟨r, cohSolves_solvableLE_one r⟩
  | succ m ih =>
    intro r hr
    have : Fintype (Idx (m + 1 + 1)) := Fintype.ofFinite _
    obtain ⟨k, hk⟩ := partFam_solved (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) ih
      Finset.univ r hr
    refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
    obtain ⟨i, ⟨e⟩⟩ := (solvableLE_iff (m + 1 + 1) K).mp hK
    exact ⟨⟨i, Or.inr (Finset.mem_univ i)⟩, ⟨e⟩⟩

end ClassInductionAux

open ClassInductionAux

/-- For every bound `n` and every arity `r ≥ 1`, cohomological `k`-consistency of some width `k`
solves the `r`-ary coset instances over the finite solvable groups of order at most `n`. -/
theorem solves_solvable_of_card_le (n r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Finite K ∧ Group.IsSolvable K ∧ Nat.card K ≤ n) r k := by
  obtain ⟨k, hk⟩ := solvableLE_succ_solved n r hr
  exact ⟨k, cohSolves_mono (fun K _ hK => ⟨hK.1, hK.2.1, hK.2.2.trans n.le_succ⟩) hk⟩

/-- For every finite family of finite solvable groups and every arity `r ≥ 1` there is a width
`k ≥ r` such that cohomological `k`-consistency accepts a coset instance of arity at most `r` over
the family if and only if the instance has a solution. -/
theorem thm_3_6_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      (J.Accepts k ↔ J.Sol.Nonempty) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := solves_solvable_of_card_le (∑ i, Nat.card (G i)) r hr
  refine ⟨k, hk.1, fun J hJ hover har =>
    ⟨fun hacc => hk.2 J hJ (fun x => ?_) har hacc, def_2_2_sound_proved J k⟩⟩
  obtain ⟨i, ⟨e⟩⟩ := hover x
  refine ⟨Finite.of_equiv _ e.symm.toEquiv,
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective, ?_⟩
  exact (Nat.card_congr e.toEquiv).trans_le
    (Finset.single_le_sum (f := fun j => Nat.card (G j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

end CosetCSP
