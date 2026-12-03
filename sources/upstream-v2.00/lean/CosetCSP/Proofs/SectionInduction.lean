/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure
import CosetCSP.Proofs.ClassInduction
import CosetCSP.Proofs.SmallClaims

/-!
# Induction steps beyond solvable groups

Both results take the class form of Theorem 4.2 (adjoining a monolithic group whose minimal normal
subgroup is not abelian) as a hypothesis, `AdjoinsMonolith`.

* `cor_4_3_general_of`: one step. A group `Γ` without abelian minimal normal subgroups, whose proper
  subgroups and proper quotients lie in a solved family, may be added to the family.
* `solves_sections_of`: a finite family closed under subgroups and quotients, in which every
  non-solvable monolithic member has a non-abelian minimal normal subgroup, is solved at every
  arity.
-/

namespace CosetCSP

open ClassInductionAux

/-- The class form of Theorem 4.2: if `Coh_k₀` solves the instances of arity `2 r` over a class
which is closed under isomorphism and contains `Γ / M` and every proper subgroup of `Γ`, where `M`
is the only minimal normal subgroup of `Γ` and is not abelian, then `Coh_{k₀ + 2 r}` solves the
instances of arity `r` over the class together with `Γ`. -/
def AdjoinsMonolith : Prop :=
  ∀ (𝒦 : GroupClass),
    (∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K') →
    ∀ (Γ : Type) [Group Γ] [Finite Γ] (M : Subgroup Γ) [M.Normal], IsMinimalNormal M →
      (∀ N : Subgroup Γ, IsMinimalNormal N → N = M) →
      (¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) →
      𝒦 (Γ ⧸ M) → (∀ H : Subgroup Γ, H ≠ ⊤ → 𝒦 H) →
      ∀ r k₀ : ℕ, 1 ≤ r → CohSolves 𝒦 (2 * r) k₀ →
        CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r (k₀ + 2 * r)

/-- One step for a class which is solved at every arity and closed under isomorphism: a non-trivial
finite group `Γ` can be added if its proper subgroups and its quotients by non-trivial normal
subgroups lie in the class and, in case `Γ` is monolithic, its minimal normal subgroup is not
abelian. -/
theorem solves_adjoin_of (hadj : AdjoinsMonolith) (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves 𝒦 r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] [Nontrivial Γ]
    (hΓ : ∀ M : Subgroup Γ, IsMinimalNormal M → (∀ N : Subgroup Γ, IsMinimalNormal N → N = M) →
      ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : ∀ (N : Subgroup Γ) [N.Normal], N ≠ ⊥ → 𝒦 (Γ ⧸ N))
    (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → 𝒦 H) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k₀, hk₀⟩ := hsolve (2 * r) (by omega)
  by_cases hm : IsMonolithic Γ
  · obtain ⟨M, hM, huniq⟩ := hm
    have : M.Normal := hM.1
    exact ⟨_, hadj 𝒦 hiso Γ M hM huniq (hΓ M hM huniq) (hquot M hM.2.1) hproper r k₀ hr hk₀⟩
  · obtain ⟨N₁, N₂, h1, h2, hne1, hne2, hint⟩ := prop_2_5_1_nonmonolithic_proved Γ hm
    refine ⟨k₀, prop_2_5_1_proved 𝒦 Γ N₁ N₂ hint r k₀ (cohSolves_mono (fun K _ hK => ?_) hk₀)⟩
    rcases hK with h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact h
    · exact hiso _ _ (hquot N₁ hne1) ⟨e.symm⟩
    · exact hiso _ _ (hquot N₂ hne2) ⟨e.symm⟩

/-- A family closed under isomorphism, as every `familyClass` is. -/
theorem familyClass_iso {ι : Type} (G : ι → Type) [∀ i, Group (G i)] (K K' : Type) [Group K]
    [Group K'] (hK : familyClass G K) (e : Nonempty (K ≃* K')) : familyClass G K' := by
  obtain ⟨i, ⟨f⟩⟩ := hK
  obtain ⟨e⟩ := e
  exact ⟨i, ⟨e.symm.trans f⟩⟩

/-- Corollary 4.3 in its general form, from the class form of Theorem 4.2. -/
theorem cor_4_3_general_of (hadj : AdjoinsMonolith) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] [Nontrivial Γ]
    (hΓ : ∀ M : Subgroup Γ, IsMinimalNormal M → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : ∀ (N : Subgroup Γ) [N.Normal], N ≠ ⊥ → ∃ i, Nonempty (Γ ⧸ N ≃* G i))
    (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  solves_adjoin_of hadj (familyClass G) (fun K K' _ _ => familyClass_iso G K K') hsolve Γ
    (fun M hM _ => hΓ M hM) (fun N _ hN => hquot N hN) hproper r hr

namespace SectionInductionAux

variable {ι : Type} (G : ι → Type) [∀ i, Group (G i)]

/-- The members of the family that are solvable or isomorphic to a member with index in `s`. -/
abbrev partClass (s : Finset ι) : GroupClass :=
  fun (K : Type) [Group K] =>
    familyClass G K ∧ (Group.IsSolvable K ∨ ∃ i ∈ s, Nonempty (K ≃* G i))

/-- `s` contains, up to isomorphism, every non-solvable member that is smaller than one of its
members. -/
def Closed (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j, ¬ Group.IsSolvable (G j) → Nat.card (G j) < Nat.card (G i) →
    ∃ i' ∈ s, Nonempty (G j ≃* G i')

theorem partClass_iso (s : Finset ι) (K K' : Type) [Group K] [Group K'] (hK : partClass G s K)
    (e : Nonempty (K ≃* K')) : partClass G s K' := by
  obtain ⟨e⟩ := e
  refine ⟨familyClass_iso G K K' hK.1 ⟨e⟩, ?_⟩
  rcases hK.2 with h | ⟨i, hi, ⟨f⟩⟩
  · exact Or.inl (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
  · exact Or.inr ⟨i, hi, ⟨e.symm.trans f⟩⟩

/-- The solvable members alone are solved at every arity, by Theorem 3.6. -/
theorem partClass_empty_solved [Finite ι] [∀ i, Finite (G i)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (partClass G ∅) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := solves_solvable_of_card_le (∑ i, Nat.card (G i)) r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨⟨i, ⟨e⟩⟩, h | ⟨_, hi, _⟩⟩ := hK
  · refine ⟨Finite.of_equiv _ e.symm.toEquiv, h, (Nat.card_congr e.toEquiv).trans_le ?_⟩
    exact Finset.single_le_sum (f := fun j => Nat.card (G j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  · exact absurd hi (Finset.notMem_empty _)

/-- A step of the induction: how a non-solvable member `G a` is added to the members already
treated, which contain its proper subgroups and its quotients by non-trivial normal subgroups. -/
def Step : Prop :=
  ∀ (a : ι) (s : Finset ι), ¬ Group.IsSolvable (G a) → Closed G s →
    (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (partClass G s) r' k₀) →
    (∀ H : Subgroup (G a), H ≠ ⊤ → partClass G s H) →
    (∀ (N : Subgroup (G a)) [N.Normal], N ≠ ⊥ → partClass G s (G a ⧸ N)) →
    ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => partClass G s K ∨ Nonempty (K ≃* G a)) r k

/-- The induction on the non-solvable members, in order of increasing size. -/
theorem partClass_solved [Finite ι] [DecidableEq ι] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hstep : Step G)
    (s : Finset ι) : Closed G s → ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves (partClass G s) r k := by
  induction s using Finset.induction_on_max_value (fun i => Nat.card (G i)) with
  | empty => exact fun _ r hr => partClass_empty_solved G r hr
  | insert a s ha hmax ih =>
    intro hc r hr
    have hcs : Closed G s := by
      intro i hi j hj hlt
      obtain ⟨i', hi', ⟨f⟩⟩ := hc i (Finset.mem_insert_of_mem hi) j hj hlt
      refine ⟨i', (Finset.mem_insert.mp hi').resolve_left fun h => ?_, ⟨f⟩⟩
      have h1 := Nat.card_congr f.toEquiv
      rw [h] at h1
      exact absurd (hlt.trans_le (hmax i hi)) (by omega)
    by_cases hsol : Group.IsSolvable (G a)
    · obtain ⟨k, hk⟩ := ih hcs r hr
      refine ⟨k, cohSolves_mono (fun K _ hK => ⟨hK.1, ?_⟩) hk⟩
      rcases hK.2 with h | ⟨i, hi, ⟨f⟩⟩
      · exact Or.inl h
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl (Group.isSolvable_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective)
      · exact Or.inr ⟨i, hi, ⟨f⟩⟩
    -- every member smaller than `G a` is in the smaller class
    have hsmall : ∀ (K : Type) [Group K] (j : ι), Nonempty (K ≃* G j) →
        Nat.card K < Nat.card (G a) → partClass G s K := by
      rintro K _ j ⟨f⟩ hlt
      refine ⟨⟨j, ⟨f⟩⟩, ?_⟩
      by_cases hj : Group.IsSolvable (G j)
      · exact Or.inl (Group.isSolvable_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective)
      have hlt' : Nat.card (G j) < Nat.card (G a) := (Nat.card_congr f.toEquiv) ▸ hlt
      obtain ⟨i', hi', ⟨g⟩⟩ := hc a (Finset.mem_insert_self a s) j hj hlt'
      refine Or.inr ⟨i', (Finset.mem_insert.mp hi').resolve_left fun h => ?_, ⟨f.trans g⟩⟩
      have h1 := Nat.card_congr g.toEquiv
      rw [h] at h1
      omega
    have hproper : ∀ H : Subgroup (G a), H ≠ ⊤ → partClass G s H := by
      intro H hH
      obtain ⟨j, hj⟩ := hsub a H
      refine hsmall H j hj (lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h => hH ?_)
      exact Subgroup.eq_top_of_card_eq H h
    have hquot' : ∀ (N : Subgroup (G a)) [N.Normal], N ≠ ⊥ → partClass G s (G a ⧸ N) := by
      intro N _ hN
      obtain ⟨j, hj⟩ := hquot a N
      refine hsmall _ j hj ?_
      have h1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hN
      have h2 : Nat.card (G a) = Nat.card (G a ⧸ N) * Nat.card N :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have h3 : 0 < Nat.card (G a ⧸ N) := Nat.card_pos
      rw [h2]
      exact lt_mul_of_one_lt_right h3 h1
    obtain ⟨k, hk⟩ := hstep a s hsol hcs (ih hcs) hproper hquot' r hr
    refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
    rcases hK.2 with h | ⟨i, hi, ⟨f⟩⟩
    · exact Or.inl ⟨hK.1, Or.inl h⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr ⟨f⟩
    · exact Or.inl ⟨hK.1, Or.inr ⟨i, hi, ⟨f⟩⟩⟩

/-- A finite family closed under subgroups and quotients is solved at every arity if every
non-solvable member can be added by a step. -/
theorem familyClass_solved [Finite ι] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hstep : Step G) (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set s : Finset ι := Finset.univ.filter fun i => ¬ Group.IsSolvable (G i) with hs
  have hc : Closed G s := fun _ _ j hj _ =>
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ⟨MulEquiv.refl _⟩⟩
  obtain ⟨k, hk⟩ := partClass_solved G hsub hquot hstep s hc r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ⟨hK, ?_⟩) hk⟩
  obtain ⟨i, ⟨e⟩⟩ := hK
  by_cases hi : Group.IsSolvable (G i)
  · exact Or.inl (Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ⟨e⟩⟩

theorem nontrivial_of_not_isSolvable {Γ : Type*} [Group Γ] (h : ¬ Group.IsSolvable Γ) :
    Nontrivial Γ := by
  rcases subsingleton_or_nontrivial Γ with h' | h'
  · exact absurd (inferInstance : Group.IsSolvable Γ) h
  · exact h'

end SectionInductionAux

open SectionInductionAux in
/-- A finite family closed under subgroups and quotients, in which every non-solvable monolithic
member has a non-abelian minimal normal subgroup, is solved at every arity. From the class form of
Theorem 4.2. -/
theorem solves_sections_of (hadj : AdjoinsMonolith) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hmono : ∀ i, ¬ Group.IsSolvable (G i) → ∀ M : Subgroup (G i), IsMinimalNormal M →
      (∀ N : Subgroup (G i), IsMinimalNormal N → N = M) → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (familyClass G) r k := by
  refine familyClass_solved G hsub hquot (fun a s hsol _ ih hproper hquot' r' hr' => ?_) r hr
  have := nontrivial_of_not_isSolvable hsol
  exact solves_adjoin_of hadj (partClass G s) (fun K K' _ _ => partClass_iso G s K K') ih (G a)
    (hmono a hsol) hquot' hproper r' hr'

end CosetCSP
