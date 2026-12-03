/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Slots
import CosetCSP.Proofs.PhaseARadical
import CosetCSP.Proofs.QuotientReduction
import CosetCSP.Proofs.SolvableOverHSS

/-!
# Theorem 4.11, the reduction to the non-central step

Theorem 4.11 solves the coset instances over a `p`-group extension `G` of a group `Γ`. This file
proves it from the statement of Theorem 4.10 and from one further statement, `NonCentralStep`: the
step which adjoins a Phase-B group through a minimal normal `p`-subgroup that some perfect monolith
lift does not centralize.

* Stage 1: all subquotients of `Γ` are solved, and Theorem 4.7 adjoins the Phase-A quotients `H / N`
  of subgroups of `G` with `N` inside the normal `p`-subgroup, smallest first.
* Stage 2: Hypothesis (H1) gives the base family, and the Phase-B quotients are adjoined, smallest
  first. The slot data of such a quotient are pulled back from its image in `Γ`.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

/-- The statement of Theorem 4.10. -/
def CentralCoverLifting : Prop :=
  ∀ {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (_ : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (_ : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal]
    (_ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (_ : ∃ i, Nonempty (K ⧸ Z ≃* G i))
    (_ : ∀ H : Subgroup K, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (S : ∀ i, IsPhaseB (G i) → SlotData (G i)) (SK : SlotData K)
    (_ : Z ≤ SK.total ⊓ SK.aux)
    (_ : ∀ i (h : IsPhaseB (G i)), (S i h).Admissible (phaseAClass G))
    (_ : SK.Admissible (phaseAClass G))
    (_ : ∀ i (h : IsPhaseB (G i)) i' (h' : IsPhaseB (G i')), (S i h).NonQuotient (S i' h'))
    (_ : ∀ i (h : IsPhaseB (G i)), (S i h).NonQuotient SK ∧ SK.NonQuotient (S i h))
    (_ : SK.NonQuotient SK)
    (_ : ∀ j, ⁅SK.monolithLift j, Z⁆ = ⊥)
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (_ : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (_ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (_ : ∀ i (h : IsPhaseB (G i)), (S i h).Covered (phaseAClass G) T Q)
    (_ : SK.Covered (phaseAClass G) T Q)
    (r : ℕ) (_ : 1 ≤ r),
    ∃ k : ℕ, CohSolves
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k

/-- The non-central step of Theorem 4.11: a solved family closed under subgroups, whose Phase-B
members carry slot data satisfying (H3), is solved together with a group `K` which has a minimal
normal elementary abelian `p`-subgroup `Z` inside `N^tot ∩ A`, all of whose proper subgroups and
whose quotient by `Z` lie in the family, whose Phase-A subquotients have commuting factors modulo
`O_p`, and in which some perfect monolith lift does not centralize `Z`. -/
def NonCentralStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (_ : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (_ : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal]
    (_ : IsMinimalNormal Z)
    (_ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (_ : ∀ a ∈ Z, a ^ p = 1)
    (_ : ∃ i, Nonempty (K ⧸ Z ≃* G i))
    (_ : ∀ H : Subgroup K, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (_ : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (_ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (S : ∀ i, IsPhaseB (G i) → SlotData (G i)) (SK : SlotData K)
    (_ : ∀ i (h : IsPhaseB (G i)), (S i h).Hypothesis3 p (phaseAClass G) ∧
      (S i h).Covered (phaseAClass G) T Q)
    (_ : SK.Hypothesis3 p (phaseAClass G))
    (_ : SK.Covered (phaseAClass G) T Q)
    (_ : Z ≤ SK.total ⊓ SK.aux)
    (_ : ∀ (H : Subgroup K) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (_ : ∃ j, ⁅SK.monolithLift j, Z⁆ ≠ ⊥)
    (r : ℕ) (_ : 1 ≤ r),
    ∃ k : ℕ, CohSolves
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k

namespace PGroupAux

open RadicalAux ClassInductionAux

/-! ## Maps with solvable kernel -/

section Kernel

variable {A B : Type} [Group A] [Group B]

theorem isSolvable_of_pGroup (p : ℕ) [Fact p.Prime] [Finite A] (h : IsPGroup p A) :
    Group.IsSolvable A := by
  have := h.isNilpotent
  infer_instance

theorem isSolvable_comap (f : A →* B) (hker : Group.IsSolvable f.ker) (V : Subgroup B)
    (hV : Group.IsSolvable V) : Group.IsSolvable (V.comap f) := by
  have hle : f.ker ≤ V.comap f := fun x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact one_mem V
  have := hker
  have := hV
  refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle) (f.subgroupComap V)
    fun x hx => ?_
  exact ⟨⟨x.1, congrArg Subtype.val (MonoidHom.mem_ker.mp hx)⟩, rfl⟩

/-- A surjection of finite groups with solvable kernel pulls the solvable radical back to the
solvable radical. -/
theorem solvRadical_comap [Finite A] [Finite B] (f : A →* B) (hf : Function.Surjective f)
    (hker : Group.IsSolvable f.ker) : (solvRadical B).comap f = solvRadical A :=
  le_antisymm
    (le_solvRadical _ inferInstance
      (isSolvable_comap f hker _ (text_solvRadical_proved B).1))
    (Subgroup.map_le_iff_le_comap.mp (solvRadical_map_le f hf))

/-- A finite group is Phase A if it maps onto a Phase-A group with solvable kernel. -/
theorem phaseA_of_solvableKernel [Finite A] (f : A →* B) (hf : Function.Surjective f)
    (hker : Group.IsSolvable f.ker) (hB : IsPhaseA B) : IsPhaseA A := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  exact lem_4_9_extension_proved A f.ker hker
    (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hB)

theorem derivedLimit_map_le (f : A →* B) : (derivedLimit A).map f ≤ derivedLimit B :=
  le_iInf fun n => (Subgroup.map_mono (iInf_le _ n)).trans (map_derivedSeries_le_derivedSeries f n)

theorem derivedLimit_map_eq [Finite A] (f : A →* B) (hf : Function.Surjective f) :
    (derivedLimit A).map f = derivedLimit B := by
  refine le_antisymm (derivedLimit_map_le f) ?_
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq A
  rw [hn, map_derivedSeries_eq hf]
  exact iInf_le _ n

theorem map_derivedLimit_comap [Finite A] (f : A →* B) (hf : Function.Surjective f)
    (X' : Subgroup A) (X : Subgroup B) (h : X' = X.comap f) :
    ((derivedLimit X').map X'.subtype).map f = (derivedLimit X).map X.subtype := by
  subst h
  rw [← derivedLimit_map_eq (f.subgroupComap X)
    (f.subgroupComap_surjective X hf), Subgroup.map_map, Subgroup.map_map]
  rfl

theorem socle_map_equiv (e : A ≃* B) : (socle A).map e.toMonoidHom = socle B := by
  refine le_antisymm (socle_map_le _ e.surjective) fun b hb => ?_
  exact ⟨e.symm b, socle_map_le e.symm.toMonoidHom e.symm.surjective ⟨b, hb, rfl⟩,
    e.apply_symm_apply b⟩

theorem mem_socle_equiv (e : A ≃* B) (x : A) : e x ∈ socle B ↔ x ∈ socle A := by
  rw [← socle_map_equiv e]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← e.injective hxy]
  · exact fun h => ⟨x, h, rfl⟩

theorem socleFactors_map (e : A ≃* B) {E : Subgroup A} (hE : E ∈ socleFactors A) :
    E.map e.toMonoidHom ∈ socleFactors B := by
  obtain ⟨hle, hnorm, hsimple⟩ := hE
  refine ⟨(Subgroup.map_mono hle).trans (socle_map_equiv e).le, ?_, ?_⟩
  · rintro g hg _ ⟨x, hx, rfl⟩
    rw [← socle_map_equiv e] at hg
    obtain ⟨y, hy, rfl⟩ := hg
    exact ⟨y * x * y⁻¹, hnorm y hy x hx, by simp⟩
  · have := hsimple
    exact (e.subgroupMap E).symm.isSimpleGroup

theorem minimalNormal_map_equiv (e : A ≃* B) {N : Subgroup A} (h : IsMinimalNormal N) :
    IsMinimalNormal (N.map e.toMonoidHom) :=
  minimalNormal_map h e.toMonoidHom e.surjective fun hbot =>
    h.2.1 ((Subgroup.map_eq_bot_iff_of_injective N (f := e.toMonoidHom) e.injective).mp hbot)

theorem monolithic_equiv (e : A ≃* B) (h : IsMonolithic A) : IsMonolithic B := by
  obtain ⟨N, hN, huniq⟩ := h
  refine ⟨N.map e.toMonoidHom, minimalNormal_map_equiv e hN, fun M hM => ?_⟩
  have h1 := huniq _ (minimalNormal_map_equiv e.symm hM)
  have h2 : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id B :=
    MonoidHom.ext e.apply_symm_apply
  rw [← h1, Subgroup.map_map, h2, Subgroup.map_id]

end Kernel

/-! ## `p`-subgroups -/

section PSubgroups

variable {K : Type} [Group K] [Finite K] (p : ℕ) [Fact p.Prime]

omit [Finite K] [Fact p.Prime] in
theorem le_pCore' (N : Subgroup K) (hn : N.Normal) (hN : IsPGroup p N) : N ≤ pCore p K :=
  le_iSup (fun i : {N : Subgroup K // N.Normal ∧ IsPGroup p N} => i.1) ⟨N, hn, hN⟩

omit [Finite K] in
theorem pCore_comap_le {H : Type} [Group H] [Finite H] (f : K →* H) (hker : IsPGroup p f.ker) :
    (pCore p H).comap f ≤ pCore p K := by
  have hp : IsPGroup p (pCore p H) := BlockAux.pCore_isPGroup p
  exact le_pCore' p _ inferInstance (hp.comap_of_ker_isPGroup f hker)

/-- `O_p` centralizes every minimal normal `p`-subgroup. -/
theorem pCore_le_centralizer (Z : Subgroup K) (hZ : IsMinimalNormal Z) (hZp : IsPGroup p Z) :
    pCore p K ≤ Subgroup.centralizer (Z : Set K) := by
  have := hZ.1
  have hQ : IsPGroup p (pCore p K) := BlockAux.pCore_isPGroup p
  rcases hZ.2.2 ⁅Z, pCore p K⁆ inferInstance (Subgroup.commutator_le_left Z (pCore p K)) with
    h | h
  · refine Subgroup.commutator_eq_bot_iff_le_centralizer.mp ?_
    rw [Subgroup.commutator_comm]
    exact h
  · exfalso
    have hnil : Group.IsNilpotent (pCore p K) := hQ.isNilpotent
    obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (pCore p K)).mp hnil
    have hall : ∀ m, Z ≤ (pCore p K).lowerCentralSeries m := by
      intro m
      induction m with
      | zero => exact le_pCore' p Z hZ.1 hZp
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        exact h.ge.trans (Subgroup.commutator_mono ih le_rfl)
    exact hZ.2.1 (le_bot_iff.mp (hn ▸ hall n))

/-- A non-trivial normal `p`-subgroup contains a minimal normal subgroup which is elementary
abelian. -/
theorem exists_minimal_pSubgroup (R : Subgroup K) [R.Normal] (hR : IsPGroup p R) (hne : R ≠ ⊥) :
    ∃ Z : Subgroup K, IsMinimalNormal Z ∧ Z ≤ R ∧ (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧
      (∀ a ∈ Z, a ^ p = 1) := by
  obtain ⟨q, Z, hq, hZ, hZR, hab, hpow⟩ :=
    SolvableOverHSS.exists_minimal_le R (isSolvable_of_pGroup p hR) hne
  have hqp : q = p := by
    obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ.2.1
    have hz1' : z ≠ 1 := fun h => hz1 (Subtype.ext h)
    obtain ⟨k, hk⟩ := hR ⟨z, hZR hz⟩
    have hzk : z ^ p ^ k = 1 := congrArg Subtype.val hk
    have : Fact q.Prime := ⟨hq⟩
    have h1 : orderOf z = q := orderOf_eq_prime (hpow z hz) hz1'
    have h2 : q ∣ p ^ k := h1 ▸ orderOf_dvd_of_pow_eq_one hzk
    exact (Nat.prime_dvd_prime_iff_eq hq Fact.out).mp (hq.dvd_of_dvd_pow h2)
  subst hqp
  exact ⟨Z, hZ, hZR, hab, hpow⟩

/-- Factor-commutativity modulo `O_p` passes up along a surjection whose kernel is a `p`-group. -/
theorem factorCommutativity_of_pKernel {H : Type} [Group H] [Finite H] (f : K →* H)
    (hf : Function.Surjective f) (hker : IsPGroup p f.ker)
    (h : FactorCommutativity H (pCore p H)) : FactorCommutativity K (pCore p K) := by
  have hrad := solvRadical_comap f hf (isSolvable_of_pGroup p hker)
  let g : K ⧸ solvRadical K →* H ⧸ solvRadical H :=
    QuotientGroup.map (solvRadical K) (solvRadical H) f hrad.ge
  have hginj : Function.Injective g := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical K) x
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    rw [← hrad]
    exact (QuotientGroup.eq_one_iff (f a)).mp (MonoidHom.mem_ker.mp hx)
  have hgsurj : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective _).comp hf) _
  let e : K ⧸ solvRadical K ≃* H ⧸ solvRadical H := MulEquiv.ofBijective g ⟨hginj, hgsurj⟩
  intro E hE E' hE' hne
  have hlift : ∀ F : Subgroup (K ⧸ solvRadical K),
      (perfectLift K F).map f ≤ perfectLift H (F.map e.toMonoidHom) := by
    intro F
    have hmem : ∀ x : F.comap (QuotientGroup.mk' (solvRadical K)),
        f x.1 ∈ (F.map e.toMonoidHom).comap (QuotientGroup.mk' (solvRadical H)) :=
      fun x => ⟨QuotientGroup.mk' (solvRadical K) x.1, x.2, rfl⟩
    let φ := (f.comp (F.comap (QuotientGroup.mk' (solvRadical K))).subtype).codRestrict _ hmem
    rintro _ ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨φ x, derivedLimit_map_le φ ⟨x, hx, rfl⟩, rfl⟩
  have hmain := h _ (socleFactors_map e hE) _ (socleFactors_map e hE')
    fun heq => hne (Subgroup.map_injective (f := e.toMonoidHom) e.injective heq)
  have hmap : (⁅perfectLift K E, perfectLift K E'⁆).map f ≤ pCore p H := by
    rw [Subgroup.map_commutator]
    exact (Subgroup.commutator_mono (hlift E) (hlift E')).trans hmain
  exact (Subgroup.map_le_iff_le_comap.mp hmap).trans (pCore_comap_le p f hker)

end PSubgroups

/-! ## Extensions of subquotients of `Γ` by `p`-groups -/

section Extensions

variable (p : ℕ) (Γ : Type) [Group Γ]

/-- `K` maps onto a subquotient of `Γ` with a `p`-group kernel. -/
def PExt (K : Type) [Group K] : Prop :=
  ∃ (s : Sec Γ (⊤ : Subgroup Γ)) (f : K →* s.Grp), Function.Surjective f ∧ IsPGroup p f.ker

variable {p Γ} {K : Type} [Group K]

theorem pExt_subgroup (h : PExt p Γ K) (W : Subgroup K) : PExt p Γ W := by
  obtain ⟨s, f, hf, hker⟩ := h
  obtain ⟨t, ⟨e⟩⟩ := exists_sec_subgroup s (W.map f)
  refine ⟨t, e.toMonoidHom.comp (f.subgroupMap W), e.surjective.comp
    (f.subgroupMap_surjective W), ?_⟩
  have hle : (e.toMonoidHom.comp (f.subgroupMap W)).ker ≤ f.ker.comap W.subtype := by
    intro x hx
    have h1 : f.subgroupMap W x = 1 := e.injective (by rw [map_one]; exact hx)
    exact congrArg Subtype.val h1
  exact (hker.comap_of_injective W.subtype W.subtype_injective).to_le hle

theorem pExt_quotient (h : PExt p Γ K) (Z : Subgroup K) [Z.Normal] : PExt p Γ (K ⧸ Z) := by
  obtain ⟨s, f, hf, hker⟩ := h
  have : (Z.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have htop : Z.map f ≤ ((⊤ : Subgroup Γ).subgroupOf s.H).map (QuotientGroup.mk' s.N) := by
    intro x _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective s.N x
    exact ⟨y, trivial, rfl⟩
  obtain ⟨t, ⟨e⟩⟩ := exists_sec_quotient s (Z.map f) htop
  let g : K ⧸ Z →* s.Grp ⧸ Z.map f :=
    QuotientGroup.map Z (Z.map f) f (Subgroup.le_comap_map f Z)
  have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective _).comp hf) _
  refine ⟨t, e.toMonoidHom.comp g, e.surjective.comp hg, ?_⟩
  have hle : (e.toMonoidHom.comp g).ker ≤ f.ker.map (QuotientGroup.mk' Z) := by
    intro x hx
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective Z x
    have h1 : g (QuotientGroup.mk' Z k) = 1 := e.injective (by rw [map_one]; exact hx)
    obtain ⟨z, hz, hzk⟩ := (QuotientGroup.eq_one_iff (f k)).mp h1
    refine ⟨z⁻¹ * k, ?_, ?_⟩
    · change f (z⁻¹ * k) = 1
      rw [map_mul, map_inv, hzk, inv_mul_cancel]
    · rw [map_mul, map_inv]
      have hz1 : QuotientGroup.mk' Z z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      rw [hz1, inv_one, one_mul]
  exact (hker.map (QuotientGroup.mk' Z)).to_le hle

theorem pExt_section (h : PExt p Γ K) (H : Subgroup K) (N : Subgroup H) [N.Normal] :
    PExt p Γ (H ⧸ N) :=
  pExt_quotient (pExt_subgroup h H) N

theorem factorCommutativity_of_pExt [Fact p.Prime] [Finite Γ] [Finite K]
    (h2 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (h : PExt p Γ K) (hA : IsPhaseA K) : FactorCommutativity K (pCore p K) := by
  obtain ⟨s, f, hf, hker⟩ := h
  exact factorCommutativity_of_pKernel p f hf hker
    (h2 s.H s.N (phaseA_of_surjective f hf hA))

end Extensions

/-! ## Adjoining the members of a finite set of groups, smallest first -/

section Ascent

variable {ι : Type} (W : ι → Type) [∀ i, Group (W i)]

/-- The class of the groups isomorphic to a group `W i` with `i` in `Y`. -/
abbrev fam (Y : Set ι) : GroupClass := familyClass (fun y : Y => W y.1)

theorem fam_iff (Y : Set ι) (K : Type) [Group K] :
    fam W Y K ↔ ∃ i ∈ Y, Nonempty (K ≃* W i) := by
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y.1, y.2, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩

theorem fam_mono {Y Y' : Set ι} (h : Y ⊆ Y') (K : Type) [Group K] (hK : fam W Y K) :
    fam W Y' K := by
  obtain ⟨i, hi, e⟩ := (fam_iff W Y K).mp hK
  exact (fam_iff W Y' K).mpr ⟨i, h hi, e⟩

/-- The class of `Y` is closed under subgroups. -/
def SubClosed (Y : Set ι) : Prop := ∀ i ∈ Y, ∀ H : Subgroup (W i), fam W Y H

theorem solved_adjoin_all [Finite ι] [∀ i, Finite (W i)] (Y₀ X : Set ι)
    (hbase : SubClosed W Y₀) (hsolve : Solved (fam W Y₀))
    (hX : ∀ i ∈ X, ∀ H : Subgroup (W i), fam W (Y₀ ∪ X) H)
    (step : ∀ Y : Set ι, Y₀ ⊆ Y → Y ⊆ Y₀ ∪ X → SubClosed W Y → Solved (fam W Y) → ∀ i ∈ X,
      (∀ H : Subgroup (W i), H ≠ ⊤ → fam W Y H) →
      (∀ j ∈ X, Nat.card (W j) < Nat.card (W i) → fam W Y (W j)) →
      Solved (fun (K : Type) [Group K] => fam W Y K ∨ Nonempty (K ≃* W i))) :
    Solved (fam W (Y₀ ∪ X)) := by
  classical
  let good : Set (Set ι) := {Y | Y₀ ⊆ Y ∧ Y ⊆ Y₀ ∪ X ∧ SubClosed W Y ∧ Solved (fam W Y)}
  have hne : good.Nonempty := ⟨Y₀, subset_rfl, Set.subset_union_left, hbase, hsolve⟩
  obtain ⟨Y, ⟨h0, hsubX, hclosed, hsol⟩, hmax⟩ :=
    Set.exists_max_image good Set.ncard (Set.toFinite _) hne
  have hall : ∀ i ∈ X, fam W Y (W i) := by
    intro i0 hi0
    by_contra hbad
    obtain ⟨i, ⟨hiX, hinot⟩, hmin⟩ := Set.exists_min_image {i | i ∈ X ∧ ¬ fam W Y (W i)}
      (fun i => Nat.card (W i)) (Set.toFinite _) ⟨i0, hi0, hbad⟩
    have hsmall : ∀ j ∈ X, Nat.card (W j) < Nat.card (W i) → fam W Y (W j) := by
      intro j hj hlt
      by_contra h
      exact absurd (hmin j ⟨hj, h⟩) (not_le.mpr hlt)
    have hproper : ∀ H : Subgroup (W i), H ≠ ⊤ → fam W Y H := by
      intro H hH
      obtain ⟨j, hj, ⟨e⟩⟩ := (fam_iff W _ _).mp (hX i hiX H)
      have hlt : Nat.card (W j) < Nat.card (W i) := by
        rw [← Nat.card_congr e.toEquiv]
        exact lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h =>
          hH (Subgroup.eq_top_of_card_eq H h)
      rcases hj with hj | hj
      · exact (fam_iff W _ _).mpr ⟨j, h0 hj, ⟨e⟩⟩
      · exact familyClass_iso _ _ _ (hsmall j hj hlt) ⟨e.symm⟩
    have hnew := step Y h0 hsubX hclosed hsol i hiX hproper hsmall
    have hiY : i ∉ Y := fun h => hinot ((fam_iff W _ _).mpr ⟨i, h, ⟨MulEquiv.refl _⟩⟩)
    have hmono : ∀ (K : Type) [Group K], fam W (insert i Y) K →
        fam W Y K ∨ Nonempty (K ≃* W i) := by
      intro K _ hK
      obtain ⟨j, hj, e⟩ := (fam_iff W _ _).mp hK
      rcases Set.mem_insert_iff.mp hj with h | hj
      · exact Or.inr (h ▸ e)
      · exact Or.inl ((fam_iff W _ _).mpr ⟨j, hj, e⟩)
    have hgood : insert i Y ∈ good := by
      refine ⟨h0.trans (Set.subset_insert _ _), Set.insert_subset (Or.inr hiX) hsubX, ?_,
        fun r hr => ?_⟩
      · intro j hj
        rcases Set.mem_insert_iff.mp hj with h | hj
        · subst h
          intro H
          by_cases hH : H = ⊤
          · exact (fam_iff W _ _).mpr ⟨_, Set.mem_insert _ _,
              ⟨(MulEquiv.subgroupCongr hH).trans Subgroup.topEquiv⟩⟩
          · exact fam_mono W (Set.subset_insert _ _) _ (hproper H hH)
        · intro H
          exact fam_mono W (Set.subset_insert _ _) _ (hclosed j hj H)
      · obtain ⟨k, hk⟩ := hnew r hr
        exact ⟨k, cohSolves_mono hmono hk⟩
    have hlt := Set.ncard_lt_ncard (Set.ssubset_insert hiY) (Set.toFinite _)
    exact absurd (hmax _ hgood) (not_le.mpr hlt)
  intro r hr
  obtain ⟨k, hk⟩ := hsol r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨j, hj, ⟨e⟩⟩ := (fam_iff W _ _).mp hK
  rcases hj with hj | hj
  · exact (fam_iff W _ _).mpr ⟨j, h0 hj, ⟨e⟩⟩
  · exact familyClass_iso _ _ _ (hall j hj) ⟨e.symm⟩

end Ascent

/-- Two families of groups, joined. -/
def Join {α β : Type} (A : α → Type) (B : β → Type) : α ⊕ β → Type
  | .inl a => A a
  | .inr b => B b

instance joinGroup {α β : Type} (A : α → Type) (B : β → Type) [∀ a, Group (A a)]
    [∀ b, Group (B b)] : ∀ i, Group (Join A B i)
  | .inl a => inferInstanceAs (Group (A a))
  | .inr b => inferInstanceAs (Group (B b))

instance joinFinite {α β : Type} (A : α → Type) (B : β → Type) [∀ a, Finite (A a)]
    [∀ b, Finite (B b)] : ∀ i, Finite (Join A B i)
  | .inl a => inferInstanceAs (Finite (A a))
  | .inr b => inferInstanceAs (Finite (B b))

/-! ## Slot data pulled back along a surjection -/

section Pullback

variable {H K : Type} [Group H] [Group K]

/-- The preimages of the subgroups of slot data. -/
abbrev pullSlots (f : K →* H) (S : SlotData H) : SlotData K where
  count := S.count
  kernel j := (S.kernel j).comap f
  kernel_normal j := (S.kernel_normal j).comap f
  aux := S.aux.comap f
  aux_normal := S.aux_normal.comap f

/-- The quotient by the preimage of a normal subgroup is the quotient by that subgroup. -/
noncomputable def slotEquiv (f : K →* H) (hf : Function.Surjective f) (N : Subgroup H)
    [N.Normal] : K ⧸ N.comap f ≃* H ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq
      (show N.comap f = ((QuotientGroup.mk' N).comp f).ker by
        rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk'])).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' N).comp f)
      ((QuotientGroup.mk'_surjective N).comp hf))

theorem slotEquiv_mk (f : K →* H) (hf : Function.Surjective f) (N : Subgroup H) [N.Normal]
    (k : K) : slotEquiv f hf N (QuotientGroup.mk' (N.comap f) k) = QuotientGroup.mk' N (f k) :=
  rfl

theorem monolithLift_map [Finite K] (f : K →* H) (hf : Function.Surjective f) (S : SlotData H)
    (j : Fin S.count) : ((pullSlots f S).monolithLift j).map f = S.monolithLift j := by
  refine map_derivedLimit_comap f hf _ _ ?_
  change (socle (K ⧸ (S.kernel j).comap f)).comap (QuotientGroup.mk' ((S.kernel j).comap f)) ⊓
      S.aux.comap f ⊓ (⨅ (j' : Fin S.count) (_ : j' ≠ j), (S.kernel j').comap f) = _
  rw [Subgroup.comap_inf, Subgroup.comap_inf]
  congr 1
  · congr 1
    ext k
    exact (mem_socle_equiv (slotEquiv f hf (S.kernel j))
      (QuotientGroup.mk' ((S.kernel j).comap f) k)).symm
  · simp only [Subgroup.comap_iInf]

theorem pull_hypothesis3 (p : ℕ) [Fact p.Prime] [Finite H] [Finite K] (f : K →* H)
    (hf : Function.Surjective f) (hker : IsPGroup p f.ker) (S : SlotData H) (C₀ C : GroupClass)
    (h : S.Hypothesis3 p C₀)
    (hiso : ∀ (X Y : Type) [Group X] [Group Y], C₀ X → Nonempty (X ≃* Y) → C Y) :
    (pullSlots f S).Hypothesis3 p C := by
  have hsol : Group.IsSolvable f.ker := isSolvable_of_pGroup p hker
  have hlift : (pullSlots f S).liftTotal.map f = S.liftTotal := by
    unfold SlotData.liftTotal
    rw [Subgroup.map_iSup]
    exact iSup_congr fun j => monolithLift_map f hf S j
  have htotal : (pullSlots f S).total = S.total.comap f := by
    unfold SlotData.total
    rw [Subgroup.comap_iInf]
  refine
    { count_pos := h.count_pos
      kernel_injective := (Subgroup.comap_injective hf).comp h.kernel_injective
      phaseB := fun (j : Fin S.count) hA => h.phaseB j (phaseA_of_surjective
        (slotEquiv f hf (S.kernel j)).toMonoidHom (slotEquiv f hf (S.kernel j)).surjective hA)
      monolithic := fun (j : Fin S.count) =>
        monolithic_equiv (slotEquiv f hf (S.kernel j)).symm (h.monolithic j)
      nonabelian := fun (j : Fin S.count) hab => h.nonabelian j fun a ha b hb => ?_
      nonQuotient := fun (j j' : Fin S.count) g hg => ?_
      phaseA_aux := phaseA_of_surjective (slotEquiv f hf S.aux).symm.toMonoidHom
        (slotEquiv f hf S.aux).symm.surjective h.phaseA_aux
      quotient_aux := hiso _ _ h.quotient_aux ⟨(slotEquiv f hf S.aux).symm⟩
      phaseA_slot := fun (j : Fin S.count) => ?_
      phaseA_liftTotal := ?_
      solvable_total_aux := ?_
      lift_lift := fun (e e' : Fin S.count) hne => ?_
      lift_total := fun (e : Fin S.count) => ?_ }
  · let eq := slotEquiv f hf (S.kernel j)
    have h1 := hab (eq.symm a) ((mem_socle_equiv eq.symm a).mpr ha) (eq.symm b)
      ((mem_socle_equiv eq.symm b).mpr hb)
    exact eq.symm.injective (by rw [map_mul, map_mul]; exact h1)
  · let eq := slotEquiv f hf (S.kernel j)
    let eq' := slotEquiv f hf (S.kernel j')
    let c := QuotientGroup.congr (socle (K ⧸ (S.kernel j).comap f)) (socle (H ⧸ S.kernel j)) eq
      (socle_map_equiv eq)
    exact h.nonQuotient j j' (eq'.toMonoidHom.comp (g.comp c.symm.toMonoidHom))
      (eq'.surjective.comp (hg.comp c.symm.surjective))
  · let eq := slotEquiv f hf (S.kernel j)
    let c := QuotientGroup.congr (socle (K ⧸ (S.kernel j).comap f)) (socle (H ⧸ S.kernel j)) eq
      (socle_map_equiv eq)
    exact phaseA_of_surjective c.symm.toMonoidHom c.symm.surjective (h.phaseA_slot j)
  · let g : K ⧸ (pullSlots f S).liftTotal →* H ⧸ S.liftTotal :=
      QuotientGroup.map _ _ f (Subgroup.map_le_iff_le_comap.mp hlift.le)
    have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
      ((QuotientGroup.mk'_surjective _).comp hf) _
    have hle : g.ker ≤ f.ker.map (QuotientGroup.mk' (pullSlots f S).liftTotal) := by
      intro x hx
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (pullSlots f S).liftTotal x
      have h1 : f k ∈ S.liftTotal := (QuotientGroup.eq_one_iff (f k)).mp hx
      rw [← hlift] at h1
      obtain ⟨l, hl, hlk⟩ := h1
      refine ⟨l⁻¹ * k, ?_, ?_⟩
      · change f (l⁻¹ * k) = 1
        rw [map_mul, map_inv, hlk, inv_mul_cancel]
      · rw [map_mul, map_inv]
        have hl1 : QuotientGroup.mk' (pullSlots f S).liftTotal l = 1 :=
          (QuotientGroup.eq_one_iff l).mpr hl
        rw [hl1, inv_one, one_mul]
    have hgp : IsPGroup p g.ker := (hker.map _).to_le hle
    exact phaseA_of_solvableKernel g hg (isSolvable_of_pGroup p hgp) h.phaseA_liftTotal
  · have e : (pullSlots f S).total ⊓ (pullSlots f S).aux = (S.total ⊓ S.aux).comap f := by
      rw [htotal, Subgroup.comap_inf]
    rw [e]
    exact isSolvable_comap f hsol _ h.solvable_total_aux
  · have hmap : (⁅(pullSlots f S).monolithLift e, (pullSlots f S).monolithLift e'⁆).map f ≤
        pCore p H := by
      rw [Subgroup.map_commutator, monolithLift_map f hf S, monolithLift_map f hf S]
      exact h.lift_lift e e' hne
    exact (Subgroup.map_le_iff_le_comap.mp hmap).trans (pCore_comap_le p f hker)
  · have hmap : (⁅(pullSlots f S).monolithLift e, (pullSlots f S).total⁆).map f ≤ pCore p H := by
      rw [Subgroup.map_commutator, monolithLift_map f hf S, htotal]
      exact (Subgroup.commutator_mono le_rfl (Subgroup.map_comap_le f S.total)).trans
        (h.lift_total e)
    exact (Subgroup.map_le_iff_le_comap.mp hmap).trans (pCore_comap_le p f hker)

theorem pull_covered (f : K →* H) (hf : Function.Surjective f) (S : SlotData H)
    (C₀ C : GroupClass) {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (h : S.Covered C₀ T Q) (hC : ∀ V : Subgroup H, C₀ V → C (V.comap f)) :
    (pullSlots f S).Covered C T Q := by
  obtain ⟨cls, hcls, hfa⟩ := h
  refine ⟨cls, fun j => (hcls j).map fun e => e.trans (slotEquiv f hf (S.kernel j)).symm,
    fun iso => ?_⟩
  let iso' : ∀ j : Fin S.count, T (cls j) ≃* H ⧸ S.kernel j := fun j =>
    (iso j).trans (slotEquiv f hf (S.kernel j))
  have e : (⨅ j : Fin S.count, ((Q (cls j)).map (iso j).toMonoidHom).comap
        (QuotientGroup.mk' ((S.kernel j).comap f))) =
      (⨅ j : Fin S.count, ((Q (cls j)).map (iso' j).toMonoidHom).comap
        (QuotientGroup.mk' (S.kernel j))).comap f := by
    rw [Subgroup.comap_iInf]
    refine iInf_congr fun j => ?_
    ext k
    constructor
    · rintro ⟨q, hq, hqk⟩
      refine ⟨q, hq, ?_⟩
      change slotEquiv f hf (S.kernel j) (iso j q) = QuotientGroup.mk' (S.kernel j) (f k)
      rw [show iso j q = QuotientGroup.mk' ((S.kernel j).comap f) k from hqk]
      rfl
    · rintro ⟨q, hq, hqk⟩
      exact ⟨q, hq, (slotEquiv f hf (S.kernel j)).injective hqk⟩
  change C (⨅ j : Fin S.count, ((Q (cls j)).map (iso j).toMonoidHom).comap
    (QuotientGroup.mk' ((S.kernel j).comap f)) : Subgroup K)
  rw [e]
  exact hC _ (hfa iso')

theorem pull_structured (p : ℕ) [Fact p.Prime] [Finite H] [Finite K] (f : K →* H)
    (hf : Function.Surjective f) (hker : IsPGroup p f.ker) (C₀ C : GroupClass) {τ : Type}
    (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (h : HasStructuredSlots H p C₀ T Q)
    (hiso : ∀ (X Y : Type) [Group X] [Group Y], C₀ X → Nonempty (X ≃* Y) → C Y)
    (hC : ∀ V : Subgroup H, C₀ V → C (V.comap f)) :
    ∃ S : SlotData K, S.Hypothesis3 p C ∧ S.Covered C T Q ∧ f.ker ≤ S.total ⊓ S.aux := by
  obtain ⟨S, h3, hcov⟩ := h
  have hle : ∀ V : Subgroup H, f.ker ≤ V.comap f := fun V x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact one_mem V
  exact ⟨pullSlots f S, pull_hypothesis3 p f hf hker S C₀ C h3 hiso,
    pull_covered f hf S C₀ C T Q hcov hC, le_inf (le_iInf fun j => hle _) (hle _)⟩

theorem admissible_of {p : ℕ} {S : SlotData H} {C : GroupClass} (h : S.Hypothesis3 p C) :
    S.Admissible C :=
  ⟨h.count_pos, h.kernel_injective, h.phaseB, h.monolithic, h.nonabelian, h.quotient_aux,
    h.solvable_total_aux⟩

theorem nonQuotient_of {p : ℕ} {S : SlotData H} {S' : SlotData K} {C C' : GroupClass}
    (h : S.Hypothesis3 p C) (h' : S'.Hypothesis3 p C') : S.NonQuotient S' :=
  fun j j' g hg => h'.phaseB j' (phaseA_of_surjective g hg (h.phaseA_slot j))

end Pullback

/-- A quotient of a subgroup `H` of `G` by a normal subgroup inside `P` maps onto a subgroup of
`G / P ≃ Γ`, with the image of `H ∩ P` as kernel. -/
theorem exists_top {G Γ : Type} [Group G] [Group Γ] (P : Subgroup G) [P.Normal]
    (e : G ⧸ P ≃* Γ) (t : Sec G P) :
    ∃ (H : Subgroup Γ) (f : t.Grp →* H), Function.Surjective f ∧
      f.ker = (P.subgroupOf t.H).map (QuotientGroup.mk' t.N) := by
  let π : G →* Γ := e.toMonoidHom.comp (QuotientGroup.mk' P)
  have hπ : ∀ x : G, π x = 1 ↔ x ∈ P := fun x => by
    constructor
    · intro h
      exact (QuotientGroup.eq_one_iff x).mp (e.injective (by rw [map_one]; exact h))
    · intro h
      change e (QuotientGroup.mk' P x) = 1
      rw [show QuotientGroup.mk' P x = 1 from (QuotientGroup.eq_one_iff x).mpr h, map_one]
  let πH : t.H →* t.H.map π := π.subgroupMap t.H
  have hk : πH.ker = P.subgroupOf t.H := by
    ext x
    constructor
    · exact fun h => (hπ x.1).mp (congrArg Subtype.val h)
    · exact fun h => Subtype.ext ((hπ x.1).mpr h)
  have hN : t.N ≤ πH.ker := hk ▸ t.le
  refine ⟨t.H.map π, QuotientGroup.lift t.N πH hN, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := π.subgroupMap_surjective t.H y
    exact ⟨QuotientGroup.mk' t.N x, hx⟩
  · rw [QuotientGroup.ker_lift, hk]

end PGroupAux

open RadicalAux PGroupAux ClassInductionAux in
/-- Theorem 4.11, from the statement of Theorem 4.10 and the non-central step. -/
theorem thm_4_11_of (h410 : CentralCoverLifting) (hstep : NonCentralStep)
    (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ]
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup Γ, Nonempty (K ≃* H)) r' k₀)
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (h1 : ∀ {ι : Type} [Finite ι] (A : ι → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)],
      (∀ (i : ι) (H : Subgroup (A i)), ∃ j, Nonempty (H ≃* A j)) → (∀ i, IsPhaseA (A i)) →
      (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass A) r' k₀) →
      (∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
        ∃ i, Nonempty (H ⧸ N ≃* A i)) →
      ∃ (κ : Type) (_ : Finite κ) (F : κ → Type) (_ : ∀ j, Group (F j)) (_ : ∀ j, Finite (F j)),
        (∀ (j : κ) (H : Subgroup (F j)), ∃ j', Nonempty (H ≃* F j')) ∧
        (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass F) r' k₀) ∧
        (∀ i, ∃ j, Nonempty (A i ≃* F j)) ∧
        (∀ j, IsPhaseA (F j) → ∃ i, Nonempty (F j ≃* A i)) ∧
        (∀ H : Subgroup Γ, ∃ j, Nonempty (H ≃* F j)) ∧
        (∀ j, IsPhaseB (F j) → HasStructuredSlots (F j) p (familyClass A) T Q))
    (h2 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  classical
  obtain ⟨eΓ⟩ := hquot
  have hRp : ∀ t : Sec G P, IsPGroup p ((P.subgroupOf t.H).map (QuotientGroup.mk' t.N)) :=
    fun t => (hP.comap_of_injective t.H.subtype t.H.subtype_injective).map _
  have hRn : ∀ t : Sec G P, ((P.subgroupOf t.H).map (QuotientGroup.mk' t.N)).Normal :=
    fun t => Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have hext : ∀ t : Sec G P, PExt p Γ t.Grp := by
    intro t
    obtain ⟨H, f, hf, hk⟩ := exists_top P eΓ t
    let u : Sec Γ (⊤ : Subgroup Γ) := ⟨H, ⊥, inferInstance, bot_le⟩
    let b : H ≃* u.Grp := QuotientGroup.quotientBot.symm
    refine ⟨u, b.toMonoidHom.comp f, b.surjective.comp hf, ?_⟩
    have hle : (b.toMonoidHom.comp f).ker ≤ f.ker := fun x hx =>
      b.injective (by rw [map_one]; exact hx)
    exact (show IsPGroup p f.ker by rw [hk]; exact hRp t).to_le hle
  have hfc : ∀ (t : Sec G P) (H : Subgroup t.Grp) (N : Subgroup H) [N.Normal],
      IsPhaseA (H ⧸ N) → FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) :=
    fun t H N _ hA => factorCommutativity_of_pExt h2 (pExt_section (hext t) H N) hA
  -- Stage 1: the Phase-A groups
  let W := Join (fun s : Sec Γ (⊤ : Subgroup Γ) => s.Grp) (fun t : Sec G P => t.Grp)
  let Y₀ : Set (Sec Γ (⊤ : Subgroup Γ) ⊕ Sec G P) :=
    {i | ∃ s : Sec Γ (⊤ : Subgroup Γ), i = .inl s ∧ IsPhaseA s.Grp}
  let X : Set (Sec Γ (⊤ : Subgroup Γ) ⊕ Sec G P) :=
    {i | ∃ t : Sec G P, i = .inr t ∧ IsPhaseA t.Grp}
  have hbase : SubClosed W Y₀ := by
    rintro _ ⟨s, rfl, hs⟩ H
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup s (show Subgroup s.Grp from H)
    have hu : IsPhaseA u.Grp :=
      phaseA_of_surjective e.toMonoidHom e.surjective (lem_4_9_subgroup_proved s.Grp hs _)
    exact (fam_iff W _ _).mpr ⟨.inl u, ⟨u, rfl, hu⟩, ⟨e⟩⟩
  have hbaseSol : Solved (fam W Y₀) := by
    intro r' hr'
    obtain ⟨k, hk⟩ := hsolve r' hr'
    refine ⟨k, cohSolves_quotients (fun Qt _ hQt => ?_) hk⟩
    obtain ⟨i, ⟨s, rfl, -⟩, ⟨e⟩⟩ := (fam_iff W _ _).mp hQt
    let e' : Qt ≃* s.Grp := e
    exact ⟨s.H, inferInstance, inferInstance, ⟨s.H, ⟨MulEquiv.refl _⟩⟩,
      e'.symm.toMonoidHom.comp (QuotientGroup.mk' s.N),
      e'.symm.surjective.comp (QuotientGroup.mk'_surjective _)⟩
  have hXsub : ∀ i ∈ X, ∀ H : Subgroup (W i), fam W (Y₀ ∪ X) H := by
    rintro _ ⟨t, rfl, ht⟩ H
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup t (show Subgroup t.Grp from H)
    have hu : IsPhaseA u.Grp :=
      phaseA_of_surjective e.toMonoidHom e.surjective (lem_4_9_subgroup_proved t.Grp ht _)
    exact (fam_iff W _ _).mpr ⟨.inr u, Or.inr ⟨u, rfl, hu⟩, ⟨e⟩⟩
  have hAll : ∀ i ∈ Y₀ ∪ X, IsPhaseA (W i) := by
    rintro i (⟨s, rfl, hs⟩ | ⟨t, rfl, ht⟩)
    · exact hs
    · exact ht
  have hstage1 : Solved (fam W (Y₀ ∪ X)) := by
    refine solved_adjoin_all W Y₀ X hbase hbaseSol hXsub ?_
    rintro Y h0 hYX hclosed hsol _ ⟨t, rfl, ht⟩ - - r' hr'
    have := hRn t
    refine thm_4_7_proved (fun y : Y => W y.1) (fun y H => hclosed y.1 y.2 H)
      (fun y => hAll y.1 (hYX y.2)) hsol t.Grp
      ((P.subgroupOf t.H).map (QuotientGroup.mk' t.N))
      (isSolvable_of_pGroup p (hRp t)) ?_ ?_ r' hr'
    · obtain ⟨H, f, hf, hk⟩ := exists_top P eΓ t
      let u : Sec Γ (⊤ : Subgroup Γ) := ⟨H, ⊥, inferInstance, bot_le⟩
      let e : t.Grp ⧸ (P.subgroupOf t.H).map (QuotientGroup.mk' t.N) ≃* u.Grp :=
        ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective f hf)).trans
          QuotientGroup.quotientBot.symm
      have hu : IsPhaseA u.Grp := phaseA_of_surjective e.toMonoidHom e.surjective
        (lem_4_9_quotient_proved t.Grp ht _)
      exact ⟨⟨.inl u, h0 ⟨u, rfl, hu⟩⟩, ⟨e⟩⟩
    · intro H N _ _ hne
      have hM : IsPhaseA (H ⧸ N) :=
        lem_4_9_quotient_proved H (lem_4_9_subgroup_proved t.Grp ht H) N
      have hRM : IsPGroup p ((((P.subgroupOf t.H).map (QuotientGroup.mk' t.N)).subgroupOf H).map
          (QuotientGroup.mk' N)) :=
        ((hRp t).comap_of_injective H.subtype H.subtype_injective).map _
      have : ((((P.subgroupOf t.H).map (QuotientGroup.mk' t.N)).subgroupOf H).map
          (QuotientGroup.mk' N)).Normal :=
        Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
      obtain ⟨Z, hZ, hZle, hab, hpow⟩ := exists_minimal_pSubgroup p _ hRM hne
      have hZp : IsPGroup p Z := hRM.to_le hZle
      refine ⟨hM, p, Z, Fact.out, hZ, hZle, hab, hpow, Or.inr fun E hE E' hE' hEE => ?_⟩
      exact (hfc t H N hM E hE E' hE' hEE).trans (pCore_le_centralizer p Z hZ hZp)
  -- the base family of Hypothesis (H1)
  have hunion : SubClosed W (Y₀ ∪ X) := by
    rintro i (hi | hi) H
    · exact fam_mono W Set.subset_union_left _ (hbase i hi H)
    · exact hXsub i hi H
  obtain ⟨κ, hκ, F, hFg, hFf, hFsub, hFsol, hAF, -, hΓF, hslots⟩ :=
    h1 (fun a : ↥(Y₀ ∪ X) => W a.1) (fun a H => hunion a.1 a.2 H) (fun a => hAll a.1 a.2)
      hstage1 (fun H N _ hA =>
        ⟨⟨.inl ⟨H, N, inferInstance, fun _ _ => trivial⟩,
          Or.inl ⟨_, rfl, hA⟩⟩, ⟨MulEquiv.refl _⟩⟩)
  -- Stage 2: the Phase-B groups
  let V := Join F (fun t : Sec G P => t.Grp)
  let Z₀ : Set (κ ⊕ Sec G P) := Set.range Sum.inl
  let XB : Set (κ ⊕ Sec G P) := {i | ∃ t : Sec G P, i = .inr t ∧ IsPhaseB t.Grp}
  have hPA : ∀ t : Sec G P, IsPhaseA t.Grp → familyClass F t.Grp := by
    intro t ht
    obtain ⟨j, ⟨e⟩⟩ := hAF ⟨.inr t, Or.inr ⟨t, rfl, ht⟩⟩
    exact ⟨j, ⟨e⟩⟩
  have hZ₀fam : ∀ (M : Type) [Group M], familyClass F M → fam V Z₀ M := by
    rintro M _ ⟨j, ⟨e⟩⟩
    exact (fam_iff V _ _).mpr ⟨.inl j, ⟨j, rfl⟩, ⟨e⟩⟩
  have hbase2 : SubClosed V Z₀ := by
    rintro _ ⟨j, rfl⟩ H
    obtain ⟨j', ⟨e⟩⟩ := hFsub j (show Subgroup (F j) from H)
    exact (fam_iff V _ _).mpr ⟨.inl j', ⟨j', rfl⟩, ⟨e⟩⟩
  have hbase2Sol : Solved (fam V Z₀) := by
    intro r' hr'
    obtain ⟨k, hk⟩ := hFsol r' hr'
    refine ⟨k, cohSolves_mono (fun M _ hM => ?_) hk⟩
    obtain ⟨_, ⟨j, rfl⟩, ⟨e⟩⟩ := (fam_iff V _ _).mp hM
    exact ⟨j, ⟨e⟩⟩
  have hX2sub : ∀ i ∈ XB, ∀ H : Subgroup (V i), fam V (Z₀ ∪ XB) H := by
    rintro _ ⟨t, rfl, -⟩ H
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup t (show Subgroup t.Grp from H)
    by_cases hu : IsPhaseA u.Grp
    · exact fam_mono V Set.subset_union_left _
        (hZ₀fam _ (familyClass_iso F _ _ (hPA u hu) ⟨e.symm⟩))
    · exact (fam_iff V _ _).mpr ⟨.inr u, Or.inr ⟨u, rfl, hu⟩, ⟨e⟩⟩
  -- every Phase-B quotient maps onto a Phase-B member of the base family
  have hdown : ∀ t : Sec G P, IsPhaseB t.Grp → ∃ (j : κ) (f : t.Grp →* F j),
      Function.Surjective f ∧ f.ker = (P.subgroupOf t.H).map (QuotientGroup.mk' t.N) ∧
        IsPhaseB (F j) := by
    intro t ht
    obtain ⟨H, f, hf, hk⟩ := exists_top P eΓ t
    obtain ⟨j, ⟨e⟩⟩ := hΓF H
    have hk' : (e.toMonoidHom.comp f).ker = (P.subgroupOf t.H).map (QuotientGroup.mk' t.N) := by
      rw [← hk]
      ext x
      exact ⟨fun h => e.injective (by rw [map_one]; exact h), fun h => by
        change e (f x) = 1
        rw [MonoidHom.mem_ker.mp h, map_one]⟩
    refine ⟨j, e.toMonoidHom.comp f, e.surjective.comp hf, hk', fun hA => ht ?_⟩
    exact phaseA_of_solvableKernel (e.toMonoidHom.comp f) (e.surjective.comp hf)
      (isSolvable_of_pGroup p (show IsPGroup p (e.toMonoidHom.comp f).ker by
        rw [hk']; exact hRp t)) hA
  have hstage2 : Solved (fam V (Z₀ ∪ XB)) := by
    refine solved_adjoin_all V Z₀ XB hbase2 hbase2Sol hX2sub ?_
    rintro Y h0 hYX hclosed hsol _ ⟨t, rfl, ht⟩ hproper hsmall r' hr'
    obtain ⟨j, f, hf, hk, hjB⟩ := hdown t ht
    have hkp : IsPGroup p f.ker := by rw [hk]; exact hRp t
    have := hRn t
    by_cases hR : (P.subgroupOf t.H).map (QuotientGroup.mk' t.N) = ⊥
    · have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (hk.trans hR)
      let e : t.Grp ≃* F j := MulEquiv.ofBijective f ⟨hinj, hf⟩
      have hmem : fam V Y t.Grp :=
        fam_mono V h0 _ (hZ₀fam _ ⟨j, ⟨e⟩⟩)
      obtain ⟨k, hk'⟩ := hsol r' hr'
      refine ⟨k, cohSolves_mono (fun M _ hM => ?_) hk'⟩
      rcases hM with hM | ⟨⟨g⟩⟩
      · exact hM
      · exact familyClass_iso _ _ _ hmem ⟨(show M ≃* t.Grp from g).symm⟩
    obtain ⟨Z, hZ, hZle, hab, hpow⟩ := exists_minimal_pSubgroup p _ (hRp t) hR
    have := hZ.1
    have hquotZ : fam V Y (t.Grp ⧸ Z) := by
      obtain ⟨u, ⟨e⟩⟩ := exists_sec_quotient t Z hZle
      by_cases hu : IsPhaseA u.Grp
      · exact fam_mono V h0 _ (hZ₀fam _ (familyClass_iso F _ _ (hPA u hu) ⟨e.symm⟩))
      have hlt : Nat.card u.Grp < Nat.card t.Grp := by
        rw [← Nat.card_congr e.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
        have : Nontrivial Z := (Subgroup.nontrivial_iff_ne_bot Z).mpr hZ.2.1
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      exact familyClass_iso _ _ _ (hsmall (.inr u) ⟨u, rfl, hu⟩ hlt) ⟨e.symm⟩
    -- the class of the Phase-A members of the current family
    let Gf : Y → Type := fun y => V y.1
    have hphase : ∀ (M : Type) [Group M], IsPhaseA M → familyClass F M → phaseAClass Gf M := by
      rintro M _ hM ⟨i, ⟨e⟩⟩
      refine ⟨⟨.inl i, h0 ⟨i, rfl⟩⟩, ?_, ⟨e⟩⟩
      exact phaseA_of_surjective e.toMonoidHom e.surjective hM
    have hmemA : ∀ (M : Type) [Group M],
        familyClass (fun a : ↥(Y₀ ∪ X) => W a.1) M → phaseAClass Gf M := by
      rintro M _ ⟨a, ⟨e⟩⟩
      obtain ⟨i, ⟨g⟩⟩ := hAF a
      exact hphase M (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective (hAll a.1 a.2))
        ⟨i, ⟨e.trans g⟩⟩
    have hpull : ∀ (u : Sec G P), IsPhaseB u.Grp → ∃ S : SlotData u.Grp,
        S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q ∧
          (P.subgroupOf u.H).map (QuotientGroup.mk' u.N) ≤ S.total ⊓ S.aux := by
      intro u hu
      obtain ⟨i, g, hg, hgk, hiB⟩ := hdown u hu
      have hgp : IsPGroup p g.ker := by rw [hgk]; exact hRp u
      obtain ⟨S, hS3, hScov, hSle⟩ := pull_structured p g hg hgp _ (phaseAClass Gf) T Q
        (hslots i hiB)
        (fun A B _ _ hA ⟨e⟩ => hmemA B (familyClass_iso _ A B hA ⟨e⟩))
        (fun M hM => by
          have hMA : IsPhaseA M := by
            obtain ⟨a, ⟨e⟩⟩ := hM
            exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective (hAll a.1 a.2)
          let φ : M.comap g →* M := g.subgroupComap M
          have hφ : Function.Surjective φ := g.subgroupComap_surjective M hg
          have hφk : φ.ker ≤ g.ker.comap (M.comap g).subtype := fun x hx =>
            congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
          have hφp : IsPGroup p φ.ker :=
            (hgp.comap_of_injective (M.comap g).subtype (M.comap g).subtype_injective).to_le hφk
          have hcA : IsPhaseA (M.comap g) :=
            phaseA_of_solvableKernel φ hφ (isSolvable_of_pGroup p hφp) hMA
          obtain ⟨w, ⟨e⟩⟩ := exists_sec_subgroup u (M.comap g)
          have hwA : IsPhaseA w.Grp := phaseA_of_surjective e.toMonoidHom e.surjective hcA
          exact hphase _ hcA (familyClass_iso F _ _ (hPA w hwA) ⟨e.symm⟩))
      exact ⟨S, hS3, hScov, hgk ▸ hSle⟩
    have hslotY : ∀ y : Y, IsPhaseB (Gf y) → ∃ S : SlotData (Gf y),
        S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q := by
      rintro ⟨i | u, hy⟩ hB
      · have key : ∃ S : SlotData (F i),
            S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q := by
          obtain ⟨S, hS3, cls, hcls, hfa⟩ := hslots i hB
          exact ⟨S, { hS3 with quotient_aux := hmemA _ hS3.quotient_aux }, cls, hcls,
            fun iso => hmemA _ (hfa iso)⟩
        exact key
      · have key : ∃ S : SlotData u.Grp,
            S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q := by
          obtain ⟨S, hS3, hScov, -⟩ := hpull u hB
          exact ⟨S, hS3, hScov⟩
        exact key
    let S : ∀ y, IsPhaseB (Gf y) → SlotData (Gf y) := fun y h => (hslotY y h).choose
    have hS : ∀ y (h : IsPhaseB (Gf y)), (S y h).Hypothesis3 p (phaseAClass Gf) ∧
        (S y h).Covered (phaseAClass Gf) T Q := fun y h => (hslotY y h).choose_spec
    obtain ⟨SK, hSK, hcovK, hRle⟩ := hpull t ht
    have hZK : Z ≤ SK.total ⊓ SK.aux := hZle.trans hRle
    have hsubY : ∀ (y : Y) (H : Subgroup (Gf y)), ∃ y', Nonempty (H ≃* Gf y') :=
      fun y H => hclosed y.1 y.2 H
    by_cases hc : ∀ j, ⁅SK.monolithLift j, Z⁆ = ⊥
    · exact h410 Gf hsubY hsol t.Grp Z hab hquotZ hproper S SK hZK
        (fun y h => admissible_of (hS y h).1) (admissible_of hSK)
        (fun y h y' h' => nonQuotient_of (hS y h).1 (hS y' h').1)
        (fun y h => ⟨nonQuotient_of (hS y h).1 hSK, nonQuotient_of hSK (hS y h).1⟩)
        (nonQuotient_of hSK hSK) hc T Q hT hQ (fun y h => (hS y h).2) hcovK r' hr'
    · have hc' : ∃ j, ⁅SK.monolithLift j, Z⁆ ≠ ⊥ := not_forall.mp hc
      exact hstep p Gf hsubY hsol t.Grp Z hZ hab hpow hquotZ hproper T Q hT hQ S SK hS hSK
        hcovK hZK (fun H N _ hA => hfc t H N hA) hc' r' hr'
  -- `G` itself is the quotient of `G` by the trivial subgroup
  let top : Sec G P := ⟨⊤, ⊥, inferInstance, bot_le⟩
  let eTop : top.Grp ≃* G := QuotientGroup.quotientBot.trans Subgroup.topEquiv
  have hG : fam V (Z₀ ∪ XB) top.Grp := by
    by_cases h : IsPhaseA top.Grp
    · exact fam_mono V Set.subset_union_left _ (hZ₀fam _ (hPA top h))
    · exact (fam_iff V _ _).mpr ⟨.inr top, Or.inr ⟨top, rfl, h⟩, ⟨MulEquiv.refl _⟩⟩
  obtain ⟨k, hk⟩ := hstage2 r hr
  refine ⟨k, cohSolves_mono (fun M _ hM => ?_) hk⟩
  obtain ⟨e⟩ := hM
  exact familyClass_iso _ _ _ hG ⟨(e.trans eTop.symm).symm⟩

end CosetCSP
