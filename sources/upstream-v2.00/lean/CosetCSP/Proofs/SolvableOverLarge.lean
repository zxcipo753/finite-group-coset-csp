/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LargeDimensions
import CosetCSP.Proofs.PermutationExtensions

/-!
# Solvable extensions of quotients of semilinear groups up to dimension twenty-four

Let a finite group have a normal subgroup with solvable quotient which is a quotient of a group of
semilinear permutations of dimension at most `15`, or at most `24` in characteristic `2`. Such
groups, for example the automorphism groups of the simple quotients of semilinear groups, are
solved at every arity, given Schreier's conjecture.

* `residual_of_derivedLimit`: if in the derived limit `D` of a finite group `K` every top chief
  factor `(B, C)` satisfies `[B, C] ≤ O_p(D)`, then every top chief factor `(A, N)` of `K`
  satisfies `[A, N] ≤ O_p(K)`. No bound on the number of factors is used.
* `section_data`: what the induction over sections uses.
* `layered_over_large`, `layered_aut_large`, `thm_8_3_2_aut_proved`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SolvableLargeAux

open NilSectionAux SpreadAux

/-! ## Group theory -/

/-- A finite group is Phase A when finitely many normal subgroups with trivial intersection all
have Phase-A quotients. -/
theorem phaseA_of_separating {X : Type} [Group X] [Finite X] {ι : Type} [Finite ι]
    (N : ι → Subgroup X) [∀ i, (N i).Normal] (hbot : ⨅ i, N i = ⊥)
    (h : ∀ i, IsPhaseA (X ⧸ N i)) : IsPhaseA X := by
  let f : X →* ∀ i, X ⧸ N i := MonoidHom.pi fun i => QuotientGroup.mk' (N i)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun x hx => ?_
    have h1 : x ∈ ⨅ i, N i :=
      Subgroup.mem_iInf.mpr fun i => (QuotientGroup.eq_one_iff x).mp (congrFun hx i)
    rwa [hbot, Subgroup.mem_bot] at h1
  exact SolvableOverAux.phaseA_of_injective f hf fun U => PhaseAAux.outer_of_pi _ h U

/-- Minimal normality passes along an isomorphism. -/
theorem isMinimalNormal_map {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {M : Subgroup X}
    (h : IsMinimalNormal M) : IsMinimalNormal (M.map e.toMonoidHom) := by
  have hinj : Function.Injective e.toMonoidHom := e.injective
  refine ⟨Subgroup.Normal.map h.1 _ e.surjective, fun h0 => h.2.1
    ((Subgroup.map_eq_bot_iff_of_injective _ hinj).mp h0), fun U hU hle => ?_⟩
  have h1 : U.comap e.toMonoidHom ≤ M :=
    (Subgroup.comap_mono hle).trans (Subgroup.comap_map_eq_self_of_injective hinj M).le
  have h2 : (U.comap e.toMonoidHom).map e.toMonoidHom = U :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective U
  rcases h.2.2 _ (hU.comap _) h1 with h3 | h3
  · left
    rw [← h2, h3, Subgroup.map_bot]
  · right
    rw [← h2, h3]

/-- Modulo its centralizer, a non-abelian minimal normal subgroup stays minimal normal and
non-abelian, and its centralizer becomes trivial. -/
theorem centralizer_quotient {Q : Type} [Group Q] (M : Subgroup Q) (hM : IsMinimalNormal M)
    (hna : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) (C : Subgroup Q) [C.Normal]
    (hC : C = Subgroup.centralizer (M : Set Q)) :
    M ⊓ C = ⊥ ∧ IsMinimalNormal (M.map (QuotientGroup.mk' C)) ∧
      (¬ ∀ a ∈ M.map (QuotientGroup.mk' C), ∀ b ∈ M.map (QuotientGroup.mk' C),
        a * b = b * a) ∧
      Subgroup.centralizer (M.map (QuotientGroup.mk' C) : Set (Q ⧸ C)) = ⊥ := by
  have := hM.1
  have h0 : M ⊓ C = ⊥ := by
    rcases hM.2.2 (M ⊓ C) inferInstance inf_le_left with h | h
    · exact h
    refine absurd (fun a ha b hb => ?_) hna
    have h1 : b ∈ M ⊓ C := h.symm ▸ hb
    have h2 : b ∈ Subgroup.centralizer (M : Set Q) := hC ▸ h1.2
    exact Subgroup.mem_centralizer_iff.mp h2 a ha
  have key : ∀ x : Q, ∀ m ∈ M, QuotientGroup.mk' C x * QuotientGroup.mk' C m =
      QuotientGroup.mk' C m * QuotientGroup.mk' C x → x * m = m * x := by
    intro x m hm h
    have h1 : ⁅x, m⁆ ∈ M ⊓ C := by
      refine ⟨?_, (QuotientGroup.eq_one_iff _).mp ?_⟩
      · rw [commutatorElement_def]
        exact M.mul_mem (hM.1.conj_mem m hm x) (M.inv_mem hm)
      · change QuotientGroup.mk' C ⁅x, m⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact h
    rw [h0, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have hn : (M.map (QuotientGroup.mk' C)).Normal :=
    Subgroup.Normal.map hM.1 _ (QuotientGroup.mk'_surjective C)
  refine ⟨h0, ⟨hn, fun h => hM.2.1 ?_, fun U hU hle => ?_⟩, fun h => hna fun a ha b hb =>
    key a b hb (h _ (Subgroup.mem_map_of_mem _ ha) _ (Subgroup.mem_map_of_mem _ hb)), ?_⟩
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha => ?_
    have h1 : QuotientGroup.mk' C a ∈ M.map (QuotientGroup.mk' C) :=
      Subgroup.mem_map_of_mem _ ha
    rw [h, Subgroup.mem_bot] at h1
    have h2 : a ∈ M ⊓ C := ⟨ha, (QuotientGroup.eq_one_iff a).mp h1⟩
    rwa [h0, Subgroup.mem_bot] at h2
  · have := hU
    rcases hM.2.2 (M ⊓ U.comap (QuotientGroup.mk' C)) inferInstance inf_le_left with h | h
    · refine Or.inl ((Subgroup.eq_bot_iff_forall _).mpr fun u hu => ?_)
      obtain ⟨a, ha, rfl⟩ := hle hu
      have h1 : a ∈ M ⊓ U.comap (QuotientGroup.mk' C) := ⟨ha, hu⟩
      rw [h, Subgroup.mem_bot] at h1
      rw [h1, map_one]
    · refine Or.inr (le_antisymm hle (Subgroup.map_le_iff_le_comap.mpr ?_))
      exact h.symm.le.trans inf_le_right
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C z
    refine (QuotientGroup.eq_one_iff x).mpr (hC.symm ▸ ?_)
    refine Subgroup.mem_centralizer_iff.mpr fun m hm => ?_
    have h1 := Subgroup.mem_centralizer_iff.mp hz _
      (Subgroup.mem_map_of_mem (QuotientGroup.mk' C) hm)
    exact (key x m hm h1.symm).symm

/-- A top chief factor from a surjection: a perfect normal subgroup which maps onto a non-abelian
minimal normal subgroup with trivial centralizer of a Phase-B group. -/
theorem topChief_of_surjective {D Y : Type} [Group D] [Finite D] [Group Y] (f : D →* Y)
    (hf : Function.Surjective f) (B : Subgroup D) [B.Normal] (hB : ⁅B, B⁆ = B)
    (hmin : IsMinimalNormal (B.map f))
    (hna : ¬ ∀ a ∈ B.map f, ∀ b ∈ B.map f, a * b = b * a)
    (hC : Subgroup.centralizer (B.map f : Set Y) = ⊥) (hY : ¬ IsPhaseA Y)
    (hsol : Group.IsSolvable (B ⊓ f.ker : Subgroup D)) : TopChief B f.ker := by
  let e : D ⧸ f.ker ≃* Y := QuotientGroup.quotientKerEquivOfSurjective f hf
  have himg : (B.map f).map e.symm.toMonoidHom = B.map (QuotientGroup.mk' f.ker) := by
    rw [Subgroup.map_map]
    congr 1
    exact MonoidHom.ext fun x => e.symm_apply_eq.mpr rfl
  refine ⟨hB, himg ▸ isMinimalNormal_map e.symm hmin, fun hab => hna ?_, ?_,
    fun h => hY (SolvableOverAux.phaseA_of_injective e.symm.toMonoidHom e.symm.injective h), hsol⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := congrArg e (hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩)
    exact (map_mul e _ _).symm.trans (h1.trans (map_mul e _ _))
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => e.injective ?_
    rw [map_one]
    have h1 : e z ∈ Subgroup.centralizer (B.map f : Set Y) := by
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have h2 := congrArg e (Subgroup.mem_centralizer_iff.mp hz _
        (Subgroup.mem_map_of_mem (QuotientGroup.mk' f.ker) hx))
      exact (map_mul e _ _).symm.trans (h2.trans (map_mul e _ _))
    rwa [hC, Subgroup.mem_bot] at h1

/-- A perfect normal subgroup `A` satisfies `[A, N] ≤ [A, A ∩ N]`. -/
theorem commutator_le_inf {K : Type} [Group K] (A N : Subgroup K) [A.Normal] [N.Normal]
    (hA : ⁅A, A⁆ = A) : ⁅A, N⁆ ≤ ⁅A, A ⊓ N⁆ := by
  let q := QuotientGroup.mk' ⁅A, A ⊓ N⁆
  have hq : ∀ X : Subgroup K, X ≤ ⁅A, A ⊓ N⁆ → X.map q = ⊥ := fun X hX => by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hX
  have h1 : ⁅⁅A.map q, N.map q⁆, A.map q⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator]
    exact hq _ ((Subgroup.commutator_mono (Subgroup.commutator_le_inf A N) le_rfl).trans
      (Subgroup.commutator_comm _ _).le)
  have h2 : ⁅⁅N.map q, A.map q⁆, A.map q⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (N.map q) (A.map q)]
    exact h1
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  rw [← Subgroup.map_commutator, hA, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk'] at h3
  exact h3

/-! ## Residual commutativity and the derived limit -/

/-- The step inside a normal subgroup `D` with solvable quotient. -/
theorem commutator_le_of_normal (p : ℕ) [Fact p.Prime] (K : Type) [Group K] [Finite K]
    (D : Subgroup K) [D.Normal] (hq : Group.IsSolvable (K ⧸ D))
    (hD : ∀ (B C : Subgroup D) [B.Normal] [C.Normal], TopChief B C → ⁅B, C⁆ ≤ pCore p D)
    (A N : Subgroup K) [A.Normal] [N.Normal] (htop : TopChief A N) (hAD : A ≤ D) :
    ⁅A.subgroupOf D, N.subgroupOf D⁆ ≤ pCore p D := by
  set A' : Subgroup D := A.subgroupOf D with hA'
  set N' : Subgroup D := N.subgroupOf D with hN'
  have hA'p : ⁅A', A'⁆ = A' := by
    refine Subgroup.map_injective D.subtype_injective ?_
    rw [Subgroup.map_commutator, hA', Subgroup.map_subgroupOf_eq_of_le hAD, htop.perfect]
  -- the image `T` of `A` in `D / (D ∩ N)`, and the embedding into `K / N`
  set T : Subgroup (D ⧸ N') := A'.map (QuotientGroup.mk' N') with hT
  have hTn : T.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N')
  let ι : D ⧸ N' →* K ⧸ N := QuotientGroup.map N' N D.subtype le_rfl
  have hι : ∀ x : D, ι (QuotientGroup.mk' N' x) = QuotientGroup.mk' N (x : K) := fun _ => rfl
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_one ι).mpr fun z hz => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' z
    exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff (x : K)).mp hz)
  have hTι : T.map ι = A.map (QuotientGroup.mk' N) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨QuotientGroup.mk' N' ⟨a, hAD ha⟩, ⟨⟨a, hAD ha⟩, ha, rfl⟩, rfl⟩
  have hTC : ∀ z : D ⧸ N', (∀ t ∈ T, t * z = z * t) → z = 1 := by
    intro z hz
    apply hιinj
    rw [map_one]
    have h1 : ι z ∈ Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) := by
      refine Subgroup.mem_centralizer_iff.mpr fun w hw => ?_
      have hw' : w ∈ T.map ι := hTι.symm ▸ hw
      obtain ⟨t, ht, rfl⟩ := hw'
      rw [← map_mul, ← map_mul, hz t ht]
    rwa [htop.centralizer, Subgroup.mem_bot] at h1
  have hTne : T ≠ ⊥ := fun h => htop.minimal.2.1 (by rw [← hTι, h, Subgroup.map_bot])
  have hTp : ⁅T, T⁆ = T := by rw [hT, ← Subgroup.map_commutator, hA'p]
  obtain ⟨M, hMmin, hMT⟩ := PhaseAAux.exists_minimalNormal_le T hTn hTne
  have := hMmin.1
  -- conjugation by elements of `K`
  let c : K → MulAut D := fun k => MulAut.conjNormal k
  have hc : ∀ (k : K) (x : D), ((c k x : D) : K) = k * x * k⁻¹ := fun k x =>
    MulAut.conjNormal_apply k x
  have hcN : ∀ k, N'.map (c k).toMonoidHom = N' := by
    intro k
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change ((c k x : D) : K) ∈ N
      rw [hc]
      exact (inferInstance : N.Normal).conj_mem _ hx k
    · intro x hx
      refine ⟨(c k).symm x, ?_, (c k).apply_symm_apply x⟩
      change (((c k).symm x : D) : K) ∈ N
      have h1 := hc k ((c k).symm x)
      rw [MulEquiv.apply_symm_apply] at h1
      have h2 : (((c k).symm x : D) : K) = k⁻¹ * x * (k⁻¹)⁻¹ := by
        rw [h1]
        group
      rw [h2]
      exact (inferInstance : N.Normal).conj_mem _ hx k⁻¹
  have hcA : ∀ k, A'.map (c k).toMonoidHom ≤ A' := by
    rintro k _ ⟨x, hx, rfl⟩
    change ((c k x : D) : K) ∈ A
    rw [hc]
    exact (inferInstance : A.Normal).conj_mem _ hx k
  let σ : K → (D ⧸ N' ≃* D ⧸ N') := fun k => QuotientGroup.congr N' N' (c k) (hcN k)
  have hσ : ∀ (k : K) (x : D), σ k (QuotientGroup.mk' N' x) = QuotientGroup.mk' N' (c k x) :=
    fun _ _ => rfl
  have hισ : ∀ k z, ι (σ k z) =
      QuotientGroup.mk' N k * ι z * (QuotientGroup.mk' N k)⁻¹ := by
    intro k z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' z
    rw [hσ, hι, hι, hc, map_mul, map_mul, map_inv]
  have hσT : ∀ k, T.map (σ k).toMonoidHom ≤ T := by
    rintro k _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c k x, hcA k ⟨x, hx, rfl⟩, rfl⟩
  have hMk : ∀ k, IsMinimalNormal (M.map (σ k).toMonoidHom) := fun k =>
    isMinimalNormal_map (σ k) hMmin
  -- the conjugates of `M` generate `T`
  set S : Subgroup (D ⧸ N') := ⨆ k : K, M.map (σ k).toMonoidHom with hS
  have hST : S ≤ T := iSup_le fun k => (Subgroup.map_mono hMT).trans (hσT k)
  have hSn : (S.map ι).Normal := by
    refine ⟨fun w hw g => ?_⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N g
    have h1 : S.map ι ≤
        (S.map ι).comap (MulAut.conj (QuotientGroup.mk' N k)).toMonoidHom := by
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun k' => ?_
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨σ (k * k') m, Subgroup.mem_iSup_of_mem (k * k') ⟨m, hm, rfl⟩, ?_⟩
      change ι (σ (k * k') m) =
        QuotientGroup.mk' N k * ι (σ k' m) * (QuotientGroup.mk' N k)⁻¹
      rw [hισ, hισ, map_mul]
      group
    exact h1 hw
  have hSA : S = T := by
    have hle : S.map ι ≤ A.map (QuotientGroup.mk' N) := (Subgroup.map_mono hST).trans hTι.le
    rcases htop.minimal.2.2 _ hSn hle with h | h
    · have h1 : S = ⊥ := (Subgroup.map_eq_bot_iff_of_injective _ hιinj).mp h
      refine absurd (le_bot_iff.mp ?_) (hMk 1).2.1
      rw [← h1]
      exact le_iSup (fun k => M.map (σ k).toMonoidHom) 1
    · exact Subgroup.map_injective hιinj (h.trans hTι.symm)
  -- `M` is non-abelian
  have hMna : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := by
    intro hab
    have h1 : S ≤ solvRadical (D ⧸ N') := by
      refine iSup_le fun k => le_solvRadical _ (hMk k).1 ?_
      refine Group.isSolvable_of_comm fun a b => Subtype.ext ?_
      obtain ⟨x, hx, ex⟩ := a.2
      obtain ⟨y, hy, ey⟩ := b.2
      change (a : D ⧸ N') * b = b * a
      rw [← ex, ← ey, ← map_mul, ← map_mul, hab x hx y hy]
    have := (text_solvRadical_proved (D ⧸ N')).1
    have h2 : Group.IsSolvable T :=
      Group.isSolvable_of_isSolvable_injective
        (Subgroup.inclusion_injective (hSA.symm.le.trans h1))
    exact hTne (LiftAux.eq_bot_of_perfect_solvable hTp)
  set C : Subgroup (D ⧸ N') := Subgroup.centralizer (M : Set (D ⧸ N')) with hC
  have hCn : C.Normal := by
    refine ⟨fun x hx g => Subgroup.mem_centralizer_iff.mpr fun m hm => ?_⟩
    have h1 : g⁻¹ * m * g ∈ M := by
      have := hMmin.1.conj_mem m hm g⁻¹
      rwa [inv_inv] at this
    have h2 := Subgroup.mem_centralizer_iff.mp hx _ h1
    calc m * (g * x * g⁻¹) = g * ((g⁻¹ * m * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * m * g)) * g⁻¹ := by rw [h2]
      _ = g * x * g⁻¹ * m := by group
  obtain ⟨hMC, hmin, hna, hcen⟩ := centralizer_quotient M hMmin hMna C hC
  -- the quotient of `D / (D ∩ N)` by the centralizer of `M` is Phase B
  have hPhase : ¬ IsPhaseA ((D ⧸ N') ⧸ C) := by
    intro h
    have hn : ∀ k, (C.map (σ k).toMonoidHom).Normal := fun k =>
      Subgroup.Normal.map hCn _ (σ k).surjective
    have hall : ∀ k, IsPhaseA ((D ⧸ N') ⧸ C.map (σ k).toMonoidHom) := fun k =>
      SolvableOverAux.phaseA_of_injective
        (QuotientGroup.congr C (C.map (σ k).toMonoidHom) (σ k) rfl).symm.toMonoidHom
        (QuotientGroup.congr C (C.map (σ k).toMonoidHom) (σ k) rfl).symm.injective h
    have hbot : ⨅ k, C.map (σ k).toMonoidHom = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => hTC x fun t ht => ?_
      have h1 : S ≤ Subgroup.centralizer ({x} : Set (D ⧸ N')) := by
        refine iSup_le fun k => ?_
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨c0, hc0, e⟩ := Subgroup.mem_iInf.mp hx k
        refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
        rw [Set.mem_singleton_iff.mp hy, ← e, ← map_mul, ← map_mul,
          (Subgroup.mem_centralizer_iff.mp hc0 m hm).symm]
      exact (Subgroup.mem_centralizer_iff.mp (h1 (hSA.symm ▸ ht)) x rfl).symm
    have hQ : IsPhaseA (D ⧸ N') := phaseA_of_separating _ hbot hall
    have hr : ι.range = D.map (QuotientGroup.mk' N) := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' w
        exact ⟨x, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨QuotientGroup.mk' N' ⟨x, hx⟩, rfl⟩
    have hrn : ι.range.Normal :=
      hr.symm ▸ Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
    have hDr : D ≤ ι.range.comap (QuotientGroup.mk' N) := fun x hx =>
      ⟨QuotientGroup.mk' N' ⟨x, hx⟩, rfl⟩
    have hsq : Group.IsSolvable ((K ⧸ N) ⧸ ι.range) := by
      have := hq
      exact Group.isSolvable_of_surjective
        (f := QuotientGroup.map D ι.range (QuotientGroup.mk' N) hDr)
        (QuotientGroup.map_surjective_of_surjective _ _ _
          ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)) hDr)
    exact htop.phaseB (PermExtAux.phaseA_of_normal (K ⧸ N) ι.range
      (SolvableOverAux.phaseA_of_injective (MonoidHom.ofInjective hιinj).symm.toMonoidHom
        (MonoidHom.ofInjective hιinj).symm.injective hQ) hsq)
  -- the perfect normal subgroup of `D` above `M`
  set X : Subgroup D := A' ⊓ M.comap (QuotientGroup.mk' N') with hX
  have hXn : X.Normal := by
    have : (M.comap (QuotientGroup.mk' N')).Normal := hMmin.1.comap _
    rw [hX]
    infer_instance
  have hchar : (derivedLimit X).Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    unfold derivedLimit
    rw [Subgroup.comap_iInf]
    exact iInf_congr fun n =>
      Subgroup.characteristic_iff_comap_eq.mp (derivedSeries_characteristic _ n) φ
  set B : Subgroup D := (derivedLimit X).map X.subtype with hB
  have hBn : B.Normal := by
    rw [hB]
    exact ConjAct.normal_of_characteristic_of_normal
  have hBp : ⁅B, B⁆ = B := by
    rw [hB, ← Subgroup.map_commutator, LiftAux.derivedLimit_perfect]
  have hBX : B ≤ X := Subgroup.map_subtype_le _
  have hMp : ⁅M, M⁆ = M := by
    rcases hMmin.2.2 ⁅M, M⁆ inferInstance (Subgroup.commutator_le_left M M) with h | h
    · refine absurd (fun a ha b hb => ?_) hMna
      have h1 := Subgroup.commutator_mem_commutator ha hb
      rwa [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    · exact h
  have hBM : B.map (QuotientGroup.mk' N') = M := by
    let g : X →* M := ((QuotientGroup.mk' N').comp X.subtype).codRestrict M fun x => x.2.2
    have hg : Function.Surjective g := by
      rintro ⟨m, hm⟩
      obtain ⟨a, ha, e⟩ := hMT hm
      have haX : a ∈ X := ⟨ha, show QuotientGroup.mk' N' a ∈ M from e.symm ▸ hm⟩
      exact ⟨⟨a, haX⟩, Subtype.ext e⟩
    have hMt : ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ := by
      refine Subgroup.map_injective M.subtype_injective ?_
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hMp]
    have h1 : (derivedLimit X).map g = ⊤ := by
      rw [PGroupAux.derivedLimit_map_eq g hg]
      exact top_le_iff.mp (LiftAux.perfect_le_derivedLimit hMt)
    have h2 : (QuotientGroup.mk' N').comp X.subtype = M.subtype.comp g :=
      MonoidHom.ext fun _ => rfl
    rw [hB, Subgroup.map_map, h2, ← Subgroup.map_map, h1, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  let f : D →* (D ⧸ N') ⧸ C := (QuotientGroup.mk' C).comp (QuotientGroup.mk' N')
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective C).comp (QuotientGroup.mk'_surjective N')
  have hBf : B.map f = M.map (QuotientGroup.mk' C) :=
    (Subgroup.map_map B (QuotientGroup.mk' C) (QuotientGroup.mk' N')).symm.trans
      (congrArg (Subgroup.map (QuotientGroup.mk' C)) hBM)
  have hNf : N' ≤ f.ker := fun x hx => by
    have h1 : QuotientGroup.mk' N' x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    exact MonoidHom.mem_ker.mpr
      ((congrArg (QuotientGroup.mk' C) h1).trans (map_one (QuotientGroup.mk' C)))
  have hsol : Group.IsSolvable (B ⊓ f.ker : Subgroup D) := by
    have hle : B ⊓ f.ker ≤ A' ⊓ N' := by
      rintro x ⟨hxB, hxf⟩
      refine ⟨(hBX hxB).1, (QuotientGroup.eq_one_iff x).mp ?_⟩
      have h1 : QuotientGroup.mk' N' x ∈ M ⊓ C :=
        ⟨(hBX hxB).2, (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hxf)⟩
      rwa [hMC, Subgroup.mem_bot] at h1
    let g : (B ⊓ f.ker : Subgroup D) →* (A ⊓ N : Subgroup K) :=
      (D.subtype.comp (B ⊓ f.ker).subtype).codRestrict (A ⊓ N) fun x => hle x.2
    have hg : Function.Injective g := fun a b e =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
    have := htop.solvable
    exact Group.isSolvable_of_isSolvable_injective hg
  have htop' : TopChief B f.ker := topChief_of_surjective f hf B hBp (hBf.symm ▸ hmin)
    (hBf.symm ▸ hna) (hBf.symm ▸ hcen) hPhase hsol
  have hBN : ⁅B, N'⁆ ≤ pCore p D :=
    (Subgroup.commutator_mono le_rfl hNf).trans (hD B f.ker htop')
  have hck : ∀ k, ⁅B.map (c k).toMonoidHom, N'⁆ ≤ pCore p D := by
    intro k
    have h1 := (Subgroup.map_mono (f := (c k).toMonoidHom) hBN).trans
      (BlockAux.map_pCore_le p (c k))
    rwa [Subgroup.map_commutator, hcN] at h1
  -- the conjugates of `B` generate `A`
  set L : Subgroup D := ⨆ k : K, B.map (c k).toMonoidHom with hL
  have hLn : L.Normal := by
    have : ∀ k, (B.map (c k).toMonoidHom).Normal := fun k =>
      Subgroup.Normal.map hBn _ (c k).surjective
    rw [hL]
    infer_instance
  have hLA : L ≤ A' := iSup_le fun k =>
    (Subgroup.map_mono (hBX.trans inf_le_left)).trans (hcA k)
  have hLS : L.map (QuotientGroup.mk' N') = S := by
    rw [hL, hS, Subgroup.map_iSup]
    refine iSup_congr fun k => ?_
    have h : (QuotientGroup.mk' N').comp (c k).toMonoidHom =
        (σ k).toMonoidHom.comp (QuotientGroup.mk' N') := MonoidHom.ext fun x => (hσ k x).symm
    rw [Subgroup.map_map, h, ← Subgroup.map_map, hBM]
  have hAL : A' ≤ L := by
    have h1 : A' ≤ L ⊔ (A' ⊓ N') := by
      intro a ha
      have h2 : QuotientGroup.mk' N' a ∈ L.map (QuotientGroup.mk' N') := by
        rw [hLS, hSA]
        exact ⟨a, ha, rfl⟩
      obtain ⟨l, hl, e⟩ := h2
      have h3 : l⁻¹ * a ∈ A' ⊓ N' :=
        ⟨A'.mul_mem (A'.inv_mem (hLA hl)) ha, QuotientGroup.eq.mp e⟩
      have h4 := Subgroup.mul_mem _ (Subgroup.mem_sup_left (T := A' ⊓ N') hl)
        (Subgroup.mem_sup_right (S := L) h3)
      rwa [mul_inv_cancel_left] at h4
    have hsolv : Group.IsSolvable (A' ⊓ N' : Subgroup D) := by
      let g : (A' ⊓ N' : Subgroup D) →* (A ⊓ N : Subgroup K) :=
        (D.subtype.comp (A' ⊓ N').subtype).codRestrict (A ⊓ N) fun x => x.2
      have hg : Function.Injective g := fun a b e =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
      have := htop.solvable
      exact Group.isSolvable_of_isSolvable_injective hg
    have h2 : A'.map (QuotientGroup.mk' L) ≤ (A' ⊓ N').map (QuotientGroup.mk' L) := by
      refine (Subgroup.map_mono h1).trans ?_
      rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
    have h3 : Group.IsSolvable ((A' ⊓ N').map (QuotientGroup.mk' L)) :=
      Group.isSolvable_of_surjective
        (f := (QuotientGroup.mk' L).subgroupMap (A' ⊓ N'))
        ((QuotientGroup.mk' L).subgroupMap_surjective _)
    have h4 : Group.IsSolvable (A'.map (QuotientGroup.mk' L)) :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h2)
    have h5 : ⁅A'.map (QuotientGroup.mk' L), A'.map (QuotientGroup.mk' L)⁆ =
        A'.map (QuotientGroup.mk' L) := by rw [← Subgroup.map_commutator, hA'p]
    have h6 := LiftAux.eq_bot_of_perfect_solvable h5
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h6
  have := BlockAux.pCore_normal' (G := D) p
  have key : ∀ Y : Subgroup D, ⁅Y, N'⁆ ≤ pCore p D ↔
      Y.map (QuotientGroup.mk' (pCore p D)) ≤
        Subgroup.centralizer (N'.map (QuotientGroup.mk' (pCore p D))) := by
    intro Y
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  refine (Subgroup.commutator_mono hAL le_rfl).trans ((key L).mpr ?_)
  rw [hL, Subgroup.map_iSup]
  exact iSup_le fun k => (key _).mp (hck k)

/-- Residual commutativity passes from the derived limit to the group. -/
theorem residual_of_derivedLimit (p : ℕ) [Fact p.Prime] (K : Type) [Group K] [Finite K]
    (hD : ∀ (B C : Subgroup (derivedLimit K)) [B.Normal] [C.Normal], TopChief B C →
      ⁅B, C⁆ ≤ pCore p (derivedLimit K))
    (A N : Subgroup K) [A.Normal] [N.Normal] (htop : TopChief A N) : ⁅A, N⁆ ≤ pCore p K := by
  have hAD : A ≤ derivedLimit K := LiftAux.perfect_le_derivedLimit htop.perfect
  have h0 := commutator_le_of_normal p K (derivedLimit K) (text_derivedLimit_proved K).1 hD
    A N htop hAD
  refine (commutator_le_inf A N htop.perfect).trans (le_trans ?_
    ((Subgroup.map_mono h0).trans (SolvableOverAux.map_pCore_derivedLimit_le p K).2))
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hAD,
    Subgroup.subgroupOf_map_subtype]
  exact Subgroup.commutator_mono le_rfl (le_inf inf_le_right (inf_le_left.trans hAD))

/-! ## The sections -/

/-- Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
`A` of semilinear permutations of dimension at most `15`, or at most `24` in characteristic `2`.
In every section of `Γ` factors commute modulo `O_p`, there are no twenty-five independent
perfect subgroups, and every top chief factor `(B, C)` satisfies `[B, C] ≤ O_p`. -/
theorem section_data (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (Γ : Type) [Group Γ]
    [Finite Γ] (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (A : Type) [Group A]
    [Finite A] (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F)) (f : A →* N) (hf : Function.Surjective f)
    (H : Subgroup Γ) (K : Type) [Group K] [Finite K] (ψ : H →* K)
    (hψ : Function.Surjective ψ) :
    FactorCommutativity K (pCore p K) ∧ ¬ Spread K 25 ∧
      ∀ (B C : Subgroup K) [B.Normal] [C.Normal], TopChief B C → ⁅B, C⁆ ≤ pCore p K := by
  obtain ⟨M, g, hg, hk⟩ := SolvableOverAux.exists_cover N hq f hf H ψ hψ
  have := hk
  have hd' : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24) := hd.imp (fun h => by omega) id
  let φM : M →* Equiv.Perm (Fin d → F) := φ.comp M.subtype
  have hφM : Function.Injective φM := hφ.comp M.subtype_injective
  have hfcM : ∀ L : Subgroup M, FactorCommutativity L (pCore p L) := fun L =>
    ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
      (OneSlotAux.fc_semilinear p d hd (φM.comp L.subtype) (hφM.comp L.subtype_injective)
        (fun a => hsl _) ⊥)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : FactorCommutativity M (pCore p M) :=
      ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
        (OneSlotAux.fc_semilinear p d hd φM hφM (fun a => hsl _) ⊥)
    exact SolvableOverAux.fc_of_derivedLimit p K
      (SolvableOverAux.fc_pCore_of_surjective p g hg h1)
  · rintro ⟨J, h1, h2, h3, h4⟩
    have hD : SpreadAux.Spread (derivedLimit K) 25 := SpreadAux.of_family _ J
      (fun i => LiftAux.perfect_le_derivedLimit (h1 i)) h1 h2 h3 h4
    have := SpreadAux.semilinear p d hd' φM hφM (fun a => hsl _)
      (SpreadAux.of_surjective g hg hD)
    omega
  · intro B C _ _ htop
    refine residual_of_derivedLimit p K (fun B' C' _ _ h => ?_) B C htop
    exact OneSlotAux.residual_section hOut p d hd' φM hφM (fun a => hsl _)
      (fun L _ _ => hfcM L) g hg hk B' C' h.perfect h.minimal h.nonabelian h.centralizer
      h.phaseB h.solvable

/-- Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
`A` of semilinear permutations of dimension at most `15`, or at most `24` in characteristic `2`.
Then the induction over sections applies to `Γ`. -/
theorem layered_over_large (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (Γ : Type)
    [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (A : Type)
    [Group A] [Finite A] (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F)) (f : A →* N) (hf : Function.Surjective f) :
    LargeAux.Layered Γ := by
  have data := fun (H : Subgroup Γ) (K : Type) [Group K] [Finite K] (ψ : H →* K)
      (hψ : Function.Surjective ψ) =>
    section_data hOut p d hd Γ N hq A φ hφ hsl f hf H K ψ hψ
  refine ⟨fun H K _ _ ψ hψ => ?_, fun s _ => (data s.H s.Grp (QuotientGroup.mk' s.N)
    (QuotientGroup.mk'_surjective s.N)).2.1, fun s B C _ _ h => ?_⟩
  · exact ⟨pCore p K, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent,
      (data H K ψ hψ).1⟩
  · exact ⟨pCore p s.Grp, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent,
      (data s.H s.Grp (QuotientGroup.mk' s.N) (QuotientGroup.mk'_surjective s.N)).2.2 B C h⟩

/-- The induction over sections applies to `Aut(S)` for a finite simple quotient `S` of a group
of semilinear permutations of dimension at most `15`, or at most `24` in characteristic `2`. -/
theorem layered_aut_large (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] [Finite (MulAut S)]
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f) :
    LargeAux.Layered (MulAut S) := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  let g : A →* I := (MulAut.conj : S →* MulAut S).rangeRestrict.comp f
  have hg : Function.Surjective g :=
    (MulAut.conj : S →* MulAut S).rangeRestrict_surjective.comp hf
  exact layered_over_large hOut p d hd (MulAut S) I (hOut S) A
    ((semilinearGroup F (Fin d → F)).subtype.comp A.subtype)
    ((semilinearGroup F (Fin d → F)).subtype_injective.comp A.subtype_injective)
    (fun a => a.1.2) g hg

end SolvableLargeAux

/-- Theorem 8.3(2), the automorphism groups, given Schreier's conjecture: `Aut(S)` is solved at
every arity for a finite simple quotient `S` of a group of semilinear permutations of dimension
at most `15`, or at most `24` in characteristic `2`. -/
theorem thm_8_3_2_aut_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semilinearGroup F (Fin d → F)))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (MulAut S) := Finite.of_injective (fun e : MulAut S => (e : S → S))
    DFunLike.coe_injective
  exact LargeAux.solves_of_layered hOut (MulAut S)
    (SolvableLargeAux.layered_aut_large hOut p d hd F S A f hf) r hr

end CosetCSP
