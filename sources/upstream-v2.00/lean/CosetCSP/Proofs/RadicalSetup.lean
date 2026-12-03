/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.RadicalInstance
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.ExactLift
import CosetCSP.Proofs.CentralizerInduction
import CosetCSP.Proofs.CentralizerLift
import CosetCSP.Proofs.LiftGroups

/-!
# The set-up of a step which adjoins a group through a minimal normal subgroup

Let `Γ` have a minimal normal elementary abelian `p`-subgroup `Z` with `Γ ⧸ Z` and every proper
subgroup in a solved class. `exists_minimalModule` gives `Z` as an irreducible module of `Γ ⧸ Z`.
`solves_adjoin_shifted` reduces the adjoining of `Γ` to the instances in shifted form: if every such
instance with a coherent family of large width has a solution, then the class with `Γ` is solved.
-/

open scoped commutatorElement Pointwise

namespace CosetCSP

namespace RadicalAux

open PhaseAAux SocleStructureAux LiftAux FactorAux SupportAux ClassInductionAux
  SectionInductionAux

/-- A class is solved when some width solves it at every arity. -/
def Solved (𝒦 : GroupClass) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves 𝒦 r k

/-! ## The module -/

/-- An action by automorphisms on a finite abelian group of exponent `p` is a representation over
the field with `p` elements. -/
theorem exists_actionModule {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [CommGroup A]
    [Finite A] (hp : ∀ a : A, a ^ p = 1) (θ : G →* MulAut A) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V)
      (ρ : Representation (ZMod p) G V) (c : A ≃ V),
      (∀ a b, c (a * b) = c a + c b) ∧ ∀ g a, ρ g (c a) = c (θ g a) := by
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) fun z =>
    Additive.toMul.injective (hp (Additive.toMul z))
  let act : G → (Additive A →+ Additive A) := fun g => (θ g).toMonoidHom.toAdditive
  let ρ : Representation (ZMod p) G (Additive A) :=
    { toFun := fun g => (act g).toZModLinearMap p
      map_one' := LinearMap.ext fun z => by
        refine Additive.toMul.injective ?_
        change θ 1 (Additive.toMul z) = Additive.toMul z
        rw [map_one, MulAut.one_apply]
      map_mul' := fun a b => LinearMap.ext fun z => by
        refine Additive.toMul.injective ?_
        change θ (a * b) (Additive.toMul z) = θ a (θ b (Additive.toMul z))
        rw [map_mul, MulAut.mul_apply] }
  exact ⟨Additive A, inferInstance, inferInstance, inferInstanceAs (Finite A), ρ,
    Additive.ofMul, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A minimal normal elementary abelian `p`-subgroup is an irreducible module of the quotient. -/
theorem exists_minimalModule (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime]
    (Z : Subgroup Γ) [Z.Normal] (hZmin : IsMinimalNormal Z)
    (hZab : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hZp : ∀ a ∈ Z, a ^ p = 1) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V)
      (ρ : Representation (ZMod p) (Γ ⧸ Z) V) (c : Z ≃ V),
      (∀ a b, c (a * b) = c a + c b) ∧
      (∀ (g : Γ) (z : Z), ρ (QuotientGroup.mk' Z g) (c z) =
        c ⟨g * z.1 * g⁻¹, (inferInstance : Z.Normal).conj_mem _ z.2 g⟩) ∧
      (∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      Nontrivial V := by
  classical
  -- the module
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (hZab a.1 a.2 b.1 b.2) }
  have hker : Z ≤ (MulAut.conjNormal : Γ →* MulAut Z).ker := by
    intro a ha
    refine MonoidHom.mem_ker.mpr (MulEquiv.ext fun z => Subtype.ext ?_)
    rw [MulAut.conjNormal_apply]
    change a * z.1 * a⁻¹ = z.1
    rw [hZab a ha _ z.2, mul_inv_cancel_right]
  obtain ⟨V, hV1, hV2, hV3, ρ, c, hcadd, hρc⟩ := exists_actionModule (p := p) (A := Z)
    (G := Γ ⧸ Z) (fun a => Subtype.ext (by simpa using hZp a.1 a.2))
    (QuotientGroup.lift Z MulAut.conjNormal hker)
  have hρ : ∀ (g : Γ) (z : Z), ρ (QuotientGroup.mk' Z g) (c z) =
      c ⟨g * z.1 * g⁻¹, (inferInstance : Z.Normal).conj_mem _ z.2 g⟩ := by
    intro g z
    rw [hρc]
    exact congrArg c (Subtype.ext (MulAut.conjNormal_apply g z))
  have hc1 : c 1 = 0 := by
    have h := hcadd 1 1
    rw [mul_one] at h
    exact (left_eq_add.mp h)
  have hcinv : ∀ a : Z, c a⁻¹ = -c a := fun a => by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← hcadd, inv_mul_cancel, hc1]
  have : Nontrivial Z := (Subgroup.nontrivial_iff_ne_bot Z).mpr hZmin.2.1
  have : Nontrivial V := c.symm.nontrivial
  have hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let B : Subgroup Γ :=
      { carrier := {g | ∃ h : g ∈ Z, c ⟨g, h⟩ ∈ W}
        mul_mem' := by
          rintro a b ⟨ha, wa⟩ ⟨hb, wb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          have h := hcadd ⟨a, ha⟩ ⟨b, hb⟩
          change c (⟨a, ha⟩ * ⟨b, hb⟩) ∈ W
          rw [h]
          exact add_mem wa wb
        one_mem' := ⟨one_mem _, by
          change c 1 ∈ W
          rw [hc1]
          exact zero_mem W⟩
        inv_mem' := by
          rintro a ⟨ha, wa⟩
          refine ⟨inv_mem ha, ?_⟩
          change c (⟨a, ha⟩ : Z)⁻¹ ∈ W
          rw [hcinv]
          exact neg_mem wa }
    have hBn : B.Normal := by
      refine ⟨fun a ha g => ?_⟩
      obtain ⟨h, w⟩ := ha
      refine ⟨(inferInstance : Z.Normal).conj_mem a h g, ?_⟩
      have h1 := hW (QuotientGroup.mk' Z g) _ w
      rwa [hρ] at h1
    have hBZ : B ≤ Z := fun g hg => Exists.elim hg fun h _ => h
    rcases hZmin.2.2 B hBn hBZ with h | h
    · refine Or.inl ((Submodule.eq_bot_iff W).mpr fun w hw => ?_)
      have h1 : (c.symm w).1 ∈ B := ⟨(c.symm w).2, by
        rw [Subtype.coe_eta, c.apply_symm_apply]
        exact hw⟩
      rw [h, Subgroup.mem_bot] at h1
      have h2 : c.symm w = 1 := Subtype.ext h1
      rw [← c.apply_symm_apply w, h2, hc1]
    · refine Or.inr (top_le_iff.mp fun w _ => ?_)
      have h1 : (c.symm w).1 ∈ B := h.symm ▸ (c.symm w).2
      obtain ⟨_, h2⟩ := h1
      rwa [Subtype.coe_eta, c.apply_symm_apply] at h2
  refine ⟨V, hV1, hV2, hV3, ρ, c, hcadd, hρ, hirr, ?_⟩
  infer_instance

/-! ## The instance -/

/-- A group `Γ` with an elementary abelian normal subgroup `Z`, whose quotient by `Z` and proper
subgroups lie in a solved class, can be added to the class if every instance in shifted form, over
the class and `Γ`, with a coherent family of large width has a solution. -/
theorem solves_adjoin_shifted (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsub : ∀ (K : Type) [Group K], 𝒦 K → ∀ H : Subgroup K, 𝒦 H) (hsolve : Solved 𝒦)
    (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime] (Z : Subgroup Γ) [Z.Normal]
    (hZab : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hZp : ∀ a ∈ Z, a ^ p = 1)
    (hq : 𝒦 (Γ ⧸ Z)) (hprop : ∀ M : Subgroup Γ, M ≠ ⊤ → 𝒦 M)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) (Γ ⧸ Z) V) (c : Z ≃ V)
    (hcadd : ∀ a b, c (a * b) = c a + c b)
    (hρ : ∀ (g : Γ) (z : Z), ρ (QuotientGroup.mk' Z g) (c z) =
      c ⟨g * z.1 * g⁻¹, (inferInstance : Z.Normal).conj_mem _ z.2 g⟩)
    (r : ℕ) (hr : 1 ≤ r)
    (solver : ∀ (R k₀ k : ℕ), 2 ≤ R → k₀ + R + 1 ≤ k → CohSolves 𝒦 R k₀ →
      ∀ (D : ShiftedForm p), D.J.Arity R → ∀ S : D.J.Family, D.J.IsCohFamily k S →
      (∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
        a * b⁻¹ * c ∈ S U) →
      (∀ c, D.J.rel c = S (D.J.scope c)) →
      (∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U) →
      ∀ [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
      (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
      ∀ (new : D.J.X → Prop) (θ : ∀ x : {x // new x}, D.Q x.1 ≃* Γ ⧸ Z)
        (ψ : ∀ x : {x // new x}, D.A x.1 ≃ₗ[ZMod p] V),
      (∀ (x : {x // new x}) (q : D.Q x.1) (a : D.A x.1), ψ x (q • a) = ρ (θ x q) (ψ x a)) →
      (∀ x, ¬ new x → Subsingleton (D.A x)) → (∀ x, 𝒦 (D.Q x)) →
      (∀ x, ¬ new x → 𝒦 (D.J.K x)) →
      (∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → 𝒦 M) →
      (∀ x, new x → ∃ z ∈ S {x}, D.π x (z ⟨x, Finset.mem_singleton_self x⟩) = 1) →
      D.J.Sol.Nonempty) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r k := by
  classical
  by_cases hΓ : 𝒦 Γ
  · obtain ⟨k, hk⟩ := hsolve r hr
    refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
    rcases hK with hK | ⟨⟨f⟩⟩
    · exact hK
    · exact hiso _ _ hΓ ⟨f.symm⟩
  -- the instance
  set R : ℕ := max r 2 with hRdef
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := le_trans one_le_two hR2
  obtain ⟨k₀, hk₀⟩ := hsolve R hR1
  set k : ℕ := k₀ + R + 1 with hkdef
  have hRk : R ≤ k := by omega
  have hrk : r ≤ k := (le_max_left r 2).trans hRk
  refine ⟨k, hrk, fun J hJ hO hrJ hacc => ?_⟩
  have hJR : J.Arity R := fun c => (hrJ c).trans (le_max_left _ _)
  set S := J.cohFixpoint k with hSdef
  have hS : J.IsCohFamily k S := PinningAux.fixpoint_isCoh J k
  have hSne : ∀ U : Finset J.X, U.card ≤ k → (S U).Nonempty := by
    intro U hU
    obtain ⟨s, hs⟩ := (show (S ∅).Nonempty from hacc)
    obtain ⟨t, ht, -⟩ := hS.exists_extension U ∅ (Finset.empty_subset U) hU s hs
    exact ⟨t, ht⟩
  have hSm : ∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U := fun U hU a ha b hb c hc =>
    MaltsevClosure.cohFixpoint_maltsev hJ k U hU ha hb hc
  -- every variable ranges over a coset
  have h1k : ∀ x : J.X, ({x} : Finset J.X).card ≤ k := fun x => by
    rw [Finset.card_singleton]
    omega
  have hcos : ∀ x : J.X, ∃ (H : Subgroup (J.K x)) (g : J.K x),
      {a | ∃ t ∈ S {x}, t ⟨x, Finset.mem_singleton_self x⟩ = a} = g • (H : Set (J.K x)) := by
    intro x
    obtain ⟨t, ht⟩ := hSne {x} (h1k x)
    refine MaltsevClosure.exists_coset_of_maltsev _ ⟨_, t, ht, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact ⟨a * b⁻¹ * c, hSm _ (h1k x) a ha b hb c hc, rfl⟩
  choose H g hHg using hcos
  have hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U,
      (g v.1)⁻¹ * u v ∈ H v.1 := by
    intro U hU u hu v
    have hsubU : ({v.1} : Finset J.X) ⊆ U := Finset.singleton_subset_iff.mpr v.2
    have h1 : u v ∈ g v.1 • (H v.1 : Set (J.K v.1)) := by
      rw [← hHg v.1]
      exact ⟨_, hS.restrict_mem U _ hsubU hU u hu, rfl⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h1
    exact h1
  set J1 := J.shift g H J.C J.scope S with hJ1
  have hS1 : J1.IsCohFamily k (J.shiftFamily g H S) :=
    Instance.shiftFamily_isCohFamily hS hmem
  have hS1ne : (J.shiftFamily g H S ∅).Nonempty := Instance.shiftFamily_nonempty hmem hacc
  have hacc1 : J1.Accepts k := PinningAux.accepts_of_family J1 hS1 hS1ne
  have hJ1R : J1.Arity R := hJR
  have hJ1c : J1.IsCoset := by
    intro c
    have hck : (J.scope c).card ≤ k := (hJR c).trans hRk
    have hne : (J.shiftFamily g H S (J.scope c)).Nonempty := by
      obtain ⟨u, hu⟩ := hSne _ hck
      refine ⟨fun v => ⟨(g v.1)⁻¹ * u v, hmem _ hck u hu v⟩, ?_⟩
      change J.unshift g H (J.scope c) _ ∈ S (J.scope c)
      have e : J.unshift g H (J.scope c)
          (fun v => ⟨(g v.1)⁻¹ * u v, hmem _ hck u hu v⟩) = u :=
        funext fun v => mul_inv_cancel_left _ _
      rw [e]
      exact hu
    obtain ⟨M, m, e⟩ := MaltsevClosure.exists_coset_of_maltsev _ hne
      (Instance.shiftFamily_maltsev hSm _ hck)
    exact ⟨M, m, e⟩
  -- the starting sets at single variables are everything
  have hfull : ∀ (x : J.X) (a : H x), ∃ t ∈ J1.cohFixpoint k {x},
      t ⟨x, Finset.mem_singleton_self x⟩ = a := by
    intro x a
    have h1 : g x * a.1 ∈ {a | ∃ t ∈ S {x}, t ⟨x, Finset.mem_singleton_self x⟩ = a} := by
      rw [hHg x]
      exact ⟨a.1, a.2, rfl⟩
    obtain ⟨t, ht, e⟩ := h1
    let t1 : J1.Local {x} := fun v => ⟨(g v.1)⁻¹ * t v, hmem _ (h1k x) t ht v⟩
    have ht1 : t1 ∈ J.shiftFamily g H S {x} := by
      change J.unshift g H {x} t1 ∈ S {x}
      have e' : J.unshift g H {x} t1 = t := funext fun v => mul_inv_cancel_left _ _
      rw [e']
      exact ht
    refine ⟨t1, MaltsevClosure.subset_cohFixpoint hS1 {x} (h1k x) ht1, Subtype.ext ?_⟩
    change (g x)⁻¹ * t ⟨x, Finset.mem_singleton_self x⟩ = a.1
    rw [e, inv_mul_cancel_left]
  have hO1 : ∀ x : J.X, 𝒦 (H x) ∨ Nonempty (H x ≃* Γ) := by
    intro x
    rcases hO x with h | ⟨⟨f⟩⟩
    · exact Or.inl (hsub _ h (H x))
    by_cases htop : H x = ⊤
    · exact Or.inr ⟨(MulEquiv.subgroupCongr htop).trans (Subgroup.topEquiv.trans f)⟩
    refine Or.inl (hiso ((H x).map f.toMonoidHom) _ (hprop _ fun h => htop ?_)
      ⟨(f.subgroupMap (H x)).symm⟩)
    refine Subgroup.map_injective (f := f.toMonoidHom) f.injective (h.trans ?_)
    exact (Subgroup.map_top_of_surjective f.toMonoidHom f.surjective).symm
  -- the minimal normal subgroup on the variables outside the class
  let new : J.X → Prop := fun x => ¬ 𝒦 (H x)
  have hnew : ∀ x, new x → Nonempty (H x ≃* Γ) := fun x h => (hO1 x).resolve_left h
  let Zx : ∀ x : J1.X, Subgroup (J1.K x) := fun x =>
    if h : new x then Z.comap (hnew x h).some.toMonoidHom else ⊥
  have hZpos : ∀ (x : J.X) (h : new x), Zx x = Z.comap (hnew x h).some.toMonoidHom :=
    fun x h => dif_pos h
  have hZneg : ∀ x : J.X, ¬ new x → Zx x = ⊥ := fun x h => dif_neg h
  have : ∀ x, (Zx x).Normal := by
    intro (x : J.X)
    by_cases h : new x
    · rw [hZpos x h]
      exact inferInstance
    · rw [hZneg x h]
      exact inferInstance
  have : ∀ x, DecidableEq (J1.K x ⧸ Zx x) := fun _ => Classical.decEq _
  have : ∀ x, Fintype (J1.K x ⧸ Zx x) := fun _ => Fintype.ofFinite _
  have hZcomm : ∀ x, ∀ a ∈ Zx x, ∀ b ∈ Zx x, a * b = b * a := by
    intro (x : J.X) a ha b hb
    by_cases h : new x
    · rw [hZpos x h] at ha hb
      refine (hnew x h).some.injective ?_
      rw [map_mul, map_mul]
      exact hZab _ ha _ hb
    · rw [hZneg x h, Subgroup.mem_bot] at ha
      rw [ha, one_mul, mul_one]
  have hZxp : ∀ x, ∀ a ∈ Zx x, a ^ p = 1 := by
    intro (x : J.X) a ha
    by_cases h : new x
    · rw [hZpos x h] at ha
      refine (hnew x h).some.injective ?_
      rw [map_pow, map_one]
      exact hZp _ ha
    · rw [hZneg x h, Subgroup.mem_bot] at ha
      rw [ha, one_pow]
  have hmap : ∀ (x : J.X) (h : new x),
      (Zx x).map ((hnew x h).some : H x →* Γ) = Z := by
    intro x h
    rw [hZpos x h]
    exact Subgroup.map_comap_eq_self_of_surjective (hnew x h).some.surjective Z
  have hZq : ∀ x, 𝒦 (J1.K x ⧸ Zx x) := by
    intro (x : J.X)
    by_cases h : new x
    · exact hiso _ _ hq ⟨(QuotientGroup.congr (Zx x) Z (hnew x h).some (hmap x h)).symm⟩
    · have hx : 𝒦 (H x) := not_not.mp h
      exact hiso _ _ hx ⟨((QuotientGroup.quotientMulEquivOfEq (hZneg x h)).trans
        QuotientGroup.quotientBot).symm⟩
  have hlift := exactLift_quot 𝒦 R k₀ k hR1 hk₀ (by omega) J1 hJ1c hJ1R hacc1 Zx hZq
  obtain ⟨D, instF, instD, S', e, κ, g1, harity, hS', -, hrel, hscope, hbar, hfrom, -, hchar, -,
    hx⟩ := exists_normalization p J1 R k hJ1R hR1 hRk (J1.cohFixpoint k)
      (PinningAux.fixpoint_isCoh J1 k) hacc1
      (fun U hU a ha b hb c hc => MaltsevClosure.cohFixpoint_maltsev hJ1c k U hU ha hb hc)
      Zx hZcomm hZxp hlift
  suffices h : D.J.Sol.Nonempty by
    obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, -⟩ := hfrom y hy
    exact ⟨_, Instance.sol_of_shift_sol hS.toIsConsistentFamily (fun c => (hJR c).trans hRk)
      (fun c => ⟨c, rfl⟩) hz⟩
  have hfinQ : ∀ x, Finite (D.Q x) := fun x => Finite.of_surjective (D.π x) (D.π_surjective x)
  -- the new variables of the shifted form
  let new' : D.J.X → Prop := fun x => new (e x)
  choose hκ f hf hfπ hrange hfr using hx
  have hfsurj : ∀ x : D.J.X, Function.Surjective (f x) := by
    intro x q
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (Zx (e x))
      (QuotientGroup.mk' (Zx (e x)) (g1 (e x)) * q)
    obtain ⟨t, ht, et⟩ := hfull (e x) a
    refine (hfr x q).mpr ⟨t, ht, ?_⟩
    rw [et]
    exact ha
  have hZι : ∀ (x : D.J.X) (a : D.A x), κ x (D.ι x (Multiplicative.ofAdd a)) ∈ Zx (e x) := by
    intro x a
    rw [← hrange x]
    exact ⟨_, rfl⟩
  have hκsurj : ∀ x : D.J.X, Function.Surjective (κ x) := by
    intro x w
    obtain ⟨q, hq'⟩ := hfsurj x (QuotientGroup.mk' (Zx (e x)) w)
    obtain ⟨y, rfl⟩ := D.π_surjective x q
    rw [← hfπ x] at hq'
    have h1 : (κ x y)⁻¹ * w ∈ Zx (e x) := QuotientGroup.eq.mp hq'
    rw [← hrange x] at h1
    obtain ⟨a, ha⟩ := h1
    refine ⟨y * D.ι x a, ?_⟩
    have ha' : κ x (D.ι x a) = (κ x y)⁻¹ * w := ha
    rw [map_mul, ha', mul_inv_cancel_left]
  let κe : ∀ x : D.J.X, D.J.K x ≃* H (e x) := fun x =>
    MulEquiv.ofBijective (κ x) ⟨hκ x, hκsurj x⟩
  let Φ : ∀ x : {x // new' x}, D.J.K x.1 ≃* Γ := fun x =>
    (κe x.1).trans (hnew (e x.1) x.2).some
  let θ : ∀ x : {x // new' x}, D.Q x.1 ≃* Γ ⧸ Z := fun x =>
    (MulEquiv.ofBijective (f x.1) ⟨hf x.1, hfsurj x.1⟩).trans
      (QuotientGroup.congr (Zx (e x.1)) Z (hnew (e x.1) x.2).some (hmap (e x.1) x.2))
  have hθ : ∀ (x : {x // new' x}) (y : D.J.K x.1),
      θ x (D.π x.1 y) = QuotientGroup.mk' Z (Φ x y) := by
    intro x y
    change QuotientGroup.congr (Zx (e x.1)) Z (hnew (e x.1) x.2).some (hmap (e x.1) x.2)
      (f x.1 (D.π x.1 y)) = _
    rw [← hfπ x.1]
    rfl
  have hψm : ∀ (x : {x // new' x}) (a : D.A x.1),
      Φ x (D.ι x.1 (Multiplicative.ofAdd a)) ∈ Z := by
    intro x a
    have h1 := hZι x.1 a
    rw [hZpos (e x.1) x.2] at h1
    exact h1
  let ψ0 : ∀ x : {x // new' x}, D.A x.1 →+ V := fun x =>
    AddMonoidHom.mk' (fun a => c (⟨_, hψm x a⟩ : Z)) fun a b => by
      rw [← hcadd]
      refine congrArg c (Subtype.ext ?_)
      change Φ x (D.ι x.1 (Multiplicative.ofAdd (a + b))) =
        Φ x (D.ι x.1 (Multiplicative.ofAdd a)) * Φ x (D.ι x.1 (Multiplicative.ofAdd b))
      rw [ofAdd_add, map_mul, map_mul]
  have hψbij : ∀ x, Function.Bijective (ψ0 x) := by
    intro x
    constructor
    · intro a b hab
      have h1 : Φ x (D.ι x.1 (Multiplicative.ofAdd a)) =
          Φ x (D.ι x.1 (Multiplicative.ofAdd b)) :=
        congrArg Subtype.val (c.injective hab)
      exact Multiplicative.ofAdd.injective (D.ι_injective x.1 ((Φ x).injective h1))
    · intro v
      obtain ⟨z, rfl⟩ := c.surjective v
      have h1 : (hnew (e x.1) x.2).some.symm z.1 ∈ Zx (e x.1) := by
        rw [hZpos (e x.1) x.2]
        change (hnew (e x.1) x.2).some ((hnew (e x.1) x.2).some.symm _) ∈ Z
        rw [MulEquiv.apply_symm_apply]
        exact z.2
      rw [← hrange x.1] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨a.toAdd, congrArg c (Subtype.ext ?_)⟩
      have ha' : κ x.1 (D.ι x.1 a) = (hnew (e x.1) x.2).some.symm z.1 := ha
      change (hnew (e x.1) x.2).some (κ x.1 (D.ι x.1 a)) = z.1
      rw [ha', MulEquiv.apply_symm_apply]
  let ψ : ∀ x : {x // new' x}, D.A x.1 ≃ₗ[ZMod p] V := fun x =>
    LinearEquiv.ofBijective ((ψ0 x).toZModLinearMap p) (hψbij x)
  have hψ : ∀ (x : {x // new' x}) (q : D.Q x.1) (a : D.A x.1),
      ψ x (q • a) = ρ (θ x q) (ψ x a) := by
    intro x q a
    obtain ⟨y, rfl⟩ := D.π_surjective x.1 q
    change c (⟨_, hψm x (D.π x.1 y • a)⟩ : Z) = ρ (θ x (D.π x.1 y)) (c ⟨_, hψm x a⟩)
    rw [hθ, hρ]
    refine congrArg c (Subtype.ext ?_)
    change Φ x (D.ι x.1 (Multiplicative.ofAdd (D.π x.1 y • a))) =
      Φ x y * Φ x (D.ι x.1 (Multiplicative.ofAdd a)) * (Φ x y)⁻¹
    rw [D.ι_smul, map_mul, map_mul, map_inv]
  have hold : ∀ x : D.J.X, ¬ new' x → Subsingleton (D.A x) := by
    intro x h
    refine ⟨fun a b => ?_⟩
    have key : ∀ a : D.A x, D.ι x (Multiplicative.ofAdd a) = 1 := by
      intro a
      have h1 := hZι x a
      rw [hZneg (e x) h, Subgroup.mem_bot] at h1
      exact hκ x (h1.trans (map_one _).symm)
    exact Multiplicative.ofAdd.injective (D.ι_injective x ((key a).trans (key b).symm))
  have hQK : ∀ x : D.J.X, 𝒦 (D.Q x) := fun x =>
    hiso _ _ (hsub _ (hZq (e x)) (f x).range) ⟨(MonoidHom.ofInjective (hf x)).symm⟩
  refine solver R k₀ k hR2 le_rfl hk₀ D harity S' hS' ?_ hrel hscope hbar new' θ ψ hψ hold
    hQK ?_ ?_ ?_
  · intro U hU a ha b hb c hc
    obtain ⟨ta, hta, ea⟩ := (hchar U hU a).mp ha
    obtain ⟨tb, htb, eb⟩ := (hchar U hU b).mp hb
    obtain ⟨tc, htc, ec⟩ := (hchar U hU c).mp hc
    refine (hchar U hU _).mpr ⟨ta * tb⁻¹ * tc, MaltsevClosure.cohFixpoint_maltsev hJ1c k _
      (by rwa [Finset.card_map]) hta htb htc, fun x => ?_⟩
    change ta ⟨e x.1, Finset.mem_map_of_mem e.toEmbedding x.2⟩ *
        (tb ⟨e x.1, Finset.mem_map_of_mem e.toEmbedding x.2⟩)⁻¹ *
        tc ⟨e x.1, Finset.mem_map_of_mem e.toEmbedding x.2⟩ =
      g1 (e x.1) * κ x.1 (a x * (b x)⁻¹ * c x)
    rw [ea x, eb x, ec x, map_mul, map_mul, map_inv]
    group
  · intro x h
    have h1 : 𝒦 (H (e x)) := not_not.mp h
    exact hiso _ _ (hsub _ h1 (κ x).range) ⟨(MonoidHom.ofInjective (hκ x)).symm⟩
  · intro x h M hM
    refine hiso (M.map (Φ ⟨x, h⟩).toMonoidHom) _ (hprop _ fun htop => hM ?_)
      ⟨((Φ ⟨x, h⟩).subgroupMap M).symm⟩
    refine Subgroup.map_injective (f := (Φ ⟨x, h⟩).toMonoidHom) (Φ ⟨x, h⟩).injective
      (htop.trans ?_)
    exact (Subgroup.map_top_of_surjective _ (Φ ⟨x, h⟩).surjective).symm
  · intro x _
    have hk1 : ({x} : Finset D.J.X).card ≤ k := by
      rw [Finset.card_singleton]
      omega
    have key : ∀ (W : Finset J.X) (_ : W = {e x}) (hm : e x ∈ W),
        ∃ t ∈ J1.cohFixpoint k W, t ⟨e x, hm⟩ = g1 (e x) := by
      rintro W rfl hm
      exact hfull (e x) (g1 (e x))
    obtain ⟨t, ht, et⟩ := key (({x} : Finset D.J.X).map e.toEmbedding)
      (Finset.map_singleton _ _) (Finset.mem_map_of_mem _ (Finset.mem_singleton_self x))
    refine ⟨1, (hchar _ hk1 1).mpr ⟨t, ht, fun y => ?_⟩, map_one _⟩
    obtain ⟨y, hy⟩ := y
    obtain rfl := Finset.mem_singleton.mp hy
    rw [Pi.one_apply, map_one, mul_one]
    exact et

end RadicalAux

end CosetCSP
