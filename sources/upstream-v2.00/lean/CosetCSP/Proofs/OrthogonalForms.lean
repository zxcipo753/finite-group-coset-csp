/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.OrthogonalReps

/-!
# Perfect groups of isometries in small dimension

Let a family of perfect normal subgroups with solvable pairwise commutators generate a finite group
which preserves a quadratic form with non-degenerate polar form over an algebraically closed field.

* In characteristic `2` and dimension at most `10`, at most `bnd n` members act non-trivially,
  where `bnd 10 = 4`.
* In odd characteristic and dimension at most `14`: if a perfect group permutes at least five such
  subgroups transitively, then they all act trivially.

Both proofs are by induction on the dimension: a non-zero invariant totally singular subspace `S`
leads to `S` and `S^⊥ / S`; an invariant non-degenerate subspace splits the space. In odd
characteristic the irreducible case groups the irreducible constituents of the generated subgroup
by the set of members acting non-trivially on them.
-/

namespace CosetCSP

namespace OrthoAux

open QuadraticMap
open scoped commutatorElement Pointwise

variable {k : Type} [Field k]
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module k V]

/-- `ρ` preserves the quadratic form `Q`. -/
def Preserves (ρ : Representation k G V) (Q : QuadraticForm k V) : Prop :=
  ∀ (g : G) (v : V), Q (ρ g v) = Q v

/-- The orthogonal complement of a subspace for the polar form of `Q`. -/
abbrev perp (Q : QuadraticForm k V) (W : Submodule k V) : Submodule k V :=
  LinearMap.BilinForm.orthogonal (polarBilin Q) W

variable {ρ : Representation k G V} {Q : QuadraticForm k V}

theorem mem_perp {W : Submodule k V} {x : V} :
    x ∈ perp Q W ↔ ∀ w ∈ W, polarBilin Q w x = 0 := Iff.rfl

theorem polar_isRefl (Q : QuadraticForm k V) :
    LinearMap.BilinForm.IsRefl (polarBilin Q : LinearMap.BilinForm k V) := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢
  rwa [polar_comm]

theorem apply_inv_apply (ρ : Representation k G V) (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem inv_apply_apply (ρ : Representation k G V) (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem polar_preserved (h : Preserves ρ Q) (g : G) (x y : V) :
    polarBilin Q (ρ g x) (ρ g y) = polarBilin Q x y := by
  simp only [polarBilin_apply_apply, polar, ← map_add, h _ _]

theorem polar_move (h : Preserves ρ Q) (g : G) (x y : V) :
    polarBilin Q x (ρ g y) = polarBilin Q (ρ g⁻¹ x) y := by
  conv_lhs => rw [← apply_inv_apply ρ g x]
  exact polar_preserved h g _ _

theorem inv_perp (h : Preserves ρ Q) {W : Submodule k V} (hW : Inv ρ W) : Inv ρ (perp Q W) := by
  intro g x hx w hw
  change polarBilin Q w (ρ g x) = 0
  rw [polar_move h]
  exact hx _ (hW g⁻¹ w hw)

/-- If `J` fixes `W` pointwise, then `a v - v` is orthogonal to `W` for every `a` in `J`. -/
theorem sub_mem_perp (h : Preserves ρ Q) (J : Subgroup G) (W : Submodule k V)
    (hfix : ∀ a ∈ J, ∀ w ∈ W, ρ a w = w) : ∀ a ∈ J, ∀ v : V, ρ a v - v ∈ perp Q W := by
  intro a ha v w hw
  change polarBilin Q w (ρ a v - v) = 0
  rw [map_sub, sub_eq_zero, polar_move h, hfix _ (inv_mem ha) w hw]

/-- A perfect group which fixes a subspace `S ≤ S^⊥` and acts trivially on `S^⊥ / S` acts
trivially. -/
theorem fixes_of_perp (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G] (h : Preserves ρ Q)
    (J : Subgroup G) (hJ : ⁅J, J⁆ = J) (S : Submodule k V) (hS : Inv ρ S)
    (h1 : ∀ a ∈ J, ∀ s ∈ S, ρ a s = s) (h2 : ∀ a ∈ J, ∀ x ∈ perp Q S, ρ a x - x ∈ S) :
    Fixes ρ J := by
  have hP := inv_perp h hS
  have hfix : Fixes (subRep ρ (perp Q S) hP) J :=
    fixes_of_filtration p _ J hJ (S.comap (perp Q S).subtype)
      (fun a ha w hw => Subtype.ext (h1 a ha w hw)) fun a ha v => h2 a ha v v.2
  exact fixes_of_filtration p ρ J hJ (perp Q S) ((fixes_sub_iff ρ _ hP J).mp hfix)
    (sub_mem_perp h J S h1)

theorem le_perp_of_singular (S : Submodule k V) (hsing : ∀ s ∈ S, Q s = 0) : S ≤ perp Q S := by
  intro x hx w hw
  change polarBilin Q w x = 0
  rw [polarBilin_apply_apply, polar, hsing _ (add_mem hw hx), hsing _ hw, hsing _ hx]
  simp

/-- The quadratic space `S^⊥ / S` of an invariant totally singular subspace `S`. -/
theorem exists_subquotient (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]
    [FiniteDimensional k V] (h : Preserves ρ Q)
    (hQ : (polarBilin Q : LinearMap.BilinForm k V).Nondegenerate) (S : Submodule k V)
    (hS : Inv ρ S) (hsing : ∀ s ∈ S, Q s = 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (σ : Representation k G W) (Q' : QuadraticForm k W),
      Preserves σ Q' ∧ (polarBilin Q' : LinearMap.BilinForm k W).Nondegenerate ∧
      Module.finrank k W + 2 * Module.finrank k S = Module.finrank k V ∧
      ∀ J : Subgroup G, ⁅J, J⁆ = J → (∀ a ∈ J, ∀ s ∈ S, ρ a s = s) → Fixes σ J →
        Fixes ρ J := by
  have hle := le_perp_of_singular S hsing
  have hP := inv_perp h hS
  let Y : Submodule k (perp Q S) := S.comap (perp Q S).subtype
  have hrad : Y ≤ (Q.comp (perp Q S).subtype).radical := by
    intro y hy
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨show Q (y : V) = 0 from hsing _ hy, fun n => ?_⟩
    have h0 : polar Q (y : V) (n : V) = 0 := n.2 (y : V) hy
    change Q ((y : V) + (n : V)) = Q (n : V)
    have hQy : Q (y : V) = 0 := hsing _ hy
    rw [polar, hQy, sub_zero, sub_eq_zero] at h0
    exact h0
  have hY : Inv (subRep ρ (perp Q S) hP) Y := fun g y hy => hS g _ hy
  let Q' : QuadraticForm k (perp Q S ⧸ Y) := (Q.comp (perp Q S).subtype).lift Y hrad
  refine ⟨perp Q S ⧸ Y, inferInstance, inferInstance, inferInstance,
    quotRep (subRep ρ (perp Q S) hP) Y hY, Q', ?_, ?_, ?_, ?_⟩
  · intro g x
    induction x using Submodule.Quotient.induction_on with
    | _ v => exact h g v
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (polar_isRefl Q')).mpr
      fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      refine (Submodule.Quotient.mk_eq_zero Y).mpr ?_
      have hv : (v : V) ∈ perp Q (perp Q S) := by
        intro y hy
        have h0 : polarBilin Q (v : V) y = 0 := hx (Submodule.Quotient.mk ⟨y, hy⟩)
        exact polar_isRefl Q _ _ h0
      have e : perp Q (perp Q S) = S :=
        LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) S
      rwa [e] at hv
  · have h1 := Submodule.finrank_quotient_add_finrank Y
    have h2 : Module.finrank k Y = Module.finrank k S :=
      (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have h3 := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
      (B := (polarBilin Q : LinearMap.BilinForm k V)) S
    rw [LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ, inf_bot_eq, finrank_bot, add_zero] at h3
    change Module.finrank k S + Module.finrank k (perp Q S) = _ at h3
    omega
  · intro J hJ h1 h2
    refine fixes_of_perp p h J hJ S hS h1 fun a ha x hx => ?_
    exact (fixes_quot_iff _ Y hY J).mp h2 a ha ⟨x, hx⟩

theorem nondeg_restrict (W : Submodule k V) (hW : Disjoint W (perp Q W)) :
    (polarBilin (Q.comp W.subtype) : LinearMap.BilinForm k W).Nondegenerate := by
  have h := LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal
    (polarBilin Q : LinearMap.BilinForm k V) (polar_isRefl Q) hW
  have e : (polarBilin (Q.comp W.subtype) : LinearMap.BilinForm k W) =
      LinearMap.BilinForm.restrict (polarBilin Q) W :=
    LinearMap.ext₂ fun _ _ => rfl
  rwa [e]

theorem preserves_sub (h : Preserves ρ Q) (W : Submodule k V) (hW : Inv ρ W) :
    Preserves (subRep ρ W hW) (Q.comp W.subtype) := fun g w => h g w

/-- A perfect group of isometries of a non-degenerate quadratic plane is trivial. -/
theorem fixes_of_finrank_two [IsAlgClosed k] [FiniteDimensional k V]
    (hdim : Module.finrank k V = 2)
    (hQ : (polarBilin Q : LinearMap.BilinForm k V).Nondegenerate) (h : Preserves ρ Q)
    (J : Subgroup G) (hJ : ⁅J, J⁆ = J) : Fixes ρ J := by
  have hexp : ∀ (x y : V) (c d : k),
      Q (c • x + d • y) = c * c * Q x + d * d * Q y + c * d * polar Q x y := by
    intro x y c d
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right]
    simp only [smul_eq_mul]
    ring
  have hsing : ∃ e : V, e ≠ 0 ∧ Q e = 0 := by
    let bb := Module.finBasisOfFinrankEq k V hdim
    by_cases h1 : Q (bb 1) = 0
    · exact ⟨bb 1, bb.ne_zero 1, h1⟩
    let poly : Polynomial k := Polynomial.C (Q (bb 1)) * Polynomial.X ^ 2 +
      Polynomial.C (polar Q (bb 0) (bb 1)) * Polynomial.X + Polynomial.C (Q (bb 0))
    have hdeg : poly.degree = 2 := Polynomial.degree_quadratic h1
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root poly (by rw [hdeg]; decide)
    refine ⟨(1 : k) • bb 0 + t • bb 1, fun h0 => ?_, ?_⟩
    · have := Fintype.linearIndependent_iff.mp bb.linearIndependent ![1, t]
        (by simpa [Fin.sum_univ_two] using h0) 0
      simp at this
    · rw [hexp]
      have : Q (bb 1) * t ^ 2 + polar Q (bb 0) (bb 1) * t + Q (bb 0) = 0 := by
        simpa [poly, Polynomial.IsRoot] using ht
      linear_combination this
  obtain ⟨e, he0, he⟩ := hsing
  have hpartner : ∃ f : V, Q f = 0 ∧ polar Q e f = 1 := by
    have : ∃ v : V, polarBilin Q e v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact he0 (hQ.1 e hc)
    obtain ⟨v, hv⟩ := this
    obtain ⟨f₀, h1⟩ : ∃ f₀ : V, polar Q e f₀ = 1 := by
      refine ⟨(polarBilin Q e v)⁻¹ • v, ?_⟩
      change polarBilin Q e ((polarBilin Q e v)⁻¹ • v) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    refine ⟨(1 : k) • f₀ + (-Q f₀) • e, ?_, ?_⟩
    · rw [hexp, he, polar_comm Q f₀ e, h1]
      ring
    · rw [polar_add_right, polar_smul_right, polar_smul_right, polar_self, he, h1]
      simp
  obtain ⟨f, hf, hef⟩ := hpartner
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp [polar] at hef
  have hli : LinearIndependent k ![e, f] := by
    refine LinearIndependent.pair_iff.mpr fun c d hcd => ?_
    have h1 := congrArg (polarBilin Q e) hcd
    have h2 := congrArg (fun z => polarBilin Q z f) hcd
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, polarBilin_apply_apply, polar_self, he, hf, hef, smul_eq_mul,
      nsmul_zero, mul_zero, zero_add, add_zero, mul_one] at h1 h2
    exact ⟨h2, h1⟩
  let bb := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hbb : (bb : Fin 2 → V) = ![e, f] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hsplit : ∀ v : V, Q v = 0 → v ∈ k ∙ e ∨ v ∈ k ∙ f := by
    intro v hv
    have hrepr : v = bb.repr v 0 • e + bb.repr v 1 • f := by
      conv_lhs => rw [← bb.sum_repr v]
      rw [Fin.sum_univ_two, hbb]
      rfl
    have h0 : bb.repr v 0 * bb.repr v 1 = 0 := by
      rw [hrepr, hexp, he, hf, hef] at hv
      simpa [← hrepr] using hv
    rcases mul_eq_zero.mp h0 with h1 | h1
    · refine Or.inr (Submodule.mem_span_singleton.mpr ⟨bb.repr v 1, ?_⟩)
      conv_rhs => rw [hrepr, h1, zero_smul, zero_add]
    · refine Or.inl (Submodule.mem_span_singleton.mpr ⟨bb.repr v 0, ?_⟩)
      conv_rhs => rw [hrepr, h1, zero_smul, add_zero]
  -- the singular lines
  let α := {P : Submodule k V // Module.finrank k P = 1 ∧ ∀ v ∈ P, Q v = 0}
  have hline : ∀ v : V, v ≠ 0 → Q v = 0 →
      Module.finrank k (k ∙ v) = 1 ∧ ∀ w ∈ k ∙ v, Q w = 0 := by
    intro v hv0 hv
    refine ⟨finrank_span_singleton hv0, fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [QuadraticMap.map_smul, hv, smul_zero]
  have htwo : ∀ P : α, P.1 = k ∙ e ∨ P.1 = k ∙ f := by
    intro P
    have hP0 : P.1 ≠ ⊥ := fun h0 => by
      have := P.2.1
      rw [h0, finrank_bot] at this
      exact absurd this (by decide)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hP0
    have hPv : k ∙ v = P.1 :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
        (by rw [finrank_span_singleton hv0, P.2.1])
    have key : ∀ g : V, g ≠ 0 → v ∈ k ∙ g → P.1 = k ∙ g := by
      intro g hg hvg
      rw [← hPv]
      exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hvg)
        (by rw [finrank_span_singleton hv0, finrank_span_singleton hg])
    rcases hsplit v (P.2.2 v hv) with h1 | h1
    · exact Or.inl (key e he0 h1)
    · exact Or.inr (key f hf0 h1)
  classical
  let code : α → Fin 2 := fun P => if P.1 = k ∙ e then 0 else 1
  have hcode : Function.Injective code := by
    intro P P' hPP
    refine Subtype.ext ?_
    by_cases h1 : P.1 = k ∙ e <;> by_cases h2 : P'.1 = k ∙ e <;> simp [code, h1, h2] at hPP
    · rw [h1, h2]
    · rw [(htwo P).resolve_left h1, (htwo P').resolve_left h2]
  have : Finite α := Finite.of_injective code hcode
  have hα : Nat.card α ≤ 3 :=
    (Nat.card_le_card_of_injective code hcode).trans (by simp)
  have hmove : ∀ (g : G) (P : α), Module.finrank k (P.1.map (ρ g)) = 1 ∧
      ∀ v ∈ P.1.map (ρ g), Q v = 0 := by
    intro g P
    have hinj : Function.Injective (ρ g) := Function.LeftInverse.injective (inv_apply_apply ρ g)
    refine ⟨?_, ?_⟩
    · rw [← (Submodule.equivMapOfInjective (ρ g) hinj P.1).finrank_eq]
      exact P.2.1
    · rintro _ ⟨v, hv, rfl⟩
      rw [h]
      exact P.2.2 v hv
  let act : MulAction G α :=
    { smul := fun g P => ⟨P.1.map (ρ g), hmove g P⟩
      one_smul := fun P => Subtype.ext (by
        change P.1.map (ρ 1) = P.1
        rw [map_one]
        exact Submodule.map_id _)
      mul_smul := fun g g' P => Subtype.ext (by
        change P.1.map (ρ (g * g')) = (P.1.map (ρ g')).map (ρ g)
        rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]) }
  have hfixline : ∀ v : V, v ≠ 0 → Q v = 0 → ∀ a ∈ J, ∃ c : k, ρ a v = c • v := by
    intro v hv0 hv a ha
    have h1 := PermBoundAux.perm_three hα (PermBoundAux.perfect_type hJ)
      ((MulAction.toPermHom G α).comp J.subtype) ⟨a, ha⟩
    have h2 : a • (⟨k ∙ v, hline v hv0 hv⟩ : α) = ⟨k ∙ v, hline v hv0 hv⟩ :=
      Equiv.Perm.ext_iff.mp h1 _
    have h3 : (k ∙ v).map (ρ a) = k ∙ v := congrArg Subtype.val h2
    have h4 : ρ a v ∈ k ∙ v :=
      h3 ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h4
    exact ⟨c, hc.symm⟩
  have hcomm : ∀ a ∈ J, ∀ b ∈ J, ρ a * ρ b = ρ b * ρ a := by
    intro a ha b hb
    obtain ⟨c1, h1⟩ := hfixline e he0 he a ha
    obtain ⟨c2, h2⟩ := hfixline e he0 he b hb
    obtain ⟨d1, h3⟩ := hfixline f hf0 hf a ha
    obtain ⟨d2, h4⟩ := hfixline f hf0 hf b hb
    refine bb.ext fun i => ?_
    rw [hbb]
    fin_cases i
    · simp [Module.End.mul_apply, h1, h2, smul_smul, mul_comm]
    · simp [Module.End.mul_apply, h3, h4, smul_smul, mul_comm]
  intro a ha v
  have := PermBoundAux.hom_trivial_of_commute (PermBoundAux.perfect_type hJ)
    ((MonoidHom.toHomUnits ρ).comp J.subtype) (fun x y => Units.ext (by
      simpa using hcomm x x.2 y y.2)) ⟨a, ha⟩
  have h' := congrArg (fun u : (Module.End k V)ˣ => (u : Module.End k V) v) this
  simpa using h'

/-! ## Characteristic `2` -/

/-- The bound on the number of members which act non-trivially on a quadratic space of
dimension `n ≤ 10` in characteristic `2`. -/
def bnd (n : ℕ) : ℕ := [0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4].getD n 4

theorem bnd_singular : ∀ n < 11, ∀ d < 6, 1 ≤ d → 2 * d ≤ n → d / 2 + bnd (n - 2 * d) ≤ bnd n := by
  decide

theorem bnd_split_table : ∀ (n u : Fin 11) (t : Fin 4),
    (u.1 < n.1 ∧ 1 ≤ u.1 ∧ 2 ^ t.1 ≤ u.1 ∧ (u.1 = 2 → t.1 = 0)) →
      t.1 + bnd (n.1 - u.1) ≤ bnd n.1 := by
  decide

theorem bnd_split (n u t : ℕ) (hn : n < 11) (hun : u < n) (ht : t < 4) (h1 : 1 ≤ u)
    (h2 : 2 ^ t ≤ u) (h3 : u = 2 → t = 0) : t + bnd (n - u) ≤ bnd n :=
  bnd_split_table ⟨n, hn⟩ ⟨u, hun.trans hn⟩ ⟨t, ht⟩ ⟨hun, h1, h2, h3⟩

theorem bnd_irreducible : ∀ n < 11, ∀ t < 4, 2 ^ t ≤ n → n ≠ 2 → t ≤ bnd n := by
  decide

theorem bnd_line : ∀ n < 11, 2 ≤ n → (n - 2) / 2 ≤ bnd n := by
  decide

theorem lt_four_of_two_pow_le {t u : ℕ} (h : 2 ^ t ≤ u) (hu : u ≤ 15) : t < 4 := by
  by_contra h4
  have : 2 ^ 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- A minimal non-zero invariant subspace. -/
theorem exists_irreducible_sub [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) :
    ∃ U : Submodule k V, U ≠ ⊥ ∧ Inv ρ U ∧
      ∀ U' : Submodule k V, U' ≤ U → Inv ρ U' → U' = ⊥ ∨ U' = U := by
  obtain ⟨U, -, hU0, hUinv, hmin⟩ := TensorBoundAux.exists_minimal (Set.range ρ) ⊤ top_ne_bot
    fun _ _ _ _ => trivial
  exact ⟨U, hU0, fun g w hw => hUinv _ ⟨g, rfl⟩ w hw,
    fun U' hle hinv => hmin U' hle fun a ⟨g, hg⟩ w hw => hg ▸ hinv g w hw⟩

theorem irreducible_sub (ρ : Representation k G V) (U : Submodule k V) (hU : Inv ρ U)
    (hmin : ∀ U' : Submodule k V, U' ≤ U → Inv ρ U' → U' = ⊥ ∨ U' = U) :
    ∀ W : Submodule k U, Inv (subRep ρ U hU) W → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  have hle : W.map U.subtype ≤ U := Submodule.map_subtype_le _ _
  have hinv : Inv ρ (W.map U.subtype) := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨_, hW g w hw, rfl⟩
  rcases hmin _ hle hinv with h | h
  · exact Or.inl (Submodule.map_injective_of_injective U.injective_subtype
      (h.trans (Submodule.map_bot _).symm))
  · refine Or.inr (Submodule.map_injective_of_injective U.injective_subtype ?_)
    rw [h, Submodule.map_subtype_top]

theorem fixes_of_isCompl (ρ : Representation k G V) (J : Subgroup G) (U W : Submodule k V)
    (h : IsCompl U W) (hU : ∀ a ∈ J, ∀ u ∈ U, ρ a u = u)
    (hW : ∀ a ∈ J, ∀ w ∈ W, ρ a w = w) : Fixes ρ J := by
  intro a ha v
  have : v ∈ U ⊔ W := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp this
  rw [map_add, hU a ha u hu, hW a ha w hw]

variable {ι : Type} [Finite ι] {J : ι → Subgroup G}

/-- **Characteristic `2`.** In a quadratic space of dimension `n ≤ 10` at most `bnd n` members of
the family act non-trivially. -/
theorem active_le_bnd [IsAlgClosed k] [CharP k 2] [Finite G] (hcore : Core k G 2)
    (hJ : Family J) (n : ℕ) (hn : n ≤ 10) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V) (Q : QuadraticForm k V), Preserves ρ Q →
      (polarBilin Q : LinearMap.BilinForm k V).Nondegenerate → Module.finrank k V = n →
      (active ρ J).ncard ≤ bnd n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ Q h hQ hV
    have hempty : (∀ i, Fixes ρ (J i)) → (active ρ J).ncard ≤ bnd n := by
      intro hall
      have : active ρ J = ∅ := Set.eq_empty_of_forall_notMem fun i hi => hi (hall i)
      simp [this]
    rcases subsingleton_or_nontrivial V with hs | hnt
    · exact hempty fun i a _ v => Subsingleton.elim _ _
    by_cases hS : ∃ S : Submodule k V, Inv ρ S ∧ S ≠ ⊥ ∧ ∀ s ∈ S, Q s = 0
    · obtain ⟨S, hSinv, hS0, hsing⟩ := hS
      obtain ⟨W, _, _, _, σ, Q', h', hQ', hdim, hfix⟩ :=
        exists_subquotient 2 h hQ S hSinv hsing
      have hd : 0 < Module.finrank k S :=
        Nat.pos_of_ne_zero fun h0 => hS0 (Submodule.finrank_eq_zero.mp h0)
      have h1 := two_mul_active_le 2 hcore hJ (Module.finrank k S) (by omega) S
        (subRep ρ S hSinv) rfl
      have h2 := ih (Module.finrank k W) (by omega) (by omega) W σ Q' h' hQ' rfl
      have hsub : active ρ J ⊆ active (subRep ρ S hSinv) J ∪ active σ J := by
        intro i hi
        by_contra hc
        rw [Set.mem_union, not_or] at hc
        exact hi (hfix (J i) (hJ.perf i) ((fixes_sub_iff ρ S hSinv _).mp (not_not.mp hc.1))
          (not_not.mp hc.2))
      have h3 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h4 := bnd_singular n (by omega) (Module.finrank k S) (by omega) hd (by omega)
      rw [show Module.finrank k W = n - 2 * Module.finrank k S by omega] at h2
      omega
    obtain ⟨U, hU0, hUinv, hmin⟩ := exists_irreducible_sub ρ
    have hUpos : 0 < Module.finrank k U :=
      Nat.pos_of_ne_zero fun h0 => hU0 (Submodule.finrank_eq_zero.mp h0)
    have hPinv := inv_perp h hUinv
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
    by_cases hdis : U ⊓ perp Q U = ⊥
    · have hcompl : IsCompl U (perp Q U) :=
        (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (polar_isRefl Q)).mpr
          (disjoint_iff.mpr hdis)
      by_cases htop : U = ⊤
      · have hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤ := fun W hW => by
          have := hmin W (htop ▸ le_top) hW
          rwa [htop] at this
        by_cases h2 : n = 2
        · exact hempty fun i => fixes_of_finrank_two (hV.trans h2) hQ h (J i) (hJ.perf i)
        have ht := two_pow_active_le 2 hcore hJ ρ hirr (by omega)
        exact bnd_irreducible n (by omega) _ (lt_four_of_two_pow_le ht (by omega))
          (hV ▸ ht) h2
      · have hUlt : Module.finrank k U < Module.finrank k V := Submodule.finrank_lt htop
        have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
        have hdisP : Disjoint (perp Q U) (perp Q (perp Q U)) := by
          rw [show perp Q (perp Q U) = U from
            LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) U]
          exact hcompl.disjoint.symm
        have ht := two_pow_active_le 2 hcore hJ (subRep ρ U hUinv)
          (irreducible_sub ρ U hUinv hmin) (by omega)
        have ht2 : Module.finrank k U = 2 → (active (subRep ρ U hUinv) J).ncard = 0 := by
          intro h2
          have : active (subRep ρ U hUinv) J = ∅ := Set.eq_empty_of_forall_notMem fun i hi =>
            hi (fixes_of_finrank_two h2 (nondeg_restrict U (disjoint_iff.mpr hdis))
              (preserves_sub h U hUinv) (J i) (hJ.perf i))
          simp [this]
        have hrest := ih (Module.finrank k (perp Q U)) (by omega) (by omega) (perp Q U)
          (subRep ρ _ hPinv) (Q.comp (perp Q U).subtype) (preserves_sub h _ hPinv)
          (nondeg_restrict _ hdisP) rfl
        have hsub : active ρ J ⊆
            active (subRep ρ U hUinv) J ∪ active (subRep ρ _ hPinv) J := by
          intro i hi
          by_contra hc
          rw [Set.mem_union, not_or] at hc
          exact hi (fixes_of_isCompl ρ (J i) U _ hcompl
            ((fixes_sub_iff ρ U hUinv _).mp (not_not.mp hc.1))
            ((fixes_sub_iff ρ _ hPinv _).mp (not_not.mp hc.2)))
        have h3 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        have h4 := bnd_split n (Module.finrank k U) _ (by omega) (by omega)
          (lt_four_of_two_pow_le ht (by omega)) hUpos ht ht2
        rw [show Module.finrank k (perp Q U) = n - Module.finrank k U by omega] at hrest
        omega
    · have hUle : U ≤ perp Q U := by
        rcases hmin (U ⊓ perp Q U) inf_le_left
          (fun g w hw => ⟨hUinv g w hw.1, hPinv g w hw.2⟩) with h0 | h0
        · exact absurd h0 hdis
        · exact h0.ge.trans inf_le_right
      have hzero : ∀ u ∈ U, Q u = 0 → u = 0 := by
        let Z : Submodule k V :=
          { carrier := {u | u ∈ U ∧ Q u = 0}
            add_mem' := fun {x y} hx hy => by
              refine ⟨add_mem hx.1 hy.1, ?_⟩
              have h0 : polar Q x y = 0 := hUle hy.1 x hx.1
              rw [QuadraticMap.map_add Q, hx.2, hy.2, h0]
              simp
            zero_mem' := ⟨zero_mem _, map_zero _⟩
            smul_mem' := fun c x hx =>
              ⟨U.smul_mem c hx.1, by rw [QuadraticMap.map_smul, hx.2, smul_zero]⟩ }
        have hZinv : Inv ρ Z := fun g w hw => ⟨hUinv g w hw.1, (h g w).trans hw.2⟩
        intro u hu hQu
        rcases hmin Z (fun _ hw => hw.1) hZinv with h0 | h0
        · have : u ∈ Z := ⟨hu, hQu⟩
          rwa [h0, Submodule.mem_bot] at this
        · refine absurd ⟨U, hUinv, hU0, fun s hs => ?_⟩ hS
          have : s ∈ Z := h0.symm ▸ hs
          exact this.2
      obtain ⟨u₀, hu₀, hu₀0⟩ := (Submodule.ne_bot_iff U).mp hU0
      have hQu₀ : Q u₀ ≠ 0 := fun h0 => hu₀0 (hzero u₀ hu₀ h0)
      have hspan : U = k ∙ u₀ := by
        refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₀)
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (Q v / Q u₀) (n := 2) (by omega)
        have h0 : polar Q v (c • u₀) = 0 := hUle (U.smul_mem c hu₀) v hv
        have h1 : Q (v + c • u₀) = 0 := by
          rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, h0, add_zero, smul_eq_mul,
            ← pow_two, hc, div_mul_cancel₀ _ hQu₀]
          exact CharTwo.add_self_eq_zero _
        have h2 := hzero _ (add_mem hv (U.smul_mem c hu₀)) h1
        rw [add_eq_zero_iff_eq_neg] at h2
        rw [h2]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      have hfixU : ∀ g : G, ∀ u ∈ U, ρ g u = u := by
        intro g u hu
        have h1 : ρ g u₀ ∈ k ∙ u₀ := hspan ▸ hUinv g u₀ hu₀
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
        have h2 := h g u₀
        rw [← hc, QuadraticMap.map_smul, smul_eq_mul] at h2
        have h3 : c * c = 1 := mul_right_cancel₀ hQu₀ (by rw [h2, one_mul])
        have h4 : (c + 1) * (c + 1) = 0 := by
          have : (c + 1) * (c + 1) = c * c + 1 + (c + c) := by ring
          rw [this, h3, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
        have h5 : c = 1 := by
          have := mul_self_eq_zero.mp h4
          rwa [CharTwo.add_eq_zero] at this
        have h6 : ρ g u₀ = u₀ := by rw [← hc, h5, one_smul]
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hu)
        rw [map_smul, h6]
      let Y : Submodule k (perp Q U) := U.comap (perp Q U).subtype
      have hY : Inv (subRep ρ _ hPinv) Y := fun g y hy => hUinv g _ hy
      have hu1 : Module.finrank k U = 1 := by rw [hspan, finrank_span_singleton hu₀0]
      have hdimY : Module.finrank k Y = Module.finrank k U :=
        (Submodule.comapSubtypeEquivOfLe hUle).finrank_eq
      have h3 := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
        (B := (polarBilin Q : LinearMap.BilinForm k V)) U
      rw [LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ, inf_bot_eq, finrank_bot,
        add_zero] at h3
      change Module.finrank k U + Module.finrank k (perp Q U) = _ at h3
      have hq := Submodule.finrank_quotient_add_finrank Y
      have hUP := Submodule.finrank_mono hUle
      have hquot := two_mul_active_le 2 hcore hJ (Module.finrank k (perp Q U ⧸ Y)) (by omega)
        (perp Q U ⧸ Y) (quotRep (subRep ρ _ hPinv) Y hY) rfl
      have hsub : active ρ J ⊆ active (quotRep (subRep ρ _ hPinv) Y hY) J := by
        intro i hi hc
        refine hi (fixes_of_perp 2 h (J i) (hJ.perf i) U hUinv (fun a _ u hu => hfixU a u hu)
          fun a ha x hx => ?_)
        exact (fixes_quot_iff _ Y hY _).mp hc a ha ⟨x, hx⟩
      have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h5 := bnd_line n (by omega) (by omega)
      omega

/-! ## Odd characteristic -/

omit [Finite ι] in
/-- A family of perfect subgroups which normalize each other and have solvable commutators is a
`Family` in the subgroup it generates. -/
theorem family_iSup {D : Type} [Group D] (J : ι → Subgroup D) (hperf : ∀ i, ⁅J i, J i⁆ = J i)
    (hnorm : ∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i)
    (hsolv : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup D)) :
    Family fun i => (J i).subgroupOf (⨆ j, J j) := by
  have hmap : ∀ i, ((J i).subgroupOf (⨆ j, J j)).map (⨆ j, J j).subtype = J i := fun i =>
    Subgroup.map_subgroupOf_eq_of_le (le_iSup J i)
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · refine Subgroup.map_injective (Subgroup.subtype_injective _) ?_
    rw [Subgroup.map_commutator, hmap, hperf]
  · have hle : (⨆ j, J j) ≤ Subgroup.normalizer (J i : Set D) := by
      refine iSup_le fun j b hb => Subgroup.mem_normalizer_iff.mpr fun a => ?_
      refine ⟨fun ha => hnorm i j b hb a ha, fun ha => ?_⟩
      have := hnorm i j b⁻¹ (inv_mem hb) _ ha
      simpa [mul_assoc] using this
    exact ⟨fun a ha l => (Subgroup.mem_normalizer_iff.mp (hle l.2) a).mp ha⟩
  · have := hsolv i j hij
    have hle : (⁅(J i).subgroupOf (⨆ j, J j), (J j).subgroupOf (⨆ j, J j)⁆).map
        (⨆ j, J j).subtype ≤ ⁅J i, J j⁆ := by
      rw [Subgroup.map_commutator, hmap, hmap]
    let φ : (⁅(J i).subgroupOf (⨆ j, J j), (J j).subgroupOf (⨆ j, J j)⁆ : Subgroup _) →*
        (⁅J i, J j⁆ : Subgroup D) :=
      ((⨆ j, J j).subtype.comp (Subgroup.subtype _)).codRestrict _ fun x =>
        hle (Subgroup.mem_map_of_mem _ x.2)
    have hφ : Function.Injective φ := fun x y e =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
    exact Group.isSolvable_of_isSolvable_injective hφ
  · refine Subgroup.map_injective (Subgroup.subtype_injective _) ?_
    rw [Subgroup.map_iSup, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact iSup_congr hmap

variable {D : Type} [Group D] {J : ι → Subgroup D} [MulAction D ι]

/-- The irreducible case in odd characteristic: at least five subgroups permuted transitively by
a perfect group cannot act non-trivially on an irreducible quadratic space of dimension at most
`14`. -/
theorem false_of_irreducible [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [Finite D]
    (hcore : ∀ (H : Type) [Group H] [Finite H], Core k H p)
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) [MulAction.IsPretransitive D ι]
    (h5 : 5 ≤ Nat.card ι) (hconj : ∀ (g : D) (i : ι) (a : D), a ∈ J (g • i) ↔ g⁻¹ * a * g ∈ J i)
    (hperf : ∀ i, ⁅J i, J i⁆ = J i) (hnorm : ∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i)
    (hsolv : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup D))
    [FiniteDimensional k V] [Nontrivial V] (ρ : Representation k D V) (Q : QuadraticForm k V)
    (h : Preserves ρ Q) (hQ : (polarBilin Q : LinearMap.BilinForm k V).Nondegenerate)
    (hdim : Module.finrank k V ≤ 14) (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤)
    (i₀ : ι) (hi₀ : ¬ Fixes ρ (J i₀)) : False := by
  classical
  set L : Subgroup D := ⨆ j, J j with hL
  have hfam : Family fun i => (J i).subgroupOf L := family_iSup J hperf hnorm hsolv
  let ρL : Representation k L V := ρ.comp L.subtype
  have hρL : Preserves ρL Q := fun l v => h l v
  have hJL : ∀ i, J i ≤ L := fun i => le_iSup J i
  have hLn : ∀ (g : D), ∀ l ∈ L, g⁻¹ * l * g ∈ L := by
    intro g l hl
    have : L ≤ L.comap (MulAut.conj g⁻¹).toMonoidHom := by
      refine iSup_le fun i a ha => ?_
      refine hJL (g⁻¹ • i) ((hconj g⁻¹ i _).mpr ?_)
      simpa [mul_assoc] using ha
    have h1 := this hl
    simpa using h1
  have hcancel : ∀ (g a : D) (w : V), ρ a (ρ g w) = ρ g (ρ (g⁻¹ * a * g) w) := by
    intro g a w
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  let Min : Submodule k V → Prop := fun W => W ≠ ⊥ ∧ Inv ρL W ∧
    ∀ W' : Submodule k V, W' ≤ W → Inv ρL W' → W' = ⊥ ∨ W' = W
  let supp : Submodule k V → Set ι := fun W => {i | ¬ ∀ a ∈ J i, ∀ w ∈ W, ρ a w = w}
  have hback : ∀ (g : D) (W : Submodule k V), (W.map (ρ g⁻¹)).map (ρ g) = W := by
    intro g W
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    exact Submodule.map_id _
  have hinj : ∀ g : D, Function.Injective (ρ g) := fun g =>
    Function.LeftInverse.injective (inv_apply_apply ρ g)
  have hmapInv : ∀ (g : D) (W : Submodule k V), Inv ρL W → Inv ρL (W.map (ρ g)) := by
    rintro g W hW l _ ⟨w, hw, rfl⟩
    change ρ (l : D) (ρ g w) ∈ _
    rw [hcancel]
    exact ⟨_, hW ⟨_, hLn g l l.2⟩ w hw, rfl⟩
  have hmapMin : ∀ (g : D) (W : Submodule k V), Min W → Min (W.map (ρ g)) := by
    rintro g W ⟨hW0, hWinv, hWmin⟩
    refine ⟨fun h0 => hW0 (Submodule.map_injective_of_injective (hinj g)
      (h0.trans (Submodule.map_bot _).symm)), hmapInv g W hWinv, fun W' hle hW' => ?_⟩
    have hle' : W'.map (ρ g⁻¹) ≤ W := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hle hx
      rwa [inv_apply_apply]
    rcases hWmin _ hle' (hmapInv g⁻¹ W' hW') with h0 | h0
    · refine Or.inl ?_
      rw [← hback g W', h0, Submodule.map_bot]
    · refine Or.inr ?_
      rw [← hback g W', h0]
  have hsupp : ∀ (g : D) (W : Submodule k V), g • supp W ⊆ supp (W.map (ρ g)) := by
    intro g W i hi
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hi
    intro hfix
    refine hi fun a ha w hw => hinj g ?_
    have ha' : g * a * g⁻¹ ∈ J i := by
      have := (hconj g⁻¹ i a).mp ha
      simpa using this
    have h1 := hfix _ ha' _ (Submodule.mem_map_of_mem hw)
    rw [hcancel] at h1
    rwa [show g⁻¹ * (g * a * g⁻¹) * g = a by group] at h1
  have hsupp_eq : ∀ (g : D) (W : Submodule k V), supp (W.map (ρ g)) = g • supp W := by
    intro g W
    refine Set.Subset.antisymm ?_ (hsupp g W)
    have h1 := hsupp g⁻¹ (W.map (ρ g))
    have h2 : (W.map (ρ g)).map (ρ g⁻¹) = W := by
      have := hback g⁻¹ W
      rwa [inv_inv] at this
    rw [h2] at h1
    have h3 := Set.smul_set_mono (a := g) h1
    rwa [smul_inv_smul] at h3
  let U : Set ι → Submodule k V := fun Λ => ⨆ W : {W // Min W ∧ supp W = Λ}, W.1
  have hleU : ∀ W, Min W → W ≤ U (supp W) := fun W hW =>
    le_iSup (fun X : {X // Min X ∧ supp X = supp W} => X.1) ⟨W, hW, rfl⟩
  have hexMin : ∃ W, Min W := by
    obtain ⟨W, h1, h2, h3⟩ := exists_irreducible_sub ρL
    exact ⟨W, h1, h2, h3⟩
  have hsupMin : (⨆ W : {W // Min W}, W.1) = ⊤ := by
    have hM : Inv ρ (⨆ W : {W // Min W}, W.1) := by
      intro g x hx
      have : (⨆ W : {W // Min W}, W.1) ≤ (⨆ W : {W // Min W}, W.1).comap (ρ g) := by
        refine iSup_le fun W y hy => ?_
        exact Submodule.mem_iSup_of_mem
          (p := fun X : {X // Min X} => X.1) ⟨_, hmapMin g _ W.2⟩ (Submodule.mem_map_of_mem hy)
      exact this hx
    refine (hirr _ hM).resolve_left fun h0 => ?_
    obtain ⟨W, hW⟩ := hexMin
    refine hW.1 (le_bot_iff.mp (h0 ▸ le_iSup (fun X : {X // Min X} => X.1) ⟨W, hW⟩))
  have hsupU : (⨆ Λ, U Λ) = ⊤ := by
    rw [eq_top_iff, ← hsupMin]
    exact iSup_le fun W => (hleU _ W.2).trans (le_iSup U _)
  have hfixU : ∀ (Λ : Set ι) (i : ι), i ∉ Λ → ∀ a ∈ J i, ∀ x ∈ U Λ, ρ a x = x := by
    intro Λ i hi a ha x hx
    have : U Λ ≤ LinearMap.eqLocus (ρ a) LinearMap.id := by
      refine iSup_le fun W y hy => ?_
      have : i ∉ supp W.1 := W.2.2.symm ▸ hi
      exact not_not.mp this a ha y hy
    exact this hx
  have horth1 : ∀ (Λ Λ' : Set ι) (i : ι), i ∈ Λ → i ∉ Λ' → U Λ ≤ perp Q (U Λ') := by
    intro Λ Λ' i hi hi'
    refine iSup_le fun W => ?_
    obtain ⟨W, ⟨hW0, hWinv, hWmin⟩, hWs⟩ := W
    let C : Submodule k V := Submodule.span k {x | ∃ a ∈ J i, ∃ w ∈ W, x = ρ a w - w}
    have hCW : C ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, w, hw, rfl⟩
      exact sub_mem (hWinv ⟨a, hJL i ha⟩ w hw) hw
    have hCinv : Inv ρL C := by
      intro l x hx
      have : C ≤ C.comap (ρL l) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, w, hw, rfl⟩
        change ρ (l : D) (ρ a w - w) ∈ C
        have hconjl : (l : D) * a * (l : D)⁻¹ ∈ J i := by
          have h1 := (hfam.normal i).conj_mem ⟨a, hJL i ha⟩ ha l
          exact h1
        refine Submodule.subset_span ⟨_, hconjl, ρ (l : D) w, hWinv l w hw, ?_⟩
        rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply (ρ _), ← map_mul,
          ← map_mul]
        congr 3
        group
      exact this hx
    have hC : C = W := by
      refine (hWmin C hCW hCinv).resolve_left fun h0 => ?_
      have : i ∈ supp W := hWs.symm ▸ hi
      refine this fun a ha w hw => ?_
      have h1 : ρ a w - w ∈ C := Submodule.subset_span ⟨a, ha, w, hw, rfl⟩
      rwa [h0, Submodule.mem_bot, sub_eq_zero] at h1
    change W ≤ _
    rw [← hC]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, w, hw, rfl⟩ y hy
    change polarBilin Q y (ρ a w - w) = 0
    rw [map_sub, sub_eq_zero, polar_move h, hfixU Λ' i hi' _ (inv_mem ha) y hy]
  have horth : ∀ Λ Λ' : Set ι, Λ ≠ Λ' → U Λ ≤ perp Q (U Λ') := by
    intro Λ Λ' hne
    by_cases h1 : ∃ i ∈ Λ, i ∉ Λ'
    · obtain ⟨i, hi, hi'⟩ := h1
      exact horth1 Λ Λ' i hi hi'
    · push Not at h1
      have h2 : ¬ Λ' ⊆ Λ := fun h2 => hne (Set.Subset.antisymm h1 h2)
      obtain ⟨i, hi, hi'⟩ := Set.not_subset.mp h2
      intro x hx y hy
      exact polar_isRefl Q _ _ (horth1 Λ' Λ i hi hi' hy x hx)
  have hnondeg : ∀ Λ, Disjoint (U Λ) (perp Q (U Λ)) := by
    intro Λ
    rw [Submodule.disjoint_def]
    intro x hx hxp
    refine hQ.2 x fun y => ?_
    have : (⨆ Λ', U Λ') ≤ LinearMap.ker ((polarBilin Q : LinearMap.BilinForm k V).flip x) := by
      refine iSup_le fun Λ' z hz => ?_
      change polarBilin Q z x = 0
      by_cases hΛ : Λ' = Λ
      · subst hΛ
        exact hxp z hz
      · exact horth Λ Λ' (Ne.symm hΛ) hx z hz
    exact this (hsupU ▸ Submodule.mem_top)
  have hsum : ∀ F : Finset (Set ι), ∑ Λ ∈ F, Module.finrank k (U Λ) =
      Module.finrank k (F.sup U : Submodule k V) := by
    intro F
    induction F using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | insert Λ F hΛ ih =>
      rw [Finset.sum_insert hΛ, Finset.sup_insert, ih]
      have hle : F.sup U ≤ perp Q (U Λ) :=
        Finset.sup_le fun Λ' hΛ' => horth Λ' Λ fun e => hΛ (e ▸ hΛ')
      have h0 : U Λ ⊓ F.sup U = ⊥ :=
        disjoint_iff.mp ((hnondeg Λ).mono_right hle)
      have := Submodule.finrank_sup_add_finrank_inf_eq (U Λ) (F.sup U)
      rw [h0, finrank_bot, add_zero] at this
      exact this.symm
  have hUmap : ∀ (g : D) (Λ : Set ι), Module.finrank k (U Λ) ≤ Module.finrank k (U (g • Λ)) := by
    intro g Λ
    have hle : (U Λ).map (ρ g) ≤ U (g • Λ) := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun W y hy => ?_
      refine Submodule.mem_iSup_of_mem
        (p := fun X : {X // Min X ∧ supp X = g • Λ} => X.1)
        ⟨_, hmapMin g _ W.2.1, ?_⟩ (Submodule.mem_map_of_mem hy)
      rw [hsupp_eq, W.2.2]
    rw [(Submodule.equivMapOfInjective (ρ g) (hinj g) (U Λ)).finrank_eq]
    exact Submodule.finrank_mono hle
  have hUeq : ∀ (g : D) (Λ : Set ι), Module.finrank k (U (g • Λ)) = Module.finrank k (U Λ) := by
    intro g Λ
    refine le_antisymm ?_ (hUmap g Λ)
    have := hUmap g⁻¹ (g • Λ)
    rwa [inv_smul_smul] at this
  have hbig : ∀ W, Min W → 2 ^ (supp W).ncard ≤ Module.finrank k W := by
    intro W hW
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.1
    have hWdim := Submodule.finrank_le W
    have ht := two_pow_active_le p (hcore L) hfam (subRep ρL W hW.2.1)
      (irreducible_sub ρL W hW.2.1 hW.2.2) (by omega)
    have e : active (subRep ρL W hW.2.1) (fun i => (J i).subgroupOf L) = supp W := by
      ext i
      refine not_congr ((fixes_sub_iff ρL W hW.2.1 _).trans ⟨fun hf a ha w hw => ?_,
        fun hf a ha w hw => hf a ha w hw⟩)
      exact hf ⟨a, hJL i ha⟩ ha w hw
    rwa [e] at ht
  have hex : ∃ W, Min W ∧ i₀ ∈ supp W := by
    by_contra hc
    refine hi₀ fun a ha v => ?_
    have : (⨆ W : {W // Min W}, W.1) ≤ LinearMap.eqLocus (ρ a) LinearMap.id := by
      refine iSup_le fun W y hy => ?_
      have : i₀ ∉ supp W.1 := fun hm => hc ⟨W.1, W.2, hm⟩
      exact not_not.mp this a ha y hy
    exact this (hsupMin ▸ Submodule.mem_top)
  obtain ⟨W₀, hW₀, hi₀W⟩ := hex
  set Λ₀ := supp W₀ with hΛ₀
  have hΛpos : 0 < Λ₀.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i₀, hi₀W⟩
  have hWU : Module.finrank k W₀ ≤ Module.finrank k (U Λ₀) :=
    Submodule.finrank_mono (hleU W₀ hW₀)
  have h2W := hbig W₀ hW₀
  have h3 : 3 ≤ Module.finrank k (U Λ₀) := by
    by_contra hlt
    have h2 : 2 ≤ 2 ^ Λ₀.ncard := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ Λ₀.ncard := Nat.pow_le_pow_right (by omega) hΛpos
    have hU2 : Module.finrank k (U Λ₀) = 2 := by
      rw [← hΛ₀] at h2W
      omega
    have hUinv : Inv ρL (U Λ₀) := by
      intro l x hx
      have : U Λ₀ ≤ (U Λ₀).comap (ρL l) := by
        refine iSup_le fun W y hy => ?_
        exact Submodule.mem_iSup_of_mem
          (p := fun X : {X // Min X ∧ supp X = Λ₀} => X.1) W (W.2.1.2.1 l y hy)
      exact this hx
    have hf := fixes_of_finrank_two hU2 (nondeg_restrict _ (hnondeg Λ₀))
      (preserves_sub hρL _ hUinv) _ (hfam.perf i₀)
    refine hi₀W fun a ha w hw => ?_
    exact (fixes_sub_iff ρL _ hUinv _).mp hf ⟨a, hJL i₀ ha⟩ ha w (hleU W₀ hW₀ hw)
  have : Finite (MulAction.orbit D Λ₀) := Subtype.finite
  have horbit : Nat.card (MulAction.orbit D Λ₀) ≤ 4 := by
    have hfin : (MulAction.orbit D Λ₀).Finite := Set.toFinite _
    have h1 := hsum hfin.toFinset
    have h2 : ∑ Λ ∈ hfin.toFinset, Module.finrank k (U Λ) =
        hfin.toFinset.card * Module.finrank k (U Λ₀) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun Λ hΛ => ?_
      obtain ⟨g, rfl⟩ := hfin.mem_toFinset.mp hΛ
      exact hUeq g Λ₀
    have h4 := Submodule.finrank_le (hfin.toFinset.sup U : Submodule k V)
    have h5' : hfin.toFinset.card * 3 ≤ 14 :=
      (Nat.mul_le_mul_left _ h3).trans (by omega)
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    omega
  have hstab : ∀ g : D, g • Λ₀ = Λ₀ := by
    intro g
    have h1 := PermBoundAux.perm_four horbit hD (MulAction.toPermHom D (MulAction.orbit D Λ₀)) g
    have h2 := Equiv.Perm.ext_iff.mp h1 ⟨Λ₀, MulAction.mem_orbit_self Λ₀⟩
    exact congrArg Subtype.val h2
  have huniv : Λ₀ = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D i₀ j
    have : j ∈ g • Λ₀ := hg ▸ Set.smul_mem_smul_set hi₀W
    rwa [hstab] at this
  have h32 : 2 ^ 5 ≤ 2 ^ Λ₀.ncard := by
    refine Nat.pow_le_pow_right (by omega) ?_
    rw [huniv, Set.ncard_univ]
    exact h5
  have hW14 := Submodule.finrank_le W₀
  rw [← hΛ₀] at h2W
  omega

/-- **Odd characteristic.** At least five perfect subgroups permuted transitively by a perfect
group of isometries act trivially on a quadratic space of dimension at most `14`. -/
theorem fixes_of_transitive [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2)
    [Finite D] (hcore : ∀ (H : Type) [Group H] [Finite H], Core k H p)
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) [MulAction.IsPretransitive D ι]
    (h5 : 5 ≤ Nat.card ι) (hconj : ∀ (g : D) (i : ι) (a : D), a ∈ J (g • i) ↔ g⁻¹ * a * g ∈ J i)
    (hperf : ∀ i, ⁅J i, J i⁆ = J i) (hnorm : ∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i)
    (hsolv : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup D))
    (n : ℕ) (hn : n ≤ 14) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k D V) (Q : QuadraticForm k V), Preserves ρ Q →
      (polarBilin Q : LinearMap.BilinForm k V).Nondegenerate → Module.finrank k V = n →
      ∀ i, Fixes ρ (J i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ Q h hQ hV
    rcases subsingleton_or_nontrivial V with hs | hnt
    · exact fun i a _ v => Subsingleton.elim _ _
    by_cases hS : ∃ S : Submodule k V, Inv ρ S ∧ S ≠ ⊥ ∧ ∀ s ∈ S, Q s = 0
    · obtain ⟨S, hSinv, hS0, hsing⟩ := hS
      obtain ⟨W, _, _, _, σ, Q', h', hQ', hdim, hfix⟩ :=
        exists_subquotient p h hQ S hSinv hsing
      have hd : 0 < Module.finrank k S :=
        Nat.pos_of_ne_zero fun h0 => hS0 (Submodule.finrank_eq_zero.mp h0)
      have hfixS : ∀ i, ∀ a ∈ J i, ∀ s ∈ S, ρ a s = s := by
        by_contra hc
        push Not at hc
        obtain ⟨i₀, a, ha, s, hs, hne⟩ := hc
        have hall : ∀ i : ι, ¬ ∀ a ∈ J i, ∀ s ∈ S, ρ a s = s := by
          intro i hfixi
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D i i₀
          refine hne ?_
          have hmem : g⁻¹ * a * g ∈ J i := (hconj g i a).mp (hg ▸ ha)
          have h1 := hfixi _ hmem _ (hSinv g⁻¹ s hs)
          have h2 := congrArg (ρ g) h1
          rw [apply_inv_apply, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
            ← map_mul] at h2
          rwa [show g * (g⁻¹ * a * g) * g⁻¹ = a by group] at h2
        have hfam := family_iSup J hperf hnorm hsolv
        let ρS : Representation k (⨆ j, J j : Subgroup D) S :=
          (subRep ρ S hSinv).comp (Subgroup.subtype _)
        have h1 := two_mul_active_le p (hcore _) hfam (Module.finrank k S) (by omega) S ρS rfl
        have h2 : active ρS (fun i => (J i).subgroupOf (⨆ j, J j)) = Set.univ := by
          refine Set.eq_univ_of_forall fun i hf => hall i fun b hb t ht => ?_
          exact congrArg Subtype.val (hf ⟨b, le_iSup J i hb⟩ hb ⟨t, ht⟩)
        rw [h2, Set.ncard_univ] at h1
        omega
      have hrec := ih (Module.finrank k W) (by omega) (by omega) W σ Q' h' hQ' rfl
      exact fun i => hfix (J i) (hperf i) (hfixS i) (hrec i)
    have hdisj : ∀ W : Submodule k V, Inv ρ W → W ⊓ perp Q W = ⊥ := by
      intro W hW
      by_contra h0
      have hint : Inv ρ (W ⊓ perp Q W) := fun g w hw =>
        ⟨hW g w hw.1, inv_perp h hW g w hw.2⟩
      refine hS ⟨W ⊓ perp Q W, hint, h0, fun s hs => ?_⟩
      have h1 : polar Q s s = 0 := hs.2 s hs.1
      have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq k p])
      rw [polar_self, nsmul_eq_mul, Nat.cast_two] at h1
      exact (mul_eq_zero.mp h1).resolve_left h2
    by_cases hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤
    · intro i
      by_contra hi
      exact false_of_irreducible p hcore hD h5 hconj hperf hnorm hsolv ρ Q h hQ (by omega)
        hirr i hi
    push Not at hirr
    obtain ⟨W, hW, hW0, hW1⟩ := hirr
    have hPinv := inv_perp h hW
    have hcompl : IsCompl W (perp Q W) :=
      (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (polar_isRefl Q)).mpr
        (disjoint_iff.mpr (hdisj W hW))
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hWpos : 0 < Module.finrank k W :=
      Nat.pos_of_ne_zero fun h0 => hW0 (Submodule.finrank_eq_zero.mp h0)
    have hWlt : Module.finrank k W < Module.finrank k V := Submodule.finrank_lt hW1
    have hdisP : Disjoint (perp Q W) (perp Q (perp Q W)) := by
      rw [show perp Q (perp Q W) = W from
        LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) W]
      exact hcompl.disjoint.symm
    have h1 := ih (Module.finrank k W) (by omega) (by omega) W (subRep ρ W hW)
      (Q.comp W.subtype) (preserves_sub h W hW) (nondeg_restrict W hcompl.disjoint) rfl
    have h2 := ih (Module.finrank k (perp Q W)) (by omega) (by omega) (perp Q W)
      (subRep ρ _ hPinv) (Q.comp (perp Q W).subtype) (preserves_sub h _ hPinv)
      (nondeg_restrict _ hdisP) rfl
    exact fun i => fixes_of_isCompl ρ (J i) W _ hcompl
      ((fixes_sub_iff ρ W hW _).mp (h1 i)) ((fixes_sub_iff ρ _ hPinv _).mp (h2 i))

end OrthoAux

end CosetCSP
