/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Lifting
import CosetCSP.Proofs.SolvableBase
import CosetCSP.Proofs.SemisimpleModules
import CosetCSP.Proofs.CoboundaryMod
import CosetCSP.Proofs.MinimalNormal
import CosetCSP.Proofs.Tagging
import CosetCSP.Proofs.ExactLift
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.CocycleExact
import CosetCSP.Proofs.GroupRows
import CosetCSP.Proofs.Fixpoint

/-!
# Solvable groups: adjoining a group with a non-central minimal normal subgroup

Let `G` be a finite family of finite solvable groups, closed under subgroups and solved by `Coh_k`
at every arity, and let `Γ` be a finite solvable group whose proper subgroups lie in the family,
with a non-central abelian minimal normal subgroup `N` of exponent `p` such that `Γ / N` lies in
the family. Then the family together with `Γ` is again solved by `Coh_k` at every arity.

The instance is tagged, brought into standard shifted form, and the class `c*` is shown to lie in
the last term of the chain of the cocycle, by testing it against every maximal invariant submodule
above that term.
-/

open scoped Pointwise

namespace CosetCSP

namespace NoncentralAssembly

/-! ## Membership in the class of the family -/

section FamilyClass

variable {ι : Type} (G : ι → Type) [∀ i, Group (G i)]

/-- A group isomorphic to a group of the class of the family lies in that class. -/
theorem familyClass_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : familyClass G B) : familyClass G A := by
  obtain ⟨i, ⟨f⟩⟩ := h
  exact ⟨i, ⟨e.trans f⟩⟩

/-- If the family is closed under subgroups, a group that embeds in a group of the class lies in
the class. -/
theorem familyClass_of_injective
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    {A B : Type} [Group A] [Group B] (f : A →* B) (hf : Function.Injective f)
    (hB : familyClass G B) : familyClass G A := by
  obtain ⟨i, ⟨φ⟩⟩ := hB
  have hf' : Function.Injective (φ.toMonoidHom.comp f) := φ.injective.comp hf
  obtain ⟨j, ⟨ψ⟩⟩ := hsub i (φ.toMonoidHom.comp f).range
  exact ⟨j, ⟨(MonoidHom.ofInjective hf').trans ψ⟩⟩

end FamilyClass

/-! ## The tagged subgroups -/

section Tagged

variable {Kx Γ : Type} [Group Kx] [Group Γ] (N : Subgroup Γ)

/-- A subgroup that is trivial, or corresponds to an abelian `N` under an isomorphism, is
abelian. -/
theorem tagged_comm (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (Z : Subgroup Kx)
    (h : Z = ⊥ ∨ ∃ ψ : Kx ≃* Γ, Z = N.comap ψ.toMonoidHom) :
    ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := by
  rcases h with rfl | ⟨ψ, rfl⟩
  · intro a ha b _
    rw [Subgroup.mem_bot] at ha
    rw [ha, one_mul, mul_one]
  · intro a ha b hb
    apply ψ.injective
    rw [map_mul, map_mul]
    exact hcomm _ ha _ hb

/-- A subgroup that is trivial, or corresponds to an `N` of exponent `p` under an isomorphism, has
exponent `p`. -/
theorem tagged_pow (p : ℕ) (hp : ∀ a ∈ N, a ^ p = 1) (Z : Subgroup Kx)
    (h : Z = ⊥ ∨ ∃ ψ : Kx ≃* Γ, Z = N.comap ψ.toMonoidHom) :
    ∀ a ∈ Z, a ^ p = 1 := by
  rcases h with rfl | ⟨ψ, rfl⟩
  · intro a ha
    rw [Subgroup.mem_bot] at ha
    rw [ha, one_pow]
  · intro a ha
    apply ψ.injective
    rw [map_pow, map_one]
    exact hp _ ha

/-- The quotient of a tagged domain group by its tagged subgroup lies in the class of the
family. -/
theorem tagged_quotient_mem {ι : Type} (G : ι → Type) [∀ i, Group (G i)] [N.Normal]
    (hquot : familyClass G (Γ ⧸ N)) (Z : Subgroup Kx) [Z.Normal]
    (h : (Z = ⊥ ∧ familyClass G Kx) ∨ ∃ ψ : Kx ≃* Γ, Z = N.comap ψ.toMonoidHom) :
    familyClass G (Kx ⧸ Z) := by
  rcases h with ⟨hZ, hK⟩ | ⟨ψ, hZ⟩
  · exact familyClass_of_mulEquiv G
      ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot) hK
  · have hmap : Z.map ψ.toMonoidHom = N := by
      rw [hZ]
      exact Subgroup.map_comap_eq_self_of_surjective ψ.surjective N
    exact familyClass_of_mulEquiv G (QuotientGroup.congr Z N ψ hmap) hquot

end Tagged

/-! ## One variable of the normalized instance -/

/-- The two kinds of variables after the normalization. Either the abelian subgroup is trivial, or
the new domain group is isomorphic to `Γ` with the kernel of the quotient map corresponding to
`N`. -/
theorem split_variable {Kd Kx Qx A Γ β : Type} [Group Kd] [Group Kx] [Group Qx]
    [AddCommGroup A] [Group Γ] (N : Subgroup Γ) (Z : Subgroup Kx) [Z.Normal]
    (κ : Kd →* Kx) (hκ : Function.Injective κ) (π : Kd →* Qx) (hπ : Function.Surjective π)
    (i : Multiplicative A →* Kd) (hi : Function.Injective i) (hrange : i.range = π.ker)
    (f : Qx →* Kx ⧸ Z) (hf : ∀ y, QuotientGroup.mk' Z (κ y) = f (π y))
    (hZr : (κ.comp i).range = Z) (g : Kx) (T : Set β) (v : β → Kx)
    (hfr : ∀ q, q ∈ f.range ↔ ∃ t ∈ T, QuotientGroup.mk' Z (v t) = QuotientGroup.mk' Z g * q)
    (htag : Z = ⊥ ∨ ∃ ψ : Kx ≃* Γ, Z = N.comap ψ.toMonoidHom ∧
      ∀ γ : Γ, ∃ t ∈ T, ∃ n ∈ N, ψ (v t) = γ * n) :
    Subsingleton A ∨ ∃ θ : Kd ≃* Γ, ∀ y, θ y ∈ N ↔ π y = 1 := by
  rcases htag with hbot | ⟨ψ, hZ, hcover⟩
  · left
    have h0 : ∀ a : A, a = 0 := by
      intro a
      have h1 : κ (i (Multiplicative.ofAdd a)) ∈ Z :=
        hZr ▸ ⟨Multiplicative.ofAdd a, rfl⟩
      rw [hbot, Subgroup.mem_bot] at h1
      have h2 : i (Multiplicative.ofAdd a) = 1 := hκ (h1.trans (map_one κ).symm)
      have h3 : Multiplicative.ofAdd a = 1 := hi (h2.trans (map_one i).symm)
      exact ofAdd_eq_one.mp h3
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  · right
    have hfs : Function.Surjective f := by
      intro q
      obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective Z (QuotientGroup.mk' Z g * q)
      obtain ⟨t, ht, n, hn, htn⟩ := hcover (ψ h)
      refine (hfr q).mpr ⟨t, ht, ?_⟩
      have hv : v t = h * ψ.symm n := by
        apply ψ.injective
        rw [map_mul, MulEquiv.apply_symm_apply, htn]
      have hmem : ψ.symm n ∈ Z := by
        rw [hZ]
        change ψ (ψ.symm n) ∈ N
        rwa [MulEquiv.apply_symm_apply]
      have h1 : QuotientGroup.mk' Z (ψ.symm n) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      rw [← hh, hv, map_mul, h1, mul_one]
    have hκs : Function.Surjective κ := by
      intro y
      obtain ⟨q, hq⟩ := hfs (QuotientGroup.mk' Z y)
      obtain ⟨y', rfl⟩ := hπ q
      have h1 : (κ y')⁻¹ * y ∈ Z := QuotientGroup.eq.mp ((hf y').trans hq)
      rw [← hZr] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨y' * i a, ?_⟩
      have ha' : κ (i a) = (κ y')⁻¹ * y := ha
      rw [map_mul, ha', mul_inv_cancel_left]
    refine ⟨(MulEquiv.ofBijective κ ⟨hκ, hκs⟩).trans ψ, fun y => ?_⟩
    change ψ (κ y) ∈ N ↔ π y = 1
    have h1 : ψ (κ y) ∈ N ↔ κ y ∈ Z := by
      rw [hZ]
      rfl
    have h2 : κ y ∈ Z ↔ y ∈ i.range := by
      constructor
      · intro h
        rw [← hZr] at h
        obtain ⟨a, ha⟩ := h
        exact ⟨a, hκ ha⟩
      · rintro ⟨a, rfl⟩
        exact hZr ▸ ⟨a, rfl⟩
    rw [h1, h2, hrange, MonoidHom.mem_ker]

/-! ## A variable whose domain group is a copy of `Γ` -/

section Full

variable {p : ℕ} {D : ShiftedForm p} {Γ : Type} [Group Γ] {N : Subgroup Γ} {x : D.J.X}
  (θ : D.J.K x ≃* Γ) (hθ : ∀ y, θ y ∈ N ↔ D.π x y = 1)
include hθ

/-- The elements of the abelian subgroup of the variable correspond to elements of `N`. -/
theorem full_mem (a : D.A x) : θ (D.ι x (Multiplicative.ofAdd a)) ∈ N := by
  refine (hθ _).mpr ?_
  have h : D.ι x (Multiplicative.ofAdd a) ∈ (D.π x).ker := by
    rw [← D.range_ι]
    exact ⟨_, rfl⟩
  exact h

/-- Every element of `N` comes from the abelian subgroup of the variable. -/
theorem full_exists {n : Γ} (hn : n ∈ N) :
    ∃ a : D.A x, θ (D.ι x (Multiplicative.ofAdd a)) = n := by
  have h : θ.symm n ∈ (D.π x).ker := by
    refine (hθ _).mp ?_
    rwa [MulEquiv.apply_symm_apply]
  rw [← D.range_ι] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a.toAdd, ?_⟩
  change θ (D.ι x a) = n
  rw [ha, MulEquiv.apply_symm_apply]

omit hθ in
/-- The map from the abelian subgroup of the variable to `Γ` is injective. -/
theorem full_injective {a b : D.A x}
    (h : θ (D.ι x (Multiplicative.ofAdd a)) = θ (D.ι x (Multiplicative.ofAdd b))) : a = b :=
  Multiplicative.ofAdd.injective (D.ι_injective x (θ.injective h))

/-- If `N` is a minimal normal subgroup, the abelian group of such a variable is an irreducible
module of the quotient group. -/
theorem full_irreducible
    (hmin : ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N)
    (U' : Submodule (ZMod p) (D.A x)) (hU' : ∀ q : D.Q x, ∀ u ∈ U', q • u ∈ U') :
    U' = ⊥ ∨ U' = ⊤ := by
  let N' : Subgroup Γ :=
    { carrier := {m | ∃ u ∈ U', θ (D.ι x (Multiplicative.ofAdd u)) = m}
      one_mem' := ⟨0, zero_mem _, by rw [ofAdd_zero, map_one, map_one]⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, by rw [ofAdd_add, map_mul, map_mul]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨-a, neg_mem ha, by rw [ofAdd_neg, map_inv, map_inv]⟩ }
  have hnormal : N'.Normal := by
    refine ⟨fun n hn γ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hn
    refine ⟨D.π x (θ.symm γ) • a, hU' _ _ ha, ?_⟩
    rw [D.ι_smul, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  have hle : N' ≤ N := by
    rintro _ ⟨a, _, rfl⟩
    exact full_mem θ hθ a
  rcases hmin N' hnormal hle with h | h
  · left
    refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
    have h1 : θ (D.ι x (Multiplicative.ofAdd a)) ∈ N' := ⟨a, ha, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    refine full_injective θ (h1.trans ?_)
    rw [ofAdd_zero, map_one, map_one]
  · right
    refine eq_top_iff.mpr fun a _ => ?_
    have h1 : θ (D.ι x (Multiplicative.ofAdd a)) ∈ N' := by
      rw [h]
      exact full_mem θ hθ a
    obtain ⟨b, hb, e⟩ := h1
    rwa [← full_injective θ e]

/-- For an abelian `N`, the projection of `H̄` to such a variable induces a surjection onto the
quotient of `Γ` by the centralizer of `N`, whose kernel consists of the elements that act
trivially on the abelian group of the variable. -/
theorem full_actionHom [N.Normal] (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ∃ φ : D.Hbar →* Γ ⧸ Subgroup.centralizer (N : Set Γ), Function.Surjective φ ∧
      ∀ h : D.Hbar, φ h = 1 ↔ ∀ a : D.A x, (h : ∀ x, D.Q x) x • a = a := by
  let ρ : D.J.K x →* Γ ⧸ Subgroup.centralizer (N : Set Γ) :=
    (QuotientGroup.mk' (Subgroup.centralizer (N : Set Γ))).comp θ.toMonoidHom
  have hNC : N ≤ Subgroup.centralizer (N : Set Γ) := fun n hn =>
    Subgroup.mem_centralizer_iff.mpr fun m hm => hcomm m hm n hn
  have hker : (D.π x).ker ≤ ρ.ker := fun y hy =>
    (QuotientGroup.eq_one_iff _).mpr (hNC ((hθ y).mpr hy))
  let l : D.Q x →* Γ ⧸ Subgroup.centralizer (N : Set Γ) :=
    (D.π x).liftOfSurjective (D.π_surjective x) ⟨ρ, hker⟩
  have hl : ∀ y, l (D.π x y) = ρ y := fun y =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y
  refine ⟨l.comp ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype), ?_, fun h => ?_⟩
  · intro c
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective _ c
    obtain ⟨h, hh⟩ := D.Hbar_surjective x (D.π x (θ.symm γ))
    refine ⟨h, ?_⟩
    have hh' : (h : ∀ x, D.Q x) x = D.π x (θ.symm γ) := hh
    change l ((h : ∀ x, D.Q x) x) = _
    rw [hh', hl]
    change QuotientGroup.mk' _ (θ (θ.symm γ)) = _
    rw [MulEquiv.apply_symm_apply]
  · obtain ⟨y, hy⟩ := D.π_surjective x ((h : ∀ x, D.Q x) x)
    change l ((h : ∀ x, D.Q x) x) = 1 ↔ _
    rw [← hy, hl]
    change ((θ y : Γ) : Γ ⧸ Subgroup.centralizer (N : Set Γ)) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hc a
      have h1 := hc _ (full_mem θ hθ a)
      refine full_injective θ ?_
      rw [D.ι_smul, map_mul, map_mul, map_inv, ← h1, mul_inv_cancel_right]
    · intro hfix n hn
      obtain ⟨a, rfl⟩ := full_exists θ hθ hn
      have h1 := D.ι_smul x y a
      rw [hfix a] at h1
      have h2 := congrArg θ h1
      rw [map_mul, map_mul, map_inv] at h2
      nth_rewrite 1 [h2]
      rw [inv_mul_cancel_right]

end Full

/-! ## The module `V_cok` -/

section Module

variable {p : ℕ} {D : ShiftedForm p} {Γ : Type} [Group Γ] {N : Subgroup Γ}
  (hmin : ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N)
  (hsplit : ∀ x : D.J.X, Subsingleton (D.A x) ∨
    ∃ θ : D.J.K x ≃* Γ, ∀ y, θ y ∈ N ↔ D.π x y = 1)
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
include hmin hsplit

/-- Every abelian group of a variable is zero or an irreducible module of the quotient group. -/
theorem split_irreducible (x : D.J.X) (U' : Submodule (ZMod p) (D.A x))
    (hU' : ∀ q : D.Q x, ∀ u ∈ U', q • u ∈ U') : U' = ⊥ ∨ U' = ⊤ := by
  rcases hsplit x with hs | ⟨θ, hθ⟩
  · left
    refine (Submodule.eq_bot_iff _).mpr fun a _ => ?_
    exact Subsingleton.elim _ _
  · exact full_irreducible θ hθ hmin U' hU'

/-- The module `V_cok` is semisimple above every invariant submodule. -/
theorem semisimple (M : D.CokModel V) [Finite V] (U : Submodule (ZMod p) V)
    (hU : IsInvariant D.Hbar U) : IsSemisimpleAbove D.Hbar U := by
  refine isSemisimpleAbove_of_iSup_simple (H := D.Hbar) (p := p)
    (fun i : Σ c : D.J.C, D.J.scope c => LinearMap.range (ShiftedForm.componentMap M i.1 i.2))
    ?_ ?_ (ShiftedForm.iSup_range_componentMap M) U hU
  · rintro i h _ ⟨a, rfl⟩
    exact ⟨_, ShiftedForm.componentMap_smul M i.1 i.2 h a⟩
  · intro i W hW hle
    have hinv : ∀ q : D.Q i.2.1, ∀ u ∈ W.comap (ShiftedForm.componentMap M i.1 i.2),
        q • u ∈ W.comap (ShiftedForm.componentMap M i.1 i.2) := by
      intro q u hu
      obtain ⟨h, hh⟩ := D.Hbar_surjective i.2.1 q
      have hh' : (h : ∀ x, D.Q x) i.2.1 = q := hh
      change ShiftedForm.componentMap M i.1 i.2 (q • u) ∈ W
      rw [← hh', ShiftedForm.componentMap_smul]
      exact hW h _ hu
    rcases split_irreducible hmin hsplit i.2.1 _ hinv with h0 | h1
    · left
      refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
      obtain ⟨a, rfl⟩ := hle hw
      have ha : a ∈ W.comap (ShiftedForm.componentMap M i.1 i.2) := hw
      rw [h0, Submodule.mem_bot] at ha
      rw [ha, map_zero]
    · right
      refine le_antisymm hle ?_
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ W.comap (ShiftedForm.componentMap M i.1 i.2) := by
        rw [h1]
        exact Submodule.mem_top
      exact ha

/-- For a maximal invariant submodule `W` there is a variable whose trivial coordinate forces a
trivial action on `V / W`, and the action of `H̄` on `V / W` has the quotient of `Γ` by the
centralizer of `N` as its image. -/
theorem exists_support_hom [Fact p.Prime] [N.Normal]
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (M : D.CokModel V)
    (W : Submodule (ZMod p) V) (hW : IsMaximalInvariant D.Hbar W) :
    ∃ x₁ : D.J.X,
      (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) ∧
      ∃ φ : D.Hbar →* Γ ⧸ Subgroup.centralizer (N : Set Γ), Function.Surjective φ ∧
        ∀ h : D.Hbar, φ h = 1 ↔ ∀ v : V, h • v - v ∈ W := by
  obtain ⟨⟨x₁, hx₁⟩, htriv, -⟩ := prop_2_5_3_proved p D V M ⊤ W
    (fun _ _ _ => Submodule.mem_top) hW.1 le_top hW.2.1 (fun W' hW' hle _ => hW.2.2 W' hW' hle)
  refine ⟨x₁, fun h hh v => htriv x₁ hx₁ h hh v Submodule.mem_top, ?_⟩
  obtain ⟨U₁, U₂, f, _, h1inv, h2inv, hf1, hfW, hfsurj, hfeq⟩ := hx₁
  obtain ⟨w0, hw0⟩ : ∃ w : (⊤ : Submodule (ZMod p) V), f w ∉ U₂ := by
    obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hW.2.1)
    exact ⟨⟨v, Submodule.mem_top⟩, fun h => hv ((hfW _).mp h)⟩
  have hnt : ¬ Subsingleton (D.A x₁) := fun _ =>
    hw0 (by
      rw [Subsingleton.elim (f w0) 0]
      exact zero_mem _)
  obtain ⟨θ, hθ⟩ := (hsplit x₁).resolve_left hnt
  have hU₂ : U₂ = ⊥ :=
    (full_irreducible θ hθ hmin U₂ h2inv).resolve_right fun h => hw0 (h ▸ Submodule.mem_top)
  have hU₁ : U₁ = ⊤ :=
    (full_irreducible θ hθ hmin U₁ h1inv).resolve_left fun h => hw0 (by
      have h0 := hf1 w0
      rw [h, Submodule.mem_bot] at h0
      rw [h0]
      exact zero_mem _)
  obtain ⟨φ, hφ, hker⟩ := full_actionHom θ hθ hcomm
  refine ⟨φ, hφ, fun h => (hker h).trans ?_⟩
  have hmem : ∀ w : (⊤ : Submodule (ZMod p) V), (w : V) ∈ W ↔ f w = 0 := fun w => by
    rw [← hfW w, hU₂, Submodule.mem_bot]
  have hact : ∀ w : (⊤ : Submodule (ZMod p) V),
      f ⟨h • (w : V), Submodule.mem_top⟩ = (h : ∀ x, D.Q x) x₁ • f w := by
    intro w
    have h0 := hfeq h w ⟨h • (w : V), Submodule.mem_top⟩ rfl
    rw [hU₂, Submodule.mem_bot, sub_eq_zero] at h0
    exact h0
  have hdiff : ∀ w : (⊤ : Submodule (ZMod p) V),
      h • (w : V) - (w : V) ∈ W ↔ (h : ∀ x, D.Q x) x₁ • f w = f w := by
    intro w
    have h0 := hmem (⟨h • (w : V), Submodule.mem_top⟩ - w)
    rw [map_sub, hact w, sub_eq_zero] at h0
    exact h0
  constructor
  · intro hfix v
    exact (hdiff ⟨v, Submodule.mem_top⟩).mpr (hfix _)
  · intro hv a
    have ha : a ∈ U₁ := by
      rw [hU₁]
      exact Submodule.mem_top
    obtain ⟨w, hw⟩ := hfsurj a ha
    rw [hU₂, Submodule.mem_bot, sub_eq_zero] at hw
    rw [← hw]
    exact (hdiff w).mp (hv w)

end Module

/-! ## The normalized instance has a solution -/

/-- An instance in standard shifted form whose variables are of the two kinds has a solution, as
soon as `c*` lies in every invariant submodule that satisfies the vanishing criterion at some
variable. -/
theorem shifted_sol_nonempty (p : ℕ) [Fact p.Prime] (D : ShiftedForm p)
    (hvanish : ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
      (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
      ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
      ∀ x₁ : D.J.X,
        (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) →
        (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
        D.cstar M ∈ W)
    [∀ x, Finite (D.Q x)]
    {Γ : Type} [Group Γ] [Finite Γ] [Group.IsSolvable Γ] (N : Subgroup Γ) [N.Normal]
    (hN : N ≠ ⊥) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hp : ∀ a ∈ N, a ^ p = 1)
    (hmin : ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N)
    (hnc : ¬ N ≤ Subgroup.center Γ)
    (hsplit : ∀ x : D.J.X, Subsingleton (D.A x) ∨
      ∃ θ : D.J.K x ≃* Γ, ∀ y, θ y ∈ N ↔ D.π x y = 1) :
    D.J.Sol.Nonempty := by
  obtain ⟨V, _, _, _, ⟨M⟩⟩ := prop_2_5_2_cokModel_exists_proved p D
  obtain ⟨Φ, hΦ, hΦc, hsol⟩ := prop_2_5_2_proved p D V M
  have : Finite V := ShiftedForm.finite_of_cokModel M
  have : SMulCommClass D.Hbar (ZMod p) V :=
    ⟨fun h z v => ZMod.map_smul (DistribSMul.toAddMonoidHom V h) z v⟩
  obtain ⟨_, Nst, U, -, -, -, -, hUinv, -, hUrange, hΦN, hNmem⟩ := lem_3_4_3_proved p Φ hΦc
  suffices hc : D.cstar M ∈ U from hsol.mpr (hUrange hc)
  have hss : IsSemisimpleAbove D.Hbar U := semisimple hmin hsplit M U hUinv
  have hdesc : ∀ g n : D.Hbar, (∀ v : V, n • v - v ∈ U) → Φ (g * n) - Φ g ∈ U :=
    fun g n hn => hΦN g n (hNmem n hn)
  obtain ⟨_, hcore⟩ := pCore_quotient_centralizer p Γ N hN hcomm hp hmin hnc
  obtain ⟨w, hw⟩ := exists_coboundary_mod p Φ hΦc U hUinv hss hdesc
    (Γ ⧸ Subgroup.centralizer (N : Set Γ)) hcore
    (fun W hW _ => (exists_support_hom hmin hsplit hcomm M W hW).choose_spec.2)
  refine mem_of_forall_isMaximalInvariant (H := D.Hbar) U hUinv hss _ fun W hW hUW => ?_
  obtain ⟨x₁, htriv, -⟩ := exists_support_hom hmin hsplit hcomm M W hW
  refine hvanish V M Φ hΦ W hW.1 x₁ htriv fun h hh => ?_
  have h1 := W.add_mem (hUW (hw h)) (htriv h hh w)
  rwa [sub_add_cancel] at h1

end NoncentralAssembly

open NoncentralAssembly in
/-- Adjoining to a solved family of finite solvable groups a group `Γ` with a non-central abelian
minimal normal subgroup `N` of exponent `p`, whose proper subgroups and whose quotient by `N` lie
in the family, gives a class that `Coh_k` solves at every arity. -/
theorem solves_adjoin_noncentral {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ]
    (hsubΓ : ∀ H : Subgroup Γ, H ≠ ⊤ → familyClass G H)
    (N : Subgroup Γ) [N.Normal] (hN : N ≠ ⊥) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hp : ∀ a ∈ N, a ^ p = 1)
    (hmin : ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N)
    (hnc : ¬ N ≤ Subgroup.center Γ) (hquot : familyClass G (Γ ⧸ N)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k₀, hk₀⟩ := hsolve r hr
  obtain ⟨k₁, hk₁⟩ := lem_3_3_proved p G hsub hsolve r hr
  have hrk : r ≤ max k₁ (k₀ + r) := le_trans (Nat.le_add_left r k₀) (le_max_right _ _)
  refine ⟨max k₁ (k₀ + r), hrk, fun J hJ hover harity hacc => ?_⟩
  -- tagging
  have hiso : ∀ (K K' : Type) [Group K] [Group K'], familyClass G K → Nonempty (K ≃* K') →
      familyClass G K' := by
    intro K K' _ _ hK hKK'
    obtain ⟨f⟩ := hKK'
    exact familyClass_of_mulEquiv G f.symm hK
  obtain ⟨J', Z, hZn, hcoset', harity', hacc', hsol', htag⟩ :=
    exists_tagged (familyClass G) hiso Γ N hsubΓ J hJ hover r _ harity hr hrk hacc
  refine hsol' ?_
  -- the exact lift of the quotient
  have := hZn
  have : ∀ x, Fintype (J'.K x ⧸ Z x) := fun x => Fintype.ofFinite _
  have : ∀ x, DecidableEq (J'.K x ⧸ Z x) := fun x => Classical.decEq _
  have htag' : ∀ x, (Z x = ⊥ ∧ familyClass G (J'.K x)) ∨
      ∃ ψ : J'.K x ≃* Γ, Z x = N.comap ψ.toMonoidHom :=
    fun x => (htag x).imp_right fun ⟨ψ, h, _⟩ => ⟨ψ, h⟩
  have hZq : ∀ x, familyClass G (J'.K x ⧸ Z x) :=
    fun x => tagged_quotient_mem N G hquot (Z x) (htag' x)
  have hlift := exactLift_quot (familyClass G) r k₀ _ hr hk₀ (le_max_right k₁ _) J' hcoset'
    harity' hacc' Z hZq
  -- the normalization
  obtain ⟨D, _, _, S, e, κ, g, hDar, hS, -, hSne, hrel, hscope, hHbar, hiff, -, -, -, hvar⟩ :=
    prop_2_5_2_normalization_proved p J' hcoset' r _ harity' hr hrk hacc' Z
      (fun x => tagged_comm N hcomm (Z x) ((htag' x).imp_left And.left))
      (fun x => tagged_pow N p hp (Z x) ((htag' x).imp_left And.left)) hlift
  refine hiff.mp ?_
  have hQ : ∀ x, familyClass G (D.Q x) := fun x => by
    obtain ⟨-, f, hf, -⟩ := hvar x
    exact familyClass_of_injective G hsub f hf (hZq (e x))
  have hsplit : ∀ x : D.J.X, Subsingleton (D.A x) ∨
      ∃ θ : D.J.K x ≃* Γ, ∀ y, θ y ∈ N ↔ D.π x y = 1 := fun x => by
    obtain ⟨hκ, f, -, hfκ, hZr, hfr⟩ := hvar x
    exact split_variable N (Z (e x)) (κ x) hκ (D.π x) (D.π_surjective x) (D.ι x)
      (D.ι_injective x) (D.range_ι x) f hfκ hZr (g (e x)) (J'.cohFixpoint _ {e x})
      (fun t => t ⟨e x, Finset.mem_singleton_self (e x)⟩) hfr ((htag (e x)).imp_left And.left)
  have hcosS : ∀ U : Finset D.J.X, U.card ≤ r →
      ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U)) := by
    intro U hU
    obtain ⟨c, rfl⟩ := hscope U hU
    exact ⟨D.Hc c, _, (hrel c).symm.trans (D.rel_eq c)⟩
  exact shifted_sol_nonempty p D
    (hk₁ _ (le_max_left _ _) D hDar hQ S hS hSne hrel hcosS hHbar)
    N hN hcomm hp hmin hnc hsplit

end CosetCSP
