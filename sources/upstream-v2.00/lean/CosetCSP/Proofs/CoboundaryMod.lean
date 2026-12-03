/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Groups
import CosetCSP.Proofs.SolvableBase
import CosetCSP.Proofs.GroupRows

/-!
# A cocycle is a coboundary modulo an invariant submodule

A finite group `H` acts on a finite module `V` over the field with `p` elements, the quotient
`V / U` is semisimple, and `H` acts on every simple quotient of `V` above `U` through a fixed
solvable group `A` with `O_p(A) = 1`. Then every 1-cocycle that descends modulo `U` to the action
on `V / U` is a coboundary modulo `U`.
-/

namespace CosetCSP

namespace CoboundaryModAux

section Invariant

variable {H V : Type} [Group H] {p : ℕ} [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction H V]

/-- An intersection of finitely many invariant submodules is invariant. -/
theorem isInvariant_finset_inf (S : Finset (Submodule (ZMod p) V))
    (hS : ∀ W ∈ S, IsInvariant H W) : IsInvariant H (S.inf id) := by
  intro h w hw
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, id] at hw ⊢
  exact fun W hW => hS W hW h w (hw W hW)

/-- The sum of two invariant submodules is invariant. -/
theorem isInvariant_sup {W₁ W₂ : Submodule (ZMod p) V} (h₁ : IsInvariant H W₁)
    (h₂ : IsInvariant H W₂) : IsInvariant H (W₁ ⊔ W₂) := by
  intro h w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [smul_add]
  exact Submodule.add_mem_sup (h₁ h a ha) (h₂ h b hb)

variable [Finite V]

/-- A proper invariant submodule of a finite module lies in a maximal one. -/
theorem exists_isMaximalInvariant_ge {W : Submodule (ZMod p) V} (hW : IsInvariant H W)
    (hne : W ≠ ⊤) : ∃ M : Submodule (ZMod p) V, IsMaximalInvariant H M ∧ W ≤ M := by
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun M : Submodule (ZMod p) V => (M : Set V)) SetLike.coe_injective
  obtain ⟨M, ⟨hM, hWM, hMtop⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule (ZMod p) V)).has_min
      {M | IsInvariant H M ∧ W ≤ M ∧ M ≠ ⊤} ⟨W, hW, le_rfl, hne⟩
  refine ⟨M, ⟨hM, hMtop, fun M' hM' hle => ?_⟩, hWM⟩
  by_cases htop : M' = ⊤
  · exact Or.inr htop
  · rcases hle.lt_or_eq with hlt | heq
    · exact absurd hlt (hmax M' ⟨hM', hWM.trans hle, htop⟩)
    · exact Or.inl heq.symm

/-- If `V / U` is semisimple then `U` is an intersection of finitely many maximal invariant
submodules. -/
theorem exists_finset_inf_eq {U : Submodule (ZMod p) V} (hss : IsSemisimpleAbove H U) :
    ∃ S : Finset (Submodule (ZMod p) V),
      (∀ W ∈ S, IsMaximalInvariant H W ∧ U ≤ W) ∧ S.inf id = U := by
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun M : Submodule (ZMod p) V => (M : Set V)) SetLike.coe_injective
  have hfin : {W : Submodule (ZMod p) V | IsMaximalInvariant H W ∧ U ≤ W}.Finite :=
    Set.toFinite _
  have hmem : ∀ W, W ∈ hfin.toFinset ↔ IsMaximalInvariant H W ∧ U ≤ W := fun W => by
    simp
  refine ⟨hfin.toFinset, fun W hW => (hmem W).mp hW, ?_⟩
  have hUR : U ≤ hfin.toFinset.inf id := Finset.le_inf fun W hW => ((hmem W).mp hW).2
  have hRinv : IsInvariant H (hfin.toFinset.inf id) :=
    isInvariant_finset_inf _ fun W hW => ((hmem W).mp hW).1.1
  obtain ⟨R', hR'inv, hUR', hinf, hsup⟩ := hss _ hRinv hUR
  have htop : R' = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hR'M⟩ := exists_isMaximalInvariant_ge hR'inv hne
    have hRM : hfin.toFinset.inf id ≤ M :=
      Finset.inf_le (f := id) ((hmem M).mpr ⟨hM, hUR'.trans hR'M⟩)
    have h1 := sup_le hRM hR'M
    rw [hsup, top_le_iff] at h1
    exact hM.2.1 h1
  rwa [htop, inf_top_eq] at hinf

/-- If `V / U` is semisimple then `U` is the intersection of a finite independent family of
maximal invariant submodules: for each member `W` and each vector `x` there is a vector congruent
to `x` modulo `W` that lies in all the other members. -/
theorem exists_independent_family {U : Submodule (ZMod p) V} (hss : IsSemisimpleAbove H U) :
    ∃ S : Finset (Submodule (ZMod p) V),
      (∀ W ∈ S, IsMaximalInvariant H W ∧ U ≤ W) ∧ S.inf id = U ∧
        ∀ W ∈ S, ∀ x : V, ∃ m : V, m - x ∈ W ∧ ∀ M ∈ S, M ≠ W → m ∈ M := by
  classical
  obtain ⟨S, ⟨hS, hinf⟩, hmin⟩ :=
    (wellFounded_lt (α := Finset (Submodule (ZMod p) V))).has_min
      {S | (∀ W ∈ S, IsMaximalInvariant H W ∧ U ≤ W) ∧ S.inf id = U}
      (exists_finset_inf_eq hss)
  refine ⟨S, hS, hinf, fun W hW x => ?_⟩
  have hrest : ∀ M ∈ S.erase W, IsMaximalInvariant H M ∧ U ≤ M := fun M hM =>
    hS M (Finset.mem_of_mem_erase hM)
  have hsum : IsInvariant H (W ⊔ (S.erase W).inf id) :=
    isInvariant_sup (hS W hW).1.1 (isInvariant_finset_inf _ fun M hM => (hrest M hM).1.1)
  have htop : W ⊔ (S.erase W).inf id = ⊤ := by
    refine ((hS W hW).1.2.2 _ hsum le_sup_left).resolve_left fun heq => ?_
    have hle : (S.erase W).inf id ≤ W := le_sup_right.trans heq.le
    have hsplit : S.inf id = W ⊓ (S.erase W).inf id := by
      conv_lhs => rw [← Finset.insert_erase hW]
      rw [Finset.inf_insert, id]
    rw [hinf, inf_eq_right.mpr hle] at hsplit
    exact hmin (S.erase W) ⟨hrest, hsplit.symm⟩ (Finset.erase_ssubset hW)
  have hx : x ∈ W ⊔ (S.erase W).inf id := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨m, ?_, fun M hM hne => ?_⟩
  · rw [sub_add_cancel_right]
    exact neg_mem ha
  · exact Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne, hM⟩) hm

end Invariant

section QuotientAction

variable {H A V : Type} [Group H] [Group A] (p : ℕ) [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction H V] {W : Submodule (ZMod p) V}

/-- The linear map induced by an element of `H` on the quotient by an invariant submodule. -/
def actQuot (hW : IsInvariant H W) (h : H) : (V ⧸ W) →ₗ[ZMod p] (V ⧸ W) :=
  W.mapQ W ((DistribSMul.toAddMonoidHom V h).toZModLinearMap p) fun w hw => hW h w hw

/-- Two elements with the same image under a homomorphism whose kernel acts trivially modulo `W`
act in the same way modulo `W`. -/
theorem mk_smul_eq_of_map_eq (hW : IsInvariant H W) (φ : H →* A)
    (hker : ∀ n : H, φ n = 1 → ∀ v : V, n • v - v ∈ W) {g h : H} (e : φ g = φ h) (v : V) :
    (Submodule.Quotient.mk (g • v) : V ⧸ W) = Submodule.Quotient.mk (h • v) := by
  rw [Submodule.Quotient.eq]
  have hn : φ (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h1 := hW h _ (hker _ hn v)
  rwa [smul_sub, smul_smul, mul_inv_cancel_left] at h1

/-- A chosen preimage of `φ h` acts on `V / W` as `h` does. -/
theorem actQuot_surjInv (hW : IsInvariant H W) (φ : H →* A) (hs : Function.Surjective φ)
    (hker : ∀ n : H, φ n = 1 → ∀ v : V, n • v - v ∈ W) (h : H) (v : V) :
    actQuot p hW (Function.surjInv hs (φ h)) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (h • v) :=
  mk_smul_eq_of_map_eq p hW φ hker (Function.surjInv_eq hs (φ h)) v

/-- The action of `A` on `V / W` through a surjection `φ : H →* A` whose kernel acts trivially
on `V / W`. -/
@[reducible] noncomputable def quotAction (hW : IsInvariant H W) (φ : H →* A)
    (hs : Function.Surjective φ) (hker : ∀ n : H, φ n = 1 → ∀ v : V, n • v - v ∈ W) :
    DistribMulAction A (V ⧸ W) where
  smul a x := actQuot p hW (Function.surjInv hs a) x
  one_smul x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    have h1 := actQuot_surjInv p hW φ hs hker 1 v
    rw [map_one, one_smul] at h1
    exact h1
  mul_smul a b x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    obtain ⟨g, rfl⟩ := hs a
    obtain ⟨h, rfl⟩ := hs b
    change actQuot p hW (Function.surjInv hs (φ g * φ h)) (Submodule.Quotient.mk v) =
      actQuot p hW (Function.surjInv hs (φ g))
        (actQuot p hW (Function.surjInv hs (φ h)) (Submodule.Quotient.mk v))
    rw [← map_mul, actQuot_surjInv p hW φ hs hker, actQuot_surjInv p hW φ hs hker,
      actQuot_surjInv p hW φ hs hker, mul_smul]
  smul_zero a := map_zero (actQuot p hW (Function.surjInv hs a))
  smul_add a x y := map_add (actQuot p hW (Function.surjInv hs a)) x y

end QuotientAction

end CoboundaryModAux

open CoboundaryModAux in
/-- Let `Φ` be a 1-cocycle of `H` in `V` that descends modulo `U` to the action on `V / U`, where
`V / U` is semisimple and `H` acts on every simple quotient of `V` above `U` through `A`, a
non-trivial solvable group with `O_p(A) = 1`. Then `Φ` is a coboundary modulo `U`. -/
theorem exists_coboundary_mod {H V : Type} [Group H] [Finite H] (p : ℕ) [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction H V] [Finite V]
    (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ)
    (U : Submodule (ZMod p) V) (hU : IsInvariant H U) (hss : IsSemisimpleAbove H U)
    (hdesc : ∀ g n : H, (∀ v : V, n • v - v ∈ U) → Φ (g * n) - Φ g ∈ U)
    (A : Type) [Group A] [Finite A] [Group.IsSolvable A] [Nontrivial A] (hA : pCore p A = ⊥)
    (hquot : ∀ W : Submodule (ZMod p) V, IsMaximalInvariant H W → U ≤ W →
      ∃ φ : H →* A, Function.Surjective φ ∧ ∀ h : H, φ h = 1 ↔ ∀ v : V, h • v - v ∈ W) :
    ∃ w : V, ∀ h : H, Φ h - (h • w - w) ∈ U := by
  classical
  obtain ⟨S, hS, hinf, hlift⟩ := exists_independent_family hss
  -- the simple quotients of `V` above `U`
  let W : S → Submodule (ZMod p) V := fun j => j.1
  have hmax : ∀ j, IsMaximalInvariant H (W j) := fun j => (hS j.1 j.2).1
  have hUW : ∀ j, U ≤ W j := fun j => (hS j.1 j.2).2
  have hmemU : ∀ v : V, (∀ j, v ∈ W j) → v ∈ U := by
    intro v hv
    rw [← hinf]
    simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, id]
    exact fun M hM => hv ⟨M, hM⟩
  choose φ hsurj hker using fun j => hquot (W j) (hmax j) (hUW j)
  -- the subdirect product
  let ψ : H →* (S → A) :=
    { toFun := fun h j => φ j h
      map_one' := funext fun j => map_one (φ j)
      map_mul' := fun a b => funext fun j => map_mul (φ j) a b }
  have hQ : ∀ j : S, Function.Surjective (fun q : ψ.range => (q : S → A) j) := by
    intro j a
    obtain ⟨h, rfl⟩ := hsurj j a
    exact ⟨ψ.rangeRestrict h, rfl⟩
  -- the modules of the factors
  have hker' : ∀ j, ∀ n : H, φ j n = 1 → ∀ v : V, n • v - v ∈ W j :=
    fun j n hn => (hker j n).mp hn
  let act : ∀ j : S, DistribMulAction A (V ⧸ W j) := fun j =>
    quotAction p (hmax j).1 (φ j) (hsurj j) (hker' j)
  have act_mk : ∀ (j : S) (h : H) (v : V),
      φ j h • (Submodule.Quotient.mk v : V ⧸ W j) = Submodule.Quotient.mk (h • v) :=
    fun j h v => actQuot_surjInv p (hmax j).1 (φ j) (hsurj j) (hker' j) h v
  have comm : ∀ j : S, SMulCommClass A (ZMod p) (V ⧸ W j) := fun j =>
    ⟨fun a c x =>
      map_smul (actQuot p (hmax j).1 (Function.surjInv (hsurj j) a)) c x⟩
  have fin : ∀ j : S, Finite (V ⧸ W j) := fun j =>
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective (W j))
  have hfaithful : ∀ j : S, ∀ b : A, (∀ x : V ⧸ W j, b • x = x) → b = 1 := by
    intro j b hb
    obtain ⟨h, rfl⟩ := hsurj j b
    refine (hker j h).mpr fun v => ?_
    rw [← Submodule.Quotient.eq, ← act_mk j h v]
    exact hb _
  have hirr : ∀ j : S, Nontrivial (V ⧸ W j) ∧ ∀ N : Submodule (ZMod p) (V ⧸ W j),
      (∀ (b : A), ∀ u ∈ N, b • u ∈ N) → N = ⊥ ∨ N = ⊤ := by
    intro j
    constructor
    · obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr (hmax j).2.1)
      exact ⟨Submodule.Quotient.mk v, 0,
        fun h0 => hv ((Submodule.Quotient.mk_eq_zero _).mp h0)⟩
    · intro N hN
      have hC : IsInvariant H (N.comap (W j).mkQ) := by
        intro h v hv
        have h1 := hN (φ j h) (Submodule.Quotient.mk v) hv
        rw [act_mk] at h1
        exact h1
      have hle : W j ≤ N.comap (W j).mkQ := by
        intro v hv
        rw [Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr hv]
        exact zero_mem N
      rcases (hmax j).2.2 _ hC hle with h | h
      · left
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (W j) x
        have hv : v ∈ N.comap (W j).mkQ := hx
        rw [h] at hv
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact hv
      · right
        rw [eq_top_iff]
        rintro x -
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (W j) x
        have hv : v ∈ N.comap (W j).mkQ := h ▸ Submodule.mem_top
        exact hv
  -- the cocycle of the subdirect product
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : ψ.range → ∀ j : S, V ⧸ W j,
      ∀ (h : H) (j : S), Φ' (ψ.rangeRestrict h) j = Submodule.Quotient.mk (Φ h) := by
    let s : ψ.range → H := Function.surjInv ψ.rangeRestrict_surjective
    refine ⟨fun q j => Submodule.Quotient.mk (Φ (s q)), fun h j => ?_⟩
    have hs : ψ (s (ψ.rangeRestrict h)) = ψ h :=
      congrArg Subtype.val
        (Function.surjInv_eq ψ.rangeRestrict_surjective (ψ.rangeRestrict h))
    have hn : ∀ i : S, φ i (h⁻¹ * s (ψ.rangeRestrict h)) = 1 := fun i => by
      have hi : φ i (s (ψ.rangeRestrict h)) = φ i h := congrFun hs i
      rw [map_mul, map_inv, hi, inv_mul_cancel]
    have htriv : ∀ v : V, (h⁻¹ * s (ψ.rangeRestrict h)) • v - v ∈ U := fun v =>
      hmemU _ fun i => hker' i _ (hn i) v
    have h1 := hdesc h _ htriv
    rw [mul_inv_cancel_left] at h1
    change Submodule.Quotient.mk (Φ (s (ψ.rangeRestrict h))) = Submodule.Quotient.mk (Φ h)
    rw [Submodule.Quotient.eq]
    exact hUW j h1
  have hcoc : groupCohomology.IsCocycle₁ Φ' := by
    intro g h
    obtain ⟨a, rfl⟩ := ψ.rangeRestrict_surjective g
    obtain ⟨b, rfl⟩ := ψ.rangeRestrict_surjective h
    funext j
    have hact : (ψ.rangeRestrict a • Φ' (ψ.rangeRestrict b)) j =
        φ j a • Φ' (ψ.rangeRestrict b) j := rfl
    rw [← map_mul, Pi.add_apply, hact, hΦ', hΦ', hΦ', act_mk, hΦ a b,
      Submodule.Quotient.mk_add]
  obtain ⟨x, hx⟩ := lem_3_5_2_proved p (fun _ : S => A) hA (fun _ => MulEquiv.refl A)
    ψ.range hQ (fun j : S => V ⧸ W j) hfaithful hirr Φ' hcoc
  -- lift the solution to `V`
  choose y hy using fun j : S => Submodule.Quotient.mk_surjective (W j) (x j)
  choose m hm hm' using fun j : S => hlift j.1 j.2 (y j)
  refine ⟨∑ j, m j, fun h => hmemU _ fun j => ?_⟩
  have hw : (Submodule.Quotient.mk (∑ i, m i) : V ⧸ W j) = x j := by
    rw [← hy j, Submodule.Quotient.eq]
    have hsplit : ∑ i, m i - y j = (m j - y j) + ∑ i ∈ Finset.univ.erase j, m i := by
      rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)]
      abel
    rw [hsplit]
    refine add_mem (hm j) (sum_mem fun i hi => hm' i j.1 j.2 fun e => ?_)
    exact Finset.ne_of_mem_erase hi (Subtype.ext e.symm)
  have hq : φ j h • x j - x j = Φ' (ψ.rangeRestrict h) j :=
    congrFun (hx (ψ.rangeRestrict h)) j
  rw [hΦ', ← hw, act_mk] at hq
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_sub, ← hq, sub_self]

end CosetCSP
