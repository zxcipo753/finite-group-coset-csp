/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LiftStatements
import CosetCSP.Proofs.PerfectIntersection
import CosetCSP.Proofs.Radical

/-!
# Perfect lifts and proper supplements

The two statements of finite group theory of `LiftStatements`.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace LiftAux

variable {G Q : Type*} [Group G] [Group Q]

/-- A perfect subgroup lies in every term of the derived series. -/
theorem perfect_le_derivedLimit {R : Subgroup G} (hR : ⁅R, R⁆ = R) : R ≤ derivedLimit G := by
  refine le_iInf fun n => ?_
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [derivedSeries_succ, ← hR]
    exact Subgroup.commutator_mono ih ih

/-- In a finite group the derived limit is perfect. -/
theorem derivedLimit_perfect (G : Type*) [Group G] [Finite G] :
    ⁅derivedLimit G, derivedLimit G⁆ = derivedLimit G := by
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
  refine le_antisymm (Subgroup.commutator_le_self _) ?_
  conv_rhs => rw [hn]
  rw [← derivedSeries_succ]
  exact iInf_le _ (n + 1)

theorem map_perfect {R : Subgroup G} (hR : ⁅R, R⁆ = R) (f : G →* Q) :
    ⁅R.map f, R.map f⁆ = R.map f := by
  rw [← Subgroup.map_commutator, hR]

/-- A surjective homomorphism of finite groups maps the derived limit onto the derived limit. -/
theorem map_derivedLimit [Finite G] [Finite Q] (f : G →* Q) (hf : Function.Surjective f) :
    (derivedLimit G).map f = derivedLimit Q := by
  refine le_antisymm (perfect_le_derivedLimit (map_perfect (derivedLimit_perfect G) f)) ?_
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
  rw [hn, map_derivedSeries_eq hf]
  exact iInf_le _ n

/-- A perfect subgroup which is solvable is trivial. -/
theorem eq_bot_of_perfect_solvable {R : Subgroup G} (hR : ⁅R, R⁆ = R) [Group.IsSolvable R] :
    R = ⊥ := by
  have htop : ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊤ := by
    refine Subgroup.map_injective R.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hR]
  have h : ∀ n, derivedSeries R n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, htop]
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable R).solvable
  refine (Subgroup.eq_bot_iff_forall R).mpr fun x hx => ?_
  have : (⟨x, hx⟩ : R) ∈ derivedSeries R n := h n ▸ Subgroup.mem_top _
  rw [hn, Subgroup.mem_bot] at this
  exact congrArg Subtype.val this

/-- Central factors cancel in a commutator. -/
theorem commutator_central {D : Subgroup G} {z z' h h' : G} (hh : h ∈ D) (hh' : h' ∈ D)
    (hz : z ∈ D) (hz' : z' ∈ D) (cz : ∀ d ∈ D, d * z = z * d)
    (cz' : ∀ d ∈ D, d * z' = z' * d) : ⁅z * h, z' * h'⁆ = ⁅h, h'⁆ := by
  have _ := hz
  have _ := hz'
  have e1 : ∀ b ∈ D, ⁅z * h, b⁆ = ⁅h, b⁆ := by
    intro b hb
    have h1 : h * b * h⁻¹ ∈ D := mul_mem (mul_mem hh hb) (inv_mem hh)
    rw [commutatorElement_def, commutatorElement_def]
    have h2 : z * (h * b * h⁻¹) * z⁻¹ = h * b * h⁻¹ := by
      rw [← cz _ h1, mul_inv_cancel_right]
    calc z * h * b * (z * h)⁻¹ * b⁻¹ = z * (h * b * h⁻¹) * z⁻¹ * b⁻¹ := by group
      _ = h * b * h⁻¹ * b⁻¹ := by rw [h2]
  have e2 : ∀ a ∈ D, ⁅a, z' * h'⁆ = ⁅a, h'⁆ := by
    intro a ha
    rw [commutatorElement_def, commutatorElement_def]
    have h1 : a * z' = z' * a := cz' a ha
    have h2 : h' * a⁻¹ * h'⁻¹ ∈ D := mul_mem (mul_mem hh' (inv_mem ha)) (inv_mem hh')
    have h3 : z' * (h' * a⁻¹ * h'⁻¹) * z'⁻¹ = h' * a⁻¹ * h'⁻¹ := by
      rw [← cz' _ h2, mul_inv_cancel_right]
    calc a * (z' * h') * a⁻¹ * (z' * h')⁻¹
        = (a * z') * (h' * a⁻¹ * h'⁻¹) * z'⁻¹ := by group
      _ = (z' * a) * (h' * a⁻¹ * h'⁻¹) * z'⁻¹ := by rw [h1]
      _ = z' * a * z'⁻¹ * (z' * (h' * a⁻¹ * h'⁻¹) * z'⁻¹) := by group
      _ = a * (h' * a⁻¹ * h'⁻¹) := by
          rw [h3, ← h1, mul_inv_cancel_right]
      _ = a * h' * a⁻¹ * h'⁻¹ := by group
  rw [e1 _ (mul_mem hz' hh'), e2 h hh]

end LiftAux

open LiftAux

theorem perfectLift_holds : PerfectLift := by
  intro X _ K _ _ N _ hcen A hA
  set π : (∀ x, K x) →* ∀ x, K x ⧸ N x :=
    Pi.monoidHom fun x => (QuotientGroup.mk' (N x)).comp (Pi.evalMonoidHom K x) with hπ
  set P : Subgroup (∀ x, K x) :=
    Subgroup.pi Set.univ (fun x => derivedLimit (K x)) ⊓ A.comap π with hP
  set L : Subgroup (∀ x, K x) := ⁅P, P⁆ with hL
  have hPD : ∀ p ∈ P, ∀ x, p x ∈ derivedLimit (K x) := fun p hp x =>
    Subgroup.mem_pi _ |>.mp hp.1 x (Set.mem_univ x)
  -- `π` maps `P` onto `A`
  have h1 : P.map π = A := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr inf_le_right) fun a ha => ?_
    have h : ∀ x, ∃ m ∈ derivedLimit (K x), QuotientGroup.mk' (N x) m = a x := by
      intro x
      have hx : a x ∈ derivedLimit (K x ⧸ N x) :=
        perfect_le_derivedLimit (map_perfect hA (Pi.evalMonoidHom (fun x => K x ⧸ N x) x))
          ⟨a, ha, rfl⟩
      rw [← map_derivedLimit (QuotientGroup.mk' (N x)) (QuotientGroup.mk'_surjective _)] at hx
      exact hx
    choose m hm hma using h
    have e : π m = a := funext hma
    refine ⟨m, ⟨(Subgroup.mem_pi _).mpr fun x _ => hm x, ?_⟩, e⟩
    change π m ∈ A
    rw [e]
    exact ha
  have h2 : L.map π = A := by
    rw [hL, Subgroup.map_commutator, h1, hA]
  have hLP : L ≤ P := Subgroup.commutator_le_self P
  have hLperfect : ⁅L, L⁆ = L := by
    refine le_antisymm (Subgroup.commutator_le_self L) ?_
    conv_lhs => rw [hL]
    refine Subgroup.commutator_le.mpr fun p hp q hq => ?_
    have split : ∀ p ∈ P, ∃ l ∈ L, ∃ z ∈ P, (∀ d ∈ P, d * z = z * d) ∧ p = z * l := by
      intro p hp
      obtain ⟨l, hl, e⟩ : π p ∈ L.map π := by
        rw [h2, ← h1]
        exact ⟨p, hp, rfl⟩
      refine ⟨l, hl, p * l⁻¹, mul_mem hp (inv_mem (hLP hl)), fun d hd => ?_,
        (inv_mul_cancel_right p l).symm⟩
      funext x
      have hz : (p * l⁻¹) x ∈ N x := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        have h : π (p * l⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
        exact congrFun h x
      have h : (⁅derivedLimit (K x), N x⁆ : Subgroup (K x)) = ⊥ := hcen x
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h
      exact (Subgroup.mem_centralizer_iff.mp (h (hPD d hd x)) _ hz).symm
    obtain ⟨l, hl, z, hz, cz, rfl⟩ := split p hp
    obtain ⟨l', hl', z', hz', cz', rfl⟩ := split q hq
    rw [commutator_central (hLP hl) (hLP hl') hz hz' cz cz']
    exact Subgroup.commutator_mem_commutator hl hl'
  refine ⟨L, hLperfect, fun l hl => ?_, fun a ha => ?_, fun S Gs hG l hl => ?_,
    fun x hN ha l hl => ?_⟩
  · change π l ∈ A
    rw [← h2]
    exact ⟨l, hl, rfl⟩
  · rw [← h2] at ha
    obtain ⟨l, hl, e⟩ := ha
    exact ⟨l, hl, fun x => congrFun e x⟩
  · -- the restriction to the coordinates in `S`
    let res : (∀ x, K x) →* ∀ x : S, K x :=
      Pi.monoidHom fun x => Pi.evalMonoidHom K x.1
    let πS : (∀ x : S, K x) →* ∀ x : S, K x ⧸ N x :=
      Pi.monoidHom fun x => (QuotientGroup.mk' (N x.1)).comp
        (Pi.evalMonoidHom (fun x : S => K x) x)
    let resA : (∀ x, K x ⧸ N x) →* ∀ x : S, K x ⧸ N x :=
      Pi.monoidHom fun x => Pi.evalMonoidHom (fun x => K x ⧸ N x) x.1
    set AS := A.map resA with hAS
    have hASp : ⁅AS, AS⁆ = AS := map_perfect hA resA
    set G1 : Subgroup (∀ x : S, K x) := Gs ⊓ AS.comap πS with hG1
    let f : G1 →* AS := (πS.comp G1.subtype).codRestrict AS fun g => g.2.2
    have hf : Function.Surjective f := by
      rintro ⟨b, a, ha, rfl⟩
      obtain ⟨g, hg, e⟩ := hG a ha
      have e' : πS g = resA a := funext e
      refine ⟨⟨g, hg, ?_⟩, Subtype.ext e'⟩
      change πS g ∈ AS
      rw [e']
      exact ⟨a, ha, rfl⟩
    set H1 : Subgroup (∀ x : S, K x) := (derivedLimit G1).map G1.subtype with hH1
    have hH1p : ⁅H1, H1⁆ = H1 := map_perfect (derivedLimit_perfect G1) G1.subtype
    have hH1G : H1 ≤ Gs := (Subgroup.map_subtype_le _).trans inf_le_left
    have hH1onto : ∀ b ∈ AS, ∃ h ∈ H1, πS h = b := by
      intro b hb
      have htop : derivedLimit AS = ⊤ := by
        refine top_le_iff.mp (perfect_le_derivedLimit ?_)
        refine Subgroup.map_injective AS.subtype_injective ?_
        rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hASp]
      have : (⟨b, hb⟩ : AS) ∈ (derivedLimit G1).map f := by
        rw [map_derivedLimit f hf, htop]
        exact Subgroup.mem_top _
      obtain ⟨g, hg, e⟩ := this
      exact ⟨g.1, ⟨g, hg, rfl⟩, congrArg Subtype.val e⟩
    set DS : Subgroup (∀ x : S, K x) :=
      Subgroup.pi Set.univ (fun x : S => derivedLimit (K x)) with hDS
    have hH1D : H1 ≤ DS := fun h hh => (Subgroup.mem_pi _).mpr fun x _ =>
      perfect_le_derivedLimit
        (map_perfect hH1p (Pi.evalMonoidHom (fun x : S => K x) x)) ⟨h, hh, rfl⟩
    have hmain : L ≤ Gs.comap res := by
      rw [hL]
      refine Subgroup.commutator_le.mpr fun p hp q hq => ?_
      have split : ∀ p ∈ P, ∃ h ∈ H1, ∃ c ∈ DS, (∀ d ∈ DS, d * c = c * d) ∧ res p = c * h := by
        intro p hp
        have hpA : πS (res p) ∈ AS := ⟨π p, hp.2, rfl⟩
        obtain ⟨h, hh, e⟩ := hH1onto _ hpA
        have hpD : res p ∈ DS := (Subgroup.mem_pi _).mpr fun x _ => hPD p hp x.1
        refine ⟨h, hh, res p * h⁻¹, mul_mem hpD (inv_mem (hH1D hh)), fun d hd => ?_,
          (inv_mul_cancel_right _ _).symm⟩
        funext x
        have hz : (res p * h⁻¹) x ∈ N x.1 := by
          refine (QuotientGroup.eq_one_iff _).mp ?_
          have h' : πS (res p * h⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
          exact congrFun h' x
        have h' : (⁅derivedLimit (K x.1), N x.1⁆ : Subgroup (K x.1)) = ⊥ := hcen x.1
        rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h'
        have hdx : d x ∈ derivedLimit (K x.1) :=
          (Subgroup.mem_pi _).mp hd x (Set.mem_univ x)
        exact (Subgroup.mem_centralizer_iff.mp (h' hdx) _ hz).symm
      obtain ⟨h, hh, c, hc, cc, e⟩ := split p hp
      obtain ⟨h', hh', c', hc', cc', e'⟩ := split q hq
      rw [Subgroup.mem_comap, map_commutatorElement, e, e',
        commutator_central (hH1D hh) (hH1D hh') hc hc' cc cc']
      have : ⁅h, h'⁆ ∈ H1 := by
        rw [← hH1p]
        exact Subgroup.commutator_mem_commutator hh hh'
      exact hH1G this
    exact hmain hl
  · have hp : ⁅L.map (Pi.evalMonoidHom K x), L.map (Pi.evalMonoidHom K x)⁆ =
        L.map (Pi.evalMonoidHom K x) := map_perfect hLperfect _
    have hle : L.map (Pi.evalMonoidHom K x) ≤ N x := by
      rintro _ ⟨m, hm, rfl⟩
      refine (QuotientGroup.eq_one_iff _).mp ?_
      have h : π m ∈ A := h2 ▸ ⟨m, hm, rfl⟩
      exact ha _ h
    have : Group.IsSolvable (L.map (Pi.evalMonoidHom K x)) :=
      solvable_of_solvable_injective (Subgroup.inclusion_injective hle)
    have hbot := eq_bot_of_perfect_solvable hp
    have : l x ∈ L.map (Pi.evalMonoidHom K x) := ⟨l, hl, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at this

theorem properSupplement_holds : ProperSupplement := by
  intro H _ _ hH X _ Yc hYc hbot
  classical
  -- a largest normal subgroup with non-solvable quotient
  have h0 : ∃ (_ : (⊥ : Subgroup H).Normal), ¬ Group.IsSolvable (H ⧸ (⊥ : Subgroup H)) :=
    ⟨inferInstance, fun h => hH (Group.isSolvable_of_surjective
      (f := (QuotientGroup.quotientBot (G := H)).toMonoidHom)
      (QuotientGroup.quotientBot (G := H)).surjective)⟩
  obtain ⟨Y, ⟨hYn, hYs⟩, hmax⟩ := (wellFounded_gt (α := Subgroup H)).has_min
    {Y : Subgroup H | ∃ (_ : Y.Normal), ¬ Group.IsSolvable (H ⧸ Y)} ⟨⊥, h0⟩
  set φ := QuotientGroup.mk' Y with hφ
  have hφs : Function.Surjective φ := QuotientGroup.mk'_surjective Y
  set M : Subgroup (H ⧸ Y) := derivedLimit (H ⧸ Y) with hM
  have hMne : M ≠ ⊥ := by
    intro h
    have h1 := (text_derivedLimit_proved (H ⧸ Y)).1
    refine hYs ?_
    refine solvable_of_solvable_injective
      (f := QuotientGroup.mk' (derivedLimit (H ⧸ Y))) ?_
    refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
    have : a ∈ derivedLimit (H ⧸ Y) := (QuotientGroup.eq_one_iff a).mp ha
    rwa [← hM, h, Subgroup.mem_bot] at this
  have hKP : ∀ (V : Subgroup (H ⧸ Y)) [V.Normal], V ≠ ⊥ → M ≤ V := by
    intro V _ hV
    set Z : Subgroup H := V.comap φ with hZ
    have hYZ : Y ≤ Z := fun y hy => by
      have : φ y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
      change φ y ∈ V
      rw [this]
      exact one_mem V
    have hZmap : Z.map φ = V := Subgroup.map_comap_eq_self_of_surjective hφs V
    have hlt : Y < Z := by
      refine lt_of_le_of_ne hYZ fun h => hV ?_
      rw [← hZmap, ← h, hφ, QuotientGroup.map_mk'_self]
    have hZs : Group.IsSolvable (H ⧸ Z) := by
      by_contra h
      exact hmax Z ⟨inferInstance, h⟩ hlt
    have e : (H ⧸ Y) ⧸ V ≃* H ⧸ Z :=
      (QuotientGroup.quotientMulEquivOfEq hZmap.symm).trans
        (QuotientGroup.quotientQuotientEquivQuotient Y Z hYZ)
    have : Group.IsSolvable ((H ⧸ Y) ⧸ V) :=
      Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact (text_derivedLimit_proved (H ⧸ Y)).2 V this
  have hMp : ⁅M, M⁆ = M := derivedLimit_perfect (H ⧸ Y)
  -- the given normal subgroups which do not lie in `Y`
  let s : Finset X := by
    have : Fintype X := Fintype.ofFinite X
    exact Finset.univ.filter fun x => ¬ Yc x ≤ Y
  have hs : ∀ x, x ∈ s ↔ ¬ Yc x ≤ Y := fun x => by simp [s]
  set W : Subgroup H := M.comap φ with hW
  have hsM : ∀ x ∈ s, M ≤ (Yc x).map φ := by
    intro x hx
    have := (hYc x).map φ hφs
    refine hKP _ fun h => (hs x).mp hx fun y hy => ?_
    have : φ y ∈ (Yc x).map φ := ⟨y, hy, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff y).mp this
  have hinter : M ≤ (s.inf fun x => (Yc x).subgroupOf W).map (φ.comp W.subtype) := by
    refine perfect_le_map_inf s (φ.comp W.subtype) M hMp (fun m hm => ?_) _
      (fun x => (hYc x).subgroupOf W) fun x hx m hm => ?_
    · obtain ⟨h, rfl⟩ := hφs m
      exact ⟨⟨h, hm⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hsM x hx hm
      exact ⟨⟨y, hm⟩, hy, rfl⟩
  set E : Subgroup H := (s.inf fun x => (Yc x).subgroupOf W).map W.subtype with hE
  have hEM : E.map φ = M := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩
      exact w.2
    · rw [hE, Subgroup.map_map]
      exact hinter
  have hEY : ∀ x ∈ s, E ≤ Yc x := by
    intro x hx
    rintro _ ⟨w, hw, rfl⟩
    exact (Finset.inf_le (f := fun x => (Yc x).subgroupOf W) hx : _) hw
  set D : Subgroup H := (derivedLimit E).map E.subtype with hD
  have hDp : ⁅D, D⁆ = D := map_perfect (derivedLimit_perfect E) E.subtype
  have hDE : D ≤ E := Subgroup.map_subtype_le _
  have hDM : M ≤ D.map φ := by
    have hmem : ∀ e : E, φ e.1 ∈ M := fun e => hEM ▸ ⟨e.1, e.2, rfl⟩
    let f : E →* M := (φ.comp E.subtype).codRestrict M hmem
    have hf : Function.Surjective f := by
      rintro ⟨m, hm⟩
      rw [← hEM] at hm
      obtain ⟨e, he, h⟩ := hm
      exact ⟨⟨e, he⟩, Subtype.ext h⟩
    have htop : derivedLimit M = ⊤ := by
      refine top_le_iff.mp (perfect_le_derivedLimit ?_)
      refine Subgroup.map_injective M.subtype_injective ?_
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hMp]
    intro m hm
    have : (⟨m, hm⟩ : M) ∈ (derivedLimit E).map f := by
      rw [map_derivedLimit f hf, htop]
      exact Subgroup.mem_top _
    obtain ⟨e, he, h⟩ := this
    exact ⟨e.1, ⟨e, he, rfl⟩, congrArg Subtype.val h⟩
  -- the normalizer of a Sylow subgroup of `M`
  have hcard : Nat.card M ≠ 1 := fun h => hMne (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0⟩ : Nonempty (Sylow p M) := inferInstance
  set P : Subgroup (H ⧸ Y) := (P0 : Subgroup M).map M.subtype with hP
  set BG : Subgroup (H ⧸ Y) := Subgroup.normalizer (P : Set (H ⧸ Y)) with hBG
  have hfr : BG ⊔ M = ⊤ := Sylow.normalizer_sup_eq_top P0
  have hBGne : BG ≠ ⊤ := by
    intro h
    have hPn : P.Normal := Subgroup.normalizer_eq_top_iff.mp h
    have hPne : P ≠ ⊥ := fun h0 => P0.ne_bot_of_dvd_card hdvd
      ((Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp h0)
    have hMP : M ≤ P := hKP P hPne
    have hMpg : IsPGroup p M :=
      IsPGroup.to_le (IsPGroup.map P0.isPGroup' M.subtype) hMP
    have : Group.IsNilpotent M := hMpg.isNilpotent
    exact hMne (eq_bot_of_perfect_solvable hMp)
  refine ⟨Y, D, BG.comap φ, hYn, hDp, fun h => hBGne ?_, fun y hy => ?_, fun h => ?_,
    fun x => ?_⟩
  · rw [← Subgroup.map_comap_eq_self_of_surjective hφs BG, h,
      Subgroup.map_top_of_surjective φ hφs]
  · have : φ y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    change φ y ∈ BG
    rw [this]
    exact one_mem BG
  · have : φ h ∈ BG ⊔ M := hfr ▸ Subgroup.mem_top _
    obtain ⟨b, hb, m, hm, e⟩ := Subgroup.mem_sup_of_normal_right.mp this
    obtain ⟨d, hd, hdm⟩ := hDM hm
    refine ⟨d, hd, ?_⟩
    change φ (h * d⁻¹) ∈ BG
    rw [map_mul, map_inv, ← e, hdm, mul_inv_cancel_right]
    exact hb
  · by_cases h : Yc x ≤ Y
    · exact Or.inl h
    · exact Or.inr (hDE.trans (hEY x ((hs x).mpr h)))

end CosetCSP
