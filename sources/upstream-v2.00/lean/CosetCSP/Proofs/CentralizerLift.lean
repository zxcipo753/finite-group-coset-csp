/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LiftStatements
import CosetCSP.Proofs.ClassInduction
import CosetCSP.Proofs.FactorCommutativity

/-! # Lifting through a solvable kernel centralized by the derived limit -/

namespace CosetCSP
namespace CentralizerLift

open Subgroup Tagging
open scoped Pointwise

private abbrev Class (𝒬 : GroupClass) (n : ℕ) : GroupClass := fun K _ =>
  Finite K ∧ Nat.card K ≤ n ∧ ∃ (N : Subgroup K) (_ : N.Normal),
    Group.IsSolvable N ∧ ⁅derivedLimit K, N⁆ = ⊥ ∧ 𝒬 (K ⧸ N)

/-- The class is inherited by subgroups, using the restricted quotient homomorphism. -/
private theorem subgroup_mem (𝒬 : GroupClass) {n : ℕ}
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒬 K → Nonempty (K ≃* K') → 𝒬 K')
    (hsub : ∀ (K : Type) [Group K], 𝒬 K → ∀ H : Subgroup K, 𝒬 H)
    {G : Type} [Group G] (hG : Class 𝒬 n G) (A : Subgroup G) : Class 𝒬 n A := by
  obtain ⟨_, hn, N, hN, hs, hc, hq⟩ := hG
  let f := (QuotientGroup.mk' N).comp A.subtype
  have hker (x : A) : x ∈ f.ker ↔ (x : G) ∈ N := QuotientGroup.eq_one_iff (x : G)
  let j : f.ker →* N := (A.subtype.comp f.ker.subtype).codRestrict N fun x => (hker _).mp x.2
  have hsol := Group.isSolvable_of_isSolvable_injective (f := j)
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : N => (z : G)) he)))
  refine ⟨inferInstance, A.card_le_card_group.trans hn, f.ker, inferInstance, hsol, ?_, ?_⟩
  · apply commutator_eq_bot_iff_le_centralizer.mpr
    intro a ha
    have ha' : (a : G) ∈ derivedLimit G := mem_iInf.mpr fun i =>
      (map_derivedSeries_le_derivedSeries A.subtype i) (mem_map_of_mem _ (mem_iInf.mp ha i))
    exact mem_centralizer_iff.mpr fun b hb => Subtype.ext
      (mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hc ha') b ((hker _).mp hb))
  · exact hiso _ _ (hsub _ hq f.range) ⟨(QuotientGroup.quotientKerEquivRange f).symm⟩

@[reducible] private noncomputable def shifted (J : Instance) (g : J.Assignment)
    (A : ∀ x, Subgroup (J.K x)) : Instance :=
  letI : ∀ x, Fintype (A x) := fun _ => Fintype.ofFinite _
  J.reDomain (fun x => A x) J.C J.scope (Tagging.shiftInst J g A).rel

/-- A coordinatewise map carrying each surviving scope tuple into the shifted relation
sends the stable family and every pinned solution to the restricted instance. -/
private theorem shifted_accepts (J : Instance) (g : J.Assignment) (A : ∀ x, Subgroup (J.K x))
    (α : ∀ x, J.K x → A x) {k ℓ : ℕ} (hle : ℓ ≤ k) (hacc : J.Accepts k)
    (hα : ∀ c, ∀ t ∈ J.cohFixpoint k (J.scope c),
      (fun x : J.scope c => g x.val * ((α x.val (t x) : A x.val) : J.K x.val)) ∈ J.rel c) :
    (shifted J g A).Accepts ℓ := by
  classical
  let : ∀ x, Fintype (A x) := fun _ => Fintype.ofFinite _
  let S := J.cohFixpoint k
  let S' := Instance.imageFamily (J := J) α S
  let J' := shifted J g A
  have hs := def_2_2_fixpoint_isCohFamily_proved J k
  have hs' := Instance.isConsistentFamily_mono hle hs.toIsConsistentFamily
  have hnew : J'.IsCohFamily ℓ S' := by
    refine ⟨Instance.isConsistentFamily_image (J := J) (K' := fun x => A x)
      (C' := J.C) (scope' := J.scope) (rel' := J'.rel) hs' α hα, ?_⟩
    rintro U hu _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw, hp⟩ := hs.exists_pinned U (hu.trans hle) t ht
    refine ⟨Instance.imageWeights (J := J) α w, Instance.isAffineSol_image (J := J)
      (K' := fun x => A x) (C' := J.C) (scope' := J.scope) (rel' := J'.rel)
      hs' (Instance.isAffineSol_mono hle hw) α, ?_⟩
    intro a
    unfold Instance.imageWeights
    have pin (b : J.Local U) : w U b = if b = t then 1 else 0 := hp b
    simp_rw [pin]
    classical
    rw [Finset.sum_eq_single t]
    · split_ifs <;> simp_all
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨t, ht⟩ := hacc
  exact ⟨_, by simp, S', hnew, ⟨t, ht, rfl⟩⟩

/-- On the quotient solution coset, relative coordinates at every scope range over exactly
the corresponding restriction of a single subgroup. -/
private theorem quotient_data (𝒬 : GroupClass) {r k₀ k : ℕ} (hr : 1 ≤ r)
    (hQ : CohSolves 𝒬 r k₀) (hk : k₀ + r ≤ k) (J : Instance) (hJ : J.IsCoset)
    (har : J.Arity r) (ha : J.Accepts k) (N : ∀ x, Subgroup (J.K x))
    [∀ x, (N x).Normal] (hq : ∀ x, 𝒬 (J.K x ⧸ N x)) :
    ∃ (g : J.Assignment) (H : Subgroup (∀ x, J.K x ⧸ N x)),
      ∀ c (v : ∀ x : J.scope c, J.K x.val ⧸ N x.val),
        (∃ t ∈ J.cohFixpoint k (J.scope c), ∀ x : J.scope c,
          QuotientGroup.mk' (N x.val) ((g x.val)⁻¹ * t x) = v x) ↔
        ∃ h : H, ∀ x : J.scope c, (h.val x.val) = v x := by
  classical
  let : ∀ x, Fintype (J.K x ⧸ N x) := fun _ => Fintype.ofFinite _
  let : ∀ x, DecidableEq (J.K x ⧸ N x) := fun _ => Classical.decEq _
  let π (x : J.X) := QuotientGroup.mk' (N x)
  let S := J.cohFixpoint k
  let Q := J.quotInst (fun x => J.K x ⧸ N x) π S r
  have hl := exactLift_quot 𝒬 r k₀ k hr hQ hk J hJ har ha N hq
  have hcos : Q.IsCoset := (thm_2_3_2_proved J hJ r k har (by omega) ha _ π
    (fun _ => QuotientGroup.mk'_surjective _)).1
  have hne : Q.Sol.Nonempty := by
    have h := ha.image (J.mapLocal (fun x => π x) ∅)
    rw [hl ∅ (by simp)] at h
    exact h.of_image
  let Sol : Set (∀ x : J.X, J.K x ⧸ N x) := Q.Sol
  obtain ⟨H, q, he⟩ := MaltsevClosure.exists_coset_of_maltsev Sol hne
    (fun a ha b hb d hd c => def_2_1_maltsev_proved Q hcos c _ _ _ (ha c) (hb c) (hd c))
  change Subgroup (∀ x : J.X, J.K x ⧸ N x) at H
  let gv : ∀ x : J.X, J.K x ⧸ N x := q
  choose g hg using fun x : J.X => (QuotientGroup.mk'_surjective (N x)) (gv x)
  refine ⟨g, H, fun c v => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, hval⟩
    have h : J.mapLocal (fun x => π x) (J.scope c) t ∈
        J.mapLocal (fun x => π x) (J.scope c) '' S (J.scope c) := ⟨t, ht, rfl⟩
    rw [hl _ (har c)] at h
    obtain ⟨y, hy, eqy⟩ := h
    change y ∈ Sol at hy
    rw [he] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    refine ⟨⟨d,hd⟩, fun x => ?_⟩
    have hv : gv x * d x.val = π x (t x) := congrFun eqy x
    rw [← hval, map_mul, map_inv, hg, ← hv, inv_mul_cancel_left]
  · rintro ⟨d, hd⟩
    have hy : q * d.val ∈ Sol := he ▸ ⟨d.val, d.property, rfl⟩
    have h : Q.proj (J.scope c) (q * d.val) ∈ Q.proj (J.scope c) '' Q.Sol := ⟨_, hy, rfl⟩
    rw [← hl _ (har c)] at h
    obtain ⟨t, ht, et⟩ := h
    refine ⟨t, ht, fun x => ?_⟩
    have hv : π x (t x) = gv x * d.val x.val := congrFun et x
    rw [map_mul, map_inv, hg, hv, inv_mul_cancel_left, hd]

/-- Choose the perfect correction using only the coset of the supplement's normal subgroup. -/
private theorem choose_correction {H : Type} [Group H] (Y D B : Subgroup H) [Y.Normal] (hy : Y ≤ B)
    (hs : ∀ h : H, ∃ d ∈ D, h * d⁻¹ ∈ B) :
    ∃ δ : H → D, (∀ h, h * (δ h : H)⁻¹ ∈ B) ∧
      ∀ a b, (QuotientGroup.mk' Y) a = (QuotientGroup.mk' Y) b → δ a = δ b := by
  choose v hv using fun a : H ⧸ Y => (QuotientGroup.mk'_surjective Y) a
  choose d hd hb using fun a : H ⧸ Y => hs (v a)
  let q := QuotientGroup.mk' Y
  refine ⟨fun h => ⟨d (q h), hd _⟩, fun h => ?_, fun a b h => Subtype.ext (congrArg d h)⟩
  have eq : h * (v (q h))⁻¹ ∈ Y := (QuotientGroup.eq_one_iff _).mp (by
    change q _ = 1
    rw [map_mul, map_inv, hv, mul_inv_cancel])
  simpa [mul_assoc] using B.mul_mem (hy eq) (hb (q h))

/-- A proper supplement has a proper coordinate image: at a coordinate whose kernel lies in
the supplement, a full image would give the whole group. -/
private theorem proper_projection {X : Type} {K : X → Type} [∀ x, Group (K x)]
    (H : Subgroup (∀ x, K x)) (Y D B : Subgroup H) (hne : B ≠ ⊤) (hy : Y ≤ B)
    (hs : ∀ h : H, ∃ d ∈ D, h * d⁻¹ ∈ B)
    (split : ∀ x, ((Pi.evalMonoidHom K x).comp H.subtype).ker ≤ Y ∨
      D ≤ ((Pi.evalMonoidHom K x).comp H.subtype).ker) :
    ∃ x, B.map ((Pi.evalMonoidHom K x).comp H.subtype) ≠ ⊤ := by
  classical
  by_contra! full
  apply hne
  apply top_unique
  intro h _
  obtain ⟨d, hd, hb⟩ := hs h
  by_cases he : ∀ x, d.val x = 1
  · have h1 : d = 1 := Subtype.ext (funext he)
    simpa [h1] using hb
  · obtain ⟨x, hx⟩ := not_forall.mp he
    let f := (Pi.evalMonoidHom K x).comp H.subtype
    have hker : f.ker ≤ B := ((split x).resolve_right (fun hh => hx (hh hd))).trans hy
    obtain ⟨a, ha, heq⟩ := (show f h ∈ B.map f from (full x) ▸ mem_top _)
    have hk : h * a⁻¹ ∈ f.ker := by change f _ = 1; rw [map_mul, map_inv, heq, mul_inv_cancel]
    simpa using B.mul_mem (hker hk) ha

/-- In one round the new domains are preimages of coordinate projections of a supplement.
The same coordinate map preserves every constraint. -/
private theorem round_map (hPL : PerfectLift) (hSUP : ProperSupplement)
    (J : Instance) {r k : ℕ} (hJ : J.IsCoset) (har : J.Arity r) (hrk : r ≤ k)
    (N : ∀ x, Subgroup (J.K x)) [∀ x, (N x).Normal]
    (hN : ∀ x, Group.IsSolvable (N x)) (hc : ∀ x, ⁅derivedLimit (J.K x), N x⁆ = ⊥)
    (g : J.Assignment) (H : Subgroup (∀ x, J.K x ⧸ N x))
    (scopes : ∀ c (v : ∀ x : J.scope c, J.K x.val ⧸ N x.val),
      (∃ t ∈ J.cohFixpoint k (J.scope c), ∀ x : J.scope c,
        QuotientGroup.mk' (N x.val) ((g x.val)⁻¹ * t x) = v x) ↔
        ∃ h : H, ∀ x : J.scope c, h.val x.val = v x) :
    ∃ (A : ∀ x, Subgroup (J.K x)) (α : ∀ x, J.K x → A x),
      (∀ c, ∀ t ∈ J.cohFixpoint k (J.scope c),
        (fun x : J.scope c => g x.val * ((α x.val (t x) : A x.val) : J.K x.val)) ∈ J.rel c) ∧
      ((∀ x, Group.IsSolvable (A x)) ∨ ∃ x, A x ≠ ⊤) := by
  classical
  let π (x : J.X) := QuotientGroup.mk' (N x)
  let ev (x : J.X) := (Pi.evalMonoidHom (fun y => J.K y ⧸ N y) x).comp H.subtype
  have hbot : (⨅ x, (ev x).ker) = ⊥ := eq_bot_iff.mpr fun h hh =>
    mem_bot.mpr (Subtype.ext (funext fun x => mem_iInf.mp hh x))
  have choice : ∃ Y D B : Subgroup H, Y.Normal ∧ ⁅D,D⁆ = D ∧ Y ≤ B ∧
      (∀ h : H, ∃ d ∈ D, h * d⁻¹ ∈ B) ∧
      (∀ x, (ev x).ker ≤ Y ∨ D ≤ (ev x).ker) ∧ (Group.IsSolvable B ∨ B ≠ ⊤) := by
    by_cases hs : Group.IsSolvable H
    · refine ⟨⊤, ⊥, ⊤, inferInstance, by simp, le_rfl, ?_, fun _ => Or.inl le_top,
        Or.inl inferInstance⟩
      exact fun _ => ⟨1, one_mem _, mem_top _⟩
    obtain ⟨Y,D,B,hy,hd,hb,hY,hD,hc⟩ := hSUP H hs (fun x => (ev x).ker)
      (fun x => (ev x).normal_ker) hbot
    exact ⟨Y,D,B,hy,hd,hY,hD,hc,Or.inr hb⟩
  obtain ⟨Y,D,B,hy,hd,hY,hD,split,halt⟩ := choice
  obtain ⟨δ,hδ,δeq⟩ := choose_correction Y D B hY hD
  let A (x : J.X) := (B.map (ev x)).comap (π x)
  let DA := D.map H.subtype
  have dperf : ⁅DA,DA⁆ = DA := by rw [← map_commutator, hd]
  obtain ⟨L, _, _, onto, restrictL, trivialL⟩ := hPL J.K N hc DA dperf
  have rep (d : D) : ∃ l ∈ L, ∀ x, π x (l x) = d.val.val x :=
    onto _ (mem_map_of_mem H.subtype d.property)
  choose liftD memL lift_eq using rep
  let pick (x : J.X) (z : J.K x) : H :=
    if h : ∃ a : H, ev x a = π x ((g x)⁻¹ * z) then h.choose else 1
  have pick_eq (x : J.X) (z : J.K x) (h : H) (he : ev x h = π x ((g x)⁻¹ * z)) :
      ev x (pick x z) = ev x h := by
    have hex := (show ∃ a : H, ev x a = π x ((g x)⁻¹ * z) from ⟨h, he⟩)
    exact (by simpa only [pick, dite_eq_left hex] using hex.choose_spec : _ = _).trans he.symm
  let val (x : J.X) (z : J.K x) := (g x)⁻¹ * z * ((liftD (δ (pick x z))) x)⁻¹
  have compatible (x : J.X) (z : J.K x) (h : H) (he : ev x h = π x ((g x)⁻¹ * z)) :
      (liftD (δ (pick x z))) x = (liftD (δ h)) x := by
    rcases split x with hk | hk
    · apply congrArg (fun d : D => liftD d x)
      apply δeq
      apply (QuotientGroup.eq_iff_div_mem).mpr
      apply hk
      change ev x _ = 1
      rw [map_div, pick_eq x z h he, div_self']
    · have dz : ∀ a ∈ DA, a x = 1 := by
        rintro _ ⟨d, hd', rfl⟩
        exact hk hd'
      have aux := trivialL x (hN x) dz
      exact (aux _ (memL _)).trans (aux _ (memL _)).symm
  let α (x : J.X) (z : J.K x) : A x := if hz : val x z ∈ A x then ⟨_,hz⟩ else 1
  have alpha_eq (x : J.X) (z : J.K x) (h : H) (he : ev x h = π x ((g x)⁻¹ * z)) :
      (α x z : J.K x) = (g x)⁻¹ * z * (liftD (δ h) x)⁻¹ := by
    have hv : val x z = (g x)⁻¹ * z * (liftD (δ h) x)⁻¹ := by
      dsimp only [val]
      rw [compatible x z h he]
    have hz : val x z ∈ A x := by
      change π x (val x z) ∈ B.map (ev x)
      refine ⟨_, hδ h, ?_⟩
      rw [map_mul (ev x), map_inv (ev x), hv, map_mul (π x), map_inv (π x), lift_eq, ← he]
      rfl
    simpa only [α, dite_eq_left hz] using hv
  refine ⟨A, α, ?_, ?_⟩
  · intro c t ht
    let U := J.scope c
    obtain ⟨C, t₀, hC⟩ := hJ c
    have fix := def_2_2_fixpoint_isCohFamily_proved J k
    have memrel (u : J.Local U) (hu : u ∈ J.cohFixpoint k U) : u ∈ J.rel c :=
      fix.subset_localSol U ((har c).trans hrk) hu c (Finset.Subset.refl _)
    have diff (u v : J.Local U) (hu : u ∈ J.cohFixpoint k U) (hv : v ∈ J.cohFixpoint k U) :
        u⁻¹ * v ∈ C := by
      obtain ⟨a, ha, ea⟩ := (hC ▸ memrel u hu)
      obtain ⟨b, hb, eb⟩ := (hC ▸ memrel v hv)
      rw [← ea, ← eb]
      simpa [smul_eq_mul, mul_assoc] using C.mul_mem (C.inv_mem ha) hb
    have lifts (a : ∀ x, J.K x ⧸ N x) (ha : a ∈ DA) :
        ∃ v ∈ C, ∀ x : U, QuotientGroup.mk (v x) = a x.val := by
      obtain ⟨d, _, rfl⟩ := ha
      obtain ⟨u, hu, eu⟩ := (scopes c (fun _ => 1)).mpr ⟨1, fun _ => rfl⟩
      obtain ⟨v, hv, ev'⟩ := (scopes c (fun x => d.val x.val)).mpr ⟨d, fun _ => rfl⟩
      refine ⟨u⁻¹ * v, diff u v hu hv, fun x => ?_⟩
      change π x ((u x)⁻¹ * v x) = d.val x.val
      have eq : u x = g x.val * ((g x.val)⁻¹ * u x) := (mul_inv_cancel_left _ _).symm
      have e₁ : π x (u x) = π x (g x.val) := by
        calc
          _ = π x (g x.val) * π x ((g x.val)⁻¹ * u x) := by rw [← map_mul, ← eq]
          _ = _ := by rw [eu x, mul_one]
      rw [map_mul, map_inv, e₁, ← map_inv, ← map_mul]
      exact ev' x
    obtain ⟨h, he⟩ := (scopes c _).mp ⟨t, ht, fun _ => rfl⟩
    have hLC := restrictL U C lifts _ (memL (δ h))
    have hr : t * (fun x : U => liftD (δ h) x.val)⁻¹ ∈ J.rel c := by
      obtain ⟨a, ha, ea⟩ := (hC ▸ memrel t ht)
      rw [hC, ← ea]
      exact ⟨_, C.mul_mem ha (C.inv_mem hLC), (mul_assoc _ _ _).symm⟩
    convert hr using 1
    funext x
    rw [alpha_eq x.val (t x) h (he x)]
    change g x.val * ((g x.val)⁻¹ * t x * (liftD (δ h) x.val)⁻¹) = t x * (liftD (δ h) x.val)⁻¹
    group
  · rcases halt with hs | hne
    · left
      intro x
      have hnker : (π x).ker = N x := QuotientGroup.ker_mk' _
      have : Group.IsSolvable (π x).ker := by rw [hnker]; exact hN x
      have := Group.isSolvable_of_surjective ((ev x).subgroupMap_surjective B)
      exact FactorTransfer.solvable_preimage (π x) (B.map (ev x))
    · right
      obtain ⟨x, hx⟩ := proper_projection H Y D B hne hY hD split
      exact ⟨x, fun he => hx (by
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N x))
          (B.map (ev x))]
        rw [show (B.map (ev x)).comap (π x) = ⊤ from he, Subgroup.map_top]
        exact (π x).range_eq_top_of_surjective (QuotientGroup.mk'_surjective _))⟩

end CentralizerLift
open CentralizerLift in
/-- The centralizer lifting theorem in class form. Each nonsolvable round reduces the
sum of the orders of the domain groups, while the width stays fixed. -/
theorem solves_centralizer_lift_of (hPL : PerfectLift) (hSUP : ProperSupplement) (𝒬 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒬 K → Nonempty (K ≃* K') → 𝒬 K')
    (hsub : ∀ (K : Type) [Group K], 𝒬 K → ∀ H : Subgroup K, 𝒬 H)
    (n r k₀ ks : ℕ) (hr : 1 ≤ r) (hQ : CohSolves 𝒬 r k₀)
    (hsolv : CohSolves (fun (K : Type) [Group K] => Finite K ∧ Group.IsSolvable K ∧
      Nat.card K ≤ n) r ks) :
    CohSolves (fun (K : Type) [Group K] => Finite K ∧ Nat.card K ≤ n ∧
        ∃ (N : Subgroup K) (_ : N.Normal), Group.IsSolvable N ∧ ⁅derivedLimit K, N⁆ = ⊥ ∧ 𝒬 (K ⧸ N))
      r (max (k₀ + r) ks) := by
  classical
  let k := max (k₀ + r) ks
  have hk : k₀ + r ≤ k := le_max_left _ _
  have hrk : r ≤ k := (Nat.le_add_left _ _).trans hk
  let size (J : Instance) := ∑ x, Nat.card (J.K x)
  have main (m : ℕ) : ∀ J : Instance, size J = m → J.IsCoset → J.Over (Class 𝒬 n) →
      J.Arity r → J.Accepts k → J.Sol.Nonempty := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro J hm hJ hover har ha
      choose N hN hs hc hq using fun x => (hover x).2.2
      obtain ⟨g, H, hg⟩ := quotient_data 𝒬 hr hQ hk J hJ har ha N hq
      obtain ⟨A, α, hα, halt⟩ := round_map hPL hSUP J hJ har hrk N hs hc g H hg
      let J' := shifted J g A
      have hJ' : J'.IsCoset := by
        apply Tagging.shiftInst_isCoset (g := g) (Q := A) hJ
        intro c
        obtain ⟨s₀, hs₀⟩ := (show (J.cohFixpoint k ∅).Nonempty from ha)
        obtain ⟨t, ht, _⟩ := (def_2_2_fixpoint_isCohFamily_proved J k).exists_extension
          (J.scope c) ∅ (Finset.empty_subset _) ((har c).trans hrk) s₀ hs₀
        exact ⟨fun x => α x.val (t x), hα c t ht⟩
      have hover' : J'.Over (Class 𝒬 n) := fun x => subgroup_mem 𝒬 hiso hsub (hover x) (A x)
      apply Tagging.shiftInst_sol (g := g) (Q := A)
      rcases halt with hsol | ⟨x,hx⟩
      · exact hsolv.2 J' hJ' (fun y => ⟨inferInstance, hsol y, (hover' y).2.1⟩) har
          (shifted_accepts J g A α (le_max_right _ _) ha hα)
      · have hlt : size J' < m := by
          rw [← hm]
          change (∑ y, Nat.card (A y)) < ∑ y, Nat.card (J.K y)
          refine Finset.sum_lt_sum (fun y _ => (A y).card_le_card_group) ⟨x, Finset.mem_univ _, ?_⟩
          exact (A x).card_le_card_group.lt_of_ne (fun he => hx ((A x).card_eq_iff_eq_top.mp he))
        exact ih _ hlt J' rfl hJ' hover' har (shifted_accepts J g A α le_rfl ha hα)
  exact ⟨hrk, fun J hJ hw har ha => main _ J rfl hJ hw har ha⟩

end CosetCSP
