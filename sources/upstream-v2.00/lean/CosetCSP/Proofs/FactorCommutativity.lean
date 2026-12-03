/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Radical
import CosetCSP.Defs.Groups

/-! # Perfect lifts under central extensions and coordinate projections -/

namespace CosetCSP
namespace FactorTransfer

open Subgroup

variable {G H : Type} [Group G] [Group H]

private theorem core_le (p : ℕ) (A : Subgroup G) (hn : A.Normal) (hp : IsPGroup p A) :
    A ≤ pCore p G :=
  le_iSup (fun i : {A : Subgroup G // A.Normal ∧ IsPGroup p A} => i.val) ⟨A, hn, hp⟩

private theorem core_normal (p : ℕ) : (pCore p G).Normal := by
  let I := {A : Subgroup G // A.Normal ∧ IsPGroup p A}
  have : ∀ i : I, i.val.Normal := fun i => i.2.1
  exact Subgroup.iSup_normal (fun i : I => i.val)

attribute [local instance] core_normal

private theorem core_p (p : ℕ) [Fact p.Prime] [Finite G] : IsPGroup p (pCore p G) := by
  let I := {A : Subgroup G // A.Normal ∧ IsPGroup p A}
  have : ∀ i : I, i.val.Normal := fun i => i.2.1
  exact Sylow.iSup_of_normal (fun i : I => i.val) fun i => i.2.2

private theorem map_limit_eq [Finite G] (f : G →* H) (hf : Function.Surjective f) :
    (derivedLimit G).map f = derivedLimit H := by
  apply le_antisymm
  · refine le_iInf fun n => (map_mono (iInf_le _ n)).trans ?_
    exact (map_derivedSeries_eq hf n).le
  · obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
    rw [hn, map_derivedSeries_eq hf]
    exact iInf_le _ n

private theorem limit_perfect [Finite G] : ⁅derivedLimit G, derivedLimit G⁆ = derivedLimit G := by
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition (derivedSeries_antitone G)
  have he : derivedLimit G = derivedSeries G n := le_antisymm (iInf_le _ n) <| le_iInf fun m =>
    (le_total n m).elim (fun h => (hn m h).le) (fun h => derivedSeries_antitone G h)
  rw [he, ← derivedSeries_succ]
  exact (hn _ (Nat.le_succ _)).symm

private abbrev residual (A : Subgroup G) := (derivedLimit A).map A.subtype

private theorem residual_map [Finite G] (A : Subgroup G) (f : G →* H) :
    (residual A).map f = residual (A.map f) := by
  have h := congrArg (Subgroup.map (A.map f).subtype)
    (map_limit_eq (f.subgroupMap A) (f.subgroupMap_surjective A))
  have he : (A.map f).subtype.comp (f.subgroupMap A) = f.comp A.subtype := by ext; rfl
  simpa only [Subgroup.map_map, he, residual] using h

private theorem residual_mono {A B : Subgroup G} (hle : A ≤ B) :
    residual A ≤ residual B := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Subgroup.inclusion hle x, ?_, rfl⟩
  apply Subgroup.mem_iInf.mpr
  intro n
  exact (map_derivedSeries_le_derivedSeries (Subgroup.inclusion hle) n)
    (mem_map_of_mem _ (Subgroup.mem_iInf.mp hx n))

private theorem lift_perfect [Finite G] (E : Subgroup (G ⧸ solvRadical G)) :
    ⁅perfectLift G E, perfectLift G E⁆ = perfectLift G E := by
  unfold perfectLift
  rw [← map_commutator, limit_perfect]

private abbrev radMap (f : G →* H) (hf : Function.Surjective f) :=
  QuotientGroup.map (solvRadical G) (solvRadical H) f
    (map_le_iff_le_comap.mp (solvRadical_map_le f hf))

private theorem radMap_surj (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (radMap f hf) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ ((QuotientGroup.mk'_surjective _).comp hf) _

private theorem lift_map_le [Finite G] (f : G →* H) (hf : Function.Surjective f)
    (E : Subgroup (G ⧸ solvRadical G)) :
    (perfectLift G E).map f ≤ perfectLift H (E.map (radMap f hf)) := by
  rw [show perfectLift G E = residual _ from rfl, residual_map]
  exact residual_mono (map_le_iff_le_comap.mpr fun x hx => mem_map_of_mem (radMap f hf) hx)

private theorem lift_map_eq [Finite G] (f : G →* H) (hf : Function.Surjective f)
    (hi : Function.Injective (radMap f hf)) (E : Subgroup (G ⧸ solvRadical G)) :
    (perfectLift G E).map f = perfectLift H (E.map (radMap f hf)) := by
  unfold perfectLift
  rw [residual_map]
  apply congrArg residual
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_map_of_mem (radMap f hf) hx
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  change radMap f hf (QuotientGroup.mk' _ x) ∈ E.map (radMap f hf) at hy
  obtain ⟨z, hz, he⟩ := hy
  exact ⟨x, (show QuotientGroup.mk' _ x ∈ E from hi he ▸ hz), rfl⟩

/-- A simple factor that survives a surjection remains a simple factor. A minimal normal
subgroup of the target either belongs to the image of the socle or centralizes it. -/
theorem factor_map (f : G →* H) (hf : Function.Surjective f) {E : Subgroup G}
    (he : E ∈ socleFactors G) (hne : E.map f ≠ ⊥) : E.map f ∈ socleFactors H := by
  obtain ⟨hle, hnorm, hsimple⟩ := he
  let A := (socle G).map f
  have hA : A.Normal := (inferInstance : (socle G).Normal).map f hf
  have hm : A ≤ normalizer (E.map f : Set H) :=
    (map_mono (le_normalizer_iff.mpr hnorm)).trans (le_normalizer_map f)
  refine ⟨(map_mono hle).trans (socle_map_le f hf), le_normalizer_iff.mp ?_, ?_⟩
  · refine iSup_le fun ⟨N, hn, _, hmin⟩ => ?_
    rcases hmin (N ⊓ A) inferInstance inf_le_left with hbot | hall
    · have hc := commutator_eq_bot_iff_le_centralizer.mp
          (commutator_eq_bot_of_disjoint (disjoint_iff.mpr hbot))
      exact (hc.trans (Subgroup.centralizer_le (map_mono hle))).trans (centralizer_le_normalizer _)
    · exact ((inf_eq_left.mp hall).trans hm)
  · let t := f.subgroupMap E
    have hsur := f.subgroupMap_surjective E
    have hi : Function.Injective t := (MonoidHom.ker_eq_bot_iff t).mp <|
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal t.ker).resolve_right fun ht => by
        apply hne
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨z,hz,rfl⟩ := hy
        have hh : (⟨z,hz⟩ : E) ∈ t.ker := ht ▸ mem_top _
        exact mem_bot.mpr (congrArg Subtype.val (show t ⟨z,hz⟩ = 1 from hh))
    exact (MulEquiv.ofBijective t ⟨hi, hsur⟩).isSimpleGroup_congr.mp hsimple

theorem factor_comm {E F : Subgroup G} (he : E ∈ socleFactors G)
    (hf : F ∈ socleFactors G) (hne : E ≠ F) : ⁅E,F⁆ = ⊥ := by
  obtain ⟨he, hne', hsE⟩ := he
  obtain ⟨hf, hnf, hsF⟩ := hf
  have eN : E ≤ normalizer F := he.trans (le_normalizer_iff.mpr hnf)
  have fN : F ≤ normalizer E := hf.trans (le_normalizer_iff.mpr hne')
  have nF := normal_subgroupOf_of_le_normalizer eN
  have nE := normal_subgroupOf_of_le_normalizer fN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (F.subgroupOf E) with h | h
  · exact eq_bot_iff.mpr <| (le_inf (le_normalizer_iff_commutator_le_left.mp fN)
      (le_normalizer_iff_commutator_le_right.mp eN)).trans
      (subgroupOf_eq_bot.mp h).symm.eq_bot.le
  · have hef := subgroupOf_eq_top.mp h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (E.subgroupOf F) with hh | hh
    · exact eq_bot_iff.mpr <| (le_inf (le_normalizer_iff_commutator_le_left.mp fN)
        (le_normalizer_iff_commutator_le_right.mp eN)).trans (subgroupOf_eq_bot.mp hh).eq_bot.le
    · exact (hne (le_antisymm hef (subgroupOf_eq_top.mp hh))).elim

theorem solvable_preimage (f : G →* H) [Group.IsSolvable f.ker]
    (U : Subgroup H) [Group.IsSolvable U] : Group.IsSolvable (U.comap f) := by
  let g : U.comap f →* U := (f.comp (U.comap f).subtype).codRestrict _ fun x => x.2
  let i : g.ker →* f.ker := ((U.comap f).subtype.comp g.ker.subtype).codRestrict _ fun x =>
    congrArg Subtype.val (show g x.val = 1 from x.2)
  have : Group.IsSolvable g.ker := Group.isSolvable_of_isSolvable_injective (f := i)
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : G)) he))
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g (by rw [range_subtype])

private theorem lift_trivial [Finite G] {E : Subgroup (G ⧸ solvRadical G)}
    [Group.IsSolvable E] : perfectLift G E = ⊥ := by
  let q := QuotientGroup.mk' (solvRadical G)
  have hker : q.ker = solvRadical G := QuotientGroup.ker_mk' _
  have : Group.IsSolvable q.ker := by
    rw [hker]
    exact (text_solvRadical_proved G).1
  obtain ⟨n, hn⟩ := (solvable_preimage q E).solvable
  have hb : derivedLimit (E.comap q) = ⊥ := eq_bot_iff.mpr ((iInf_le _ n).trans hn.le)
  exact (congrArg (Subgroup.map (E.comap q).subtype) hb).trans (Subgroup.map_bot _)

/-- In a quotient, each surviving simple factor is a simple factor. Two commuting factors
with the same image have abelian image, whose perfect lift vanishes. -/
private theorem factor_image_bound [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (p : ℕ) (hc : FactorCommutativity H (pCore p H)) {E F : Subgroup (G ⧸ solvRadical G)}
    (he : E ∈ socleFactors _) (ht : F ∈ socleFactors _) (hne : E ≠ F) :
    (⁅perfectLift G E, perfectLift G F⁆).map f ≤ pCore p H := by
  let g := radMap f hf
  have hg := radMap_surj f hf
  rw [map_commutator]
  apply (commutator_mono (lift_map_le f hf E) (lift_map_le f hf F)).trans
  change ⁅perfectLift H (E.map g), perfectLift H (F.map g)⁆ ≤ _
  by_cases e0 : E.map g = ⊥
  · rw [e0, lift_trivial]; simp
  by_cases f0 : F.map g = ⊥
  · rw [f0, lift_trivial (E := ⊥)]; simp
  by_cases eq : E.map g = F.map g
  · have hab : ⁅F.map g, F.map g⁆ = ⊥ := by
      simpa only [Subgroup.map_commutator, eq, Subgroup.map_bot] using
        congrArg (Subgroup.map g) (factor_comm he ht hne)
    have := commutator_self_eq_bot_iff.mp hab
    rw [eq, lift_trivial]
    simp
  · exact hc _ (factor_map g hg he e0) _ (factor_map g hg ht f0) eq

/-- Modulo the p-core of a central extension, the preimage of the p-core is central. -/
private theorem preimage_core_central [Finite G] [Finite H] (p : ℕ) [Fact p.Prime]
    (f : G →* H) (hf : Function.Surjective f) (hc : f.ker ≤ center G) :
    ∀ (x : G), f x ∈ pCore p H →
      @QuotientGroup.mk' _ _ (pCore p G) (core_normal p) x ∈ center (G ⧸ pCore p G) := by
  have nH : (pCore p H).Normal := core_normal p
  have nG : (pCore p G).Normal := core_normal p
  let D := (pCore p H).comap f
  let t : D →* pCore p H := (f.comp D.subtype).codRestrict _ fun x => x.2
  have ht : Function.Surjective t := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have := (core_p (G := H) p).isNilpotent
  have hnil : Group.IsNilpotent D := Subgroup.isNilpotent_of_ker_le_center t fun z hz =>
    mem_center_iff.mpr fun b => Subtype.ext <| mem_center_iff.mp
      (hc (show (z : G) ∈ f.ker from congrArg Subtype.val (show t z = 1 from hz))) b
  let S : Sylow p D := Classical.choice inferInstance
  have hn := Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent S
  have := S.characteristic_of_normal hn
  have hle := core_le p ((S : Subgroup D).map D.subtype) inferInstance (S.isPGroup'.map D.subtype)
  have sur : (S : Subgroup D).map t = ⊤ :=
    ((S.mapSurjective ht).is_maximal' ((core_p p).to_subgroup ⊤) le_top).symm
  let q := QuotientGroup.mk' (pCore p G)
  intro x hx
  obtain ⟨s, hs, he⟩ := (show (⟨f x,hx⟩ : pCore p H) ∈ (S : Subgroup D).map t from
    sur ▸ mem_top _)
  have hqs : q (s : G) = 1 := (QuotientGroup.eq_one_iff _).mpr (hle (mem_map_of_mem _ hs))
  have hker : (s : G)⁻¹ * x ∈ f.ker := by
    change f _ = 1
    rw [map_mul, map_inv, show f (s : G) = f x from congrArg Subtype.val he, inv_mul_cancel]
  have hq := (map_center_le_center (f := q) (QuotientGroup.mk'_surjective _))
    (mem_map_of_mem q (hc hker))
  rwa [map_mul, map_inv, hqs, inv_one, one_mul] at hq

private theorem radMap_injective_of_central [Finite G] [Finite H] (f : G →* H)
    (hf : Function.Surjective f) (hc : f.ker ≤ center G) : Function.Injective (radMap f hf) := by
  have : IsMulCommutative f.ker := ⟨⟨fun a b => Subtype.ext (mem_center_iff.mp (hc b.2) a)⟩⟩
  have := (text_solvRadical_proved H).1
  have hle := le_solvRadical ((solvRadical H).comap f) inferInstance
    (solvable_preimage f (solvRadical H))
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro y hy
  induction y using QuotientGroup.induction_on with
  | _ x => exact mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr
      (hle ((QuotientGroup.eq_one_iff (f x)).mp hy)))

/-- A commutator contained in the center vanishes if its first argument is perfect. -/
private theorem perfect_central_comm {A B : Subgroup G} (hA : ⁅A,A⁆ = A)
    (hle : ⁅A,B⁆ ≤ center G) : ⁅A,B⁆ = ⊥ := by
  have z : ⁅⁅A,B⁆, A⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
    (hle.trans (center_le_centralizer _))
  conv_lhs => lhs; rw [← hA]
  exact commutator_commutator_eq_bot_of_rotate z (by rwa [commutator_comm B A])

end FactorTransfer

open Subgroup FactorTransfer in
/-- Theorem 5.1(1), central prime-to-p stability. -/
theorem thm_5_1_1_proved (p : ℕ) [Fact p.Prime] (L Lh : Type) [Group L] [Finite L]
    [Group Lh] [Finite Lh] (hL : commutator L = ⊤) (hLh : commutator Lh = ⊤) (f : Lh →* L)
    (hf : Function.Surjective f) (hcentral : f.ker ≤ Subgroup.center Lh)
    (hp : (Nat.card f.ker).Coprime p) :
    FactorCommutativity L (pCore p L) ↔ FactorCommutativity Lh (pCore p Lh) := by
  have hn : (pCore p Lh).Normal := core_normal p
  have hi := radMap_injective_of_central f hf hcentral
  let e := MulEquiv.ofBijective (radMap f hf) ⟨hi, radMap_surj f hf⟩
  constructor
  · intro h E he F hF hne
    let q := QuotientGroup.mk' (pCore p Lh)
    have hz : ⁅(perfectLift Lh E).map q, (perfectLift Lh F).map q⁆ ≤ center _ := by
      rw [← map_commutator]
      rintro _ ⟨x, hx, rfl⟩
      exact preimage_core_central p f hf hcentral x
        (factor_image_bound f hf p h he hF hne (mem_map_of_mem f hx))
    have hperf : ⁅(perfectLift Lh E).map q, (perfectLift Lh E).map q⁆ =
        (perfectLift Lh E).map q := by
      rw [← map_commutator, lift_perfect]
    rw [← QuotientGroup.ker_mk' (pCore p Lh)]
    exact (Subgroup.map_eq_bot_iff _).mp
      ((map_commutator _ _ q).trans (perfect_central_comm hperf hz))
  · intro h E he F hF hne
    let pre (A : Subgroup (L ⧸ solvRadical L)) := A.map e.symm.toMonoidHom
    have back (A : Subgroup (L ⧸ solvRadical L)) : (pre A).map (radMap f hf) = A := by
      change (A.map e.symm.toMonoidHom).map e.toMonoidHom = A
      simp [Subgroup.map_map]
    have survive (A : Subgroup _) (hA : A ∈ socleFactors (L ⧸ solvRadical L)) : pre A ≠ ⊥ := by
      intro hb
      have ht := back A
      rw [hb, Subgroup.map_bot] at ht
      exact A.nontrivial_iff_ne_bot.mp hA.2.2.toNontrivial ht.symm
    have hpE := factor_map e.symm.toMonoidHom e.symm.surjective he (survive E he)
    have hpF := factor_map e.symm.toMonoidHom e.symm.surjective hF (survive F hF)
    have hh := h _ hpE _ hpF (fun eq => hne ((back E).symm.trans
      ((congrArg (Subgroup.map (radMap f hf)) eq).trans (back F))))
    have hm := Subgroup.map_mono (f := f) hh
    rw [map_commutator, lift_map_eq f hf hi, lift_map_eq f hf hi, back, back] at hm
    exact hm.trans (core_le p _ (hn.map f hf) ((core_p p).map f))

open Subgroup FactorTransfer in
/-- Lemma 5.4(1), transfer to a subgroup of a finite direct power. -/
theorem lem_5_4_1_proved (p : ℕ) [Fact p.Prime] (G₀ : Type) [Group G₀] [Finite G₀]
    (h : ∀ H : Subgroup G₀, ⁅H, H⁆ = H → FactorCommutativity H (pCore p H))
    (Ω : Type) [Finite Ω] (L : Subgroup (Ω → G₀)) (hL : ⁅L, L⁆ = L) :
    FactorCommutativity L (pCore p L) := by
  classical
  let := Fintype.ofFinite Ω
  let t (i : Ω) := (Pi.evalMonoidHom (fun _ : Ω => G₀) i).comp L.subtype
  let D (i : Ω) := (pCore p (t i).range).comap (t i).rangeRestrict
  have n (i : Ω) : (D i).Normal := (core_normal p).comap _
  let P := ⨅ i, D i
  have hP : IsPGroup p P := by
    intro x
    have hi (i : Ω) : (t i).rangeRestrict x.val ∈ pCore p (t i).range :=
      Subgroup.mem_iInf.mp x.property i
    choose k hk using fun i => (core_p p : IsPGroup p (pCore p (t i).range))
      (⟨_,hi i⟩ : pCore p (t i).range)
    refine ⟨Finset.univ.sup k, Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
    change (t i x.val) ^ p ^ Finset.univ.sup k = 1
    apply (orderOf_dvd_iff_pow_eq_one).mp
    have he := congrArg (fun a : pCore p (t i).range => ((a.val : (t i).range) : G₀)) (hk i)
    exact (orderOf_dvd_iff_pow_eq_one.mpr he).trans
      (pow_dvd_pow p (Finset.le_sup (Finset.mem_univ i)))
  intro E he F hF hne
  apply le_trans _ (core_le p P (Subgroup.normal_iInf_normal n) hP)
  refine le_iInf fun i => map_le_iff_le_comap.mp ?_
  have hpH : ⁅(t i).range,(t i).range⁆ = (t i).range := by
    simp only [t, MonoidHom.range_comp, Subgroup.range_subtype]
    rw [← map_commutator, hL]
  exact factor_image_bound _ (t i).rangeRestrict_surjective p (h _ hpH) he hF hne


end CosetCSP
