/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Nilpotent length, and subdirect powers of a solvable group with trivial `p`-core
-/

namespace CosetCSP

open Subgroup
open scoped commutatorElement

universe u

/-- A group that maps injectively into a nilpotent group is nilpotent. -/
theorem isNilpotent_of_injective' {G K : Type*} [Group G] [Group K] [Group.IsNilpotent K]
    (f : G →* K) (hf : Function.Injective f) : Group.IsNilpotent G :=
  Subgroup.isNilpotent_of_ker_le_center f (by
    rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
    exact bot_le)

/-- `G` has a series of length at most `n` with nilpotent factors. -/
def NilLength : ℕ → ∀ (G : Type u) [Group G], Prop
  | 0, G, _ => Subsingleton G
  | n + 1, G, _ => ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ NilLength n (G ⧸ N)

/-- Nilpotent length passes to every group that maps injectively into the given one. -/
theorem NilLength.of_injective :
    ∀ (n : ℕ) {G K : Type u} [Group G] [Group K] (f : K →* G), Function.Injective f →
      NilLength n G → NilLength n K
  | 0, G, K, _, _, f, hf, h => by
    have : Subsingleton G := h
    exact hf.subsingleton
  | n + 1, G, K, _, _, f, hf, h => by
    obtain ⟨N, hN, hnil, hq⟩ := h
    refine ⟨N.comap f, inferInstance, ?_, ?_⟩
    · let r : N.comap f →* N := (f.comp (N.comap f).subtype).codRestrict N fun x => x.2
      have hr : Function.Injective r := fun a b hab =>
        Subtype.ext (hf (congrArg Subtype.val hab))
      exact isNilpotent_of_injective' r hr
    · let g : K ⧸ N.comap f →* G ⧸ N := QuotientGroup.map (N.comap f) N f le_rfl
      have hg : Function.Injective g := by
        rw [injective_iff_map_eq_one]
        intro x
        induction x using QuotientGroup.induction_on with
        | _ k =>
          intro hk
          rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hk
          exact (QuotientGroup.eq_one_iff k).mpr hk
      exact NilLength.of_injective n g hg hq

/-- Nilpotent length passes to quotients. -/
theorem NilLength.of_surjective :
    ∀ (n : ℕ) {G K : Type u} [Group G] [Group K] (f : G →* K), Function.Surjective f →
      NilLength n G → NilLength n K
  | 0, G, K, _, _, f, hf, h => by
    have : Subsingleton G := h
    exact hf.subsingleton
  | n + 1, G, K, _, _, f, hf, h => by
    obtain ⟨N, hN, hnil, hq⟩ := h
    have hN' : (N.map f).Normal := hN.map f hf
    refine ⟨N.map f, hN', ?_, ?_⟩
    · exact Group.nilpotent_of_surjective (f.subgroupMap N) (f.subgroupMap_surjective N)
    · let g : G ⧸ N →* K ⧸ N.map f := QuotientGroup.map N (N.map f) f (le_comap_map f N)
      have hg : Function.Surjective g := by
        intro y
        induction y using QuotientGroup.induction_on with
        | _ k =>
          obtain ⟨x, rfl⟩ := hf k
          exact ⟨QuotientGroup.mk x, rfl⟩
      exact NilLength.of_surjective n g hg hq

/-- Nilpotent length passes to finite powers. -/
theorem NilLength.pi {ι : Type u} [Finite ι] :
    ∀ (n : ℕ) {G : Type u} [Group G], NilLength n G → NilLength n (ι → G)
  | 0, G, _, h => by
    have : Subsingleton G := h
    exact (inferInstance : Subsingleton (ι → G))
  | n + 1, G, _, h => by
    obtain ⟨N, hN, hnil, hq⟩ := h
    let g : (ι → G) →* (ι → G ⧸ N) :=
      MonoidHom.pi fun j => (QuotientGroup.mk' N).comp (Pi.evalMonoidHom (fun _ : ι => G) j)
    have hmem : ∀ x : ι → G, x ∈ g.ker ↔ ∀ j, x j ∈ N := by
      intro x
      rw [MonoidHom.mem_ker, funext_iff]
      exact forall_congr' fun j => QuotientGroup.eq_one_iff (x j)
    refine ⟨g.ker, inferInstance, ?_, ?_⟩
    · let r : g.ker →* (ι → N) :=
        MonoidHom.pi fun j => ((Pi.evalMonoidHom (fun _ : ι => G) j).comp g.ker.subtype).codRestrict
          N fun x => (hmem x).mp x.2 j
      have hr : Function.Injective r := by
        intro a b hab
        apply Subtype.ext
        funext j
        exact congrArg Subtype.val (congrFun hab j)
      exact isNilpotent_of_injective' r hr
    · exact NilLength.of_injective n (QuotientGroup.kerLift g) (QuotientGroup.kerLift_injective g)
        (NilLength.pi n hq)

/-- A finite solvable group has finite nilpotent length. -/
theorem exists_nilLength_of_derivedSeries :
    ∀ (n : ℕ) (G : Type u) [Group G], derivedSeries G n = ⊥ → NilLength n G
  | 0, G, _, h => by
    rw [derivedSeries_zero] at h
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Subgroup G) := h ▸ mem_top a
    have hb : b ∈ (⊥ : Subgroup G) := h ▸ mem_top b
    rw [mem_bot.mp ha, mem_bot.mp hb]
  | n + 1, G, _, h => by
    refine ⟨derivedSeries G n, derivedSeries_normal G n, ?_, ?_⟩
    · have hab : ∀ a b : derivedSeries G n, a * b = b * a := by
        intro a b
        have hc : ⁅(a : G), (b : G)⁆ ∈ derivedSeries G (n + 1) := by
          rw [derivedSeries_succ]
          exact commutator_mem_commutator a.2 b.2
        rw [h, mem_bot] at hc
        exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp hc)
      let : CommGroup (derivedSeries G n) :=
        { (inferInstance : Group (derivedSeries G n)) with mul_comm := hab }
      infer_instance
    · apply exists_nilLength_of_derivedSeries n
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries G n)),
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

variable (p : ℕ) [Fact p.Prime]

/-- **Subdirect non-vanishing.** Let `A ≠ 1` be a finite solvable group with no nontrivial normal
`p`-subgroup, and `Q` a subgroup of a finite power of `A` that projects onto every factor. Then
`Q` has a normal subgroup of order prime to `p` that maps nontrivially to every factor. -/
theorem exists_normal_not_dvd_of_subdirect {A : Type u} [Group A] [Finite A]
    [Group.IsSolvable A] [Nontrivial A]
    (hcore : ∀ N : Subgroup A, N.Normal → IsPGroup p N → N = ⊥)
    {ι : Type u} [Finite ι] (Q : Subgroup (ι → A))
    (hsurj : ∀ j : ι, Function.Surjective ((Pi.evalMonoidHom (fun _ : ι => A) j).comp Q.subtype)) :
    ∃ F : Subgroup Q, F.Normal ∧ ¬ p ∣ Nat.card F ∧
      ∀ j : ι, F.map ((Pi.evalMonoidHom (fun _ : ι => A) j).comp Q.subtype) ≠ ⊥ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ n, NilLength n A := by
    obtain ⟨n, hn⟩ := (Group.IsSolvable.solvable : ∃ n, derivedSeries A n = ⊥)
    exact ⟨n, exists_nilLength_of_derivedSeries n A hn⟩
  have hmin : NilLength (Nat.find hex) A := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hmin
    exact not_subsingleton A hmin
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hm] at hmin
  obtain ⟨N, hN, hnil, hquot⟩ := hmin
  set π : ι → (Q →* A) := fun j => (Pi.evalMonoidHom (fun _ : ι => A) j).comp Q.subtype with hπ
  let F : Subgroup Q := ⨅ j, N.comap (π j)
  have hFmem : ∀ x : Q, x ∈ F ↔ ∀ j, π j x ∈ N := fun x => by
    simp [F, mem_iInf]
  have hFnormal : F.Normal := by
    refine ⟨fun x hx g => (hFmem _).mpr fun j => ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hN.conj_mem _ ((hFmem x).mp hx j) _
  have hFnil : Group.IsNilpotent F := by
    let r : F →* (ι → N) :=
      MonoidHom.pi fun j => ((π j).comp F.subtype).codRestrict N fun x => (hFmem x).mp x.2 j
    have hr : Function.Injective r := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      funext j
      exact congrArg Subtype.val (congrFun hab j)
    exact isNilpotent_of_injective' r hr
  refine ⟨F, hFnormal, ?_, ?_⟩
  · -- a Sylow `p`-subgroup of the nilpotent group `F` is characteristic, so it maps into the core
    intro hdvd
    have : Finite Q := inferInstance
    obtain P : Sylow p F := Classical.choice inferInstance
    have hPn : (P : Subgroup F).Normal :=
      Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent P
    have hPchar : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
    set P' : Subgroup Q := (P : Subgroup F).map F.subtype with hP'
    have hP'n : P'.Normal := inferInstance
    have hP'p : IsPGroup p P' := P.isPGroup'.map F.subtype
    have hP'bot : P' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxj : ∀ j, π j x = 1 := by
        intro j
        have himg : P'.map (π j) = ⊥ :=
          hcore _ (hP'n.map (π j) (hsurj j)) (hP'p.map (π j))
        exact mem_bot.mp (himg ▸ mem_map_of_mem (π j) hx)
      rw [mem_bot]
      apply Subtype.ext
      funext j
      exact hxj j
    have hPbot : (P : Subgroup F) = ⊥ :=
      (map_eq_bot_iff_of_injective _ F.subtype_injective).mp hP'bot
    exact (P.ne_bot_of_dvd_card hdvd) hPbot
  · intro j hj
    have hle : F ≤ (π j).ker := by
      intro x hx
      rw [MonoidHom.mem_ker, ← mem_bot, ← hj]
      exact mem_map_of_mem (π j) hx
    -- `Q ⧸ F` embeds in a power of `A ⧸ N`, so it is short; but it maps onto `A`
    have hQF : NilLength m (Q ⧸ F) := by
      let g : Q ⧸ F →* (ι → A ⧸ N) :=
        QuotientGroup.lift F (MonoidHom.pi fun j => (QuotientGroup.mk' N).comp (π j)) (by
          intro x hx
          rw [MonoidHom.mem_ker]
          funext i
          exact (QuotientGroup.eq_one_iff _).mpr ((hFmem x).mp hx i))
      have hg : Function.Injective g := by
        rw [injective_iff_map_eq_one]
        intro y
        induction y using QuotientGroup.induction_on with
        | _ x =>
          intro hx
          apply (QuotientGroup.eq_one_iff x).mpr
          rw [hFmem]
          intro i
          exact (QuotientGroup.eq_one_iff _).mp (congrFun hx i)
      exact NilLength.of_injective m g hg (NilLength.pi m (ι := ι) hquot)
    let q : Q ⧸ F →* A := QuotientGroup.lift F (π j) hle
    have hq : Function.Surjective q := by
      intro a
      obtain ⟨x, hx⟩ := hsurj j a
      exact ⟨QuotientGroup.mk x, hx⟩
    have : NilLength m A := NilLength.of_surjective m q hq hQF
    exact Nat.find_min hex (by omega : m < Nat.find hex) this

end CosetCSP
