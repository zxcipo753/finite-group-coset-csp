/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PerfectIntersection
import CosetCSP.Proofs.Tagging
import CosetCSP.Proofs.ExactLift
import CosetCSP.Proofs.AffineFunctional

/-! # Lifting solutions over a nonabelian monolith -/

namespace CosetCSP

open Subgroup
open scoped Pointwise

namespace SemisimpleLift

variable {X : Type} [Fintype X] [DecidableEq X] {K : X → Type} [∀ x, Group (K x)]
  [∀ x, Finite (K x)]

/-- A maximal independent set of full coordinates, together with the other coordinates,
determines every variable by a binary relation. -/
private theorem roots (B : Finset X → Set (∀ x, K x)) (F : Set X)
    (symm : ∀ x ∈ F, ∀ y ∈ F, Determines B x y → Determines B y x) :
    ∃ R : Finset X, (∀ x ∉ F, x ∈ R) ∧
      (∀ u ∈ R, u ∈ F → ∀ y ∈ R, y ≠ u → ¬ Determines B y u) ∧
      ∀ x, ∃ y ∈ R, Determines B y x := by
  classical
  let ind (R : Finset X) := ∀ u ∈ R, u ∈ F → ∀ y ∈ R, y ≠ u → ¬ Determines B y u
  let O := Finset.univ.filter (fun x => x ∉ F)
  have init : ind O := fun u hu hf => False.elim ((Finset.mem_filter.mp hu).2 hf)
  obtain ⟨R, ⟨ho, hi⟩, hmax⟩ := (wellFounded_gt (α := Finset X)).has_min
    {R : Finset X | O ⊆ R ∧ ind R} ⟨O, Finset.Subset.refl _, init⟩
  have old : ∀ x ∉ F, x ∈ R := fun x hx => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨R, old, hi, fun x => ?_⟩
  by_cases hx : x ∈ R
  · exact ⟨x, hx, fun _ _ _ _ he => he⟩
  by_contra! h
  have hxF : x ∈ F := by_contra fun h' => hx (old x h')
  apply hmax (insert x R) ⟨ho.trans (Finset.subset_insert ..), ?_⟩ (Finset.ssubset_insert hx)
  intro u hu huf y hy hyu
  rcases Finset.mem_insert.mp hu with hux | huR
  · subst u
    exact h y (Finset.mem_of_mem_insert_of_ne hy hyu)
  · rcases Finset.mem_insert.mp hy with hyx | hyR
    · subst y
      exact fun hd => h u huR (symm x hxF u huf hd)
    · exact hi u huR huf y hyR hyu

/-- Corrections supported at different prescribed coordinates can be multiplied in any order. -/
private theorem combine (A : Subgroup (∀ x, K x)) (U : Finset X) (m : ∀ x, K x)
    (h : ∀ x ∈ U, ∃ a ∈ A, a x = m x ∧ ∀ y ∈ U, y ≠ x → a y = 1) :
    ∃ a ∈ A, ∀ x ∈ U, a x = m x := by
  classical
  have aux (V : Finset X) (hV : V ⊆ U) :
      ∃ a ∈ A, ∀ y ∈ U, a y = if y ∈ V then m y else 1 := by
    induction V using Finset.induction_on with
    | empty => exact ⟨1, A.one_mem, by simp⟩
    | insert x s hxs ih =>
      obtain ⟨a, ha, hv⟩ := ih (Finset.subset_insert x s |>.trans hV)
      obtain ⟨b, hb, hx, hy⟩ := h x (hV (Finset.mem_insert_self ..))
      refine ⟨a * b, A.mul_mem ha hb, fun y hyU => ?_⟩
      by_cases hyx : y = x
      · subst y; simp [hv x hyU, hx, hxs]
      · simp [hv y hyU, hy y hyU hyx, hyx]
  obtain ⟨a, ha, hval⟩ := aux U (Finset.Subset.refl _)
  exact ⟨a, ha, fun x hx => by simpa [hx] using hval x hx⟩

/-- Choose values on determining coordinates, then realize all choices on each scope. For
a scope of size at most `r`, add at most one determining coordinate per variable. -/
private theorem glue (B : Finset X → Set (∀ x, K x)) (F : Set X) (Z : ∀ x, Subgroup (K x))
    (g : ∀ x, K x) (r : ℕ) (hr : 1 ≤ r)
    (extend : ∀ T : Finset X, T.card ≤ 2*r → ∀ W ⊆ T, ∀ s ∈ B W,
      ∃ b ∈ B T, ∀ x ∈ W, b x = s x)
    (restrict : ∀ T : Finset X, T.card ≤ 2*r → ∀ W ⊆ T, B T ⊆ B W)
    (cos : ∀ T : Finset X, T.card ≤ 2*r → ∃ (A : Subgroup (∀ x, K x)) (t : ∀ x, K x),
      B T = t • (A : Set (∀ x, K x)))
    (fiber : ∀ T : Finset X, T.card ≤ 2*r → ∃ b ∈ B T, ∀ x ∈ T, (b x)⁻¹ * g x ∈ Z x)
    (old : ∀ x ∉ F, Z x = ⊥)
    (full : ∀ x ∈ F, ∀ a : K x, ∃ b ∈ B {x}, b x = a)
    (card : ∀ x ∈ F, ∀ y ∈ F, Nat.card (K x) = Nat.card (K y))
    (perf : ∀ x ∈ F, ⁅Z x, Z x⁆ = Z x)
    (mon : ∀ x ∈ F, ∀ N : Subgroup (K x), N.Normal → N ≠ ⊥ → Z x ≤ N) :
    ∃ a : ∀ x, K x, ∀ T : Finset X, T.card ≤ r → ∃ b ∈ B T, ∀ x ∈ T, b x = a x := by
  classical
  have pair (x y : X) : ({x,y} : Finset X).card ≤ 2*r :=
    (Finset.card_le_two).trans (by omega)
  have onto (x : X) (hx : x ∈ F) (T : Finset X) (hT : T.card ≤ 2*r) (hxT : x ∈ T) (a : K x) :
      ∃ b ∈ B T, b x = a := by
    obtain ⟨s, hs, hsa⟩ := full x hx a
    obtain ⟨b, hb, hag⟩ := extend T hT {x} (Finset.singleton_subset_iff.mpr hxT) s hs
    exact ⟨b, hb, (hag x (by simp)).trans hsa⟩
  obtain ⟨R, _, independent, cover⟩ := roots B F fun x hx y hy hd =>
    determines_swap B y x (card y hy x hx) (onto y hy _ (pair y x) (by simp))
      (onto x hx _ (pair y x) (by simp)) hd
  choose anchor hroot hdet using cover
  have witness (x : X) : ∃ s ∈ B {x,anchor x}, s (anchor x) = g (anchor x) := by
    by_cases hf : anchor x ∈ F
    · exact onto _ hf _ (pair x _) (by simp) _
    · obtain ⟨b, hb, he⟩ := fiber {x,anchor x} (pair ..)
      have h := he (anchor x) (by simp)
      rw [old _ hf, Subgroup.mem_bot, inv_mul_eq_one] at h
      exact ⟨b, hb, h⟩
  choose s hs hg using witness
  refine ⟨fun x => s x x, fun T hT => ?_⟩
  let V := T ∪ T.image anchor
  have hv : V.card ≤ 2*r := (Finset.card_union_le ..).trans <| by
    have h := Finset.card_image_le (s := T) (f := anchor)
    omega
  have hTV : T ⊆ V := Finset.subset_union_left
  obtain ⟨b, hb, hbg⟩ := fiber V hv
  obtain ⟨A, t, ht⟩ := cos V hv
  let U := V ∩ R
  let m (x : X) := (b x)⁻¹ * g x
  have corr (x : X) (hx : x ∈ U) :
      ∃ a ∈ A, a x = m x ∧ ∀ y ∈ U, y ≠ x → a y = 1 := by
    obtain ⟨hxV, hxR⟩ := Finset.mem_inter.mp hx
    by_cases hxF : x ∈ F
    · obtain ⟨a, ha, he, hy⟩ := correction hxV (U.erase x)
        (fun y h => (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1)
        (fun y h => independent x hxR hxF y (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2
          (Finset.ne_of_mem_erase h))
        (extend V hv) (full x hxF) (Z x) (perf x hxF) (mon x hxF) A t ht (m x) (hbg x hxV)
      exact ⟨a, ha, he, fun y hyU hyx => hy y (Finset.mem_erase.mpr ⟨hyx, hyU⟩)⟩
    · have he := hbg x hxV
      rw [old x hxF, Subgroup.mem_bot] at he
      exact ⟨1, A.one_mem, he.symm, fun _ _ _ => rfl⟩
  obtain ⟨a, ha, hag⟩ := combine A U m corr
  have hba : b * a ∈ B V := by
    rw [ht] at hb ⊢
    obtain ⟨d, hd, rfl⟩ := hb
    exact ⟨d * a, A.mul_mem hd ha, (mul_assoc t d a).symm⟩
  refine ⟨b * a, restrict V hv T hTV hba, fun x hx => ?_⟩
  have hay : anchor x ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hpair : ({x, anchor x} : Finset X) ⊆ V :=
    Finset.insert_subset (hTV hx) (Finset.singleton_subset_iff.mpr hay)
  apply hdet x _ (restrict V hv _ hpair hba) _ (hs x)
  change b _ * a _ = _
  rw [hag _ (Finset.mem_inter.mpr ⟨hay, hroot x⟩), hg]
  exact mul_inv_cancel_left _ _

end SemisimpleLift

private theorem monolith_le {Γ : Type} [Group Γ] [Finite Γ] (M : Subgroup Γ)
    (hmono : ∀ N : Subgroup Γ, IsMinimalNormal N → N = M)
    (N : Subgroup Γ) (hn : N.Normal) (hne : N ≠ ⊥) : M ≤ N := by
  obtain ⟨A, ⟨ha, ha', hle⟩, hmin⟩ := (wellFounded_lt (α := Subgroup Γ)).has_min
    {A : Subgroup Γ | A.Normal ∧ A ≠ ⊥ ∧ A ≤ N} ⟨N, hn, hne, le_rfl⟩
  rw [← hmono A ⟨ha, ha', fun B hb hba => ?_⟩]
  · exact hle
  · by_cases h : B = ⊥
    · exact Or.inl h
    · exact Or.inr (by_contra fun e => hmin B ⟨hb, h, hba.trans hle⟩ (lt_of_le_of_ne hba e))

open SemisimpleLift in
/-- Adjoin a finite group with a unique, nonabelian minimal normal subgroup. -/
theorem solves_adjoin_monolith (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (Γ : Type) [Group Γ] [Finite Γ] (M : Subgroup Γ) [M.Normal] (hM : IsMinimalNormal M)
    (hmono : ∀ N : Subgroup Γ, IsMinimalNormal N → N = M)
    (hnonab : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : 𝒦 (Γ ⧸ M)) (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → 𝒦 H)
    (r k₀ : ℕ) (hr : 1 ≤ r) (hsolve : CohSolves 𝒦 (2 * r) k₀) :
    CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r (k₀ + 2 * r) := by
  classical
  let k := k₀ + 2*r
  have hk : 2*r ≤ k := Nat.le_add_left _ _
  refine ⟨by omega, fun I hI hover hAr hAcc => ?_⟩
  obtain ⟨J, _, _, hJ, har, hacc, toSol, htag⟩ :=
    exists_tagged 𝒦 hiso Γ ⊥ hproper I hI hover r k hAr hr (by omega) hAcc
  apply toSol
  let F : Set J.X := {x | ¬ 𝒦 (J.K x)}
  let S := J.cohFixpoint k
  let B (T : Finset J.X) : Set J.Assignment := (J.proj T) ⁻¹' S T
  have tagged (x : F) : ∃ e : J.K x.val ≃* Γ, ∀ a : J.K x.val, ∃ b ∈ B {x.val}, b x.val = a := by
    rcases htag x.val with ⟨_, h⟩ | ⟨e, _, he⟩
    · exact (x.property h).elim
    refine ⟨e, fun a => ?_⟩
    obtain ⟨t, ht, n, hn, htn⟩ := he (e a)
    rw [Subgroup.mem_bot.mp hn, mul_one] at htn
    exact ⟨J.extend t, by simpa only [B, Set.mem_preimage, J.proj_extend] using ht,
      by simpa [Instance.extend] using e.injective htn⟩
  choose e unary using tagged
  let Z (x : J.X) := if h : x ∈ F then M.comap (e ⟨x,h⟩).toMonoidHom else ⊥
  have old (x : J.X) (hx : x ∉ F) : Z x = ⊥ := dite_eq_right hx
  have : ∀ x, (Z x).Normal := fun x => by dsimp [Z]; split <;> infer_instance
  let : ∀ x, Fintype (J.K x ⧸ Z x) := fun _ => Fintype.ofFinite _
  let : ∀ x, DecidableEq (J.K x ⧸ Z x) := fun _ => Classical.decEq _
  have eqM (x : F) : (Z x.val).map (e x).toMonoidHom = M := by
    dsimp [Z]
    rw [dite_eq_left x.2, map_comap_eq_self_of_surjective (e x).surjective]
  have hZ (x : J.X) : 𝒦 (J.K x ⧸ Z x) := by
    by_cases hx : x ∈ F
    · let d : F := ⟨x,hx⟩
      exact hiso _ _ hquot ⟨(QuotientGroup.congr (Z x) M (e d) (eqM d)).symm⟩
    · have hxK : 𝒦 (J.K x) := by simpa [F] using hx
      exact hiso _ _ hxK ⟨((QuotientGroup.quotientMulEquivOfEq (old x hx)).trans
        QuotientGroup.quotientBot).symm⟩
  have lift := exactLift_quot 𝒦 (2*r) k₀ k (by omega) hsolve le_rfl J hJ
    (fun c => (har c).trans (by omega)) hacc Z hZ
  let π (x : J.X) := QuotientGroup.mk' (Z x)
  let Q := J.quotInst (fun x => J.K x ⧸ Z x) π S (2*r)
  obtain ⟨t₀, ht₀⟩ := (show (S ∅).Nonempty from hacc)
  have hex : Q.Sol.Nonempty := by
    have h : J.mapLocal (fun x => π x) ∅ t₀ ∈ J.mapLocal (fun x => π x) ∅ '' S ∅ :=
      ⟨_, ht₀, rfl⟩
    rw [lift ∅ (by simp)] at h
    obtain ⟨q, hq, _⟩ := h
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hex
  let qval : ∀ x : J.X, J.K x ⧸ Z x := q
  choose g hg using fun x : J.X => (QuotientGroup.mk'_surjective (Z x)) (qval x)
  have fib (T : Finset J.X) (hT : T.card ≤ 2*r) :
      ∃ b ∈ B T, ∀ x ∈ T, (b x)⁻¹ * g x ∈ Z x := by
    have hm : Q.proj T q ∈ Q.proj T '' Q.Sol := ⟨_, hq, rfl⟩
    rw [← lift T hT] at hm
    obtain ⟨t, ht, he⟩ := hm
    refine ⟨J.extend t, by simpa only [B, Set.mem_preimage, J.proj_extend] using ht, fun x hx => ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change π x (_ * _) = 1
    have he' : π x (t ⟨x,hx⟩) = qval x := congrFun he ⟨x,hx⟩
    rw [map_mul, map_inv, hg, show J.extend t x = t ⟨x,hx⟩ from dite_eq_left hx, he', inv_mul_cancel]
  have fix := def_2_2_fixpoint_isCohFamily_proved J k
  have extB (T : Finset J.X) (ht : T.card ≤ 2*r) (W : Finset J.X) (hw : W ⊆ T)
      (s : J.Assignment) (hs : s ∈ B W) : ∃ b ∈ B T, ∀ x ∈ W, b x = s x := by
    obtain ⟨t, ht, he⟩ := fix.exists_extension T W hw (ht.trans hk) _ hs
    refine ⟨J.extend t, by simpa only [B, Set.mem_preimage, J.proj_extend] using ht, fun x hx => ?_⟩
    rw [show J.extend t x = t ⟨x,hw hx⟩ from dite_eq_left (hw hx)]
    exact congrFun he ⟨x,hx⟩
  have cos (T : Finset J.X) (hT : T.card ≤ 2*r) :
      ∃ (A : Subgroup J.Assignment) (t : J.Assignment), B T = t • (A : Set J.Assignment) := by
    obtain ⟨H, t, he⟩ := thm_2_3_1_proved J hJ k hacc T (hT.trans hk)
    refine ⟨H.comap (J.projHom T), J.extend t, Set.ext fun b => ?_⟩
    change J.proj T b ∈ J.cohFixpoint k T ↔ _
    rw [he, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    change t⁻¹ * J.proj T b ∈ H ↔ J.projHom T ((J.extend t)⁻¹ * b) ∈ H
    rw [map_mul, map_inv]
    change _ ↔ (J.proj T (J.extend t))⁻¹ * _ ∈ H
    rw [J.proj_extend]
    rfl
  have hperf : ⁅M,M⁆ = M := (hM.2.2 _ inferInstance (commutator_le_self _)).resolve_left fun hb =>
    hnonab fun a ha b hb' => congrArg Subtype.val
      ((commutator_self_eq_bot_iff.mp hb).is_comm.comm (⟨a,ha⟩ : M) ⟨b,hb'⟩)
  have mon : ∀ x ∈ F, ∀ N : Subgroup (J.K x), N.Normal → N ≠ ⊥ → Z x ≤ N := by
    intro x hx N hn hne
    let d : F := ⟨x,hx⟩
    have hle := monolith_le M hmono (N.map (e d).toMonoidHom)
      (hn.map _ (e d).surjective) (fun he =>
      hne ((Subgroup.map_eq_bot_iff_of_injective N (f := (e d).toMonoidHom)
        (e d).injective).mp he))
    intro z hz
    have heq : Z x = M.comap (e d).toMonoidHom := dite_eq_left hx
    rw [heq] at hz
    have hz' : e d z ∈ M := hz
    obtain ⟨v, hv, he⟩ := hle hz'
    exact (e d).injective he ▸ hv
  obtain ⟨a, ha⟩ := glue B F Z g r hr extB
    (fun T ht W hw _ hb => fix.restrict_mem T W hw (ht.trans hk) _ hb) cos fib old
    (fun x hx => unary ⟨x,hx⟩)
    (fun x hx y hy => Nat.card_congr ((e ⟨x,hx⟩).trans (e ⟨y,hy⟩).symm).toEquiv)
    (fun x hx => map_injective (f := (e ⟨x,hx⟩).toMonoidHom) (e ⟨x,hx⟩).injective
      (by rw [map_commutator, eqM ⟨x,hx⟩, hperf]))
    mon
  refine ⟨a, fun c => ?_⟩
  obtain ⟨b, hb, hag⟩ := ha (J.scope c) (har c)
  have he : J.proj (J.scope c) b = J.proj (J.scope c) a := funext fun x => hag x.val x.property
  rw [← he]
  exact fix.subset_localSol _ ((har c).trans (by omega)) hb c (Finset.Subset.refl _)


/-- Theorem 4.2, extension of the finite family by the monolithic group. -/
theorem thm_4_2_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (M : Subgroup Γ) [M.Normal] (hM : IsMinimalNormal M)
    (hmono : ∀ N : Subgroup Γ, IsMinimalNormal N → N = M)
    (hnonab : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : ∃ i, Nonempty (Γ ⧸ M ≃* G i))
    (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k₀, hk⟩ := hsolve (2*r) (by omega)
  refine ⟨_, solves_adjoin_monolith _ ?_ Γ M hM hmono hnonab hquot hproper r k₀ hr hk⟩
  rintro K K' _ _ ⟨i, ⟨f⟩⟩ ⟨e⟩
  exact ⟨i, ⟨e.symm.trans f⟩⟩


end CosetCSP
