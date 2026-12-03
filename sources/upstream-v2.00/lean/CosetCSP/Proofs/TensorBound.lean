/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# A dimension bound for commuting families of endomorphisms

Let `A_1, …, A_t` be sets of endomorphisms of a non-zero finite-dimensional space `V` over an
algebraically closed field. Suppose that elements of different sets commute, that no set `A_i` is
commutative, and that no proper non-zero subspace is invariant under all of them. Then
`2 ^ t ≤ dim V`.

The proof is by induction on `t`: for a minimal `A_t`-invariant subspace `U`, the space of
`A_t`-equivariant maps `U → V` carries the other sets, and a minimal invariant subspace `N` of it
satisfies `dim N * dim U ≤ dim V`.
-/

namespace CosetCSP

namespace TensorBoundAux

universe u v

variable {k : Type v} [Field k] {V : Type u} [AddCommGroup V] [Module k V]

/-- `W` is invariant under every endomorphism in `S`. -/
def Invariant (S : Set (Module.End k V)) (W : Submodule k V) : Prop :=
  ∀ a ∈ S, ∀ w ∈ W, a w ∈ W

/-- Inside a non-zero invariant subspace of a finite-dimensional space there is a minimal one. -/
theorem exists_minimal [FiniteDimensional k V] (S : Set (Module.End k V)) (W₀ : Submodule k V)
    (h0 : W₀ ≠ ⊥) (hinv : Invariant S W₀) :
    ∃ U : Submodule k V, U ≤ W₀ ∧ U ≠ ⊥ ∧ Invariant S U ∧
      ∀ U' : Submodule k V, U' ≤ U → Invariant S U' → U' = ⊥ ∨ U' = U := by
  have hne : {U : Submodule k V | U ≤ W₀ ∧ U ≠ ⊥ ∧ Invariant S U}.Nonempty :=
    ⟨W₀, le_rfl, h0, hinv⟩
  obtain ⟨U, ⟨hle, hU0, hUinv⟩, hmin⟩ := wellFounded_lt.has_min _ hne
  refine ⟨U, hle, hU0, hUinv, fun U' hU' hinv' => ?_⟩
  by_cases h : U' = ⊥
  · exact Or.inl h
  · refine Or.inr (eq_of_le_of_not_lt hU' fun hlt => ?_)
    exact hmin U' ⟨hU'.trans hle, h, hinv'⟩ hlt

/-- Schur's lemma: an endomorphism of a minimal invariant subspace that commutes with the action
is a scalar. -/
theorem schur [IsAlgClosed k] [FiniteDimensional k V] (S : Set (Module.End k V))
    (U : Submodule k V) (hU0 : U ≠ ⊥) (hUinv : Invariant S U)
    (hmin : ∀ U' : Submodule k V, U' ≤ U → Invariant S U' → U' = ⊥ ∨ U' = U)
    (e : U →ₗ[k] U)
    (he : ∀ (a : Module.End k V) (ha : a ∈ S) (x : U),
      (e ⟨a x, hUinv a ha x x.2⟩ : V) = a (e x)) :
    ∃ c : k, ∀ x : U, e x = c • x := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e : Module.End k U)
  obtain ⟨x, hx, hx0⟩ := hc.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  let K : Submodule k V := (LinearMap.ker (e - c • LinearMap.id)).map U.subtype
  have hK : ∀ y : U, (y : V) ∈ K ↔ e y = c • y := by
    intro y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      subst this
      simpa [sub_eq_zero] using hz
    · intro h
      exact ⟨y, by simp [h], rfl⟩
  have hKU : K ≤ U := Submodule.map_subtype_le _ _
  have hKinv : Invariant S K := by
    intro a ha w hw
    have hwU : w ∈ U := hKU hw
    have h1 : e ⟨w, hwU⟩ = c • ⟨w, hwU⟩ := (hK ⟨w, hwU⟩).mp hw
    refine (hK ⟨a w, hUinv a ha w hwU⟩).mpr (Subtype.ext ?_)
    rw [he a ha ⟨w, hwU⟩, h1]
    simp
  rcases hmin K hKU hKinv with h | h
  · have : (x : V) ∈ K := (hK x).mpr hx
    rw [h, Submodule.mem_bot] at this
    exact absurd (Subtype.ext this) hx0
  · exact ⟨c, fun y => (hK y).mp (h.symm ▸ y.2)⟩

/-- Linearly independent equivariant maps from a minimal invariant subspace `U` to `V` have
independent images: the sum map `U ^ m → V` is injective. -/
theorem sum_injective [IsAlgClosed k] [FiniteDimensional k V] (S : Set (Module.End k V))
    (U : Submodule k V) (hU0 : U ≠ ⊥) (hUinv : Invariant S U)
    (hmin : ∀ U' : Submodule k V, U' ≤ U → Invariant S U' → U' = ⊥ ∨ U' = U)
    {m : ℕ} (f : Fin m → (U →ₗ[k] V)) (hf : LinearIndependent k f)
    (heq : ∀ j, ∀ (a : Module.End k V) (ha : a ∈ S) (x : U),
      f j ⟨a x, hUinv a ha x x.2⟩ = a (f j x)) :
    Function.Injective (∑ j, (f j).comp (LinearMap.proj j) : (Fin m → U) →ₗ[k] V) := by
  set Φ : (Fin m → U) →ₗ[k] V := ∑ j, (f j).comp (LinearMap.proj j) with hΦ
  have hΦapp : ∀ w : Fin m → U, Φ w = ∑ j, f j (w j) := by
    intro w
    simp [hΦ, LinearMap.sum_apply]
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  -- the diagonal action on `U ^ m`
  let act : ∀ a ∈ S, Module.End k (Fin m → U) := fun a ha =>
    LinearMap.pi fun j => (a.restrict (hUinv a ha)).comp (LinearMap.proj j)
  have hact : ∀ a (ha : a ∈ S) (w : Fin m → U) j,
      act a ha w j = ⟨a (w j), hUinv a ha _ (w j).2⟩ := fun _ _ _ _ => rfl
  let T : Set (Module.End k (Fin m → U)) := {b | ∃ a, ∃ ha : a ∈ S, b = act a ha}
  have hkerinv : Invariant T (LinearMap.ker Φ) := by
    rintro _ ⟨a, ha, rfl⟩ w hw
    rw [LinearMap.mem_ker, hΦapp] at hw ⊢
    simp only [hact, heq _ a ha, ← map_sum, hw, map_zero]
  obtain ⟨W, hWker, hW0, hWinv, hWmin⟩ := exists_minimal T _ hker hkerinv
  obtain ⟨w₀, hw₀, hw₀0⟩ := (Submodule.ne_bot_iff W).mp hW0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw₀0
  let π : ∀ _ : Fin m, W →ₗ[k] U := fun j => (LinearMap.proj j).comp W.subtype
  have hπinj : Function.Injective (π j₀) := by
    rw [← LinearMap.ker_eq_bot]
    have hsub : (LinearMap.ker (π j₀)).map W.subtype ≤ W := Submodule.map_subtype_le _ _
    have hinv : Invariant T ((LinearMap.ker (π j₀)).map W.subtype) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩
      refine ⟨⟨act a ha z, hWinv (act a ha) ⟨a, ha, rfl⟩ _ z.2⟩, ?_, rfl⟩
      have hz0 : (z : Fin m → U) j₀ = 0 := hz
      change act a ha (z : Fin m → U) j₀ = 0
      rw [hact a ha]
      exact Subtype.ext (by simp [hz0])
    rcases hWmin _ hsub hinv with h | h
    · exact Submodule.map_injective_of_injective W.injective_subtype
        (h.trans (Submodule.map_bot _).symm)
    · have : w₀ ∈ (LinearMap.ker (π j₀)).map W.subtype := h.symm ▸ hw₀
      obtain ⟨z, hz, hzw⟩ := this
      refine absurd ?_ hj₀
      rw [← hzw]
      exact hz
  have hπsurj : Function.Surjective (π j₀) := by
    have hsub : (LinearMap.range (π j₀)).map U.subtype ≤ U := Submodule.map_subtype_le _ _
    have hinv : Invariant S ((LinearMap.range (π j₀)).map U.subtype) := by
      rintro a ha _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨act a ha z, hWinv (act a ha) ⟨a, ha, rfl⟩ _ z.2⟩, rfl⟩, rfl⟩
    rcases hmin _ hsub hinv with h | h
    · have : ((π j₀ ⟨w₀, hw₀⟩ : U) : V) ∈ (LinearMap.range (π j₀)).map U.subtype :=
        ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact absurd (Subtype.ext this) hj₀
    · intro y
      have : (y : V) ∈ (LinearMap.range (π j₀)).map U.subtype := h.symm ▸ y.2
      obtain ⟨z, ⟨w, rfl⟩, hz⟩ := this
      exact ⟨w, Subtype.ext hz⟩
  let e : W ≃ₗ[k] U := LinearEquiv.ofBijective (π j₀) ⟨hπinj, hπsurj⟩
  have hcomm : ∀ a (ha : a ∈ S) (y : U),
      (e.symm ⟨a y, hUinv a ha y y.2⟩ : Fin m → U) = act a ha (e.symm y : Fin m → U) := by
    intro a ha y
    let z : W :=
      ⟨act a ha (e.symm y : Fin m → U), hWinv (act a ha) ⟨a, ha, rfl⟩ _ (e.symm y).2⟩
    have : e z = ⟨a y, hUinv a ha y y.2⟩ := by
      refine Subtype.ext ?_
      change a ((e (e.symm y) : U) : V) = a y
      rw [e.apply_symm_apply]
    rw [← this, e.symm_apply_apply]
  have hscal : ∀ j, ∃ c : k, ∀ y : U, (π j).comp e.symm.toLinearMap y = c • y := by
    intro j
    refine schur S U hU0 hUinv hmin _ fun a ha y => ?_
    change ((e.symm ⟨a y, _⟩ : Fin m → U) j : V) = a ((e.symm y : Fin m → U) j : V)
    rw [hcomm a ha y, hact a ha]
  choose c hc using hscal
  have hsum : ∑ j, c j • f j = 0 := by
    refine LinearMap.ext fun y => ?_
    have h0 : Φ (e.symm y : Fin m → U) = 0 := hWker (e.symm y).2
    rw [hΦapp] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (e.symm y : Fin m → U) j = c j • y := hc j y
    rw [this, map_smul]
  have hc0 : c j₀ = 0 := Fintype.linearIndependent_iff.mp hf c hsum j₀
  have hone : (e.symm (e ⟨w₀, hw₀⟩) : Fin m → U) j₀ = c j₀ • e ⟨w₀, hw₀⟩ := hc j₀ _
  rw [e.symm_apply_apply, hc0, zero_smul] at hone
  exact hj₀ hone

/-- **The dimension bound.** Pairwise commuting, non-commutative sets of endomorphisms `A i`,
`i ∈ s`, without a proper non-zero common invariant subspace force `2 ^ |s| ≤ dim V`. -/
theorem two_pow_le_finrank [IsAlgClosed k] {ι : Type*} (s : Finset ι) :
    ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
      (A : ι → Set (Module.End k V)),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a * b = b * a) →
      (∀ i ∈ s, ∃ a ∈ A i, ∃ b ∈ A i, a * b ≠ b * a) →
      (∀ W : Submodule k V, (∀ i ∈ s, Invariant (A i) W) → W = ⊥ ∨ W = ⊤) →
      2 ^ s.card ≤ Module.finrank k V := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro V _ _ _ _ A _ _ _
    simp only [Finset.card_empty, pow_zero]
    exact Module.finrank_pos (R := k) (M := V)
  | insert t s ht ih =>
    intro V _ _ _ _ A hcomm hnc hirr
    have htm : t ∈ insert t s := Finset.mem_insert_self t s
    have hsm : ∀ i ∈ s, i ∈ insert t s := fun i hi => Finset.mem_insert_of_mem hi
    have hne : ∀ i ∈ s, i ≠ t := fun i hi h => ht (h ▸ hi)
    have htop : (⊤ : Submodule k V) ≠ ⊥ := top_ne_bot
    obtain ⟨U, -, hU0, hUinv, hUmin⟩ := exists_minimal (A t) ⊤ htop fun _ _ _ _ => trivial
    -- the equivariant maps `U → V`
    let M : Submodule k (U →ₗ[k] V) :=
      { carrier := {f | ∀ (a : Module.End k V) (ha : a ∈ A t) (x : U),
          f ⟨a x, hUinv a ha x x.2⟩ = a (f x)}
        add_mem' := fun hf hg a ha x => by simp [hf a ha x, hg a ha x]
        zero_mem' := fun a ha x => by simp
        smul_mem' := fun c f hf a ha x => by simp [hf a ha x] }
    have hM0 : M ≠ ⊥ := by
      intro h
      have : U.subtype ∈ M := fun a ha x => rfl
      rw [h, Submodule.mem_bot] at this
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).mp hU0
      exact hx0 (by simpa using LinearMap.congr_fun this ⟨x, hx⟩)
    let P : Set (Module.End k (U →ₗ[k] V)) :=
      {p | ∃ i ∈ s, ∃ b ∈ A i, p = LinearMap.llcomp k U V V b}
    have hMinv : Invariant P M := by
      rintro _ ⟨i, hi, b, hb, rfl⟩ f hf a ha x
      change b (f ⟨a x, _⟩) = a (b (f x))
      rw [hf a ha x]
      exact LinearMap.congr_fun (hcomm i (hsm i hi) t htm (hne i hi) b hb a ha) (f x)
    obtain ⟨N, hNM, hN0, hNinv, hNmin⟩ := exists_minimal P M hM0 hMinv
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN0
    -- the images of the maps in `N` span `V`
    let T : Submodule k V := ⨆ f : N, LinearMap.range (f : U →ₗ[k] V)
    have hrange : ∀ (f : N) (x : U), (f : U →ₗ[k] V) x ∈ T := fun f x =>
      Submodule.mem_iSup_of_mem f ⟨x, rfl⟩
    have hTtop : T = ⊤ := by
      have hTinv : ∀ i ∈ insert t s, Invariant (A i) T := by
        intro i hi a ha w hw
        have : T ≤ T.comap a := by
          refine iSup_le fun f => ?_
          rintro _ ⟨x, rfl⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · have := hNM f.2 a ha x
            exact Submodule.mem_comap.mpr (this ▸ hrange f _)
          · exact hrange ⟨_, hNinv _ ⟨i, his, a, ha, rfl⟩ _ f.2⟩ x
        exact this hw
      rcases hirr T hTinv with h | h
      · obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff N).mp hN0
        refine absurd (LinearMap.ext fun x => ?_) hf0
        have := hrange ⟨f, hf⟩ x
        rwa [h, Submodule.mem_bot] at this
      · exact h
    have hext : ∀ a b : Module.End k V,
        (∀ (f : N) (x : U), a ((f : U →ₗ[k] V) x) = b ((f : U →ₗ[k] V) x)) → a = b := by
      intro a b h
      have : T ≤ LinearMap.eqLocus a b := by
        refine iSup_le fun f => ?_
        rintro _ ⟨x, rfl⟩
        exact h f x
      exact LinearMap.ext fun w => this (hTtop.symm ▸ Submodule.mem_top)
    -- the other sets act on `N`
    let B : ι → Set (Module.End k N) := fun i =>
      {e | ∃ b ∈ A i, ∀ f : N, (e f : U →ₗ[k] V) = b ∘ₗ (f : U →ₗ[k] V)}
    have hlift : ∀ i ∈ s, ∀ b ∈ A i,
        ∃ e ∈ B i, ∀ f : N, (e f : U →ₗ[k] V) = b ∘ₗ (f : U →ₗ[k] V) := by
      intro i hi b hb
      exact ⟨(LinearMap.llcomp k U V V b).restrict (hNinv _ ⟨i, hi, b, hb, rfl⟩),
        ⟨b, hb, fun _ => rfl⟩, fun _ => rfl⟩
    have hih : 2 ^ s.card ≤ Module.finrank k N := by
      refine ih N B ?_ ?_ ?_
      · rintro i hi j hj hij e ⟨a, ha, hea⟩ e' ⟨b, hb, heb⟩
        refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
        have h := LinearMap.congr_fun (hcomm i (hsm i hi) j (hsm j hj) hij a ha b hb)
          ((f : U →ₗ[k] V) x)
        simpa [Module.End.mul_apply, hea, heb] using h
      · intro i hi
        obtain ⟨a, ha, b, hb, hab⟩ := hnc i (hsm i hi)
        obtain ⟨e, he, hea⟩ := hlift i hi a ha
        obtain ⟨e', he', heb⟩ := hlift i hi b hb
        refine ⟨e, he, e', he', fun h => hab (hext _ _ fun f x => ?_)⟩
        have := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h f)) x
        simpa [Module.End.mul_apply, hea, heb] using this
      · intro W hW
        have hsub : W.map N.subtype ≤ N := Submodule.map_subtype_le _ _
        have hinv : Invariant P (W.map N.subtype) := by
          rintro _ ⟨i, hi, b, hb, rfl⟩ _ ⟨f, hf, rfl⟩
          obtain ⟨e, he, heb⟩ := hlift i hi b hb
          exact ⟨e f, hW i hi e he f hf, heb f⟩
        rcases hNmin _ hsub hinv with h | h
        · exact Or.inl (Submodule.map_injective_of_injective N.injective_subtype
            (h.trans (Submodule.map_bot _).symm))
        · refine Or.inr (eq_top_iff.mpr fun f _ => ?_)
          have : (f : U →ₗ[k] V) ∈ W.map N.subtype := h.symm ▸ f.2
          obtain ⟨g, hg, hgf⟩ := this
          rwa [← Subtype.ext hgf]
    -- `dim U ≥ 2`
    have hU2 : 2 ≤ Module.finrank k U := by
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
      have hpos : 0 < Module.finrank k U := Module.finrank_pos
      by_contra hlt
      have h1 : Module.finrank k U = 1 := by omega
      obtain ⟨x₀, hx₀, hgen⟩ := finrank_eq_one_iff'.mp h1
      have hsc : ∀ a ∈ A t, ∃ c : k, ∀ w : V, a w = c • w := by
        intro a ha
        obtain ⟨c, hc⟩ := hgen ⟨a x₀, hUinv a ha x₀ x₀.2⟩
        have hall : ∀ x : U, (⟨a x, hUinv a ha x x.2⟩ : U) = c • x := by
          intro x
          obtain ⟨d, rfl⟩ := hgen x
          refine Subtype.ext ?_
          have hc' : c • (x₀ : V) = a x₀ := congrArg Subtype.val hc
          simp only [Submodule.coe_smul, map_smul, ← hc']
          exact smul_comm d c (x₀ : V)
        refine ⟨c, fun w => ?_⟩
        have := hext a (c • LinearMap.id) fun f x => by
          have hf := hNM f.2 a ha x
          rw [← hf, hall x, map_smul]
          rfl
        exact LinearMap.congr_fun this w
      obtain ⟨a, ha, b, hb, hab⟩ := hnc t htm
      obtain ⟨c, hc⟩ := hsc a ha
      obtain ⟨d, hd⟩ := hsc b hb
      refine hab (LinearMap.ext fun w => ?_)
      simp only [Module.End.mul_apply, hc, hd]
      exact smul_comm c d w
    -- `dim N * dim U ≤ dim V`
    have hprod : Module.finrank k N * Module.finrank k U ≤ Module.finrank k V := by
      let bN := Module.finBasis k N
      have hli : LinearIndependent k fun j => (bN j : U →ₗ[k] V) :=
        bN.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
      have hinj := sum_injective (A t) U hU0 hUinv hUmin (fun j => (bN j : U →ₗ[k] V)) hli
        fun j a ha x => hNM (bN j).2 a ha x
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Module.finrank_pi_fintype] using this
    rw [Finset.card_insert_of_notMem ht, pow_succ]
    exact (Nat.mul_le_mul hih hU2).trans hprod

end TensorBoundAux

end CosetCSP
