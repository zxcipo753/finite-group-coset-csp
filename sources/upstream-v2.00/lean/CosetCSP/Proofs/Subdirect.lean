/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Pinning

/-!
# The subdirect reduction (Proposition 2.5(1))

Every variable `x` of an instance is split into a finite family of variables `(x, j)`, along an
injective homomorphism of its domain group into a product of groups `B x j`. `Coh_k` accepts the
split instance when it accepts the instance, and a solution of the split instance gives a solution
of the instance. Both parts of Proposition 2.5(1) follow.
-/

open scoped Pointwise

namespace CosetCSP

namespace SubdirectAux

open PinningAux

/-- A coset instance of arity `0` has a solution. -/
theorem sol_nonempty_of_arity_zero (J : Instance) (hJ : J.IsCoset) (har : J.Arity 0) :
    J.Sol.Nonempty := by
  refine ⟨1, fun c => ?_⟩
  obtain ⟨H, g, hg⟩ := hJ c
  have hempty : J.scope c = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (har c))
  have h1 : J.proj (J.scope c) 1 = g := by
    funext x
    have hx : x.1 ∈ (∅ : Finset J.X) := hempty ▸ x.2
    exact absurd hx (Finset.notMem_empty _)
  rw [h1, hg]
  exact ⟨1, H.one_mem, by simp⟩

/-- The image of a left coset under a group homomorphism is a left coset. -/
theorem image_leftCoset {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (g : G) (s : Set G) :
    φ '' (g • s) = φ g • (φ '' s) := by
  rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  simp

section Split

variable (J : Instance) (ι : J.X → Type) [∀ x, Fintype (ι x)] (B : ∀ x, ι x → Type)
  [∀ x j, Group (B x j)] [∀ x j, Finite (B x j)] (f : ∀ x, J.K x →* ∀ j, B x j)

/-! ## The split instance -/

/-- The new variables above a set `U` of old variables. -/
def above (U : Finset J.X) : Finset (Σ x, ι x) :=
  U.sigma (fun _ => Finset.univ)

theorem mem_above {U : Finset J.X} {p : Σ x, ι x} : p ∈ above J ι U ↔ p.1 ∈ U := by
  simp [above]

/-- The tuple on the new variables `V` given by a tuple on a set `U` of old variables that contains
every old variable under `V`. -/
def push (U : Finset J.X) (V : Finset (Σ x, ι x)) (h : ∀ p ∈ V, p.1 ∈ U) :
    J.Local U →* (∀ p : V, B p.1.1 p.1.2) where
  toFun s p := f p.1.1 (s ⟨p.1.1, h p.1 p.2⟩) p.1.2
  map_one' := by
    funext p
    show f p.1.1 1 p.1.2 = 1
    rw [map_one]
    rfl
  map_mul' s t := by
    funext p
    show f p.1.1 (s ⟨p.1.1, h p.1 p.2⟩ * t ⟨p.1.1, h p.1 p.2⟩) p.1.2 =
      f p.1.1 (s ⟨p.1.1, h p.1 p.2⟩) p.1.2 * f p.1.1 (t ⟨p.1.1, h p.1 p.2⟩) p.1.2
    rw [map_mul]
    rfl

/-- The split instance: its variables are the pairs `(x, j)`, with domain `B x j`. Every constraint
becomes its image on the split scope, and for every old variable `x` one more constraint says that
the tuple on the pairs above `x` is the image of an element of the domain of `x`. -/
noncomputable def splitInst : Instance where
  X := Σ x, ι x
  decEqX := Classical.decEq _
  K := fun p => B p.1 p.2
  fintypeK := fun _ => Fintype.ofFinite _
  decEqK := fun _ => Classical.decEq _
  C := J.C ⊕ J.X
  scope := fun c => above J ι (Sum.elim J.scope (fun x => {x}) c)
  rel := fun c =>
    match c with
    | .inl c => push J ι B f (J.scope c) (above J ι (J.scope c))
        (fun _ hp => (mem_above J ι).mp hp) '' J.rel c
    | .inr x => Set.range (push J ι B f {x} (above J ι {x})
        (fun _ hp => (mem_above J ι).mp hp))

theorem split_isCoset (hJ : J.IsCoset) : (splitInst J ι B f).IsCoset := by
  rintro (c | x)
  · obtain ⟨H, g, hg⟩ := hJ c
    let φ := push J ι B f (J.scope c) (above J ι (J.scope c))
      (fun _ hp => (mem_above J ι).mp hp)
    refine ⟨H.map φ, φ g, ?_⟩
    show φ '' J.rel c = φ g • ((H.map φ : Subgroup _) : Set _)
    rw [hg, Subgroup.coe_map]
    exact image_leftCoset φ g _
  · let φ := push J ι B f {x} (above J ι {x}) (fun _ hp => (mem_above J ι).mp hp)
    refine ⟨φ.range, 1, ?_⟩
    show Set.range φ = (1 : ∀ p : above J ι {x}, B p.1.1 p.1.2) • ((φ.range : Subgroup _) : Set _)
    rw [one_smul, MonoidHom.coe_range]

theorem split_arity {r M : ℕ} (har : J.Arity r) (hr : 1 ≤ r)
    (hcard : ∀ x, Fintype.card (ι x) ≤ M) : (splitInst J ι B f).Arity (r * M) := by
  have h : ∀ U : Finset J.X, (above J ι U).card ≤ U.card * M := by
    intro U
    rw [above, Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul U _ M (fun x _ => ?_)).trans (by simp)
    simpa using hcard x
  rintro (c | x)
  · exact (h (J.scope c)).trans (Nat.mul_le_mul_right M (har c))
  · exact (h {x}).trans (Nat.mul_le_mul_right M (by simpa using hr))

/-! ## The family of the split instance -/

/-- The old variables under a set of new variables. -/
def old (V : Finset (Σ x, ι x)) : Finset J.X :=
  V.image Sigma.fst

omit [∀ x, Fintype (ι x)] in
theorem mem_old {V : Finset (Σ x, ι x)} {p : Σ x, ι x} (h : p ∈ V) : p.1 ∈ old J ι V :=
  Finset.mem_image_of_mem _ h

omit [∀ x, Fintype (ι x)] in
theorem old_mono {V W : Finset (Σ x, ι x)} (h : W ⊆ V) : old J ι W ⊆ old J ι V :=
  Finset.image_subset_image h

omit [∀ x, Fintype (ι x)] in
theorem card_old (V : Finset (Σ x, ι x)) : (old J ι V).card ≤ V.card :=
  Finset.card_image_le

/-- `push`, as a map into the tuples of the split instance. -/
def toSplit (U : Finset J.X) (V : Finset (Σ x, ι x)) (h : ∀ p ∈ V, p.1 ∈ U) (s : J.Local U) :
    (splitInst J ι B f).Local V :=
  push J ι B f U V h s

/-- The pushed-forward family: on `V`, the images of the tuples of the family on the old variables
under `V`. -/
def splitFam (S : J.Family) : (splitInst J ι B f).Family :=
  fun V => toSplit J ι B f (old J ι V) V (fun _ hp => mem_old J ι hp) '' S (old J ι V)

/-- The pushed-forward weights. -/
noncomputable def splitWeights (w : J.Weights) : (splitInst J ι B f).Weights :=
  fun V => mapWeight (toSplit J ι B f (old J ι V) V (fun _ hp => mem_old J ι hp))
    (w (old J ι V))

theorem split_isCoh {r k : ℕ} (har : J.Arity r) (hrk : r ≤ k) {S : J.Family}
    (hS : J.IsCohFamily k S) : (splitInst J ι B f).IsCohFamily k (splitFam J ι B f S) := by
  have hold : ∀ V : Finset (Σ x, ι x), V.card ≤ k → (old J ι V).card ≤ k := fun V hV =>
    (card_old J ι V).trans hV
  refine
    { subset_localSol := ?_, restrict_mem := ?_, exists_extension := ?_, exists_pinned := ?_ }
  · rintro V hV _ ⟨s, hs, rfl⟩ (c | x) h
    · have hsW := hS.restrict_mem (old J ι V) (old J ι V ∩ J.scope c) Finset.inter_subset_left
        (hold V hV) s hs
      obtain ⟨s', hs', e⟩ := hS.exists_extension (J.scope c) (old J ι V ∩ J.scope c)
        Finset.inter_subset_right ((har c).trans hrk) _ hsW
      have hrel : s' ∈ J.rel c :=
        hS.subset_localSol (J.scope c) ((har c).trans hrk) hs' c (Finset.Subset.refl _)
      refine ⟨s', hrel, ?_⟩
      funext p
      have hp1 : p.1.1 ∈ J.scope c := (mem_above J ι).mp p.2
      have hp2 : p.1.1 ∈ old J ι V := mem_old J ι (h p.2)
      exact congrArg (fun a => f p.1.1 a p.1.2)
        (congrFun e ⟨p.1.1, Finset.mem_inter.mpr ⟨hp2, hp1⟩⟩)
    · by_cases hx : x ∈ old J ι V
      · exact ⟨J.restrict (Finset.singleton_subset_iff.mpr hx) s, rfl⟩
      · refine ⟨1, ?_⟩
        funext p
        have hp : p.1.1 = x := Finset.mem_singleton.mp ((mem_above J ι).mp p.2)
        have hmem : p.1.1 ∈ old J ι V := mem_old J ι (h p.2)
        rw [hp] at hmem
        exact absurd hmem hx
  · rintro V W h hV _ ⟨s, hs, rfl⟩
    exact ⟨J.restrict (old_mono J ι h) s,
      hS.restrict_mem _ _ (old_mono J ι h) (hold V hV) s hs, rfl⟩
  · rintro V W h hV _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, e⟩ := hS.exists_extension _ _ (old_mono J ι h) (hold V hV) s hs
    refine ⟨toSplit J ι B f (old J ι V) V (fun _ hp => mem_old J ι hp) u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← e]
    rfl
  · rintro V₀ hV₀ _ ⟨s₀, hs₀, rfl⟩
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned _ (hold V₀ hV₀) s₀ hs₀
    refine ⟨splitWeights J ι B f w, ?_, ?_⟩
    · refine { support := ?_, sum_one := ?_, marginal := ?_ }
      · intro V hV t ht
        simp only [splitWeights, mapWeight]
        refine Finset.sum_eq_zero (fun s _ => ?_)
        by_cases e : toSplit J ι B f (old J ι V) V (fun _ hp => mem_old J ι hp) s = t
        · have h0 : w (old J ι V) s = 0 :=
            hw.support _ (hold V hV) s (fun hs => ht ⟨s, hs, e⟩)
          simp [h0]
        · simp [e]
      · intro V hV
        exact (sum_mapWeight _ _).trans (hw.sum_one _ (hold V hV))
      · intro V W h hV t _
        simp only [splitWeights]
        rw [sum_ite_mapWeight _ _ (fun u => (splitInst J ι B f).restrict h u = t)]
        exact sum_ite_restrict J hS.restrict_mem hw (old_mono J ι h) (hold V hV)
          (fun v => toSplit J ι B f (old J ι W) W (fun _ hp => mem_old J ι hp) v = t)
    · intro t
      have hw₀ : w (old J ι V₀) = fun s => if s = s₀ then 1 else 0 := funext hp
      simp only [splitWeights]
      rw [hw₀]
      exact mapWeight_indicator _ _ _

theorem split_nonempty {k : ℕ} {S : J.Family} (hS : J.IsCohFamily k S) (hne : (S ∅).Nonempty) :
    (splitFam J ι B f S ∅).Nonempty := by
  obtain ⟨s, hs⟩ := hne
  have h0 : old J ι ∅ = ∅ := Finset.image_empty _
  obtain ⟨u, hu, -⟩ := hS.exists_extension (old J ι ∅) ∅ (Finset.empty_subset _)
    (by rw [h0]; simp) s hs
  exact ⟨_, u, hu, rfl⟩

/-- A solution of the split instance gives a solution of the instance. -/
theorem split_sol (hf : ∀ x, Function.Injective (f x)) (h : (splitInst J ι B f).Sol.Nonempty) :
    J.Sol.Nonempty := by
  obtain ⟨z, hz⟩ := h
  have key : ∀ x : J.X, ∃ a : J.K x, ∀ j : ι x,
      f x a j = (z : ∀ p : Σ x, ι x, B p.1 p.2) ⟨x, j⟩ := by
    intro x
    obtain ⟨v, hv⟩ := hz (Sum.inr x)
    refine ⟨v ⟨x, Finset.mem_singleton_self x⟩, fun j => ?_⟩
    exact congrFun hv ⟨Sigma.mk x j, (mem_above J ι).mpr (Finset.mem_singleton_self x)⟩
  choose y hy using key
  refine ⟨y, fun c => ?_⟩
  obtain ⟨t, ht, e⟩ := hz (Sum.inl c)
  have hproj : J.proj (J.scope c) y = t := by
    funext x
    apply hf x.1
    funext j
    exact (hy x.1 j).trans
      (congrFun e ⟨Sigma.mk x.1 j, (mem_above J ι).mpr x.2⟩).symm
  rw [hproj]
  exact ht

/-- The splitting argument: if every domain group embeds in a product of at most `M` groups of the
class `𝒦'`, and `Coh_k` solves the instances of arity `r * M` over `𝒦'`, then an instance of arity
`r` that `Coh_k` accepts has a solution. -/
theorem sol_nonempty_of_split {r M k : ℕ} (hJ : J.IsCoset) (har : J.Arity r) (hr : 1 ≤ r)
    (hf : ∀ x, Function.Injective (f x)) (hcard : ∀ x, Fintype.card (ι x) ≤ M) (hM : 1 ≤ M)
    {𝒦' : GroupClass} (hB : ∀ x j, 𝒦' (B x j)) (hsolve : CohSolves 𝒦' (r * M) k)
    (hacc : J.Accepts k) : J.Sol.Nonempty := by
  have hrk : r ≤ k := (Nat.le_mul_of_pos_right r hM).trans hsolve.1
  have hS := fixpoint_isCoh J k
  refine split_sol J ι B f hf (hsolve.2 (splitInst J ι B f) (split_isCoset J ι B f hJ)
    (fun p => hB p.1 p.2) (split_arity J ι B f har hr hcard) ?_)
  exact accepts_of_family _ (split_isCoh J ι B f har hrk hS) (split_nonempty J ι B f hS hacc)

end Split

end SubdirectAux

open SubdirectAux

/-- Proposition 2.5(1), subdirect reduction: let `N₁`, `N₂` be normal subgroups of `Γ` with trivial
intersection. If `Coh_k` solves the instances of arity `2 r` over a class `𝒦` together with `Γ / N₁`
and `Γ / N₂`, then `Coh_k` solves the instances of arity `r` over `𝒦` together with `Γ`. -/
theorem prop_2_5_1_proved (𝒦 : GroupClass) (Γ : Type) [Group Γ] [Finite Γ] (N₁ N₂ : Subgroup Γ)
    [N₁.Normal] [N₂.Normal] (hN : N₁ ⊓ N₂ = ⊥) (r k : ℕ)
    (hsolve : CohSolves
      (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ ⧸ N₁) ∨ Nonempty (K ≃* Γ ⧸ N₂))
      (2 * r) k) :
    CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r k := by
  have hrk := hsolve.1
  refine ⟨by omega, fun J hJ hover har hacc => ?_⟩
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    exact sol_nonempty_of_arity_zero J hJ har
  have key : ∀ x : J.X, ∃ (ι : Type) (_ : Fintype ι) (B : ι → Type) (_ : ∀ j, Group (B j))
      (_ : ∀ j, Finite (B j)) (f : J.K x →* ∀ j, B j), Function.Injective f ∧
      (∀ j, 𝒦 (B j) ∨ Nonempty (B j ≃* Γ ⧸ N₁) ∨ Nonempty (B j ≃* Γ ⧸ N₂)) ∧
      Fintype.card ι ≤ 2 := by
    intro x
    rcases hover x with h | ⟨⟨e⟩⟩
    · refine ⟨Unit, inferInstance, fun _ => J.K x, fun _ => J.groupK x,
        fun _ => (inferInstance : Finite (J.K x)),
        MonoidHom.pi (fun _ => MonoidHom.id (J.K x)), ?_, fun _ => Or.inl h, by simp⟩
      intro a b hab
      exact congrFun hab ()
    · let N : Bool → Subgroup Γ := fun b => cond b N₂ N₁
      have hnormal : ∀ b, (N b).Normal := fun b =>
        match b with
        | false => (inferInstance : N₁.Normal)
        | true => (inferInstance : N₂.Normal)
      refine ⟨Bool, inferInstance, fun b => Γ ⧸ N b, fun b => inferInstance,
        fun b => inferInstance,
        MonoidHom.pi (fun b => (QuotientGroup.mk' (N b)).comp e.toMonoidHom), ?_, ?_, by simp⟩
      · rw [injective_iff_map_eq_one]
        intro a ha
        have h1 : e a ∈ N false :=
          (QuotientGroup.eq_one_iff (N := N false) (e a)).mp (congrFun ha false)
        have h2 : e a ∈ N true :=
          (QuotientGroup.eq_one_iff (N := N true) (e a)).mp (congrFun ha true)
        have h3 : e a ∈ N₁ ⊓ N₂ := ⟨h1, h2⟩
        rw [hN, Subgroup.mem_bot] at h3
        exact e.map_eq_one_iff.mp h3
      · intro b
        cases b
        · exact Or.inr (Or.inl ⟨MulEquiv.refl _⟩)
        · exact Or.inr (Or.inr ⟨MulEquiv.refl _⟩)
  choose ι instι B instG instF f hf hB hcard using key
  have hsolve' : CohSolves
      (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ ⧸ N₁) ∨ Nonempty (K ≃* Γ ⧸ N₂))
      (r * 2) k := by
    rw [mul_comm]
    exact hsolve
  exact sol_nonempty_of_split J ι B f hJ har hr hf hcard one_le_two hB hsolve' hacc

/-- Proposition 2.5(1), "In particular": if every finite family drawn from a class of groups is
solved by constant-width `Coh_k` at every arity, the same holds for the class of the subdirect
products of finitely many of its groups (direct products among them). -/
theorem prop_2_5_1_products_proved (𝒦 : GroupClass) (h : SolvedAtEveryArity 𝒦) :
    SolvedAtEveryArity (fun (Γ : Type) [Group Γ] => IsSubdirectProductOf 𝒦 Γ) := by
  intro ι _ G _ hG r hr
  have hG' : ∀ i, IsSubdirectProductOf 𝒦 (G i) := hG
  unfold IsSubdirectProductOf at hG'
  choose m B instB φ hB hinj hsurj using hG'
  obtain ⟨_⟩ := nonempty_fintype ι
  let M : ℕ := Finset.univ.sup m + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  have hrM : 1 ≤ r * M := hr.trans (Nat.le_mul_of_pos_right r hM)
  obtain ⟨k, hk⟩ := h (Σ i, Fin (m i)) (fun p => B p.1 p.2) (fun p => hB p.1 p.2) (r * M) hrM
  refine ⟨k, (Nat.le_mul_of_pos_right r hM).trans hk.1, fun J hJ hover har hacc => ?_⟩
  choose i he using hover
  let e : ∀ x, J.K x ≃* G (i x) := fun x => Classical.choice (he x)
  have hfin : ∀ (x : J.X) (j : Fin (m (i x))), Finite (B (i x) j) := fun x j => by
    have : Finite (G (i x)) := Finite.of_equiv (J.K x) (e x).toEquiv
    exact Finite.of_surjective _ (hsurj (i x) j)
  have hcard : ∀ x : J.X, Fintype.card (Fin (m (i x))) ≤ M := fun x => by
    rw [Fintype.card_fin]
    exact (Finset.le_sup (f := m) (Finset.mem_univ (i x))).trans (Nat.le_succ _)
  exact sol_nonempty_of_split J (fun x => Fin (m (i x))) (fun x j => B (i x) j)
    (fun x => (φ (i x)).comp (e x).toMonoidHom) hJ har hr
    (fun x => (hinj (i x)).comp (e x).injective) hcard hM
    (𝒦' := familyClass (fun p : Σ i, Fin (m i) => B p.1 p.2))
    (fun x j => ⟨⟨i x, j⟩, ⟨MulEquiv.refl _⟩⟩) hk hacc

end CosetCSP
