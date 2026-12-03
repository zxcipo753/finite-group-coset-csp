/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LiftGroups
import CosetCSP.Proofs.QuotientPush

/-!
# Coherent lifts through central kernels, and retractions of consistent families

Tools for lifting over a class of groups that is not Phase A.

* Normal subgroups that each map onto a perfect subgroup do so together.
* Two surjections onto monolithic groups, neither of which is a quotient of the other modulo its
  monolith, are either coupled by an isomorphism or independent on the monoliths.
* A perfect group of tuples of quotient elements has coherent lifts: if the kernels are abelian and
  centralized by the chosen subgroups, and every tuple has a lift in each of a set of local
  subgroups, then it has one global lift whose restrictions lie in all of them.
* The image of a consistent family under coordinatewise maps into subgroups, when the maps keep
  every set of the family, is a consistent family on the restricted instance.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace CoherentLiftAux

/-! ## Perfect images -/

section Images

variable {H Q : Type*} [Group H] [Group Q]

/-- Two normal subgroups that map onto a perfect subgroup do so together. -/
theorem le_map_inf (f : H →* Q) {M : Subgroup Q} (hM : ⁅M, M⁆ = M) (E F : Subgroup H)
    [E.Normal] [F.Normal] (hE : M ≤ E.map f) (hF : M ≤ F.map f) : M ≤ (E ⊓ F).map f :=
  calc M = ⁅M, M⁆ := hM.symm
    _ ≤ ⁅E.map f, F.map f⁆ := Subgroup.commutator_mono hE hF
    _ = ⁅E, F⁆.map f := (Subgroup.map_commutator _ _ _).symm
    _ ≤ (E ⊓ F).map f := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)

/-- Finitely many normal subgroups that map onto a perfect subgroup do so together. -/
theorem le_map_iInf {ι : Type*} [Finite ι] (f : H →* Q) (hf : Function.Surjective f)
    {M : Subgroup Q} (hM : ⁅M, M⁆ = M) (E : ι → Subgroup H) [∀ i, (E i).Normal]
    (hE : ∀ i, M ≤ (E i).map f) : M ≤ (⨅ i, E i).map f := by
  classical
  have key : ∀ s : Finset ι, ∃ F : Subgroup H, F.Normal ∧ M ≤ F.map f ∧ ∀ i ∈ s, F ≤ E i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨⊤, inferInstance, ?_, by simp⟩
      rw [Subgroup.map_top_of_surjective f hf]
      exact le_top
    | insert i s _ ih =>
      obtain ⟨F, hF, hMF, hle⟩ := ih
      have := hF
      refine ⟨E i ⊓ F, inferInstance, le_map_inf f hM (E i) F (hE i) hMF, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_left
      · exact inf_le_right.trans (hle j hj)
  cases nonempty_fintype ι
  obtain ⟨F, _, hMF, hle⟩ := key Finset.univ
  exact hMF.trans (Subgroup.map_mono (le_iInf fun i => hle i (Finset.mem_univ i)))

/-- A perfect subgroup of the range of a homomorphism of finite groups is the image of a perfect
subgroup. -/
theorem exists_perfect_over [Finite H] [Finite Q] (f : H →* Q) {P : Subgroup Q}
    (hP : ⁅P, P⁆ = P) (hrange : P ≤ f.range) :
    ∃ M : Subgroup H, ⁅M, M⁆ = M ∧ M.map f = P := by
  let g : P.comap f →* P := (f.comp (P.comap f).subtype).codRestrict P fun a => a.2
  have hg : Function.Surjective g := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := hrange hq
    exact ⟨⟨a, hq⟩, rfl⟩
  have htop : derivedLimit P = ⊤ := by
    refine top_le_iff.mp (LiftAux.perfect_le_derivedLimit ?_)
    apply Subgroup.map_injective P.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hP]
  refine ⟨(derivedLimit (P.comap f)).map (P.comap f).subtype,
    LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _, ?_⟩
  have h1 : (derivedLimit (P.comap f)).map g = ⊤ := by
    rw [LiftAux.map_derivedLimit g hg, htop]
  have h2 : f.comp (P.comap f).subtype = P.subtype.comp g := rfl
  rw [Subgroup.map_map, h2, ← Subgroup.map_map, h1, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

end Images

/-! ## Two monolithic quotients -/

/-- Two surjections onto groups in which every non-trivial normal subgroup contains `M₁`,
respectively `M₂`, where neither group is a quotient of the other modulo that subgroup: either the
surjections differ by an isomorphism, or each kernel maps onto the other monolith. -/
theorem coupled_or_independent {H K₁ K₂ : Type*} [Group H] [Group K₁] [Group K₂]
    (f₁ : H →* K₁) (f₂ : H →* K₂) (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂)
    (M₁ : Subgroup K₁) (M₂ : Subgroup K₂)
    (mono₁ : ∀ N : Subgroup K₁, N.Normal → N ≠ ⊥ → M₁ ≤ N)
    (mono₂ : ∀ N : Subgroup K₂, N.Normal → N ≠ ⊥ → M₂ ≤ N)
    (nq₁ : ∀ g : K₁ →* K₂, Function.Surjective g → ¬ M₁ ≤ g.ker)
    (nq₂ : ∀ g : K₂ →* K₁, Function.Surjective g → ¬ M₂ ≤ g.ker) :
    (∃ φ : K₁ ≃* K₂, ∀ h, f₂ h = φ (f₁ h)) ∨
      (M₁ ≤ f₂.ker.map f₁ ∧ M₂ ≤ f₁.ker.map f₂) := by
  have n1 : (f₂.ker.map f₁).Normal := Subgroup.Normal.map inferInstance f₁ h₁
  have n2 : (f₁.ker.map f₂).Normal := Subgroup.Normal.map inferInstance f₂ h₂
  by_cases e1 : f₂.ker.map f₁ = ⊥
  · have hle : f₂.ker ≤ f₁.ker := (Subgroup.map_eq_bot_iff _).mp e1
    let g : K₂ →* K₁ := f₂.liftOfSurjective h₂ ⟨f₁, hle⟩
    have hg : ∀ h, g (f₂ h) = f₁ h := fun h =>
      f₂.liftOfRightInverse_comp_apply _ _ ⟨f₁, hle⟩ h
    have gsurj : Function.Surjective g := fun a => by
      obtain ⟨h, rfl⟩ := h₁ a
      exact ⟨f₂ h, hg h⟩
    have ginj : Function.Injective g := by
      refine (MonoidHom.ker_eq_bot_iff g).mp ?_
      by_contra hne
      exact nq₂ g gsurj (mono₂ _ inferInstance hne)
    let e := MulEquiv.ofBijective g ⟨ginj, gsurj⟩
    refine Or.inl ⟨e.symm, fun h => ?_⟩
    rw [← hg h]
    exact (e.symm_apply_apply (f₂ h)).symm
  by_cases e2 : f₁.ker.map f₂ = ⊥
  · have hle : f₁.ker ≤ f₂.ker := (Subgroup.map_eq_bot_iff _).mp e2
    let g : K₁ →* K₂ := f₁.liftOfSurjective h₁ ⟨f₂, hle⟩
    have hg : ∀ h, g (f₁ h) = f₂ h := fun h =>
      f₁.liftOfRightInverse_comp_apply _ _ ⟨f₂, hle⟩ h
    have gsurj : Function.Surjective g := fun a => by
      obtain ⟨h, rfl⟩ := h₂ a
      exact ⟨f₁ h, hg h⟩
    have ginj : Function.Injective g := by
      refine (MonoidHom.ker_eq_bot_iff g).mp ?_
      by_contra hne
      exact nq₁ g gsurj (mono₁ _ inferInstance hne)
    exact Or.inl ⟨MulEquiv.ofBijective g ⟨ginj, gsurj⟩, fun h => (hg h).symm⟩
  exact Or.inr ⟨mono₁ _ n1 e1, mono₂ _ n2 e2⟩

/-! ## Coherent lifts -/

/-- A commutator does not change when its entries are multiplied by elements that commute with both
of them and with each other. -/
theorem commutator_mul_central {G : Type*} [Group G] {a b u v : G} (hau : Commute a u)
    (hav : Commute a v) (hbu : Commute b u) (huv : Commute u v) :
    ⁅a * u, b * v⁆ = ⁅a, b⁆ := by
  have h1 : u * (b * v) = b * v * u := (Commute.mul_right hbu.symm huv).eq
  have h2 : v * a⁻¹ = a⁻¹ * v := (hav.symm.inv_right).eq
  have _ := hau
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev, mul_assoc a u, h1]
  calc a * (b * v * u) * (u⁻¹ * a⁻¹) * (v⁻¹ * b⁻¹)
      = a * b * (v * a⁻¹) * v⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * v) * v⁻¹ * b⁻¹ := by rw [h2]
    _ = a * b * a⁻¹ * b⁻¹ := by group

/-- Coherent lifts. Let the kernel of every `π x` be abelian and centralized by `M x`, let `L` be a
perfect group of tuples of the quotients whose coordinates have preimages in `M x`, and suppose that
for each of a set of scopes every element of `L` has a lift to the scope inside the local group of
the scope. Then every element of `L` has a global lift with coordinates in the `M x` whose
restriction to every scope lies in the local group. -/
theorem exists_coherent_lift {X : Type*} {K Kb : X → Type*} [∀ x, Group (K x)]
    [∀ x, Group (Kb x)] (π : ∀ x, K x →* Kb x)
    (hab : ∀ x, ∀ a ∈ (π x).ker, ∀ b ∈ (π x).ker, a * b = b * a)
    (M : ∀ x, Subgroup (K x)) (hMc : ∀ x, ∀ m ∈ M x, ∀ z ∈ (π x).ker, m * z = z * m)
    (L : Subgroup (∀ x, Kb x)) (hL : ⁅L, L⁆ = L)
    (hLM : ∀ x, ∀ l ∈ L, ∃ m ∈ M x, π x m = l x)
    {τ : Type*} (S : τ → Finset X) (H : ∀ t, Subgroup (∀ x : S t, K x.1))
    (hH : ∀ t, ∀ l ∈ L, ∃ h ∈ H t, ∀ x : S t, π x.1 (h x) = l x.1)
    (l : ∀ x, Kb x) (hl : l ∈ L) :
    ∃ g : ∀ x, K x, (∀ x, g x ∈ M x) ∧ (∀ x, π x (g x) = l x) ∧
      ∀ t, (fun x : S t => g x.1) ∈ H t := by
  let P : (∀ x, K x) →* (∀ x, Kb x) :=
    MonoidHom.pi fun x => (π x).comp (Pi.evalMonoidHom K x)
  let res : ∀ t, (∀ x, K x) →* (∀ x : S t, K x.1) := fun t =>
    MonoidHom.pi fun x => Pi.evalMonoidHom K x.1
  let G : Subgroup (∀ x, K x) :=
    Subgroup.pi Set.univ M ⊓ L.comap P ⊓ ⨅ t, (H t).comap (res t)
  have key : L ≤ G.map P := by
    conv_lhs => rw [← hL]
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    choose g1 g1M g1π using fun x => hLM x a ha
    choose g2 g2M g2π using fun x => hLM x b hb
    have P1 : P g1 = a := funext g1π
    have P2 : P g2 = b := funext g2π
    have Pc : P ⁅g1, g2⁆ = ⁅a, b⁆ := by rw [map_commutatorElement, P1, P2]
    refine ⟨⁅g1, g2⁆, ⟨⟨fun x _ => ?_, ?_⟩, ?_⟩, Pc⟩
    · change ⁅g1 x, g2 x⁆ ∈ M x
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (g1M x) (g2M x)) (inv_mem (g1M x))) (inv_mem (g2M x))
    · change P ⁅g1, g2⁆ ∈ L
      rw [Pc, ← hL]
      exact Subgroup.commutator_mem_commutator ha hb
    · refine Subgroup.mem_iInf.mpr fun t => ?_
      obtain ⟨h1, h1m, h1π⟩ := hH t a ha
      obtain ⟨h2, h2m, h2π⟩ := hH t b hb
      change res t ⁅g1, g2⁆ ∈ H t
      have e : res t ⁅g1, g2⁆ = ⁅h1, h2⁆ := by
        funext x
        change ⁅g1 x.1, g2 x.1⁆ = ⁅h1 x, h2 x⁆
        have z1 : (g1 x.1)⁻¹ * h1 x ∈ (π x.1).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, g1π, h1π, inv_mul_cancel]
        have z2 : (g2 x.1)⁻¹ * h2 x ∈ (π x.1).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, g2π, h2π, inv_mul_cancel]
        have key := commutator_mul_central (a := g1 x.1) (b := g2 x.1)
          (u := (g1 x.1)⁻¹ * h1 x) (v := (g2 x.1)⁻¹ * h2 x)
          (hMc x.1 _ (g1M x.1) _ z1) (hMc x.1 _ (g1M x.1) _ z2)
          (hMc x.1 _ (g2M x.1) _ z1) (hab x.1 _ z1 _ z2)
        rw [mul_inv_cancel_left, mul_inv_cancel_left] at key
        exact key.symm
      rw [e, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem h1m h2m) (inv_mem h1m)) (inv_mem h2m)
  obtain ⟨g, ⟨⟨gM, _⟩, gH⟩, gP⟩ := key hl
  exact ⟨g, fun x => gM x (Set.mem_univ x), fun x => congrFun gP x,
    fun t => Subgroup.mem_iInf.mp gH t⟩

end CoherentLiftAux

/-! ## Retracting a consistent family -/

namespace CoherentLiftAux

open MaltsevClosure

/-- Two sums over all elements of one finite type agree when their terms agree. -/
theorem sum_univ_congr {α : Type*} {inst₁ inst₂ : Fintype α} {f g : α → ℤ} (h : ∀ a, f a = g a) :
    @Finset.sum α ℤ _ (@Finset.univ α inst₁) f = @Finset.sum α ℤ _ (@Finset.univ α inst₂) g := by
  rw [Subsingleton.elim inst₁ inst₂, funext h]

/-- Let `S` be a `Coh_k`-family and `ρ x` maps from the domains into subgroups `Q x` such that every
tuple of the family stays in its set after the maps are applied. Then the images form a
`Coh_k`-family of the instance restricted to the subgroups. -/
theorem image_restrict_isCohFamily (J : Instance) {k : ℕ} {S : J.Family}
    (hS : J.IsCohFamily k S) (Q : ∀ x, Subgroup (J.K x)) (ρ : ∀ x, J.K x → Q x)
    (hρ : ∀ U : Finset J.X, U.card ≤ k → ∀ s ∈ S U,
      (fun x : U => ((ρ x.1 (s x) : Q x.1) : J.K x.1)) ∈ S U) :
    (J.restrictDomains Q).IsCohFamily k
      (fun U => (fun (s : J.Local U) (x : U) => ρ x.1 (s x)) '' S U) where
  subset_localSol U hU := by
    rintro _ ⟨s, hs, rfl⟩ c h
    exact hS.subset_localSol U hU (hρ U hU s hs) c h
  restrict_mem U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨J.restrict h s, hS.restrict_mem U W h hU s hs, rfl⟩
  exists_extension U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hS.exists_extension U W h hU s hs
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exists_pinned := fun (U₀ : Finset J.X) hU₀ => by
    rintro _ ⟨s₀, hs, rfl⟩
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ s₀ hs
    let instQ : ∀ x, Fintype (Q x) := (J.restrictDomains Q).fintypeK
    let f : ∀ U : Finset J.X, J.Local U → (∀ x : U, Q x.1) := fun _ s x => ρ x.1 (s x)
    let pushed : ∀ U : Finset J.X, (∀ x : U, Q x.1) → ℤ := fun U => push (f U) (w U)
    refine ⟨pushed, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro (U : Finset J.X) hU t' ht'
      refine push_eq_zero _ _ _ fun t e => ?_
      exact hw.support U hU t fun ht => ht' ⟨t, ht, e⟩
    · intro (U : Finset J.X) hU
      have total : ∑ t' : (∀ x : U, Q x.1), pushed U t' = 1 :=
        (sum_push _ _).trans (hw.sum_one U hU)
      exact Eq.trans (sum_univ_congr fun _ => rfl) total
    · intro (U : Finset J.X) (W : Finset J.X) h hU s' _
      have m : push (J.restrict h) (w U) = w W :=
        funext (marginal_all hS.restrict_mem hw U W h hU)
      have e : push (fun (t' : ∀ x : U, Q x.1) (x : W) => t' ⟨x.1, h x.2⟩)
            (push (f U) (w U)) = push (f W) (w W) := by
        rw [← m, push_comp, push_comp]
        rfl
      refine Eq.trans (sum_univ_congr fun t => ?_) (congrFun e s')
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    · intro t'
      have point : w U₀ = fun t => if t = s₀ then 1 else 0 := funext hp
      have e : push (f U₀) (w U₀) = fun t' => if t' = f U₀ s₀ then 1 else 0 := by
        rw [point, push_indicator]
      exact congrFun e t'

end CoherentLiftAux

end CosetCSP
