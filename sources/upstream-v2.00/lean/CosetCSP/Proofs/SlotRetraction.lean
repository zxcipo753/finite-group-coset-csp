/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.CoherentLifts
import CosetCSP.Proofs.Radical
import CosetCSP.Proofs.Pinning
import CosetCSP.Proofs.MaltsevClosure
import CosetCSP.Defs.Slots

/-!
# Retraction of a consistent family onto a Phase-A instance through monolith slots

Let every domain group of an instance carry an abelian normal subgroup `Z`, a normal subgroup `A`
with Phase-A quotient, and finitely many surjections (the *slots*) onto monolithic Phase-B groups
with non-abelian monolith, no one of which is a quotient of another modulo its monolith. Suppose
that on every set of at most `k` variables a `Coh_k`-family has exactly the image, modulo the groups
`Z`, of one group of tuples, which is onto every coordinate. Then there are coordinatewise maps into
the joint preimages of the chosen supplements of the monoliths that keep the family. If these
preimages are Phase A and `Coh_k` solves the Phase-A instances, the instance has a solution.

The maps are built class by class: slots are *coupled* when the group of tuples sees them through an
isomorphism. For every class there is a perfect group of tuples that fills the monolith of the class
and is trivial in every other slot, and its elements have coherent lifts to the domains.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace SlotAux

open CoherentLiftAux

/-! ## The data on one domain group -/

/-- The slots on a domain group `D`: an abelian normal subgroup `Z`, a normal subgroup `A`
containing it with Phase-A quotient, and the slot maps. -/
structure SlotBase (D : Type) [Group D] where
  /-- The abelian normal subgroup. -/
  Z : Subgroup D
  Z_normal : Z.Normal
  Z_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a
  /-- The subgroup with Phase-A quotient. -/
  A : Subgroup D
  A_normal : A.Normal
  Z_le_A : Z ≤ A
  phaseA : IsPhaseA (D ⧸ A)
  /-- The number of slots. -/
  count : ℕ
  /-- The slot quotients. -/
  Kt : Fin count → Type
  group : ∀ j, Group (Kt j)
  finite : ∀ j, Finite (Kt j)
  /-- The slot maps. -/
  map : ∀ j, D →* Kt j
  map_surjective : ∀ j, Function.Surjective (map j)
  Z_le_ker : ∀ j, Z ≤ (map j).ker
  ker_injective : Function.Injective fun j => (map j).ker
  phaseB : ∀ j, IsPhaseB (Kt j)
  monolithic : ∀ j, IsMonolithic (Kt j)
  nonabelian : ∀ j, ¬ ∀ a ∈ socle (Kt j), ∀ b ∈ socle (Kt j), a * b = b * a
  solvable : Group.IsSolvable (A ⊓ ⨅ j, (map j).ker : Subgroup D)

/-- Slots through which `Z` is central, with the models of the slot quotients and their chosen
supplements. -/
structure SlotFrame (FA : GroupClass) {τ : Type} (T : τ → Type) [∀ t, Group (T t)]
    (Q : ∀ t, Subgroup (T t)) (D : Type) [Group D] extends SlotBase D where
  central : ∀ (j) (M : Subgroup D), ⁅M, M⁆ = M → M ≤ (socle (Kt j)).comap (map j) → M ≤ A →
    (∀ j', j' ≠ j → M ≤ (map j').ker) → ∀ m ∈ M, ∀ z ∈ Z, m * z = z * m
  /-- The model of every slot quotient. -/
  cls : Fin count → τ
  model : ∀ j, Nonempty (T (cls j) ≃* Kt j)
  covered : ∀ iso : ∀ j, T (cls j) ≃* Kt j,
    FA (⨅ j, ((Q (cls j)).map (iso j).toMonoidHom).comap (map j) : Subgroup D)

attribute [instance] SlotBase.Z_normal SlotBase.A_normal SlotBase.group SlotBase.finite

/-! ## Facts on groups -/

/-- In a finite monolithic group the socle is the only minimal normal subgroup, and it lies in every
non-trivial normal subgroup. -/
theorem socle_of_monolithic {G : Type*} [Group G] [Finite G] (h : IsMonolithic G) :
    IsMinimalNormal (socle G) ∧ (∀ N : Subgroup G, IsMinimalNormal N → N = socle G) ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → socle G ≤ N := by
  obtain ⟨M, hM, huniq⟩ := h
  have e : socle G = M := by
    refine le_antisymm (iSup_le fun N => (huniq N.1 N.2).le) ?_
    exact le_iSup (fun N : {N : Subgroup G // IsMinimalNormal N} => N.1) ⟨M, hM⟩
  rw [e]
  refine ⟨hM, huniq, fun N hN hne => ?_⟩
  obtain ⟨V, ⟨hV, hVne, hle⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {V : Subgroup G | V.Normal ∧ V ≠ ⊥ ∧ V ≤ N} ⟨N, hN, hne, le_rfl⟩
  have : V = M := huniq V ⟨hV, hVne, fun W hW hWV => by
    by_cases h : W = ⊥
    · exact Or.inl h
    · exact Or.inr (by_contra fun hh => hmin W ⟨hW, h, hWV.trans hle⟩ (lt_of_le_of_ne hWV hh))⟩
  exact this ▸ hle

/-- A non-abelian minimal normal subgroup is perfect. -/
theorem perfect_of_minimalNormal {G : Type*} [Group G] {M : Subgroup G} (hM : IsMinimalNormal M)
    (h : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) : ⁅M, M⁆ = M := by
  have := hM.1
  rcases hM.2.2 ⁅M, M⁆ inferInstance (Subgroup.commutator_le_self M) with e | e
  · refine absurd (fun a ha b hb => ?_) h
    have m : ⁅a, b⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [e, Subgroup.mem_bot] at m
    exact commutatorElement_eq_one_iff_mul_comm.mp m
  · exact e

/-- A perfect subgroup of a solvable subgroup is trivial. -/
theorem perfect_eq_bot_of_le_solvable {G : Type*} [Group G] {P R : Subgroup G} (hP : ⁅P, P⁆ = P)
    (hle : P ≤ R) (hR : Group.IsSolvable R) : P = ⊥ := by
  have key : ∀ n, P ≤ (derivedSeries R n).map R.subtype := by
    intro n
    induction n with
    | zero =>
      rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hle
    | succ n ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator]
      conv_lhs => rw [← hP]
      exact Subgroup.commutator_mono ih ih
  obtain ⟨n, hn⟩ := hR.solvable
  refine le_bot_iff.mp ((key n).trans ?_)
  rw [hn, Subgroup.map_bot]

/-- The elements that map a set of a finite group into itself by left multiplication. -/
def leftStab {Γ : Type*} [Group Γ] [Finite Γ] (M : Set Γ) : Subgroup Γ where
  carrier := {g | ∀ s ∈ M, g * s ∈ M}
  one_mem' s hs := by rwa [one_mul]
  mul_mem' ha hb s hs := by
    rw [mul_assoc]
    exact ha _ (hb s hs)
  inv_mem' {g} hg := by
    have pow : ∀ n : ℕ, ∀ s ∈ M, g ^ n * s ∈ M := by
      intro n
      induction n with
      | zero => intro s hs; rwa [pow_zero, one_mul]
      | succ n ih =>
        intro s hs
        rw [pow_succ, mul_assoc]
        exact ih _ (hg s hs)
    have e : g⁻¹ = g ^ (orderOf g - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [e]
    exact pow _

/-! ## Slots of an instance and their coupling -/

section Classes

variable (J : Instance) (F : ∀ x, SlotBase (J.K x))

/-- A slot of the instance: a variable and a slot of its domain group. -/
abbrev Slot : Type := Σ x : J.X, Fin (F x).count

variable (Hb : Subgroup (∀ x, J.K x ⧸ (F x).Z))

/-- The map of a slot on the group of tuples. -/
def slotMap (s : Slot J F) : Hb →* (F s.1).Kt s.2 :=
  ((QuotientGroup.lift (F s.1).Z ((F s.1).map s.2) ((F s.1).Z_le_ker s.2)).comp
    (Pi.evalMonoidHom (fun x => J.K x ⧸ (F x).Z) s.1)).comp Hb.subtype

/-- The coordinate of the group of tuples, taken modulo `A`. -/
def auxMap (x : J.X) : Hb →* J.K x ⧸ (F x).A :=
  ((QuotientGroup.map (F x).Z (F x).A (MonoidHom.id _)
      (by rw [Subgroup.comap_id]; exact (F x).Z_le_A)).comp
    (Pi.evalMonoidHom (fun x => J.K x ⧸ (F x).Z) x)).comp Hb.subtype

theorem slotMap_apply (s : Slot J F) (h : Hb) (k : J.K s.1)
    (hk : (k : J.K s.1 ⧸ (F s.1).Z) = h.1 s.1) : slotMap J F Hb s h = (F s.1).map s.2 k := by
  change QuotientGroup.lift (F s.1).Z ((F s.1).map s.2) ((F s.1).Z_le_ker s.2) (h.1 s.1) = _
  rw [← hk]
  rfl

theorem auxMap_apply (x : J.X) (h : Hb) (k : J.K x)
    (hk : (k : J.K x ⧸ (F x).Z) = h.1 x) : auxMap J F Hb x h = (k : J.K x ⧸ (F x).A) := by
  unfold auxMap
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
  rw [← hk]
  rfl

/-- Two slots are coupled when the group of tuples sees them through an isomorphism. -/
def Coupled (s s' : Slot J F) : Prop :=
  ∃ φ : (F s.1).Kt s.2 ≃* (F s'.1).Kt s'.2, ∀ h : Hb,
    slotMap J F Hb s' h = φ (slotMap J F Hb s h)

theorem coupled_equivalence : Equivalence (Coupled J F Hb) where
  refl _ := ⟨MulEquiv.refl _, fun _ => rfl⟩
  symm := fun ⟨φ, hφ⟩ => ⟨φ.symm, fun h => by rw [hφ, φ.symm_apply_apply]⟩
  trans := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨φ.trans ψ, fun h => by rw [hψ, hφ]; rfl⟩

variable (honto : ∀ x c, ∃ h ∈ Hb, h x = c)

include honto

theorem slotMap_surjective (s : Slot J F) : Function.Surjective (slotMap J F Hb s) := by
  intro c
  obtain ⟨k, rfl⟩ := (F s.1).map_surjective s.2 c
  obtain ⟨h, hh, e⟩ := honto s.1 (k : J.K s.1 ⧸ (F s.1).Z)
  exact ⟨⟨h, hh⟩, slotMap_apply J F Hb s ⟨h, hh⟩ k e.symm⟩

/-- A class of coupled slots has at most one slot at every variable. -/
theorem coupled_unique {r : Slot J F} {x : J.X} {j j' : Fin (F x).count}
    (h : Coupled J F Hb r ⟨x, j⟩) (h' : Coupled J F Hb r ⟨x, j'⟩) : j = j' := by
  have E := coupled_equivalence J F Hb
  obtain ⟨φ, hφ⟩ := E.trans (E.symm h) h'
  apply (F x).ker_injective
  change ((F x).map j).ker = ((F x).map j').ker
  ext k
  obtain ⟨t, ht, e⟩ := honto x (k : J.K x ⧸ (F x).Z)
  have a : slotMap J F Hb ⟨x, j⟩ ⟨t, ht⟩ = (F x).map j k :=
    slotMap_apply J F Hb ⟨x, j⟩ ⟨t, ht⟩ k e.symm
  have b : slotMap J F Hb ⟨x, j'⟩ ⟨t, ht⟩ = (F x).map j' k :=
    slotMap_apply J F Hb ⟨x, j'⟩ ⟨t, ht⟩ k e.symm
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← a, ← b, hφ ⟨t, ht⟩]
  exact (map_eq_one_iff φ φ.injective).symm

/-! ## The perfect group of a class -/

variable (nq : ∀ s s' : Slot J F, ∀ g : (F s.1).Kt s.2 →* (F s'.1).Kt s'.2,
  Function.Surjective g → ¬ socle ((F s.1).Kt s.2) ≤ g.ker)

include nq

/-- For every slot there is a perfect group of tuples that fills the monolith of the slot, is
trivial in every slot not coupled with it, and lies in `A` at every variable. -/
theorem exists_class_group (r : Slot J F) :
    ∃ L : Subgroup Hb, ⁅L, L⁆ = L ∧
      (∀ l ∈ L, slotMap J F Hb r l ∈ socle ((F r.1).Kt r.2)) ∧
      (∀ s, ¬ Coupled J F Hb r s → ∀ l ∈ L, slotMap J F Hb s l = 1) ∧
      (∀ x, ∀ l ∈ L, auxMap J F Hb x l = 1) ∧
      ∀ m ∈ socle ((F r.1).Kt r.2), ∃ l ∈ L, slotMap J F Hb r l = m := by
  have hsurj := slotMap_surjective J F Hb honto
  obtain ⟨hmin, huniq, hmono⟩ := socle_of_monolithic ((F r.1).monolithic r.2)
  have hM := perfect_of_minimalNormal hmin ((F r.1).nonabelian r.2)
  let E : Unit ⊕ {s // ¬ Coupled J F Hb r s} ⊕ J.X → Subgroup Hb :=
    Sum.elim (fun _ => (socle ((F r.1).Kt r.2)).comap (slotMap J F Hb r))
      (Sum.elim (fun s => (slotMap J F Hb s.1).ker) (fun x => (auxMap J F Hb x).ker))
  have : ∀ i, (E i).Normal := by
    rintro (_ | s | x)
    · exact inferInstanceAs ((socle ((F r.1).Kt r.2)).comap (slotMap J F Hb r)).Normal
    · exact inferInstanceAs (slotMap J F Hb s.1).ker.Normal
    · exact inferInstanceAs (auxMap J F Hb x).ker.Normal
  have hE : ∀ i, socle ((F r.1).Kt r.2) ≤ (E i).map (slotMap J F Hb r) := by
    rintro (_ | s | x)
    · exact (Subgroup.map_comap_eq_self_of_surjective (hsurj r) _).ge
    · obtain ⟨_, _, hmono'⟩ := socle_of_monolithic ((F s.1.1).monolithic s.1.2)
      rcases coupled_or_independent (slotMap J F Hb r) (slotMap J F Hb s.1) (hsurj r) (hsurj s.1)
        _ _ hmono hmono' (nq r s.1) (nq s.1 r) with h | h
      · exact absurd h s.2
      · exact h.1
    · intro m hm
      have hx : Function.Surjective (auxMap J F Hb x) := by
        intro c
        obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (F x).A c
        obtain ⟨h, hh, e⟩ := honto x (k : J.K x ⧸ (F x).Z)
        exact ⟨⟨h, hh⟩, auxMap_apply J F Hb x ⟨h, hh⟩ k e.symm⟩
      let D := ((slotMap J F Hb r).prod (auxMap J F Hb x)).range
      have h1 : ∀ a, ∃ d ∈ D, d.1 = a := fun a => by
        obtain ⟨h, rfl⟩ := hsurj r a
        exact ⟨_, ⟨h, rfl⟩, rfl⟩
      have h2 : ∀ b, ∃ d ∈ D, d.2 = b := fun b => by
        obtain ⟨h, rfl⟩ := hx b
        exact ⟨_, ⟨h, rfl⟩, rfl⟩
      obtain ⟨h, e⟩ := lem_4_9_decoupling_proved _ _ ((F r.1).phaseB r.2) _ hmin huniq
        ((F r.1).nonabelian r.2) (F x).phaseA D h1 h2 m hm
      exact ⟨h, (Prod.mk.inj e).2, (Prod.mk.inj e).1⟩
  have hL := le_map_iInf (slotMap J F Hb r) (hsurj r) hM E hE
  obtain ⟨L, hL1, hL2⟩ := exists_perfect_over ((slotMap J F Hb r).comp (⨅ i, E i).subtype) hM
    (fun m hm => by
      obtain ⟨h, hh, e⟩ := hL hm
      exact ⟨⟨h, hh⟩, e⟩)
  have inE : ∀ l ∈ L.map (⨅ i, E i).subtype, ∀ i, l ∈ E i := fun l hl i =>
    Subgroup.mem_iInf.mp (Subgroup.map_subtype_le L hl) i
  refine ⟨L.map (⨅ i, E i).subtype, LiftAux.map_perfect hL1 _, fun l hl => ?_,
    fun s hs l hl => ?_, fun x l hl => ?_, fun m hm => ?_⟩
  · exact inE l hl (.inl ())
  · exact inE l hl (.inr (.inl ⟨s, hs⟩))
  · exact inE l hl (.inr (.inr x))
  · rw [← hL2] at hm
    obtain ⟨a, ha, e⟩ := hm
    exact ⟨a.1, ⟨a, ha, rfl⟩, e⟩

omit honto nq in
/-- At a variable that has no slot of the class, the group of the class is trivial. -/
theorem class_off (r : Slot J F) (L : Subgroup Hb) (hL : ⁅L, L⁆ = L)
    (h2 : ∀ s, ¬ Coupled J F Hb r s → ∀ l ∈ L, slotMap J F Hb s l = 1)
    (h3 : ∀ x, ∀ l ∈ L, auxMap J F Hb x l = 1) (x : J.X)
    (hc : ¬ ∃ j, Coupled J F Hb r ⟨x, j⟩) : ∀ l ∈ L, l.1 x = 1 := by
  intro l hl
  let ev : Hb →* J.K x ⧸ (F x).Z :=
    (Pi.evalMonoidHom (fun x => J.K x ⧸ (F x).Z) x).comp Hb.subtype
  have hP : ⁅L.map ev, L.map ev⁆ = L.map ev := LiftAux.map_perfect hL ev
  let R : Subgroup (J.K x) := (F x).A ⊓ ⨅ j, ((F x).map j).ker
  have hle : L.map ev ≤ R.map (QuotientGroup.mk' (F x).Z) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective (F x).Z (t.1 x)
    refine ⟨k, ⟨?_, Subgroup.mem_iInf.mpr fun j => ?_⟩, hk⟩
    · refine (QuotientGroup.eq_one_iff k).mp ?_
      rw [← auxMap_apply J F Hb x t k hk]
      exact h3 x t ht
    · change (F x).map j k = 1
      rw [← slotMap_apply J F Hb ⟨x, j⟩ t k hk]
      exact h2 _ (fun h => hc ⟨j, h⟩) t ht
  have hR : Group.IsSolvable R := (F x).solvable
  have hsol : Group.IsSolvable (R.map (QuotientGroup.mk' (F x).Z)) :=
    Group.isSolvable_of_surjective ((QuotientGroup.mk' (F x).Z).subgroupMap_surjective R)
  have bot := perfect_eq_bot_of_le_solvable hP hle hsol
  have : l.1 x ∈ L.map ev := ⟨l, hl, rfl⟩
  rwa [bot, Subgroup.mem_bot] at this

omit nq in
/-- At a variable with a slot of the class, the group of the class has lifts in a perfect subgroup
of the domain that lies in the monolith of the slot, in `A` and in the other slot kernels. -/
theorem class_over (r : Slot J F) (L : Subgroup Hb) (hL : ⁅L, L⁆ = L)
    (h1 : ∀ l ∈ L, slotMap J F Hb r l ∈ socle ((F r.1).Kt r.2))
    (h2 : ∀ s, ¬ Coupled J F Hb r s → ∀ l ∈ L, slotMap J F Hb s l = 1)
    (h3 : ∀ x, ∀ l ∈ L, auxMap J F Hb x l = 1) (x : J.X) (j : Fin (F x).count)
    (hc : Coupled J F Hb r ⟨x, j⟩) :
    ∃ M : Subgroup (J.K x), ⁅M, M⁆ = M ∧
      (∀ l ∈ L, ∃ m ∈ M, (m : J.K x ⧸ (F x).Z) = l.1 x) ∧
      (∀ m ∈ M, ∃ l ∈ L, (m : J.K x ⧸ (F x).Z) = l.1 x) ∧
      M ≤ (socle ((F x).Kt j)).comap ((F x).map j) ∧ M ≤ (F x).A ∧
      ∀ j', j' ≠ j → M ≤ ((F x).map j').ker := by
  let ev : Hb →* J.K x ⧸ (F x).Z :=
    (Pi.evalMonoidHom (fun x => J.K x ⧸ (F x).Z) x).comp Hb.subtype
  have hP : ⁅L.map ev, L.map ev⁆ = L.map ev := LiftAux.map_perfect hL ev
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨M, hM, hmap⟩ := exists_perfect_over (QuotientGroup.mk' (F x).Z) hP (fun c _ =>
    QuotientGroup.mk'_surjective (F x).Z c)
  have key : ∀ m ∈ M, ∃ l ∈ L, (m : J.K x ⧸ (F x).Z) = l.1 x := fun m hm => by
    have : QuotientGroup.mk' (F x).Z m ∈ L.map ev := hmap ▸ Subgroup.mem_map_of_mem _ hm
    obtain ⟨l, hl, e⟩ := this
    exact ⟨l, hl, e.symm⟩
  refine ⟨M, hM, fun l hl => ?_, key, fun m hm => ?_, fun m hm => ?_, fun j' hj' m hm => ?_⟩
  · have : l.1 x ∈ M.map (QuotientGroup.mk' (F x).Z) := by
      rw [hmap]
      exact ⟨l, hl, rfl⟩
    obtain ⟨m, hm, e⟩ := this
    exact ⟨m, hm, e⟩
  · obtain ⟨l, hl, e⟩ := key m hm
    change (F x).map j m ∈ socle ((F x).Kt j)
    rw [← slotMap_apply J F Hb ⟨x, j⟩ l m e, hφ l]
    exact socle_map_le φ.toMonoidHom φ.surjective ⟨_, h1 l hl, rfl⟩
  · obtain ⟨l, hl, e⟩ := key m hm
    refine (QuotientGroup.eq_one_iff m).mp ?_
    rw [← auxMap_apply J F Hb x l m e]
    exact h3 x l hl
  · obtain ⟨l, hl, e⟩ := key m hm
    change (F x).map j' m = 1
    rw [← slotMap_apply J F Hb ⟨x, j'⟩ l m e]
    exact h2 _ (fun h => hj' (coupled_unique J F Hb honto h ⟨φ, hφ⟩)) l hl

omit nq in
/-- At every variable the group of a class has lifts in a subgroup of the domain that commutes with
`Z`, if `Z` is central for the slots; the subgroup is trivial when the variable has no slot of the
class. -/
theorem exists_local_group (r : Slot J F) (L : Subgroup Hb) (hL : ⁅L, L⁆ = L)
    (h1 : ∀ l ∈ L, slotMap J F Hb r l ∈ socle ((F r.1).Kt r.2))
    (h2 : ∀ s, ¬ Coupled J F Hb r s → ∀ l ∈ L, slotMap J F Hb s l = 1)
    (h3 : ∀ x, ∀ l ∈ L, auxMap J F Hb x l = 1) (x : J.X)
    (hcent : ∀ (j) (M : Subgroup (J.K x)), ⁅M, M⁆ = M →
      M ≤ (socle ((F x).Kt j)).comap ((F x).map j) → M ≤ (F x).A →
      (∀ j', j' ≠ j → M ≤ ((F x).map j').ker) → ∀ m ∈ M, ∀ z ∈ (F x).Z, m * z = z * m) :
    ∃ M : Subgroup (J.K x), (∀ m ∈ M, ∀ z ∈ (F x).Z, m * z = z * m) ∧
      (∀ l ∈ L, ∃ m ∈ M, (m : J.K x ⧸ (F x).Z) = l.1 x) ∧
      ((¬ ∃ j, Coupled J F Hb r ⟨x, j⟩) → M = ⊥) := by
  by_cases hc : ∃ j, Coupled J F Hb r ⟨x, j⟩
  · obtain ⟨j, hj⟩ := hc
    obtain ⟨M, hM, hlift, -, hs, hA, hk⟩ := class_over J F Hb honto r L hL h1 h2 h3 x j hj
    exact ⟨M, hcent j M hM hs hA hk, hlift, fun h => absurd ⟨j, hj⟩ h⟩
  · refine ⟨⊥, fun m hm z _ => ?_, fun l hl => ⟨1, one_mem _, ?_⟩, fun _ => rfl⟩
    · rw [Subgroup.mem_bot.mp hm, one_mul, mul_one]
    · exact (class_off J F Hb r L hL h2 h3 x hc l hl).symm

end Classes

/-! ## The retraction -/

section Retraction

variable {FA : GroupClass} {τ : Type} {T : τ → Type} [∀ t, Group (T t)] {Q : ∀ t, Subgroup (T t)}
  (J : Instance) (F : ∀ x, SlotFrame FA T Q (J.K x))
  (Hb : Subgroup (∀ x, J.K x ⧸ (F x).Z)) (honto : ∀ x c, ∃ h ∈ Hb, h x = c)
  (nq : ∀ s s' : Slot J (fun x => (F x).toSlotBase), ∀ g : (F s.1).Kt s.2 →* (F s'.1).Kt s'.2,
    Function.Surjective g → ¬ socle ((F s.1).Kt s.2) ≤ g.ker)

include honto nq

/-- Coherent lifts for a class of slots: every element `m` of the monolith of the slot `r` has a
global lift that keeps the family, is `m` in the coupled slots, is trivial in the other slots, and
is trivial at the variables that have no slot of the class. -/
theorem exists_class_lift (S : J.Family) (k : ℕ)
    (hstab : ∀ U : Finset J.X, U.card ≤ k → ∀ h ∈ Hb, ∃ g ∈ leftStab (S U), ∀ v : U,
      (g v : J.K v.1 ⧸ (F v.1).Z) = h v.1) (r : Slot J (fun x => (F x).toSlotBase)) :
    ∃ lift : socle ((F r.1).Kt r.2) → ∀ x, J.K x,
      (∀ m, ∀ U : Finset J.X, U.card ≤ k → (fun v : U => lift m v.1) ∈ leftStab (S U)) ∧
      (∀ m, ∀ s, ¬ Coupled J (fun x => (F x).toSlotBase) Hb r s →
        (F s.1).map s.2 (lift m s.1) = 1) ∧
      (∀ m, ∀ s : Slot J (fun x => (F x).toSlotBase),
        ∀ φ : (F r.1).Kt r.2 ≃* (F s.1).Kt s.2,
        (∀ h, slotMap J (fun x => (F x).toSlotBase) Hb s h =
          φ (slotMap J (fun x => (F x).toSlotBase) Hb r h)) →
        (F s.1).map s.2 (lift m s.1) = φ m.1) ∧
      (∀ m x, (¬ ∃ j, Coupled J (fun x => (F x).toSlotBase) Hb r ⟨x, j⟩) → lift m x = 1) := by
  obtain ⟨L, hL, h1, h2, h3, h4⟩ :=
    exists_class_group J (fun x => (F x).toSlotBase) Hb honto nq r
  choose M hMc hML hM1 using fun x => exists_local_group J (fun x => (F x).toSlotBase) Hb honto r
    L hL h1 h2 h3 x (F x).central
  have one : ∀ m : socle ((F r.1).Kt r.2), ∃ g : ∀ x, J.K x,
      (∀ U : Finset J.X, U.card ≤ k → (fun v : U => g v.1) ∈ leftStab (S U)) ∧
      (∀ s, ¬ Coupled J (fun x => (F x).toSlotBase) Hb r s → (F s.1).map s.2 (g s.1) = 1) ∧
      (∀ s : Slot J (fun x => (F x).toSlotBase), ∀ φ : (F r.1).Kt r.2 ≃* (F s.1).Kt s.2,
        (∀ h, slotMap J (fun x => (F x).toSlotBase) Hb s h =
          φ (slotMap J (fun x => (F x).toSlotBase) Hb r h)) →
        (F s.1).map s.2 (g s.1) = φ m.1) ∧
      (∀ x, (¬ ∃ j, Coupled J (fun x => (F x).toSlotBase) Hb r ⟨x, j⟩) → g x = 1) := by
    intro m
    obtain ⟨l, hl, hm⟩ := h4 m.1 m.2
    obtain ⟨g, gM, gπ, gH⟩ := exists_coherent_lift (K := J.K)
      (Kb := fun x => J.K x ⧸ (F x).Z) (fun x => QuotientGroup.mk' (F x).Z)
      (fun x a ha b hb => by
        rw [QuotientGroup.ker_mk'] at ha hb
        exact (F x).Z_comm a ha b hb)
      M (fun x a ha z hz => by
        rw [QuotientGroup.ker_mk'] at hz
        exact hMc x a ha z hz)
      (L.map Hb.subtype) (LiftAux.map_perfect hL _)
      (fun x t ht => by
        obtain ⟨t', ht', rfl⟩ := ht
        exact hML x t' ht')
      (τ := {U : Finset J.X // U.card ≤ k}) (fun t => t.1) (fun t => leftStab (S t.1))
      (fun t u hu => by
        obtain ⟨u', _, rfl⟩ := hu
        exact hstab t.1 t.2 u'.1 u'.2)
      l.1 ⟨l, hl, rfl⟩
    have val : ∀ s : Slot J (fun x => (F x).toSlotBase),
        (F s.1).map s.2 (g s.1) = slotMap J (fun x => (F x).toSlotBase) Hb s l := fun s =>
      (slotMap_apply J (fun x => (F x).toSlotBase) Hb s l (g s.1) (gπ s.1)).symm
    refine ⟨g, fun U hU => gH ⟨U, hU⟩, fun s hs => ?_, fun s φ hφ => ?_, fun x hx => ?_⟩
    · rw [val]
      exact h2 s hs l hl
    · rw [val, hφ l, hm]
    · have := gM x
      rwa [hM1 x hx, Subgroup.mem_bot] at this
  choose lift a b c d using one
  exact ⟨lift, a, b, c, d⟩


/-- The instance has a solution: the coordinatewise maps built from the class lifts keep the family
and send every domain into the joint preimage of the supplements, and `Coh_k` solves the instance
restricted to these preimages. -/
theorem sol_of_slot_frames (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤) (r k : ℕ) (hJ : J.IsCoset) (har : J.Arity r)
    (hA : CohSolves FA r k) (S : J.Family) (hS : J.IsCohFamily k S) (hne : (S ∅).Nonempty)
    (hmal : ∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U, a * b⁻¹ * c ∈ S U)
    (himg : ∀ U : Finset J.X, U.card ≤ k → ∀ s ∈ S U, ∃ h ∈ Hb, ∀ v : U,
      h v.1 = (s v : J.K v.1 ⧸ (F v.1).Z))
    (hlift : ∀ U : Finset J.X, U.card ≤ k → ∀ h ∈ Hb, ∃ s ∈ S U, ∀ v : U,
      (s v : J.K v.1 ⧸ (F v.1).Z) = h v.1) : J.Sol.Nonempty := by
  classical
  have hnonempty : ∀ U : Finset J.X, U.card ≤ k → (S U).Nonempty := fun U hU => by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨s, hs, _⟩ := hS.exists_extension U ∅ (Finset.empty_subset U) hU t ht
    exact ⟨s, hs⟩
  have hstab : ∀ U : Finset J.X, U.card ≤ k → ∀ h ∈ Hb, ∃ g ∈ leftStab (S U), ∀ v : U,
      (g v : J.K v.1 ⧸ (F v.1).Z) = h v.1 := by
    intro U hU h hh
    obtain ⟨s0, hs0⟩ := hnonempty U hU
    obtain ⟨h0, hh0, e0⟩ := himg U hU s0 hs0
    obtain ⟨s1, hs1, e1⟩ := hlift U hU (h * h0) (mul_mem hh hh0)
    refine ⟨s1 * s0⁻¹, fun s hs => hmal U hU s1 hs1 s0 hs0 s hs, fun v => ?_⟩
    change (s1 v : J.K v.1 ⧸ (F v.1).Z) * (s0 v : J.K v.1 ⧸ (F v.1).Z)⁻¹ = h v.1
    rw [e1 v, ← e0 v]
    exact mul_inv_cancel_right (h v.1) (h0 v.1)
  -- The classes of coupled slots, their roots and the isomorphisms from the roots.
  let B : ∀ x, SlotBase (J.K x) := fun x => (F x).toSlotBase
  let st : Setoid (Slot J B) := ⟨Coupled J B Hb, coupled_equivalence J B Hb⟩
  let root : Quotient st → Slot J B := fun a => a.out
  have hroot : ∀ s, Coupled J B Hb (root (Quotient.mk st s)) s := fun s => Quotient.mk_out s
  choose φsel hφsel using hroot
  have hα : ∀ a, Nonempty (T ((F (root a).1).cls (root a).2) ≃* (F (root a).1).Kt (root a).2) :=
    fun a => (F (root a).1).model (root a).2
  let α := fun a => Classical.choice (hα a)
  let Qroot : ∀ a, Subgroup ((F (root a).1).Kt (root a).2) :=
    fun a => (Q ((F (root a).1).cls (root a).2)).map (α a).toMonoidHom
  let Qs : ∀ s : Slot J B, Subgroup ((F s.1).Kt s.2) :=
    fun s => (Qroot (Quotient.mk st s)).map (φsel s).toMonoidHom
  let Qhat : ∀ x, Subgroup (J.K x) :=
    fun x => ⨅ j, (Qs ⟨x, j⟩).comap ((F x).map j)
  have hcov : ∀ x, FA (Qhat x) := by
    intro x
    have : ∀ j, ∃ iso : T ((F x).cls j) ≃* (F x).Kt j,
        (Q ((F x).cls j)).map iso.toMonoidHom = Qs ⟨x, j⟩ := by
      intro j
      have e : (F x).cls j = (F (root (Quotient.mk st ⟨x, j⟩)).1).cls
          (root (Quotient.mk st ⟨x, j⟩)).2 :=
        hT _ _ ⟨(Classical.choice ((F x).model j)).trans
          ((φsel ⟨x, j⟩).symm.trans (α _).symm)⟩
      have key : ∀ t, (F x).cls j = t → ∀ β : T t ≃*
            (F (root (Quotient.mk st ⟨x, j⟩)).1).Kt (root (Quotient.mk st ⟨x, j⟩)).2,
          (Q t).map β.toMonoidHom = Qroot (Quotient.mk st ⟨x, j⟩) →
          ∃ iso : T ((F x).cls j) ≃* (F x).Kt j,
            (Q ((F x).cls j)).map iso.toMonoidHom = Qs ⟨x, j⟩ := by
        intro t ht β hβ
        subst ht
        refine ⟨β.trans (φsel ⟨x, j⟩), ?_⟩
        change _ = (Qroot (Quotient.mk st ⟨x, j⟩)).map (φsel ⟨x, j⟩).toMonoidHom
        rw [← hβ, Subgroup.map_map]
        rfl
      exact key _ e (α _) rfl
    choose iso hiso using this
    have e : (⨅ j, ((Q ((F x).cls j)).map (iso j).toMonoidHom).comap ((F x).map j)) = Qhat x :=
      iInf_congr fun j => congrArg (Subgroup.comap ((F x).map j)) (hiso j)
    exact e ▸ (F x).covered iso
  -- Factorizations along the supplements.
  have hτ : ∀ a (y : (F (root a).1).Kt (root a).2),
      ∃ m : socle ((F (root a).1).Kt (root a).2), m.1⁻¹ * y ∈ Qroot a := by
    intro a y
    have top : socle ((F (root a).1).Kt (root a).2) ⊔ Qroot a = ⊤ := by
      have e : (socle (T ((F (root a).1).cls (root a).2)) ⊔
          Q ((F (root a).1).cls (root a).2)).map (α a).toMonoidHom = ⊤ := by
        rw [hQ]
        exact Subgroup.map_top_of_surjective _ (α a).surjective
      rw [Subgroup.map_sup] at e
      refine top_le_iff.mp ?_
      rw [← e]
      exact sup_le_sup (socle_map_le _ (α a).surjective) le_rfl
    have : y ∈ socle ((F (root a).1).Kt (root a).2) ⊔ Qroot a := by
      rw [top]
      trivial
    obtain ⟨m, hm, q, hq, e⟩ := Subgroup.mem_sup_of_normal_left.mp this
    refine ⟨⟨m, hm⟩, ?_⟩
    change m⁻¹ * y ∈ Qroot a
    rwa [← e, inv_mul_cancel_left]
  choose τc hτc using hτ
  choose lift lstab lother lcoupled lnone using fun a =>
    exists_class_lift J F Hb honto nq S k hstab (root a)
  have himage : ∀ a x (kk : J.K x), ∃ y : (F (root a).1).Kt (root a).2,
      ∀ j (φ : (F (root a).1).Kt (root a).2 ≃* (F x).Kt j),
        (∀ h, slotMap J B Hb ⟨x, j⟩ h = φ (slotMap J B Hb (root a) h)) →
        φ y = (F x).map j kk := by
    intro a x kk
    by_cases h : ∃ j, Coupled J B Hb (root a) ⟨x, j⟩
    · obtain ⟨j, φ, hφ⟩ := h
      refine ⟨φ.symm ((F x).map j kk), fun j' φ' hφ' => ?_⟩
      obtain rfl : j = j' := coupled_unique J B Hb honto ⟨φ, hφ⟩ ⟨φ', hφ'⟩
      have : φ' (φ.symm ((F x).map j kk)) = φ (φ.symm ((F x).map j kk)) := by
        obtain ⟨h, e⟩ := slotMap_surjective J B Hb honto (root a) (φ.symm ((F x).map j kk))
        rw [← e]
        exact (hφ' h).symm.trans (hφ h)
      rw [this]
      exact φ.apply_symm_apply _
    · exact ⟨1, fun j φ hφ => absurd ⟨j, φ, hφ⟩ h⟩
  choose img himg' using himage
  let classes : List (Quotient st) := (Finset.univ : Finset (Quotient st)).toList
  let d : ∀ x, J.K x → J.K x :=
    fun x kk => (classes.map fun a => lift a (τc a (img a x kk)) x).prod
  have hmemQ : ∀ x kk, (d x kk)⁻¹ * kk ∈ Qhat x := by
    intro x kk
    refine Subgroup.mem_iInf.mpr fun j => ?_
    have hd : (F x).map j (d x kk) = (F x).map j (lift (Quotient.mk st ⟨x, j⟩)
        (τc _ (img (Quotient.mk st ⟨x, j⟩) x kk)) x) := by
      change (F x).map j (classes.map fun a => lift a (τc a (img a x kk)) x).prod = _
      rw [map_list_prod, List.map_map,
        List.prod_map_eq_pow_single (Quotient.mk st (⟨x, j⟩ : Slot J B))]
      · rw [List.count_eq_one_of_mem (Finset.nodup_toList _)
          (Finset.mem_toList.mpr (Finset.mem_univ _)), pow_one]
        rfl
      · intro a ha _
        refine lother a _ ⟨x, j⟩ fun hc => ha ?_
        have h1 : Quotient.mk st (root a) = Quotient.mk st ⟨x, j⟩ := Quotient.sound hc
        exact (Quotient.out_eq a).symm.trans h1
    have h0 := lcoupled (Quotient.mk st ⟨x, j⟩) (τc _ (img (Quotient.mk st ⟨x, j⟩) x kk))
      ⟨x, j⟩ (φsel ⟨x, j⟩) (hφsel ⟨x, j⟩)
    have h1 := himg' (Quotient.mk st ⟨x, j⟩) x kk j (φsel ⟨x, j⟩) (hφsel ⟨x, j⟩)
    change (F x).map j ((d x kk)⁻¹ * kk) ∈ Qs ⟨x, j⟩
    rw [map_mul, map_inv, hd, h0, ← h1, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem _ (hτc _ _)
  let ρ : ∀ x, J.K x → Qhat x := fun x kk => ⟨(d x kk)⁻¹ * kk, hmemQ x kk⟩
  have hρ : ∀ U : Finset J.X, U.card ≤ k → ∀ s ∈ S U,
      (fun v : U => ((ρ v.1 (s v) : Qhat v.1) : J.K v.1)) ∈ S U := by
    intro U hU s hs
    obtain ⟨h, hh, e⟩ := himg U hU s hs
    let mh := fun a => τc a (slotMap J B Hb (root a) ⟨h, hh⟩)
    let res : (∀ x, J.K x) →* J.Local U :=
      MonoidHom.pi fun v : U => Pi.evalMonoidHom J.K v.1
    let D : ∀ x, J.K x := (classes.map fun a => lift a (mh a)).prod
    have hD : res D ∈ leftStab (S U) := by
      change res (classes.map fun a => lift a (mh a)).prod ∈ _
      rw [map_list_prod]
      refine list_prod_mem fun g hg => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      exact lstab a _ U hU
    have hdD : ∀ v : U, d v.1 (s v) = D v.1 := by
      intro v
      have : D v.1 = (classes.map fun a => lift a (mh a) v.1).prod := by
        change Pi.evalMonoidHom J.K v.1 (classes.map fun a => lift a (mh a)).prod = _
        rw [map_list_prod, List.map_map]
        rfl
      rw [this]
      refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
      by_cases hc : ∃ j, Coupled J B Hb (root a) ⟨v.1, j⟩
      · obtain ⟨j, φ, hφ⟩ := hc
        have : img a v.1 (s v) = slotMap J B Hb (root a) ⟨h, hh⟩ := by
          apply φ.injective
          rw [himg' a v.1 (s v) j φ hφ, ← hφ]
          exact (slotMap_apply J B Hb ⟨v.1, j⟩ ⟨h, hh⟩ (s v) (e v).symm).symm
        rw [this]
      · rw [lnone a _ _ hc, lnone a _ _ hc]
    have : (fun v : U => ((ρ v.1 (s v) : Qhat v.1) : J.K v.1)) = (res D)⁻¹ * s :=
      funext fun v => by
        change (d v.1 (s v))⁻¹ * s v = (D v.1)⁻¹ * s v
        rw [hdD v]
    rw [this]
    exact (inv_mem hD) s hs
  have hfam := image_restrict_isCohFamily J hS Qhat ρ hρ
  have hcos : (J.restrictDomains Qhat).IsCoset := by
    intro c
    have hcard : (J.scope c).card ≤ k := (har c).trans hA.1
    refine MaltsevClosure.exists_coset_of_maltsev ((J.restrictDomains Qhat).rel c) ?_ ?_
    · obtain ⟨s, hs⟩ := hnonempty (J.scope c) hcard
      exact ⟨_, hfam.subset_localSol (J.scope c) hcard ⟨s, hs, rfl⟩ c (Finset.Subset.refl _)⟩
    · intro a ha b hb cc hcc
      obtain ⟨H, g, e⟩ := hJ c
      have key : ∀ u v w : ∀ x : J.scope c, Qhat x.1, (fun x => (u x).1) ∈ J.rel c →
          (fun x => (v x).1) ∈ J.rel c → (fun x => (w x).1) ∈ J.rel c →
          (fun x => ((u * v⁻¹ * w) x).1) ∈ J.rel c := by
        intro u v w hu hv hw
        rw [e] at hu hv hw ⊢
        exact MaltsevClosure.coset_maltsev H g hu hv hw
      exact key a b cc ha hb hcc
  have hacc : (J.restrictDomains Qhat).Accepts k :=
    PinningAux.accepts_of_family (J.restrictDomains Qhat) hfam (hne.image _)
  obtain ⟨y, hy⟩ := hA.2 (J.restrictDomains Qhat) hcos hcov har hacc
  exact ⟨fun x => (y x : Qhat x).1, fun c => hy c⟩

end Retraction

end SlotAux

end CosetCSP
