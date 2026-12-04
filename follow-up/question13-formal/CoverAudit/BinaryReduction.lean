import CoverAudit.TreeReduction

/-! The binary-absorbing case of the nonempty one-consistent reduction
used in Zhuk's domain induction. The same compatible binary operation acts
at each constraint, and a finite fold suffices for all positions of a row. -/
namespace Question13.Geometry.TreeReduction
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D}

abbrev Binary (D : X → Type) := (x : X) → D x → D x → D x

def Compatible₂ (P : Instance X D) (f : Binary D) : Prop :=
  ∀ (c : P.C) (a b : Local D (P.scope c)), a ∈ P.rel c → b ∈ P.rel c →
    (fun j : P.scope c => f j.1 (a j) (b j)) ∈ P.rel c

def Absorbs₂ (f : Binary D) (U : Domains D) : Prop :=
  ∀ x a b, a ∈ U x ∨ b ∈ U x → f x a b ∈ U x

private theorem combineRequirements {I A : Type} [Finite I] (R : Set A) (f : A → A → A)
    (closed : ∀ a ∈ R, ∀ b ∈ R, f a b ∈ R) (H : I → A → Prop)
    (absorb : ∀ i a b, H i a ∨ H i b → H i (f a b))
    (start : R.Nonempty) (each : ∀ i, ∃ a ∈ R, H i a) : ∃ a ∈ R, ∀ i, H i a := by
  classical
  let _ := Fintype.ofFinite I
  have part (S : Finset I) : ∃ a ∈ R, ∀ i ∈ S, H i a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨start.choose,start.choose_spec,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨a,ha,h⟩ := ih
      obtain ⟨b,hb,hi⟩ := each i
      refine ⟨f a b,closed a ha b hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact absorb _ a b (Or.inr hi)
      · exact absorb j a b (Or.inl (h j hj))
  obtain ⟨a,ha,h⟩ := part Finset.univ
  exact ⟨a,ha,fun i => h i (Finset.mem_univ _)⟩

private theorem combineRealizations {f : Binary D} (poly : Compatible₂ P f)
    {U V W : Domains D} (mix : ∀ x a b, a ∈ U x → b ∈ V x → f x a b ∈ W x)
    {x : X} (T : Tree P x) (a b : D x) (ha : Realizes U T a) (hb : Realizes V T b) :
    Realizes W T (f x a b) := by
  induction T with
  | leaf x => exact mix x a b ha hb
  | glue l r left right => exact ⟨left _ _ ha.1 hb.1,right _ _ ha.2 hb.2⟩
  | atom c i branch ih =>
    obtain ⟨t,ht,rfl,h⟩ := ha
    obtain ⟨u,hu,rfl,g⟩ := hb
    exact ⟨_,poly c t u ht hu,rfl,fun j => ih j _ _ (h j) (g j)⟩

private theorem unrestricted (sd : SubdirectAtoms P) {x : X} (T : Tree P x) (a : D x) :
    Realizes (fun _ => Set.univ) T a := by
  induction T with
  | leaf => exact Set.mem_univ _
  | glue _ _ l r => exact ⟨l a,r a⟩
  | atom c i bs ih =>
    obtain ⟨t,ht,rfl⟩ := sd c i a
    exact ⟨t,ht,rfl,fun j => ih j _⟩

private theorem absorbsTree {f : Binary D} {U : Domains D} (sd : SubdirectAtoms P)
    (poly : Compatible₂ P f) (absorb : Absorbs₂ f U) {x : X} (T : Tree P x)
    (a b : D x) (h : Realizes U T a ∨ Realizes U T b) : Realizes U T (f x a b) := by
  rcases h with ha | hb
  · exact combineRealizations poly (fun x s t hs _ => absorb x s t (Or.inl hs))
      T a b ha (unrestricted sd T b)
  · exact combineRealizations poly (fun x s t _ ht => absorb x s t (Or.inr ht))
      T a b (unrestricted sd T a) hb

private theorem tree_nonempty {f : Binary D} {U : Domains D} (sd : SubdirectAtoms P)
    (poly : Compatible₂ P f) (absorb : Absorbs₂ f U) (ne : ∀ x, (U x).Nonempty)
    {x : X} (T : Tree P x) : ∃ a, Realizes U T a := by
  induction T with
  | leaf x => exact ne x
  | @glue x l r left right =>
    obtain ⟨a,ha⟩ := left
    obtain ⟨b,hb⟩ := right
    exact ⟨f x a b, absorbsTree sd poly absorb l a b (Or.inl ha),
      absorbsTree sd poly absorb r a b (Or.inr hb)⟩
  | atom c i branch ih =>
    have each (j : P.scope c) : ∃ t ∈ P.rel c, Realizes U (branch j) (t j) := by
      obtain ⟨a,ha⟩ := ih j
      obtain ⟨t,ht,rfl⟩ := sd c j a
      exact ⟨t,ht,ha⟩
    obtain ⟨u,hu,_⟩ := each i
    obtain ⟨t,ht,h⟩ := combineRequirements (P.rel c) (fun t u j => f j.1 (t j) (u j))
      (fun t ht u hu => poly c t u ht hu) (fun j t => Realizes U (branch j) (t j))
      (fun j t u => absorbsTree sd poly absorb (branch j) (t j) (u j)) ⟨u,hu⟩ each
    exact ⟨t i,t,ht,rfl,h⟩

/-- Starting with subdirect atoms, nonempty binary-absorbing restrictions
give a nonempty, one-consistent reduction; the resulting hull still absorbs
with the original operation. In particular this covers restriction of just
one sort, taking every other unary set to be the full domain. -/
theorem binaryAbsorbingHull [∀ x, Finite (D x)] {f : Binary D} {U : Domains D}
    (sd : SubdirectAtoms P) (poly : Compatible₂ P f)
    (absorb : Absorbs₂ f U) (ne : ∀ x, (U x).Nonempty) :
    Hull P U ≤ U ∧ OneConsistent P (Hull P U) ∧ (∀ x, (Hull P U x).Nonempty) ∧
      Absorbs₂ f (Hull P U) := by
  refine ⟨hull_le P U,hull_consistent P U,?_,?_⟩
  · intro x
    obtain ⟨T,h⟩ := uniformTree (P := P) (fun _ : Unit => U) x
    obtain ⟨a,ha⟩ := tree_nonempty sd poly absorb ne T
    exact ⟨a,(h () a).mp ha⟩
  · intro x a b h T
    exact absorbsTree sd poly absorb T a b (h.imp (fun ha => ha T) (fun hb => hb T))

/-- For a binary-absorbing restriction, all global coordinates can be hit
simultaneously iff each is hit by some global solution (possibly a different
solution for every coordinate). The initial solution handles an empty sort index. -/
theorem binarySolutionCriterion [Finite X] {f : Binary D} {U : Domains D}
    (poly : Compatible₂ P f) (absorb : Absorbs₂ f U) (sol : P.Sol.Nonempty) :
    (∃ a ∈ P.Sol, ∀ x, a x ∈ U x) ↔ ∀ x, ∃ a ∈ P.Sol, a x ∈ U x := by
  refine ⟨fun ⟨a,ha,h⟩ x => ⟨a,ha,h x⟩, ?_⟩
  exact combineRequirements P.Sol (fun a b x => f x (a x) (b x))
    (fun a ha b hb c => poly c _ _ (ha c) (hb c)) (fun x a => a x ∈ U x)
    (fun x a b => absorb x (a x) (b x)) sol
end
end Question13.Geometry.TreeReduction
