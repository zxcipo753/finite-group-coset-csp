import ZhukCoverLinked

/-! Rooted trees of copies of original constraints. The one-consistent
reduction below a unary restriction is computed by projection of a single
finite tree, simultaneously for any finite family of restrictions. -/
namespace Question13.Geometry.TreeReduction
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D}

/-- Glue disjoint trees at their roots, or attach one tree at each position of a
fresh copy of an original constraint. In the latter case the indicated
position of the new constraint is the root of the result. -/
inductive Tree (P : Instance X D) : X → Type
  | leaf (x : X) : Tree P x
  | glue {x : X} (left right : Tree P x) : Tree P x
  | atom (c : P.C) (root : P.scope c) (branch : (j : P.scope c) → Tree P j.1) :
      Tree P root.1

abbrev Domains (D : X → Type) := (x : X) → Set (D x)

/-- A legal assignment of a tree with prescribed root value. The single tuple
in the atom clause is shared by all branches of that occurrence. -/
def Realizes (U : Domains D) : {x : X} → Tree P x → D x → Prop
  | _, .leaf x, a => a ∈ U x
  | _, .glue l r, a => Realizes U l a ∧ Realizes U r a
  | _, .atom c i branch, a =>
    ∃ t ∈ P.rel c, t i = a ∧ ∀ j, Realizes U (branch j) (t j)

theorem root_mem {U : Domains D} {x : X} {a : D x} {T : Tree P x}
    (h : Realizes U T a) : a ∈ U x := by
  induction T with
  | leaf => exact h
  | glue _ _ left _ => exact left h.1
  | atom c i branch ih =>
    obtain ⟨t, _, rfl, h⟩ := h
    exact ih i (h i)

def Hull (P : Instance X D) (U : Domains D) (x : X) : Set (D x) :=
  {a | ∀ T : Tree P x, Realizes U T a}

/-- Every surviving value has a supporting tuple in each incident atom. This
condition permits empty domains, as required between trials in Theorem 41. -/
def OneConsistent (P : Instance X D) (V : Domains D) : Prop :=
  ∀ (c : P.C) (i : P.scope c) (a : D i.1), a ∈ V i.1 →
    ∃ t ∈ P.rel c, t i = a ∧ ∀ j, t j ∈ V j.1

theorem hull_le (P : Instance X D) (U : Domains D) : Hull P U ≤ U :=
  fun x _ ha => ha (.leaf x)

theorem le_hull_of_consistent {U V : Domains D} (below : V ≤ U)
    (consistent : OneConsistent P V) : V ≤ Hull P U := by
  intro x a ha T
  induction T with
  | leaf x => exact below x ha
  | glue l r hl hr => exact ⟨hl ha, hr ha⟩
  | atom c i branch ih =>
    obtain ⟨t, ht, e, h⟩ := consistent c i a ha
    exact ⟨t, ht, e, fun j => ih j (h j)⟩

/-- For each excluded trial/value pair choose a rejecting tree, then identify
the roots of these finitely many trees. A value in the hull survives every
such identification. The order of the quantifiers gives one common tree. -/
theorem uniformTree {B : Type} [Finite B] (U : B → Domains D)
    (x : X) [Finite (D x)] :
    ∃ T : Tree P x, ∀ b a, Realizes (U b) T a ↔ a ∈ Hull P (U b) x := by
  classical
  let _ := Fintype.ofFinite (B × D x)
  have reject (F : Finset (B × D x)) : ∃ T : Tree P x, ∀ e ∈ F,
      e.2 ∉ Hull P (U e.1) x → ¬ Realizes (U e.1) T e.2 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨.leaf x, by simp⟩
    | @insert e F _ ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases he : e.2 ∈ Hull P (U e.1) x
      · refine ⟨T, ?_⟩
        intro f hf h
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (h he).elim
        · exact hT f hf h
      · obtain ⟨S, hS⟩ := Classical.not_forall.mp he
        refine ⟨.glue S T, ?_⟩
        intro f hf h hST
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hS hST.1
        · exact hT f hf h hST.2
  obtain ⟨T, hT⟩ := reject Finset.univ
  refine ⟨T, fun b a => ⟨fun h => ?_, fun h => h T⟩⟩
  exact Classical.byContradiction fun hn => hT (b,a) (Finset.mem_univ _) hn h

theorem hull_consistent [∀ x, Finite (D x)] (P : Instance X D) (U : Domains D) :
    OneConsistent P (Hull P U) := by
  classical
  intro c i a ha
  have H (j : P.scope c) := uniformTree (P := P) (fun _ : Unit => U) j.1
  choose T eq using H
  obtain ⟨t, ht, e, ts⟩ := ha (.atom c i T)
  exact ⟨t, ht, e, fun j => (eq j () (t j)).mp (ts j)⟩

/-- The root projection is the greatest one-consistent family of subdomains.
With finite sorts and finite variables even the collection of all unary
restrictions is finite, so a tree can be chosen before *any* restriction. -/
theorem treeForAllDomains [Finite X] [∀ x, Finite (D x)] (P : Instance X D) (x : X) :
    ∃ T : Tree P x, ∀ U : Domains D,
      (∀ a, Realizes U T a ↔ a ∈ Hull P U x) ∧ Hull P U ≤ U ∧
        OneConsistent P (Hull P U) ∧ ∀ V ≤ U, OneConsistent P V → V ≤ Hull P U := by
  classical
  obtain ⟨T, hT⟩ := uniformTree (P := P) (fun U : Domains D => U) x
  exact ⟨T, fun U => ⟨hT U, hull_le P U, hull_consistent P U,
    fun _ h hV => le_hull_of_consistent h hV⟩⟩
end
end Question13.Geometry.TreeReduction
