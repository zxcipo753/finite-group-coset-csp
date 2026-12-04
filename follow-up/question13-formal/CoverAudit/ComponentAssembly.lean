import CoverAudit.PrimeTrials

/-! An obstruction to joining subdirect component solutions. Minimize the
set of components and then the set of variables on which they have to
agree. Both kinds of vertices in the resulting incidence graph have
degree at least two. -/
namespace Question13.Geometry.ComponentAssembly
open Coh
noncomputable section
variable {X I : Type} {D : X → Type} {P : Instance X D}

def Active (P : Instance X D) (S : Set P.C) (x : X) : Prop :=
  ∃ c ∈ S, x ∈ P.scope c

/-- Each selected component chooses its own genuine solution. At the
selected variables in its scope it has to agree with one common assignment. -/
def Synchronized (P : Instance X D) (parts : I → Set P.C) (selected : Finset I)
    (boundary : Finset X) : Prop :=
  ∃ f : Assign D, ∀ i ∈ selected, ∃ g ∈ (subsystem P (parts i)).Sol,
    ∀ x ∈ boundary, Active P (parts i) x → g x = f x

theorem synchronizedMono {parts : I → Set P.C} {S T : Finset I} {A B : Finset X}
    (rel : S ⊆ T) (small : A ⊆ B) (live : Synchronized P parts T B) : Synchronized P parts S A := by
  obtain ⟨f,solutions⟩ := live
  refine ⟨f,fun i hi => ?_⟩
  obtain ⟨g,hg,agree⟩ := solutions i (rel hi)
  exact ⟨g,hg,fun x hx => agree x (small hx)⟩

theorem synchronizedAll [Fintype X] [Fintype I] (parts : I → Set P.C)
    (covers : ∀ c, ∃ i, c ∈ parts i) :
    Synchronized P parts Finset.univ Finset.univ ↔ P.Sol.Nonempty := by
  constructor
  · rintro ⟨f,solutions⟩
    refine ⟨f,fun c => ?_⟩
    obtain ⟨i,hit⟩ := covers c
    obtain ⟨g,hg,agree⟩ := solutions i (Finset.mem_univ _)
    have eq (j : P.scope c) : g j.1 = f j.1 := agree j.1 (Finset.mem_univ _) ⟨c,hit,j.2⟩
    exact (congrArg (· ∈ P.rel c) (show proj (P.scope c) g = proj (P.scope c) f from funext eq)).mp (hg ⟨c,hit⟩)
  · rintro ⟨f,hf⟩
    exact ⟨f,fun i _ => ⟨f,fun c => hf c.1,fun _ _ _ => rfl⟩⟩

variable [DecidableEq X] [DecidableEq I] {parts : I → Set P.C} {S : Finset I} {M : Finset X}

private theorem sharedAt (x : X) (_hx : x ∈ M) (dead : ¬ Synchronized P parts S M)
    (live : Synchronized P parts S (M.erase x)) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Active P (parts i) x ∧ Active P (parts j) x := by
  classical
  by_contra none
  obtain ⟨f,sol⟩ := live
  choose g legal agree using fun i : S => sol i i.2
  let hit := ∃ i : S, Active P (parts i) x
  let value := if h : hit then g h.choose x else f x
  refine dead ⟨Function.update f x value,fun i hi => ⟨g ⟨i,hi⟩,legal ⟨i,hi⟩,?_⟩⟩
  intro y hy active
  by_cases eq : y = x
  · subst y
    have h : hit := ⟨⟨i,hi⟩,active⟩
    have same : (⟨i,hi⟩ : S) = h.choose := by
      apply Subtype.ext
      exact Classical.byContradiction fun apart => none ⟨i,hi,h.choose.1,h.choose.2,apart,active,h.choose_spec⟩
    simpa [value,h] using congrArg (fun j => g j x) same
  · exact (agree ⟨i,hi⟩ y (Finset.mem_erase.mpr ⟨eq,hy⟩) active).trans (Function.update_of_ne eq ..).symm

omit [DecidableEq X] in
/-- A component attached to the others at at most one selected sort can
always be reinserted. The value at its point of attachment is prescribed
by the solution of all the other components. -/
private theorem twoAttachments (var : Nonempty X) (inh : ∀ x, Nonempty (D x)) (full : ∀ i, SolutionSubdirect (subsystem P (parts i)))
    (i : I) (_hi : i ∈ S) (dead : ¬ Synchronized P parts S M)
    (live : Synchronized P parts (S.erase i) M) :
    let shared (x : X) := x ∈ M ∧ Active P (parts i) x ∧ ∃ j ∈ S.erase i, Active P (parts j) x
    ∃ x y, x ≠ y ∧ shared x ∧ shared y := by
  classical
  intro shared
  by_contra none
  obtain ⟨f,sol⟩ := live
  have anchor : ∃ g ∈ (subsystem P (parts i)).Sol, ∀ x, shared x → g x = f x := by
    by_cases hit : ∃ x, shared x
    · obtain ⟨x,hx⟩ := hit
      obtain ⟨g,hg,eq⟩ := full i x (f x)
      refine ⟨g,hg,fun y hy => ?_⟩
      have same : x = y := Classical.byContradiction fun ne => none ⟨x,y,ne,hx,hy⟩
      exact same ▸ eq
    · let x := Classical.choice var
      obtain ⟨g,hg,_⟩ := full i x (Classical.choice (inh x))
      exact ⟨g,hg,fun y hy => (hit ⟨y,hy⟩).elim⟩
  obtain ⟨g,hg,atShared⟩ := anchor
  let merged (x : X) := if Active P (parts i) x then g x else f x
  apply dead
  refine ⟨merged,fun j hj => ?_⟩
  by_cases eq : j = i
  · subst j
    exact ⟨g,hg,fun x _ act => by simp [merged,act]⟩
  · have rem := Finset.mem_erase.mpr ⟨eq,hj⟩
    obtain ⟨u,hu,atU⟩ := sol j rem
    refine ⟨u,hu,fun x hx act => (atU x hx act).trans ?_⟩
    by_cases own : Active P (parts i) x
    · simpa [merged,own] using (atShared x ⟨hx,own,j,rem,act⟩).symm
    · simp [merged,own]

structure MinimalConflict (P : Instance X D) (parts : I → Set P.C) [DecidableEq X] [DecidableEq I] where
  selected : Finset I
  boundary : Finset X
  dead : ¬ Synchronized P parts selected boundary
  dropPart : ∀ i ∈ selected, Synchronized P parts (selected.erase i) boundary
  dropVariable : ∀ x ∈ boundary, Synchronized P parts selected (boundary.erase x)
  variableDegree : ∀ x ∈ boundary, ∃ i ∈ selected, ∃ j ∈ selected, i ≠ j ∧
    Active P (parts i) x ∧ Active P (parts j) x
  componentDegree : ∀ i ∈ selected, ∃ x y, x ≠ y ∧
    (x ∈ boundary ∧ Active P (parts i) x ∧ ∃ j ∈ selected.erase i, Active P (parts j) x) ∧
    (y ∈ boundary ∧ Active P (parts i) y ∧ ∃ j ∈ selected.erase i, Active P (parts j) y)

theorem minimalConflict [Finite X] [Finite I] (inh : ∀ x, Nonempty (D x))
    (covers : ∀ c, ∃ i, c ∈ parts i) (full : ∀ i, SolutionSubdirect (subsystem P (parts i)))
    (unsat : ¬ P.Sol.Nonempty) (var : Nonempty X) : Nonempty (MinimalConflict P parts) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let bad : Set (Finset I) := {S | ¬ Synchronized P parts S Finset.univ}
  have initial : Finset.univ ∈ bad := fun h => unsat ((synchronizedAll _ covers).mp h)
  obtain ⟨S,first,minS⟩ := Set.Finite.exists_minimalFor id bad (Set.toFinite _) ⟨_,initial⟩
  let badVars : Set (Finset X) := {M | ¬ Synchronized P parts S M}
  obtain ⟨M,dead,minM⟩ := Set.Finite.exists_minimalFor id badVars (Set.toFinite _) ⟨Finset.univ,first⟩
  have dropI (i : I) (hi : i ∈ S) : Synchronized P parts (S.erase i) M := by
    apply synchronizedMono (S := S.erase i) (T := S.erase i) (B := Finset.univ) (by rfl) (Finset.subset_univ _)
    exact Classical.byContradiction fun h => (Finset.erase_ssubset hi).not_ge (minS h (Finset.erase_subset _ _))
  have dropX (x : X) (hx : x ∈ M) : Synchronized P parts S (M.erase x) :=
    Classical.byContradiction fun h => (Finset.erase_ssubset hx).not_ge (minM h (Finset.erase_subset _ _))
  exact ⟨⟨S,M,dead,dropI,dropX,fun x hx => sharedAt x hx dead (dropX x hx),
    fun i hi => twoAttachments var inh full i hi dead (dropI i hi)⟩⟩
end
end Question13.Geometry.ComponentAssembly
