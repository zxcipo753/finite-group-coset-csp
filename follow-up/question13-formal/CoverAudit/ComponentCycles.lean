import CoverAudit.ComponentBoundary
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A finite synchronization conflict contains a simple cycle in the
bipartite graph of actual components and shared original variables. An
acyclic graph therefore gives the expanded cover outright. -/
namespace Question13.Geometry.ComponentAssembly
open Coh
noncomputable section
variable {X I : Type} {D : X → Type} {P : Instance X D}

def incidenceGraph (P : Instance X D) (parts : I → Set P.C) : SimpleGraph (I ⊕ X) where
  Adj
    | .inl i, .inr x => Active P (parts i) x
    | .inr x, .inl i => Active P (parts i) x
    | _, _ => False
  symm := ⟨by rintro (i | x) (j | y) h <;> exact h⟩
  loopless := ⟨by rintro (i | x) <;> exact id⟩

private theorem finiteCycle {V : Type} [Finite V] (G : SimpleGraph V) (start : V)
    (two : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) : ¬ G.IsAcyclic := by
  classical
  intro forest
  let C := G.connectedComponentMk start
  let _ := Fintype.ofFinite C
  have nbr (v : C) : ∃ a b : C, a ≠ b ∧ C.toSimpleGraph.Adj v a ∧ C.toSimpleGraph.Adj v b := by
    obtain ⟨a,b,apart,ha,hb⟩ := two v.1
    refine ⟨⟨a,C.mem_supp_of_adj_mem_supp v.2 ha⟩,⟨b,C.mem_supp_of_adj_mem_supp v.2 hb⟩,
      fun eq => apart (congrArg Subtype.val eq),ha,hb⟩
  have member : start ∈ C.supp := rfl
  obtain ⟨a,b,diff,_,_⟩ := nbr ⟨start,member⟩
  let _ : Nontrivial C := ⟨⟨a,b,diff⟩⟩
  obtain ⟨v,leaf⟩ := (forest.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨a,b,apart,ha,hb⟩ := nbr v
  have more : 1 < C.toSimpleGraph.degree v :=
    Finset.one_lt_card_iff.mpr ⟨a,b,(C.toSimpleGraph.mem_neighborFinset v a).mpr ha,
      (C.toSimpleGraph.mem_neighborFinset v b).mpr hb,apart⟩
  omega

/-- The cycle uses only vertices participating in the minimized conflict. -/
theorem MinimalConflict.cycle [DecidableEq X] [DecidableEq I] {parts : I → Set P.C}
    (M : MinimalConflict P parts) (inh : ∀ x, Nonempty (D x)) :
    let read := Sum.map (Subtype.val : M.selected → I) (Subtype.val : M.boundary → X)
    let G := (incidenceGraph P parts).comap read
    ∃ v, ∃ q : G.Walk v v, q.IsCycle := by
  classical
  intro read G
  have somePart : M.selected.Nonempty := by
    apply Classical.byContradiction
    intro none
    exact M.dead ⟨fun x => Classical.choice (inh x),fun i hi => (none ⟨i,hi⟩).elim⟩
  obtain ⟨i,hi⟩ := somePart
  have cyclic := finiteCycle G (.inl ⟨i,hi⟩) (fun v => by
    rcases v with i | x
    · obtain ⟨x,y,diff,⟨hx,ax,_⟩,hy,ay,_⟩ := M.componentDegree i.1 i.2
      exact ⟨.inr ⟨x,hx⟩,.inr ⟨y,hy⟩,fun eq => diff (congrArg Subtype.val (Sum.inr.inj eq)),ax,ay⟩
    · obtain ⟨i,hi,j,hj,apart,ai,aj⟩ := M.variableDegree x.1 x.2
      exact ⟨.inl ⟨i,hi⟩,.inl ⟨j,hj⟩,fun eq => apart (congrArg Subtype.val (Sum.inl.inj eq)),ai,aj⟩)
  simpa only [SimpleGraph.IsAcyclic,not_forall,not_not] using cyclic

theorem MinimalConflict.obstructsForest [DecidableEq X] [DecidableEq I] {parts : I → Set P.C}
    (M : MinimalConflict P parts) (inh : ∀ x, Nonempty (D x)) : ¬ (incidenceGraph P parts).IsAcyclic := by
  let f := Sum.map (Subtype.val : M.selected → I) (Subtype.val : M.boundary → X)
  let G := incidenceGraph P parts
  let h : G.comap f →g G := ⟨f,fun e => e⟩
  have inj : Function.Injective h := by
    change Function.Injective f
    exact Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  intro acyclic
  obtain ⟨_,q,hq⟩ := M.cycle inh
  exact acyclic.comap h inj q hq
end
end Question13.Geometry.ComponentAssembly

namespace Question13.Geometry.ForkComponents
open Coh Descent
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
  [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

theorem expansionOfComponentForest (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w)
    (cr : Crucial P w) (ne : ∀ c, (P.rel c).Nonempty) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P)
    (forest : (ComponentAssembly.incidenceGraph P (fun S : Pieces (relativeFork P w poly sd rect) => S.1)).IsAcyclic) :
    Nonempty (CrucialExpansion P w) := by
  classical
  rcases expansionOrConflict inh poly cr ne sd cc irr rect with E | conflict
  · exact E
  · obtain ⟨_,⟨M⟩⟩ := conflict
    exact (M.obstructsForest inh forest).elim

end
end Question13.Geometry.ForkComponents
