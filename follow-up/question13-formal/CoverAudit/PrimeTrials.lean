import CoverAudit.AffineBoundary
import CoverAudit.TreeAttachment
import CoverAudit.InheritedCover

/-! Build a prime-root obstruction from the actual one-consistency hulls.
Disjoint weak instances keep their unrestricted subdirect solutions.
Attaching a uniform tree to every variable realizes all class restrictions
simultaneously, including restrictions at private vertices of a tree. -/
namespace Question13.Geometry
open Coh Descent Relational TreeReduction AbsorbingTrace
open scoped BigOperators
noncomputable section
variable {X I : Type} {D : X → Type} {s p : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def SolutionSubdirect (P : Instance X D) : Prop :=
  ∀ x (a : D x), ∃ f ∈ P.Sol, f x = a

private def copy (i : I) : X ↪ I × X := ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
private def slot (i : I) (S : Finset X) (j : S) : S.map (copy i) :=
  ⟨(i,j.1),Finset.mem_map.mpr ⟨j.1,j.2,rfl⟩⟩
private theorem allSlots (i : I) (S : Finset X) : Function.Surjective (slot i S) := by
  intro j
  obtain ⟨a,ha,e⟩ := Finset.mem_map.mp j.2
  exact ⟨⟨a,ha⟩,Subtype.ext e⟩

private def copies [Finite I] (F : I → Instance X D) : Instance (I × X) (D ∘ Prod.snd) where
  C := (i : I) × (F i).C
  scope c := ((F c.1).scope c.2).map (copy c.1)
  rel c := {a | (fun j => a (slot c.1 _ j)) ∈ (F c.1).rel c.2}

theorem primeRootOfTrials [Finite X] [DecidableEq X] [∀ x, Finite (D x)] [Finite I] [Fact p.Prime]
    (z : X) (label : D z → ZMod p) (arity : (s : ZMod p) = 1)
    (linear : ∀ u, label (w z u) = ∑ n, label (u n)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    (F : I → Instance X D) (weaker : ∀ i, Paths.Weaker P id (F i))
    (stable : ∀ i, Preserves (F i) w) (live : ∀ i, SolutionSubdirect (F i))
    (blocked : ∀ b, ∃ i, ¬ TrialSol (F i) (Hull P (rootFiber z label b))) :
    Nonempty (PrimeRootObstruction P w) := by
  classical
  let base := copies F
  have expansion : ExpandedAtoms P Prod.snd base := by
    rintro ⟨i,c⟩
    obtain ⟨d,inc,takes⟩ := weaker i c
    have mem (v : ((F i).scope c).map (copy i)) : v.1.2 ∈ P.scope d := by
      obtain ⟨j,rfl⟩ := allSlots i _ v
      exact inc j
    exact Or.inr ⟨d,mem,fun t ht => takes t ht⟩
  have hp : Preserves base (fun y => w y.2) := fun c a h =>
    stable c.1 c.2 (fun n j => a n (slot c.1 _ j)) h
  have full : SolutionSubdirect base := by
    rintro ⟨i,x⟩ b
    choose f good hits using fun j => live j x b
    exact ⟨fun y => f y.1 y.2,fun c => good c.1 c.2,hits i⟩
  have distinct (c : base.C) : Function.Injective (fun j : base.scope c => j.1.2) := by
    intro u v eq
    obtain ⟨j,rfl⟩ := allSlots c.1 _ u
    obtain ⟨k,rfl⟩ := allSlots c.1 _ v
    exact congrArg (slot c.1 _) (Subtype.ext eq)
  obtain ⟨T,fin,exp,restrict⟩ := attachUniversalTrees P Prod.snd base expansion
  let Q (y : I × X) := Query.compile (T y)
  let J := Attachment.instanceOf Q base
  refine ⟨{
    prime := p
    arity := arity
    root := z
    label := label
    linear := linear
    Y := Attachment.Vertex Q
    finiteY := fin
    parent := Attachment.parent Q
    J := J
    expanded := exp
    compatible := Attachment.preserves Q base w poly hp
    subdirect := Attachment.subdirect Q base full (fun y => Query.fullTreeVertex sd (T y))
    distinct := Attachment.distinctParents Q base (fun c _ => distinct c)
    blocked := ?_ }⟩
  rintro b ⟨v,good,inside⟩
  let a (y : I × X) := v (Attachment.base Q y)
  have legal := (restrict (rootFiber z label b) a).mpr ⟨v,good,fun _ => rfl,inside⟩
  obtain ⟨i,reject⟩ := blocked b
  exact reject ⟨fun x => a (i,x),fun c => legal.1 ⟨i,c⟩,fun x => legal.2 (i,x)⟩

/-- The empty-class-hull alternative constructs its own witnessing
expansion. No globally subdirect weak instance has to be supplied. -/
theorem primeRootOfEmptyHulls [Finite X] [DecidableEq X] [∀ x, Finite (D x)] [Fact p.Prime]
    (inh : ∀ x, Nonempty (D x)) (z : X) (label : D z → ZMod p) (arity : (s : ZMod p) = 1)
    (linear : ∀ u, label (w z u) = ∑ n, label (u n)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    (empty : ∀ b, ∃ x, ¬ (Hull P (rootFiber z label b) x).Nonempty) :
    Nonempty (PrimeRootObstruction P w) := by
  let J : Instance X D := {C := Empty, scope := Empty.elim, rel := fun c => c.elim}
  have full : SolutionSubdirect J := fun x b =>
    ⟨Function.update (fun y => Classical.choice (inh y)) x b,fun c => c.elim,Function.update_self ..⟩
  apply primeRootOfTrials z label arity linear poly sd (fun _ : Unit => J)
    (fun _ c => c.elim) (fun _ c => c.elim) (fun _ => full)
  intro b
  obtain ⟨x,none⟩ := empty b
  exact ⟨(),fun ⟨f,_,legal⟩ => none ⟨f x,legal x⟩⟩

theorem rectangularAtoms_of_malcev [DecidableEq X] (mal : Retraction.MalcevCompatible P) :
    RectangularAtoms P := by
  obtain ⟨m,left,right,rows⟩ := mal
  intro c i a ha u hu v hv atI away
  have eq : (fun j : P.scope c => m j.1 (a j) (u j) (v j)) = Function.update a i (v i) := by
    funext j
    by_cases same : j = i
    · subst j; rw [Function.update_self,atI,left]
    · rw [Function.update_of_ne same,away j same,right]
  exact (congrArg (· ∈ P.rel c) eq).mp (rows c a u v ha hu hv)

/-- The size used for descent counts the elements over all original
variables. Expanding a restriction tree does not enter this measure. -/
theorem primeHullStrict [Fintype X] [∀ x, Finite (D x)] [Fact p.Prime] (z : X)
    (label : D z → ZMod p) (onto : Function.Surjective label) (b : ZMod p) :
    (∑ x, Nat.card (Hull P (rootFiber z label b) x)) < ∑ x, Nat.card (D x) := by
  classical
  let U := Hull P (rootFiber z label b)
  have le (x : X) : Nat.card (U x) ≤ Nat.card (D x) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨a,other⟩ := onto (b+1)
  have excluded (h : a ∈ U z) : False := by
    have equal : label a = b := (hull_le P _ z h) rfl
    exact one_ne_zero (add_left_cancel (a := b) (other.symm.trans (equal.trans (add_zero b).symm)))
  let _ := Fintype.ofFinite (D z)
  have strict : Nat.card (U z) < Nat.card (D z) := by
    simpa only [Nat.card_eq_fintype_card] using (Fintype.card_subtype_lt excluded)
  exact Finset.sum_lt_sum (fun x _ => le x) ⟨z,Finset.mem_univ _,strict⟩

theorem CrucialExpansion.missingCover [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (E : CrucialExpansion P w) (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) : Nonempty (MissingCover P w) :=
  inheritedRelativeCover E.expanded inh sd cc irr E.compatible E.selected E.algebraic
    (fun c => ⟨_,fullCriticalRow E.crucial c.1⟩) E.y E.a E.missing

/-- The lower-domain call is needed only for a genuine nonempty class
hull. A weak instance which already has a missing cover passes it to
the parent. If all the chosen instances are globally subdirect, their
actual restriction trees give a prime-root obstruction. -/
theorem missingCoverOfPrimeChildren [Finite X] [DecidableEq X] [∀ x, Finite (D x)] [Fact p.Prime]
    (z : X) (label : D z → ZMod p) (arity : (s : ZMod p) = 1)
    (linear : ∀ u, label (w z u) = ∑ n, label (u n))
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P)
    (child : ∀ (F : Instance X D), Paths.Weaker P id F → Preserves F w → ∀ b,
      let U := Hull P (rootFiber z label b)
      (∀ x, (U x).Nonempty) → ¬ TrialSol F U → (∀ c, CriticalIn F w c U) →
      Nonempty (MissingCover F w) ∨ SolutionSubdirect F) : Nonempty (MissingCover P w) := by
  classical
  let U := fun b => Hull P (rootFiber z label b)
  have no (b) : ¬ TrialSol P (U b) := fun ⟨f,h,_⟩ => cr.2.1 ⟨f,h⟩
  obtain ⟨I,fin,F,weak,blocked,privateB⟩ := simultaneousCrucialWeakening P w inh poly U no
  by_cases someCover : ∃ i, Nonempty (MissingCover (F i) w)
  · obtain ⟨i,⟨E⟩⟩ := someCover
    exact ⟨E.overExpansion (p := id) (fun c => Or.inr ((weak i).1 c))⟩
  have full (i) : SolutionSubdirect (F i) := by
    obtain ⟨b,dead,crucial,_⟩ := privateB i
    by_cases ok : ∀ x, (U b x).Nonempty
    · exact (child (F i) (weak i).1 (weak i).2 b ok dead crucial).resolve_left (fun h => someCover ⟨i,h⟩)
    · have empty (c : (F i).C) : False := by
        obtain ⟨f,inside,_,_,_⟩ := (crucial c).witness
        exact ok (fun x => ⟨f x,inside x⟩)
      exact fun x a => ⟨Function.update (fun y => Classical.choice (inh y)) x a,
        fun c => (empty c).elim,Function.update_self ..⟩
  obtain ⟨O⟩ := primeRootOfTrials z label arity linear poly sd F (fun i => (weak i).1)
    (fun i => (weak i).2) full blocked
  obtain ⟨E⟩ := O.expansion inh hw poly cr sd cc irr rect
  exact E.missingCover inh sd cc irr

end
end Question13.Geometry
