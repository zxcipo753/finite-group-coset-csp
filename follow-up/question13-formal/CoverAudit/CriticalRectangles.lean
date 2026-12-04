import CoverAudit.MarkedChild
import CoverAudit.PrimeObservation
import CoverAudit.PrimeTrials

/-! Three-corner completion across any cut, and separation of a critical
row by a genuine homomorphic image. The original sorts need only preserve
the given operation. A quotient may have additional polymorphisms. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent AbsorbingTrace
noncomputable section
variable {I : Type} {A B : I → Type} {s : ℕ}

/-- One application of the parallelogram rule across an arbitrary cut. -/
def corners (R : Set (Assign A)) (L : Set I) : Set (Assign A) :=
  {t | ∃ a ∈ R, ∃ u ∈ R, ∃ v ∈ R,
    (∀ i ∈ L, a i = u i ∧ t i = v i) ∧ (∀ i ∉ L, u i = v i ∧ t i = a i)}

theorem subsetCorners (R : Set (Assign A)) (L : Set I) : R ⊆ corners R L :=
  fun t ht => ⟨t,ht,t,ht,t,ht,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩

theorem cornersClosed {w : Operation A (Fin s)} {R : Set (Assign A)} (closed : GloballyClosed w R)
    (L : Set I) : GloballyClosed w (corners R L) := by
  intro t ht
  choose a ha u hu v hv inside outside using ht
  refine ⟨_,closed a ha,_,closed u hu,_,closed v hv,?_,?_⟩
  · intro i hi
    exact ⟨congrArg (w i) (funext fun j => (inside j i hi).1),
      congrArg (w i) (funext fun j => (inside j i hi).2)⟩
  · intro i hi
    exact ⟨congrArg (w i) (funext fun j => (outside j i hi).1),
      congrArg (w i) (funext fun j => (outside j i hi).2)⟩

theorem cornersSingleton [DecidableEq I] (R : Set (Assign A)) (i : I) :
    corners R {i} ⊆ R ↔ Rectangular R i := by
  constructor
  · intro back a ha u hu v hv hit away
    apply back
    refine ⟨a,ha,u,hu,v,hv,?_,fun j ne => ⟨away j ne,Function.update_of_ne ne _ _⟩⟩
    rintro j (rfl : j = i)
    exact ⟨hit,Function.update_self ..⟩
  · rintro rect t ⟨a,ha,u,hu,v,hv,inside,outside⟩
    have eq : t = Function.update a i (v i) := by
      funext j
      by_cases e : j = i
      · subst j; simpa using (inside i rfl).2
      · simpa [Function.update_of_ne e] using (outside j e).2
    exact eq ▸ rect a ha u hu v hv (inside i rfl).1 (fun j ne => (outside j ne).1)

variable {X : Type} {D E : X → Type} {P : Instance X D} {w : Operation D (Fin s)}
  {U : Restriction D}

/-- One fixed global assignment supplies the missing corner on *every*
cut for which this row fails the parallelogram property. -/
theorem commonCorners [DecidableEq X] {c : P.C} (critical : CriticalIn P w c U)
    (poly : Preserves P w) :
    ∃ a : Assign D, (∀ x, a x ∈ U x) ∧ (∀ d, d ≠ c → a ∈ cylinder P d) ∧
      a ∉ cylinder P c ∧ ∀ L : Set (P.scope c),
        ¬ corners (P.rel c) L ⊆ P.rel c → proj _ a ∈ corners (P.rel c) L := by
  obtain ⟨a,within,others,out,all⟩ := critical.witness
  exact ⟨a,within,others,out,fun L bad => all _ (lt_of_le_not_ge (subsetCorners _ _) bad)
    (cornersClosed (R := P.rel c) (w := fun i : P.scope c => w i.val) (poly c) L)⟩

theorem cornersMap (f : (i : I) → A i → B i) {R : Set (Assign A)} {L : Set I} {t : Assign A}
    (ht : t ∈ corners R L) :
    (fun i => f i (t i)) ∈ corners ((fun a i => f i (a i)) '' R) L := by
  obtain ⟨a,ha,u,hu,v,hv,inside,outside⟩ := ht
  exact ⟨_,⟨a,ha,rfl⟩,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,
    fun i hi => ⟨congrArg (f i) (inside i hi).1,congrArg (f i) (inside i hi).2⟩,
    fun i hi => ⟨congrArg (f i) (outside i hi).1,congrArg (f i) (outside i hi).2⟩⟩

/-- Whenever a critical row fails at a cut, the same assignment solves
every rowwise image that completes that cut. The maps may be arbitrary
and are chosen after the assignment. -/
theorem commonImageSolution [DecidableEq X] {c : P.C} (critical : CriticalIn P w c U)
    (poly : Preserves P w) (L : Set (P.scope c)) (bad : ¬ corners (P.rel c) L ⊆ P.rel c) :
    ∃ a : Assign D, (∀ x, a x ∈ U x) ∧ a ∉ cylinder P c ∧
      ∀ {V : X → Type} (f : ∀ x, D x → V x),
        corners ((P.image f).rel c) L ⊆ (P.image f).rel c →
        (fun x => f x (a x)) ∈ (P.image f).Sol := by
  obtain ⟨a,hU,others,out,complete⟩ := commonCorners critical poly
  refine ⟨a,hU,out,?_⟩
  intro V f back d
  by_cases same : d = c
  · subst d
    exact back (cornersMap (fun i : P.scope c => f i.val) (complete L bad))
  · exact ⟨proj _ a,others d same,rfl⟩

/-- An unsatisfiable image on the restricted domains reflects
rectangularity at each marked critical row. No compatibility of the
label maps is required for this implication. -/
theorem rectangularFromImage [DecidableEq X] {c : P.C} (critical : CriticalIn P w c U)
    (poly : Preserves P w) (f : ∀ x, D x → E x)
    (dead : ¬ TrialSol (P.image f) (fun x => f x '' U x))
    (i : P.scope c) (rect : Rectangular ((P.image f).rel c) i) :
    Rectangular (P.rel c) i := by
  apply (cornersSingleton (P.rel c) i).mp
  by_contra bad
  obtain ⟨a,ha,_,sol⟩ := commonImageSolution critical poly {i} bad
  exact dead ⟨_,sol f ((cornersSingleton ((P.image f).rel c) i).mpr rect),fun x => ⟨a x,ha x,rfl⟩⟩

theorem fullRectangularFromImage [Finite X] [DecidableEq X] (cr : Crucial P w)
    (poly : Preserves P w) (f : ∀ x, D x → E x) (dead : ¬ (P.image f).Sol.Nonempty)
    (rect : RectangularAtoms (P.image f)) : RectangularAtoms P := by
  intro c i
  exact rectangularFromImage (fullCriticalRow cr c) poly f
    (fun ⟨q,hq,_⟩ => dead ⟨q,hq⟩) i (rect c i)

/-- A prime-field reading of the WNU supplies the missing corner across
any cut in each image row. This does not assume a Mal'cev operation on
the original domains or a globally realizable signed table. -/
theorem primeImageCorners {p : ℕ} [Fact p.Prime] (hs : 2 ≤ s) (arity : (s : ZMod p) = 1)
    (f : ∀ x, D x → ZMod p) (linear : ∀ x v, f x (w x v) = ∑ j, f x (v j))
    (poly : Preserves P w) (c : P.C) (L : Set (P.scope c)) :
    corners ((P.image f).rel c) L ⊆ (P.image f).rel c := by
  classical
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  rintro t ⟨_,⟨a,ha,rfl⟩,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,inside,outside⟩
  let inputs (n : Fin s) := if n = i then a else if n = j then v else u
  have yes (n : Fin s) : inputs n ∈ P.rel c := by
    unfold inputs
    split
    · exact ha
    split
    · exact hv
    · exact hu
  refine ⟨onScope w inputs,poly c inputs yes,?_⟩
  funext x
  change f x.val (w x.val (fun n => inputs n x)) = t x
  rw [linear]
  have entries (n : Fin s) : f x.val (inputs n x) =
      if n = i then f x.val (a x) else if n = j then f x.val (v x) else f x.val (u x) := by
    by_cases ei : n = i
    · simp only [inputs,ite_eq_left ei]
    · by_cases ej : n = j
      · simp only [inputs,ite_eq_right ei,ite_eq_left ej]
      · simp only [inputs,ite_eq_right ei,ite_eq_right ej]
  simp_rw [entries]
  rw [sumTwoExceptions arity i j ne]
  by_cases hx : x ∈ L
  · obtain ⟨one,two⟩ := inside x hx
    change f x.val (a x) = f x.val (u x) at one
    simpa [one] using two.symm
  · obtain ⟨one,two⟩ := outside x hx
    change f x.val (u x) = f x.val (v x) at one
    simpa [one] using two.symm

end
end Question13.Geometry.CriticalRectangles
