import Std

/- The two interfaces used in the same-width component replacement.
On finite sets an integer-linear functional on integer-valued functions
is a signed integer measure, with coefficients given by point indicators. -/
namespace CohFollowUp

structure Measure (X : Type) where
  eval : (X → Int) → Int
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ (n : Int) f, eval (fun x => n * f x) = n * eval f

def Measure.push {X Y : Type} (μ : Measure X) (f : X → Y) : Measure Y where
  eval u := μ.eval (u ∘ f)
  add u v := μ.add (u ∘ f) (v ∘ f)
  scale n u := μ.scale n (u ∘ f)

structure Diagram (Ctx : Type) (Face : Ctx → Ctx → Prop) where
  sectionAt : Ctx → Type
  restrict : ∀ {u v}, Face u v → sectionAt u → sectionAt v

/-- A witness pinned at one section, including compatibility on all faces.
`Face u v` means that `v` is a subcontext of `u`. -/
structure Witness {C : Type} {F : C → C → Prop} (D : Diagram C F)
    (t : C) (s : D.sectionAt t) where
  weights : ∀ u, Measure (D.sectionAt u)
  mass : ∀ u, (weights u).eval (fun _ => 1) = 1
  compat : ∀ {u v} (h : F u v) g,
    (weights u).eval (g ∘ D.restrict h) = (weights v).eval g
  pin : ∀ g, (weights t).eval g = g s

structure Stable {C : Type} {F : C → C → Prop} (D : Diagram C F) : Prop where
  sections : ∀ u, Nonempty (D.sectionAt u)
  extendsFace : ∀ {u v} (h : F u v) (s : D.sectionAt v),
    ∃ a, D.restrict h a = s
  signed : ∀ t (s : D.sectionAt t), Nonempty (Witness D t s)

/-- No contexts are enlarged by taking the image of a coordinate map. -/
theorem stableImage {C : Type} {F : C → C → Prop} {D E : Diagram C F}
    (φ : ∀ u, D.sectionAt u → E.sectionAt u)
    (onto : ∀ u (y : E.sectionAt u), ∃ x, φ u x = y)
    (commute : ∀ {u v} (h : F u v) x, E.restrict h (φ u x) = φ v (D.restrict h x))
    (hs : Stable D) : Stable E := by
  constructor
  · intro u
    obtain ⟨s⟩ := hs.sections u
    exact ⟨φ u s⟩
  · intro u v h s
    obtain ⟨x, rfl⟩ := onto v s
    obtain ⟨a, ha⟩ := hs.extendsFace h x
    exact ⟨φ u a, (commute h a).trans (congrArg (φ v) ha)⟩
  · intro t y
    obtain ⟨s, rfl⟩ := onto t y
    obtain ⟨μ⟩ := hs.signed t s
    refine ⟨{ weights := fun u => (μ.weights u).push (φ u)
              mass := fun u => μ.mass u
              compat := ?_
              pin := fun g => μ.pin (g ∘ φ t) }⟩
    intro u v h g
    change (μ.weights u).eval (fun x => g (E.restrict h (φ u x))) =
      (μ.weights v).eval (g ∘ φ v)
    simp only [commute]
    exact μ.compat h (g ∘ φ v)

inductive Walk {I : Type} (e : I → I → Prop) : I → I → Prop where
  | refl (i) : Walk e i i
  | snoc {i j k} : Walk e i j → e j k → Walk e i k

theorem backwardClosed {I : Type} {e : I → I → Prop} {inner : I → Prop}
    (closed : ∀ i j, e i j → inner j → inner i) {i j} (p : Walk e i j) :
    inner j → inner i := by
  induction p with
  | refl => exact id
  | snoc _ h ih => exact fun hk => ih (closed _ _ h hk)

abbrev Tuple {I : Type} (A : I → Type) := (i : I) → A i

def Implication {I : Type} {A : I → Type} (R : Tuple A → Prop)
    (E : (i : I) → A i → Prop) (i j : I) : Prop :=
  ∀ b, R b → E i (b i) → E j (b j)

def Strand {I : Type} (e : I → I → Prop) (i j : I) : Prop :=
  Walk e i j ∧ Walk e j i

/-- The sufficient condition supplied by Barto's rectangularity theorem. -/
def Rectangular {I : Type} {A : I → Type} (R : Tuple A → Prop)
    (E : (i : I) → A i → Prop) : Prop :=
  ∀ a, (∀ i, E i (a i)) →
    (∀ i, ∃ b, R b ∧ ∀ j, Strand (Implication R E) i j → a j = b j) → R a

/-- Paste the inside of a lift with the outside of a surviving tuple.
Subdirectness and properness rule out arrows from the outside to the inside. -/
theorem rectangularPaste {I : Type} {A : I → Type} (R : Tuple A → Prop)
    (E : (i : I) → A i → Prop) (inside : I → Prop) [DecidablePred inside]
    (rect : Rectangular R E)
    (subdirect : ∀ i (a : A i), ∃ b, R b ∧ b i = a)
    (proper : ∀ i, inside i → ∃ a, ¬E i a)
    (full : ∀ i, ¬inside i → ∀ a, E i a)
    (old chosen : Tuple A) (hold : R old) (hchosen : R chosen)
    (accepted : ∀ i, inside i → E i (chosen i)) :
    R (fun i => if inside i then chosen i else old i) := by
  have closed : ∀ i j, Implication R E i j → inside j → inside i := by
    intro i j edge hj
    by_cases hi : inside i
    · exact hi
    · obtain ⟨v, hv⟩ := proper j hj
      obtain ⟨b, hb, eq⟩ := subdirect j v
      have bad := edge b hb (full i hi (b i))
      rw [eq] at bad
      exact False.elim (hv bad)
  apply rect
  · intro i
    by_cases hi : inside i
    · simpa [hi] using accepted i hi
    · simpa [hi] using full i hi (old i)
  · intro i
    by_cases hi : inside i
    · refine ⟨chosen, hchosen, ?_⟩
      intro j h
      simp [backwardClosed closed h.2 hi]
    · refine ⟨old, hold, ?_⟩
      intro j h
      have hj : ¬inside j := fun hj => hi (backwardClosed closed h.1 hj)
      simp [hj]

namespace Boundary

abbrev A := Bool × Bool
def w (a b c : A) : A := ((a.1.xor b.1).xor c.1, a.2 && b.2 && c.2)
def graph (a : A) (b : Bool) : Prop := a.1 = b

theorem compatible (x y z : A) (b c d : Bool)
    (hx : graph x b) (hy : graph y c) (hz : graph z d) :
    graph (w x y z) ((b.xor c).xor d) := by
  change (x.1.xor y.1).xor z.1 = (b.xor c).xor d
  rw [show x.1 = b from hx, show y.1 = c from hy, show z.1 = d from hz]

theorem pasteFails : graph (false, false) false ∧ graph (true, false) true ∧
    ¬graph (false, false) true := by
  unfold graph
  decide

theorem nonconservative :
    w (false, false) (false, false) (true, true) ≠ (false, false) ∧
    w (false, false) (false, false) (true, true) ≠ (true, true) := by decide

end Boundary

namespace AffineTwist

/-- Sum of a selected list of equation rows over the field of two elements. -/
def parity {I : Type} (rows : List I) (value : I → Bool) : Bool :=
  rows.foldr (fun i acc => (value i).xor acc) false

private theorem distribute {I : Type} (rows : List I) (f g : I → Bool) :
    parity rows (fun i => (f i).xor (g i)) = (parity rows f).xor (parity rows g) := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    change ((f i).xor (g i)).xor (parity rows (fun j => (f j).xor (g j))) =
      ((f i).xor (parity rows f)).xor ((g i).xor (parity rows g))
    rw [ih]
    cases f i <;> cases g i <;> cases parity rows f <;> cases parity rows g <;> rfl

/-- A row dependence cancels the twists. Symmetry of the two-value output
then makes the obstruction constant on all compatible colour assignments. -/
theorem obstructionConstant {I X : Type} (rows : List I) (op : X → X → X → X)
    (rhs : I → X → Bool) (twist : I → X → X → X → Bool)
    (law : ∀ i x y z, rhs i (op x y z) =
      (((rhs i x).xor (rhs i y)).xor (rhs i z)).xor (twist i x y z))
    (cancel : ∀ x y z, parity rows (fun i => twist i x y z) = false)
    (twoValues : ∀ x y, op x x y = op y y x) (x y : X) :
    parity rows (fun i => rhs i x) = parity rows (fun i => rhs i y) := by
  have repeatLaw (a b : X) :
      parity rows (fun i => rhs i (op a a b)) = parity rows (fun i => rhs i b) := by
    simp only [law, distribute, cancel]
    cases parity rows (fun i => rhs i a) <;> cases parity rows (fun i => rhs i b) <;> rfl
  calc
    _ = parity rows (fun i => rhs i (op y y x)) := (repeatLaw y x).symm
    _ = parity rows (fun i => rhs i (op x x y)) := by rw [twoValues]
    _ = _ := repeatLaw x y

end AffineTwist

#print axioms stableImage
#print axioms rectangularPaste
#print axioms Boundary.compatible
#print axioms Boundary.pasteFails
#print axioms Boundary.nonconservative
#print axioms AffineTwist.obstructionConstant

end CohFollowUp
