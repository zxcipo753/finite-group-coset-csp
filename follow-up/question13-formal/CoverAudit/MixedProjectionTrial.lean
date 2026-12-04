import CoverAudit.PCProjection

/-! One Boolean PC sort and two Boolean join sorts. This compatible
three-variable relation witnesses why the mixed projection theorem
requires a common Mal'cev polymorphism. The relation has seven tuples. -/
namespace Question13.Geometry.MixedProjectionTrial
open Coh Descent.AbsorbingTrace Relational
abbrev X := Fin 3
abbrev V := Fin 4 → Bool

def pc (u : V) : Bool :=
  match (u 0).toNat + (u 1).toNat + (u 2).toNat + (u 3).toNat with
  | 1 | 2 | 4 => true
  | _ => false
def join (u : V) := u 0 || u 1 || u 2 || u 3
def w (x : X) : V → Bool := if x = 0 then pc else join
def row (u : X → Bool) : Prop := ¬ (u 0 = true ∧ u 1 = false ∧ u 2 = false)
def target : X → Bool := ![true,false,false]

theorem specialWNU (x : X) : WNU (w x) ∧ Special.IsSpecial (w x) := by
  have one (a b : Bool) (i : Fin 4) :
      Special.exceptAt a b i = Function.update (fun _ => a) i b := by
    funext j; by_cases e : j = i <;> simp [Special.exceptAt,Function.update,e]
  constructor
  · unfold WNU
    revert x
    decide
  · unfold Special.IsSpecial
    simp only [one]
    revert x
    decide

private abbrev Word := WTerm 4 (Bool ⊕ Bool)
private def lit (a : Bool) : Word := .var (.inl a)
private def nand (f g : Word) : Word := .node ![f,g,lit true,lit false]
private theorem evalNand (f g : Word) (a b : Bool) :
    (nand f g).eval pc (polynomialArgs a b) =
      !((f.eval pc (polynomialArgs a b)) && (g.eval pc (polynomialArgs a b))) := by
  have table (x y : Bool) : pc ![x,y,true,false] = !(x && y) := by cases x <;> cases y <;> rfl
  exact table _ _
private def mux (c yes no : Word) := nand (nand c yes) (nand (nand c c) no)
private theorem evalMux (c yes no : Word) (a b : Bool) :
    (mux c yes no).eval pc (polynomialArgs a b) = if c.eval pc (polynomialArgs a b) then
      yes.eval pc (polynomialArgs a b) else no.eval pc (polynomialArgs a b) := by
  simp only [mux,evalNand]
  generalize c.eval pc (polynomialArgs a b) = x
  generalize yes.eval pc (polynomialArgs a b) = y
  generalize no.eval pc (polynomialArgs a b) = z
  cases x <;> cases y <;> cases z <;> rfl

theorem complete : BinaryPolynomialComplete (w 0) := by
  let x : Word := .var (.inr false)
  let y : Word := .var (.inr true)
  intro f
  refine ⟨mux x (mux y (lit (f true true)) (lit (f true false)))
    (mux y (lit (f false true)) (lit (f false false))),?_⟩
  intro a b
  change (mux _ _ _).eval pc (polynomialArgs a b) = f a b
  cases a <;> cases b <;> simp [evalMux,x,y,lit,WTerm.eval,polynomialArgs]

private theorem zeroJoin (v : V) (h : join v = false) : ∀ n, v n = false := by
  revert v
  decide

theorem preserved : GloballyClosed w {u | row u} := by
  intro u legal
  rintro ⟨bad,first,second⟩
  have left := zeroJoin _ (show join (fun n => u n 1) = false from first)
  have right := zeroJoin _ (show join (fun n => u n 2) = false from second)
  have zero (n : Fin 4) : u n 0 = false := by
    cases e : u n 0
    · rfl
    · exact (legal n ⟨e,left n,right n⟩).elim
  change pc (fun n => u n 0) = true at bad
  rw [funext zero] at bad
  contradiction

theorem binarySupports : (∃ u : X → Bool, row u ∧ ∀ i, i ≠ 0 → u i = target i) ∧
    (∀ i j : X, ∃ u : X → Bool, row u ∧ u i = target i ∧ u j = target j) ∧
    (∀ i (a : Bool), ∃ u : X → Bool, row u ∧ u i = a) ∧ ¬ row target := by
  unfold row target
  decide

theorem noCommonMalcev : ¬ Nonempty (MalcevOnRelation {u : X → Bool | row u}) := by
  rintro ⟨m⟩
  obtain ⟨base,pairs,onto,missing⟩ := binarySupports
  exact missing ((mixedProjectionExact m preserved (fun i : X => i = 0)
    (fun _ e => e ▸ complete) (fun i _ => onto i) target).mpr
    ⟨base,fun i _ => pairs i⟩)

end Question13.Geometry.MixedProjectionTrial
