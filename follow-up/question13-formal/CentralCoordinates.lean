import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! Central coordinates for a Mal'tsev operation. The four entries of a term
matrix are in row-major order. Row generators allow arbitrary changes, column
generators allow congruent changes, and taking a term is closure under the
basic ternary operation. Thus the centrality field is the term condition
`C(1, η; 0)` in the one-operation reduct. -/

namespace Question13
namespace Central

noncomputable section
universe u

inductive Matrix {A : Type u} (m : A → A → A → A) (η : Setoid A) :
    A → A → A → A → Prop
  | row (a c : A) : Matrix m η a a c c
  | col {a b : A} (h : η.r a b) : Matrix m η a b a b
  | app {a b c d e f g h i j k l : A} :
      Matrix m η a b c d → Matrix m η e f g h → Matrix m η i j k l →
      Matrix m η (m a e i) (m b f j) (m c g k) (m d h l)

structure Algebra (A : Type u) where
  m : A → A → A → A
  diagLeft : ∀ a b, m a a b = b
  diagRight : ∀ a b, m a b b = a
  η : Setoid A
  compat : ∀ {a b c d e f}, η.r a b → η.r c d → η.r e f → η.r (m a c e) (m b d f)
  central : ∀ {a b c d}, Matrix m η a b c d → a = b → c = d

namespace Algebra
variable {A : Type u} (S : Algebra A)

private theorem topRelated {a b c d : A} (h : Matrix S.m S.η a b c d) : S.η.r a b := by
  induction h with
  | row a c => exact S.η.refl _
  | col h => exact h
  | app _ _ _ h₁ h₂ h₃ => exact S.compat h₁ h₂ h₃

/-- A term matrix determines its fourth entry from the other three. -/
theorem rectangle {a b c d : A} (h : Matrix S.m S.η a b c d) : S.m c a b = d := by
  have z := Matrix.app h (Matrix.col (S.topRelated h)) (Matrix.row b b)
  simpa only [S.diagLeft, S.diagRight] using
    S.central z (by simp only [S.diagLeft])

private theorem moving {a b : A} (ab : S.η.r a b) (x y : A) :
    Matrix S.m S.η x (S.m x a b) y (S.m y a b) := by
  simpa only [S.diagRight] using
    (Matrix.app (Matrix.row x y) (Matrix.row a a) (Matrix.col ab) :
      Matrix S.m S.η _ _ _ _)

theorem rebase {a b : A} (ab : S.η.r a b) (x y : A) :
    S.m x y (S.m y a b) = S.m x a b :=
  S.rectangle (S.moving ab y x)

theorem shiftLeft {a b : A} (ab : S.η.r a b) (x y z : A) :
    S.m (S.m x a b) y z = S.m (S.m x y z) a b := by
  have h := S.rectangle (Matrix.app (S.moving ab a x) (Matrix.row a y) (Matrix.row a z))
  simpa only [S.diagLeft, S.diagRight] using h.symm

theorem shiftRight {a b : A} (ab : S.η.r a b) (x y z : A) :
    S.m x y (S.m z a b) = S.m (S.m x y z) a b := by
  have h := S.rectangle (Matrix.app (Matrix.row a x) (Matrix.row a y) (S.moving ab a z))
  simpa only [S.diagLeft, S.diagRight] using h.symm

theorem shiftMiddle {a b : A} (ab : S.η.r a b) (x y z : A) :
    S.m x (S.m y a b) z = S.m (S.m x y z) b a := by
  have h := S.rectangle (Matrix.app (Matrix.row a x) (S.moving ab a y) (Matrix.row b z))
  simpa only [S.diagLeft, S.diagRight] using h.symm

theorem shiftRelated {a b : A} (ab : S.η.r a b) (x : A) : S.η.r x (S.m x a b) := by
  simpa only [S.diagRight] using S.compat (S.η.refl x) (S.η.refl a) ab

/-- The class of the chosen origin will serve as the group of translations
of every class, including classes distinct from that of the origin. -/
@[ext] structure Fiber (o : A) where
  val : A
  related : S.η.r o val

instance (o : A) : Zero (S.Fiber o) := ⟨⟨o, S.η.refl o⟩⟩
instance (o : A) : Add (S.Fiber o) :=
  ⟨fun x y => ⟨S.m x.val o y.val, S.η.trans x.related (S.shiftRelated y.related x.val)⟩⟩
instance (o : A) : Neg (S.Fiber o) :=
  ⟨fun x => ⟨S.m o x.val o, S.shiftRelated (S.η.symm x.related) o⟩⟩

instance fiberGroup (o : A) : AddCommGroup (S.Fiber o) where
  add_assoc x y z := Fiber.ext ((S.shiftRight z.related x.val o y.val).symm)
  zero_add x := Fiber.ext (S.diagLeft _ _)
  add_zero x := Fiber.ext (S.diagRight _ _)
  neg_add_cancel x := by
    apply Fiber.ext
    change S.m (S.m o x.val o) o x.val = o
    rw [S.shiftLeft (S.η.symm x.related), S.diagLeft, S.diagLeft]
  add_comm x y := by
    apply Fiber.ext
    change S.m x.val o y.val = S.m y.val o x.val
    simpa only [S.diagLeft] using S.shiftLeft x.related o o y.val
  nsmul := nsmulRec
  zsmul := zsmulRec

abbrev Label := Quotient S.η
def label (x : A) : S.Label := Quotient.mk S.η x
def origin (q : S.Label) : A := q.out

@[simp] theorem label_origin (q : S.Label) : S.label (S.origin q) = q := Quotient.out_eq _
theorem originRelated (x : A) : S.η.r (S.origin (S.label x)) x :=
  Quotient.exact (S.label_origin (S.label x))

def coord (o x : A) : S.Fiber o :=
  ⟨S.m o (S.origin (S.label x)) x, S.shiftRelated (S.originRelated x) o⟩

def act (o : A) (x : A) (v : S.Fiber o) := S.m x o v.val

@[simp] theorem label_act (o x : A) (v : S.Fiber o) :
    S.label (S.act o x v) = S.label x :=
  (Quotient.sound (S.shiftRelated v.related x)).symm

theorem act_coord (o x : A) : S.act o (S.origin (S.label x)) (S.coord o x) = x := by
  change S.m _ o (S.m o _ x) = x
  rw [S.rebase (S.originRelated x), S.diagLeft]

theorem coord_act (o x : A) (v : S.Fiber o) :
    S.coord o (S.act o x v) = S.coord o x + v := by
  apply Fiber.ext
  change S.m o (S.origin (S.label (S.act o x v))) (S.m x o v.val) =
    S.m (S.m o (S.origin (S.label x)) x) o v.val
  rw [S.label_act, S.shiftRight v.related]

@[simp] theorem coord_origin (o : A) (q : S.Label) : S.coord o (S.origin q) = 0 := by
  apply Fiber.ext
  change S.m o (S.origin (S.label (S.origin q))) (S.origin q) = o
  rw [S.label_origin, S.diagRight]

noncomputable def chart (o : A) : A ≃ S.Label × S.Fiber o where
  toFun x := (S.label x, S.coord o x)
  invFun p := S.act o (S.origin p.1) p.2
  left_inv := S.act_coord o
  right_inv := by
    rintro ⟨q,v⟩
    exact Prod.ext (by simp) (by simp [S.coord_act])

def labelOp (q r s : S.Label) : S.Label := S.label (S.m (S.origin q) (S.origin r) (S.origin s))

theorem label_m (x y z : A) :
    S.label (S.m x y z) = S.labelOp (S.label x) (S.label y) (S.label z) :=
  (Quotient.sound (S.compat (S.originRelated x) (S.originRelated y) (S.originRelated z))).symm

def twist (o : A) (q r s : S.Label) : S.Fiber o :=
  S.coord o (S.m (S.origin q) (S.origin r) (S.origin s))

/-- The middle argument gives the inverse translation in the common group. -/
theorem moveMiddle (o x y z : A) (v : S.Fiber o) :
    S.m x (S.act o y v) z = S.act o (S.m x y z) (-v) := by
  change S.m x (S.m y o v.val) z = S.m (S.m x y z) o (S.m o v.val o)
  rw [S.shiftMiddle v.related, S.rebase (S.η.symm v.related)]

/-- Fibre equation for an arbitrary operation input after choosing origins. -/
theorem coord_m (o x y z : A) :
    S.coord o (S.m x y z) = S.coord o x - S.coord o y + S.coord o z +
      S.twist o (S.label x) (S.label y) (S.label z) := by
  let a := S.origin (S.label x)
  let b := S.origin (S.label y)
  let c := S.origin (S.label z)
  let u := S.coord o x
  let v := S.coord o y
  let w := S.coord o z
  have left (t s : A) : S.m (S.act o a u) t s = S.act o (S.m a t s) u :=
    S.shiftLeft u.related a t s
  have right : S.m a b (S.act o c w) = S.act o (S.m a b c) w :=
    S.shiftRight w.related a b c
  calc S.coord o (S.m x y z) =
        S.coord o (S.m (S.act o a u) (S.act o b v) (S.act o c w)) := by
          simp only [a,b,c,u,v,w,S.act_coord]
       _ = S.coord o (S.m a b c) + w + -v + u := by
          rw [left, S.moveMiddle, right, S.coord_act, S.coord_act, S.coord_act]
       _ = _ := by change _ = u - v + w + S.coord o (S.m a b c); abel

end Algebra
end
end Central
end Question13
