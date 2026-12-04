import CentralCoordinates

namespace Question13.Central
universe u

inductive Term (V : Type u)
  | var (v : V)
  | node (a b c : Term V)

def Term.eval {V A : Type u} (m : A → A → A → A) (v : V → A) : Term V → A
  | .var i => v i
  | .node a b c => m (a.eval m v) (b.eval m v) (c.eval m v)

def TermsCentral {A : Type u} (m : A → A → A → A) (η : Setoid A) : Prop :=
  ∀ {I J : Type u} (t : Term (I ⊕ J)) (x y : I → A) (s s' : J → A),
    (∀ j, η.r (s j) (s' j)) →
    t.eval m (Sum.elim x s) = t.eval m (Sum.elim x s') →
    t.eval m (Sum.elim y s) = t.eval m (Sum.elim y s')

theorem matrix_iff_termsCentral {A : Type u} (m : A → A → A → A) (η : Setoid A) :
    (∀ {a b c d}, Matrix m η a b c d → a = b → c = d) ↔ TermsCentral m η := by
  constructor
  · intro h I J t x y s s' hη htop
    apply h _ htop
    clear htop
    induction t with
    | var i =>
      cases i with
      | inl i => exact Matrix.row (x i) (y i)
      | inr j => exact Matrix.col (hη j)
    | node a b c ha hb hc => exact Matrix.app ha hb hc
  · intro h a b c d M top
    let R := A × A
    let C := {p : A × A // η.r p.1 p.2}
    let read (i : Bool) (j : Bool) : R ⊕ C → A :=
      Sum.elim (fun p => if i then p.2 else p.1) (fun p => if j then p.1.2 else p.1.1)
    have repr : ∃ t : Term (R ⊕ C), t.eval m (read false false) = a ∧
        t.eval m (read false true) = b ∧ t.eval m (read true false) = c ∧
        t.eval m (read true true) = d := by
      clear top
      induction M with
      | row x y => exact ⟨.var (.inl (x,y)),rfl,rfl,rfl,rfl⟩
      | @col x y hxy => exact ⟨.var (.inr ⟨(x,y),hxy⟩),rfl,rfl,rfl,rfl⟩
      | app _ _ _ h₁ h₂ h₃ =>
        obtain ⟨t,rfl,rfl,rfl,rfl⟩ := h₁
        obtain ⟨u,rfl,rfl,rfl,rfl⟩ := h₂
        obtain ⟨v,rfl,rfl,rfl,rfl⟩ := h₃
        exact ⟨.node t u v,rfl,rfl,rfl,rfl⟩
    obtain ⟨t,ha,hb,hc,hd⟩ := repr
    rw [← hc,← hd]
    apply h t (fun p : R => p.1) (fun p : R => p.2) (fun p : C => p.1.1)
      (fun p : C => p.1.2) (fun p => p.2)
    exact ha.trans (top.trans hb.symm)
end Question13.Central
