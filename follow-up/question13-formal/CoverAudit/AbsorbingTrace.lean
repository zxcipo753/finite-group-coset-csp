import WNUBridgeAnchor

/-! An absorbing restriction of a relation cannot remove the zero defect at
a central pair. The proof uses term squares and one-exception inputs to the
absorbing term; it requires no cyclic label or choice of a prime. -/
namespace Question13.Descent.AbsorbingTrace
open Relational Special
noncomputable section
variable {A I : Type} {s : ℕ} {w : (Fin s → A) → A}

inductive WTerm (s : ℕ) (I : Type) where
  | var (i : I)
  | node (args : Fin s → WTerm s I)

def WTerm.eval (w : (Fin s → A) → A) (v : I → A) : WTerm s I → A
  | .var i => v i
  | .node args => w (fun j => (args j).eval w v)

private theorem WTerm.constant (t : WTerm s I) (hw : WNU w) (a : A) :
    t.eval w (fun _ => a) = a := by
  induction t with
  | var => rfl
  | node args ih =>
    change w (fun j => (args j).eval w (fun _ => a)) = a
    exact (congrArg w (funext ih)).trans (hw.2.1 a)

private theorem WTerm.congr (t : WTerm s I) (θ : Congruence w) {a b : I → A}
    (h : ∀ i, θ.r (a i) (b i)) : θ.r (t.eval w a) (t.eval w b) := by
  induction t with
  | var i => exact h i
  | node _ ih => exact θ.stable ih

private theorem WTerm.square (t : WTerm s I) {θ : Setoid A} {a b c d : I → A}
    (h : ∀ i, Square w θ (a i) (b i) (c i) (d i)) :
    Square w θ (t.eval w a) (t.eval w b) (t.eval w c) (t.eval w d) := by
  induction t with
  | var i => exact h i
  | node _ ih => exact Square.op ih

variable {ν δ : Congruence w}

private theorem exception_mod (hw : WNU w) (sp : IsSpecial w)
    (central : CentralMod w ν.toSetoid δ.toSetoid) {a b : A} (ab : ν.r a b) (i : Fin s) :
    δ.r (w (exceptAt a b i)) b := by
  classical
  let u := w (exceptAt a b i)
  have ub : ν.r u b := by
    rw [← hw.2.1 b]
    apply ν.stable
    intro j
    by_cases h : j = i
    · subst j; simp [exceptAt]
    · simpa [exceptAt,Function.update_apply,h] using ab
  have atPos (j : Fin s) : δ.r (w (exceptAt a u j)) (w (exceptAt a b j)) := by
    have e₁ : w (exceptAt a u j) = w (exceptAt a u i) := by simpa only [except_eq] using hw.2.2 a u j i
    have e₂ : w (exceptAt a b i) = w (exceptAt a b j) := by simpa only [except_eq] using hw.2.2 a b i j
    exact (e₁.trans ((sp a b i).trans e₂)) ▸ δ.refl _
  have exchange (p : Fin s → A) (j : Fin s) :
      δ.r (w (Function.update p j u)) (w (Function.update p j b)) := by
    apply central (a := w (exceptAt a u j)) (b := w (exceptAt a b j)) _ (atPos j)
    apply Square.op
    intro k
    by_cases h : k = j
    · subst k; simpa [exceptAt] using Square.col (w := w) (θ := ν.toSetoid) ub
    · simpa [exceptAt,Function.update_apply,h] using Square.row (w := w) (θ := ν.toSetoid) a (p k)
  let mix (S : Finset (Fin s)) (j : Fin s) := if j ∈ S then b else u
  have walk (S : Finset (Fin s)) : δ.r u (w (mix S)) := by
    induction S using Finset.induction_on with
    | empty => simp [mix,hw.2.1]
    | @insert j S hj ih =>
      have h := exchange (mix S) j
      have before : Function.update (mix S) j u = mix S := by
        funext k; by_cases e : k = j
        · subst k; simp [mix,hj]
        · simp [Function.update_of_ne e]
      have after : Function.update (mix S) j b = mix (insert j S) := by
        funext k; by_cases e : k = j
        · subst k; simp [mix]
        · simp [mix,e]
      rw [before,after] at h
      exact δ.trans ih h
  simpa [mix,hw.2.1] using walk Finset.univ

/-- Closure under the basic operation on ordered pairs. -/
def PairClosed (w : (Fin s → A) → A) (S : Set (A × A)) : Prop :=
  ∀ (a b : Fin s → A), (∀ j, (a j,b j) ∈ S) → (w a,w b) ∈ S

/-- A single term witnesses absorption of S in R. Its position of exception
is arbitrary and its arity is independent of the WNU arity. -/
def AbsorbingTerm {m : ℕ} (t : WTerm s (Fin m)) (w : (Fin s → A) → A)
    (R S : Set (A × A)) : Prop :=
  ∀ (p : Fin m → A × A), (∀ j, p j ∈ R) → ∀ i, (∀ j, j ≠ i → p j ∈ S) →
    (t.eval w (fun j => (p j).1),t.eval w (fun j => (p j).2)) ∈ S

private theorem tern_same (hw : WNU w) (i j : Fin s) (a : A) :
    minor w i j a a a = a := by
  have h : triple i j a a a = fun _ => a := by funext k; simp [triple]
  exact (congrArg w h).trans (hw.2.1 a)

private theorem tern_square (i j : Fin s) {θ : Setoid A} {a b c d e f g h n o p q : A}
    (h₁ : Square w θ a b c d) (h₂ : Square w θ e f g h) (h₃ : Square w θ n o p q) :
    Square w θ (minor w i j a e n) (minor w i j b f o)
      (minor w i j c g p) (minor w i j d h q) := by
  apply Square.op
  intro k
  simp only [triple]
  split_ifs <;> assumption

private theorem rectangle_mod (hw : WNU w) (sp : IsSpecial w)
    (central : CentralMod w ν.toSetoid δ.toSetoid) (i j : Fin s) (ne : i ≠ j)
    {a b c d : A} (ab : ν.r a b) (bd : ν.r b d) (sq : Square w ν.toSetoid a b c d) :
    δ.r (minor w i j c a b) d := by
  have last (x y : A) : triple i j x x y = exceptAt x y j := by
    funext k
    by_cases e : k = i
    · subst k; simp [triple,exceptAt,ne]
    · simp [triple,exceptAt,Function.update_apply,e]
  have first (x y : A) : triple i j x y y = exceptAt y x i := by
    funext k; simp [triple,exceptAt,Function.update_apply]
  have tl : δ.r (minor w i j a a b) b := by
    simpa only [minor,last] using exception_mod hw sp central ab j
  have br : δ.r (minor w i j d b b) d := by
    simpa only [minor,first] using exception_mod hw sp central bd i
  have mat := tern_square i j sq (Square.col (w := w) ab) (Square.row (w := w) b b)
  have tr : minor w i j b b b = b := tern_same hw i j b
  exact δ.trans (central mat (tr.symm ▸ tl)) br

/-- If R contains a diagonal pair and S contains a pair in ν, a compatible
absorbing subrelation S of R contains a δ-pair whenever C(1,ν;δ) holds.
This isolates the absorption contradiction on a split constraint. -/
theorem meetsFork {m : ℕ} (hw : WNU w) (sp : IsSpecial w)
    (central : CentralMod w ν.toSetoid δ.toSetoid) {R S : Set (A × A)}
    (sub : S ⊆ R) (closed : PairClosed w S) (diag : ∃ z, (z,z) ∈ R)
    (edge : ∃ b e, (b,e) ∈ S ∧ ν.r b e)
    (t : WTerm s (Fin m)) (absorbs : AbsorbingTerm t w R S) :
    ∃ u v, (u,v) ∈ S ∧ δ.r u v := by
  classical
  obtain ⟨z,hz⟩ := diag
  obtain ⟨b,e,he,be⟩ := edge
  let i : Fin s := ⟨0,by have := hw.1; omega⟩
  let j : Fin s := ⟨1,by have := hw.1; omega⟩
  have ij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let W (a : A) : Prop := ∃ l u v, δ.r l a ∧ (u,v) ∈ S ∧ Square w ν.toSetoid b l u v
  have init : W e := ⟨e,b,e,δ.refl _,he,Square.col be⟩
  have sat {a a' : A} (h : W a) (rel : δ.r a a') : W a' := by
    obtain ⟨l,u,v,h₁,h₂,h₃⟩ := h
    exact ⟨l,u,v,δ.trans h₁ rel,h₂,h₃⟩
  have close {a c d : A} (ha : W a) (hc : W c) (hd : W d) : W (minor w i j a c d) := by
    obtain ⟨l₁,u₁,v₁,r₁,p₁,h₁⟩ := ha
    obtain ⟨l₂,u₂,v₂,r₂,p₂,h₂⟩ := hc
    obtain ⟨l₃,u₃,v₃,r₃,p₃,h₃⟩ := hd
    refine ⟨minor w i j l₁ l₂ l₃,minor w i j u₁ u₂ u₃,minor w i j v₁ v₂ v₃,?_,?_,?_⟩
    · apply δ.stable
      intro k; simp only [triple]; split_ifs <;> assumption
    · apply closed
      intro k; simp only [triple]; split_ifs <;> assumption
    · have H := tern_square i j h₁ h₂ h₃
      exact (show minor w i j b b b = b from tern_same hw i j b) ▸ H
  let ext (F : Finset (Fin m)) (k : Fin m) := if k ∈ F then b else e
  let value (F : Finset (Fin m)) := t.eval w (ext F)
  have fibre (F : Finset (Fin m)) : ν.r e (value F) := by
    rw [← t.constant hw e]
    apply t.congr ν
    intro k
    dsimp [ext]
    split_ifs <;> first | exact ν.symm be | exact ν.refl e
  have one (k : Fin m) : W (value {k}) := by
    let p (l : Fin m) : A × A := if l = k then (z,z) else (b,e)
    have hR (l : Fin m) : p l ∈ R := by dsimp [p]; split_ifs <;> first | exact hz | exact sub he
    have hS := absorbs p hR k (fun l hn => by simpa [p,hn] using he)
    have sq (l : Fin m) : Square w ν.toSetoid b (ext {k} l) (p l).1 (p l).2 := by
      by_cases h : l = k
      · subst l; simpa [ext,p] using Square.row (w := w) (θ := ν.toSetoid) b z
      · simpa [ext,p,h] using Square.col (w := w) (θ := ν.toSetoid) be
    have lifted := t.square sq
    exact ⟨value {k},_,_,δ.refl _,hS,(t.constant hw b) ▸ lifted⟩
  have walk (F : Finset (Fin m)) : W (value F) := by
    induction F using Finset.induction_on with
    | empty => simpa [value,ext,t.constant hw] using init
    | @insert k F hk ih =>
      have sq (l : Fin m) : Square w ν.toSetoid e (ext {k} l) (ext F l) (ext (insert k F) l) := by
        by_cases h : l = k
        · subst l; simpa [ext,hk] using Square.col (w := w) (θ := ν.toSetoid) (ν.symm be)
        · simpa [ext,h] using Square.row (w := w) (θ := ν.toSetoid) e (ext F l)
      have h : Square w ν.toSetoid e (value {k}) (value F) (value (insert k F)) :=
        (t.constant hw e) ▸ t.square sq
      have next := rectangle_mod hw sp central i j ij (fibre {k})
        (ν.trans (ν.symm (fibre {k})) (fibre (insert k F))) h
      exact sat (close ih init (one k)) next
  have hit : W b := by simpa [value,ext,t.constant hw] using walk Finset.univ
  obtain ⟨l,u,v,rel,inS,h⟩ := hit
  exact ⟨u,v,inS,central h (δ.symm rel)⟩
end
end Question13.Descent.AbsorbingTrace
