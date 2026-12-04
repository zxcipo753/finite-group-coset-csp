import CentralRetraction
import CentralLifting

/-! A terminal sort of maximum size retains the original central congruence.
At every other sort equality suffices. Every quotient used by the next
decision call is strictly smaller than the original maximum. -/
namespace Question13.Retraction
noncomputable section
open Central Coh
variable {A B : Type}

theorem word_natural (d : A → A → A → A) (g : B → B → B → B) (f : A → B)
    (hom : ∀ x y z, f (d x y z) = g (f x) (f y) (f z)) (l : ℕ) (a b c : A) :
    f (word d l a b c) = word g l (f a) (f b) (f c) := by
  have move (s : Bool) : Function.Semiconj f (side d s b) (side g s (f b)) := by
    intro t
    cases s <;> apply hom
  unfold word
  rw [hom,(move false).iterate_right l a,(move true).iterate_right l c]

theorem wordMatrix {d : A → A → A → A} {η : Setoid A} {a b c e a' b' c' e' u v z t : A}
    (h : Matrix d η a b c e) (j : Matrix d η a' b' c' e') (k : Matrix d η u v z t) (l : ℕ) :
    Matrix d η (word d l a a' u) (word d l b b' v) (word d l c c' z) (word d l e e' t) := by
  have iter {x y z' w : A} (hm : Matrix d η x y z' w) (s : Bool) (n : ℕ) :
      Matrix d η ((side d s a')^[n] x) ((side d s b')^[n] y)
        ((side d s c')^[n] z') ((side d s e')^[n] w) := by
    induction n with
    | zero => exact hm
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      cases s
      · exact Matrix.app ih j j
      · exact Matrix.app j j ih
  exact Matrix.app (iter h false l) j (iter k true l)

theorem matrix_top (L : Layer A) {a b c d : A} (h : Matrix L.d L.η a b c d) : L.η.r a b := by
  induction h with
  | row => exact L.η.refl _
  | col h => exact h
  | app _ _ _ h j k => exact L.compatible h j k

def pullCentral (L : Layer A) (f : B → A) (hf : Function.Injective f)
    (m : B → B → B → B) (l : ℕ) (hom : ∀ a b c, f (m a b c) = word L.d l (f a) (f b) (f c))
    (ml : ∀ a b, m a a b = b) (mr : ∀ a b, m a b b = a) : Algebra B where
  m := m
  diagLeft := ml
  diagRight := mr
  η := Setoid.comap f L.η
  compat := by
    intro a b c d e g ha hb hc
    change L.η.r (f _) (f _)
    rw [hom,hom]
    change L.η.r (f a) (f b) at ha
    change L.η.r (f c) (f d) at hb
    change L.η.r (f e) (f g) at hc
    exact matrix_top L (wordMatrix (Matrix.col ha) (Matrix.col hb) (Matrix.col hc) l)
  central := by
    intro a b c d h eq
    apply hf
    apply L.central _ (congrArg f eq)
    clear eq
    induction h with
    | row => exact Matrix.row _ _
    | col h => exact Matrix.col h
    | app _ _ _ h j k => simpa only [hom] using wordMatrix h j k l

def discrete (m : B → B → B → B) (ml : ∀ a b, m a a b = b)
    (mr : ∀ a b, m a b b = a) : Algebra B where
  m := m
  diagLeft := ml
  diagRight := mr
  η := ⊥
  compat := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  central := by
    intro a b c d h eq
    clear eq
    induction h with
    | row => rfl
    | col h => exact h
    | app _ _ _ h j k => rw [h,j,k]

theorem strictQuotient {E : Type} [Finite E] (M : Algebra E)
    (nonzero : ∃ a b : E, a ≠ b ∧ M.η.r a b) : Nat.card M.Label < Nat.card E := by
  have onto : Function.Surjective M.label := Quotient.exists_rep
  by_contra! le
  obtain ⟨a,b,ne,h⟩ := nonzero
  exact ne ((onto.bijective_of_nat_card_le le).1 (Quotient.sound h))

variable {X : Type} {D : X → Type} [Finite X] [∀ x, Finite (D x)]
variable (P : Instance X D) (L : ∀ x, Layer (D x))
abbrev NonzeroAt (n : ℕ) := ∀ x, Nat.card (D x) = n →
    ∃ a b : D x, a ≠ b ∧ (L x).η.r a b

/-- The smaller quotient and the common-width stable family are produced together. -/
theorem terminalQuotientWithShape (poly : Compatible P L) (through : Through P L) {n k : ℕ}
    (hn : ∀ x, Nat.card (D x) ≤ n) (nz : NonzeroAt L n) (F : Family P k) :
    ∃ (C : Core P) (M : ∀ x, Algebra (E P C x)),
      Nonempty (Family C.word.induced k) ∧ Central.Encoding.Compatible C.word.induced M ∧
      (∀ x, Nat.card (M x).Label < n) ∧
      (∀ x, (Nat.card (E P C x) = n → (M x).η = Setoid.comap Subtype.val (L x).η) ∧
        (Nat.card (E P C x) ≠ n → (M x).η = ⊥)) := by
  classical
  obtain ⟨C,m,hF,ml,mr,compatible,form⟩ := retractToMalcev P L poly through hn F
  have base (x : X) : Nat.card (E P C x) ≤ Nat.card (D x) :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun a => a ∈ Set.range (C.word.app x)))
  have small (x : X) : ∃ M : Algebra (E P C x), M.m = m x ∧ Nat.card M.Label < n ∧
      (Nat.card (E P C x) = n → M.η = Setoid.comap Subtype.val (L x).η) ∧
      (Nat.card (E P C x) ≠ n → M.η = ⊥) := by
    by_cases h : Nat.card (E P C x) = n
    · have onto : Function.Surjective (Subtype.val : E P C x → D x) :=
        (Subtype.val_injective.bijective_of_nat_card_le (h.symm ▸ hn x)).2
      have fixes (a : D x) : (C.retract x a).1 = a := by
        obtain ⟨v,rfl⟩ := onto a
        exact congrArg Subtype.val (C.fixes x v)
      let M := pullCentral (L x) (Subtype.val : E P C x → D x) Subtype.val_injective
        (m x) (n.factorial - 1) (fun a b c => by
          rw [form x]
          exact word_natural _ _ _ (fun _ _ _ => fixes _) _ a b c) (ml x) (mr x)
      obtain ⟨a,b,ne,hab⟩ := nz x (Nat.le_antisymm (hn x) (h ▸ base x))
      obtain ⟨u,rfl⟩ := onto a
      obtain ⟨v,rfl⟩ := onto b
      have cut := strictQuotient M ⟨u,v,fun e => ne (congrArg Subtype.val e),hab⟩
      exact ⟨M,rfl,h ▸ cut,fun _ => rfl,fun e => (e h).elim⟩
    · let M := discrete (m x) (ml x) (mr x)
      have cut : Nat.card (E P C x) < n := lt_of_le_of_ne ((base x).trans (hn x)) h
      exact ⟨M,rfl,(Nat.card_le_card_of_surjective M.label Quotient.exists_rep).trans_lt cut,fun e => (h e).elim,fun _ => rfl⟩
  choose M eq hs shape using small
  refine ⟨C,M,hF,?_,hs,shape⟩
  intro c a b e ha hb he
  change C.word.induced.rel c _
  simpa only [eq] using compatible c a b e ha hb he

theorem terminalQuotient (poly : Compatible P L) (through : Through P L) {n k : ℕ}
    (hn : ∀ x, Nat.card (D x) ≤ n) (nz : NonzeroAt L n) (F : Family P k) :
    ∃ (C : Core P) (M : ∀ x, Algebra (E P C x)),
      Nonempty (Family C.word.induced k) ∧ Central.Encoding.Compatible C.word.induced M ∧
      (∀ x, Nat.card (M x).Label < n) := by
  obtain ⟨C,M,h,polyM,cut,_⟩ := terminalQuotientWithShape P L poly through hn nz F
  exact ⟨C,M,h,polyM,cut⟩
end
end Question13.Retraction
