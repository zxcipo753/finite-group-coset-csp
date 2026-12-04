import GroupInterface
import TerminalQuotient

namespace Question13.Retraction
open Coh Central
noncomputable section

def MalcevCompatible {X : Type} {D : X → Type} (P : Instance X D) : Prop :=
  ∃ d : ∀ x, D x → D x → D x → D x, (∀ x a b, d x a a b = b) ∧
    (∀ x a b, d x a b b = a) ∧ ∀ c (a b e : Local D (P.scope c)),
      a ∈ P.rel c → b ∈ P.rel c → e ∈ P.rel c →
      P.rel c (fun i => d i.1 (a i) (b i) (e i))

/-- Only strictly smaller domains occur, at the same primitive arity. -/
def SmallerMalcev (n r l : ℕ) : Prop :=
  ∀ {X : Type} [Finite X] {D : X → Type} [∀ x, Finite (D x)] (P : Instance X D),
    (∀ x, Nat.card (D x) < n) → P.Arity r → MalcevCompatible P → accepts P l → P.Sol.Nonempty

theorem pinnedQuotient {X : Type} {D : X → Type} [DecidableEq X] (P : Instance X D)
    (M : ∀ x, Algebra (D x)) (hc : Encoding.Compatible P M) (T : Finset X)
    (s : Local (Encoding.QuotDom M) T) : MalcevCompatible ((Encoding.quotient P M).pin T s) := by
  let d (x : X) := (M x).labelOp
  have left (x : X) (a b : (M x).Label) : d x a a b = b := by
    simp [d,Algebra.labelOp,(M x).diagLeft]
  have right (x : X) (a b : (M x).Label) : d x a b b = a := by
    simp [d,Algebra.labelOp,(M x).diagRight]
  refine ⟨d,left,right,?_⟩
  rintro (c | i) a b e ha hb he
  · obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    obtain ⟨t,ht,rfl⟩ := he
    exact ⟨_,hc c hu hv ht,funext fun i => (M i.1).label_m _ _ _⟩
  · let j : ({i.1} : Finset X) := ⟨i.1,Finset.mem_singleton_self _⟩
    change d i.1 (a j) (b j) (e j) = s i
    change a j = s i at ha
    change b j = s i at hb
    change e j = s i at he
    rw [ha,hb,he,left]

theorem pinArity {X : Type} {D : X → Type} [DecidableEq X] {P : Instance X D}
    {r : ℕ} (har : P.Arity r) (hr : 1 ≤ r) (T : Finset X) (s : Local D T) :
    (P.pin T s).Arity r := by
  rintro (c | i)
  · exact har c
  · simpa [Instance.pin] using hr

/-- After unary normalization, testing singletons in the first quotient gives
genuine quotient solutions through all labels. This uses the same input family. -/
theorem throughOfPins {X : Type} {D : X → Type} [DecidableEq X] (P : Instance X D)
    (L : ∀ x, Layer (D x)) {k q : ℕ} (budget : 1 + q ≤ k) (F : Family P k)
    (full : ∀ (x : X) (a : D x), ∃ s : Local D {x}, s ∈ F.kept ⟨{x},by simp; omega⟩ ∧
      s ⟨x,Finset.mem_singleton_self _⟩ = a)
    (solver : ∀ (T : Finset X) (_ : T.card ≤ 1) (s : Local (fun x => Quotient (L x).η) T),
      accepts ((quotient P L).pin T s) q → ((quotient P L).pin T s).Sol.Nonempty) :
    Through P L := by
  intro x a
  obtain ⟨s,hs,ha⟩ := full x a
  obtain ⟨y,hy,e⟩ := trueProjection (π L) solver F {x} (by simp) (by simpa using budget) s hs
  exact ⟨y,hy,(congrFun e ⟨x,Finset.mem_singleton_self _⟩).trans (congrArg (π L x) ha)⟩

/-- One uniform width suffices for the central part of the cardinality induction.
It is chosen before the variable set, its cardinality, or the input relations.
The first quotient is tested at unary pins. All terminal quotient calls use the
single strictly-smaller-sort hypothesis. -/
theorem uniformCentralStep (groups : GroupInterface.DecisionStatement) (n r q l : ℕ)
    (hr : 1 ≤ r) (smaller : SmallerMalcev n r l) :
    ∃ k : ℕ, 1 + q ≤ k ∧ ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type}
      [∀ x, Finite (D x)] (P : Instance X D) (L : ∀ x, Layer (D x)),
      Compatible P L → P.Arity r → (∀ x, Nat.card (D x) ≤ n) → NonzeroAt L n →
      (∀ (T : Finset X) (_ : T.card ≤ 1) (s : Local (fun x => Quotient (L x).η) T),
        accepts ((quotient P L).pin T s) q → ((quotient P L).pin T s).Sol.Nonempty) →
      (F : Family P k) → (∀ (x : X) (a : D x), ∃ (h : ({x} : Finset X).card ≤ k),
        ∃ s : Local D {x}, s ∈ F.kept ⟨{x},h⟩ ∧ s ⟨x,Finset.mem_singleton_self _⟩ = a) → P.Sol.Nonempty := by
  obtain ⟨g,_,group⟩ := GroupInterface.groupWidth_of_decides groups n.factorial r hr
  let k := max (1+q) (max (l+r) g)
  have b : 1 + q ≤ k := le_max_left _ _
  refine ⟨k,b,?_⟩
  intro X _ _ D _ P L poly arity hn nz first F full
  have through := throughOfPins P L b F (fun x a => (full x a).choose_spec) first
  obtain ⟨C,M,⟨V⟩,hc,cut⟩ := terminalQuotient P L poly through hn nz F
  letI (x : X) : Finite (M x).Label := Finite.of_surjective (M x).label Quotient.mk_surjective
  have sol := centralLifting C.word.induced M hc hr
    (fun x => (Nat.card_le_card_of_injective (Subtype.val : E P C x → D x)
      Subtype.val_injective).trans (hn x)) arity
    (fun T _ s => smaller _ cut (pinArity (P := Encoding.quotient C.word.induced M) arity hr T s)
      (pinnedQuotient _ M hc T s)) group
  obtain ⟨a,ha⟩ := sol.mp ((accepts_iff _ _).mpr ⟨V.lower (le_max_right _ _)⟩)
  exact ⟨_,C.decode a ha⟩
end
end Question13.Retraction
