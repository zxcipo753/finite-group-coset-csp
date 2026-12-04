import SmallerCatalogues

/-! A conditional theorem with the original Question 13 conclusion.
The structural premise supplies actual finite smaller or central instances.
It is kept separate from the proved cardinal induction and its quantifiers. -/
namespace Question13.Induction
open Coh Relational Retraction Central
noncomputable section

structure Obstruction (n s r k : ℕ) where
  X : Type
  [finiteX : Finite X]
  [decX : DecidableEq X]
  D : X → Type
  [finiteD : ∀ x, Finite (D x)]
  P : Instance X D
  w : Operation D (Fin s)
  size : ∀ x, Nat.card (D x) ≤ n
  wnu : ∀ x, WNU (w x)
  poly : Preserves P w
  arity : P.Arity r
  stable : Family P k
  empty : ¬ P.Sol.Nonempty
attribute [instance] Obstruction.finiteX Obstruction.decX Obstruction.finiteD

structure CentralObstruction (n s r k : ℕ) where
  X : Type
  [finiteX : Finite X]
  [decX : DecidableEq X]
  D : X → Type
  [finiteD : ∀ x, Finite (D x)]
  P : Instance X D
  L : ∀ x, Layer (D x)
  size : ∀ x, Nat.card (D x) ≤ n
  nonzero : NonzeroAt L n
  poly : Compatible P L
  arity : P.Arity r
  stable : Family P k
  full : ∀ x (a : D x), ∃ h : ({x} : Finset X).card ≤ k, ∃ t : Local D {x},
    t ∈ stable.kept ⟨{x},h⟩ ∧ t ⟨x,Finset.mem_singleton_self _⟩ = a
  empty : ¬ P.Sol.Nonempty
  quotientSize : ∀ x, Nat.card (Quotient (L x).η) < n
  quotientOp : Operation (fun x => Quotient (L x).η) (Fin s)
  quotientWNU : ∀ x, WNU (quotientOp x)
  quotientPoly : Preserves (quotient P L) quotientOp
attribute [instance] CentralObstruction.finiteX CentralObstruction.decX CentralObstruction.finiteD

/-- Preprocessing still required from the structural theory. The output
arity and operation arity precede both target widths. The starting width
precedes the finite input. Catalogue selection cannot inspect that input. -/
def StructuralAlternatives : Prop :=
  ∀ n s r : ℕ, ∃ t a : ℕ, 1 ≤ a ∧ ∀ q c : ℕ, ∃ k : ℕ,
    ∀ _ : Obstruction (n+1) s r k,
      Nonempty (Obstruction n t a q) ∨ Nonempty (CentralObstruction (n+1) t a c)

def CommonTerms : Prop := ∀ n, ∃ s, ∃ t : Term (Fin s), CommonTerm n s t

theorem preservesPin {X : Type} {D : X → Type} [DecidableEq X] (P : Instance X D)
    {s : ℕ} (w : Operation D (Fin s)) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (T : Finset X) (z : Local D T) : Preserves (P.pin T z) w := by
  rintro (c | i) a ha
  · exact poly c a ha
  · let u : ({i.1} : Finset X) := ⟨i.1,Finset.mem_singleton_self _⟩
    change w i.1 (fun j => a j u) = z i
    have e : (fun j => a j u) = (fun _ => z i) := funext fun j => ha j
    rw [e]
    exact (hw i.1).2.1 _

/-- All recursive calls use smaller carriers. Neither input sizes nor
numbers of coordinates occur in any chosen width. -/
theorem cardinalInduction (groups : GroupInterface.DecisionStatement)
    (terms : CommonTerms) (reduce : StructuralAlternatives) :
    ∀ n s r, ∃ k, Width n s r k := by
  intro n
  induction n with
  | zero =>
    intro s r
    exact ⟨max 1 r,fun P w hn => size_one s r P w (fun x => (hn x).trans (by decide))⟩
  | succ n ih =>
    intro s r
    obtain ⟨t,a,ar,reductions⟩ := reduce n s r
    obtain ⟨q,first⟩ := ih t a
    obtain ⟨sM,word,common⟩ := terms n
    obtain ⟨l,termSolver⟩ := ih sM a
    obtain ⟨c,_,central⟩ := uniformCentralStep groups (n+1) a q l ar
      (smaller_of_commonTerm word common termSolver)
    obtain ⟨k,step⟩ := reductions q c
    refine ⟨k,?_⟩
    intro X _ _ D _ P w size wnu poly arity accepted
    by_contra no
    obtain ⟨F⟩ := (accepts_iff _ _).mp accepted
    rcases step ⟨X,D,P,w,size,wnu,poly,arity,F,no⟩ with smaller | terminal
    · obtain ⟨B⟩ := smaller
      exact B.empty (first B.P B.w B.size B.wnu B.poly B.arity ((accepts_iff _ _).mpr ⟨B.stable⟩))
    · obtain ⟨B⟩ := terminal
      letI (x : B.X) : Finite (Quotient (B.L x).η) :=
        Finite.of_surjective (π B.L x) Quotient.mk_surjective
      apply B.empty (central B.P B.L B.poly B.arity B.size B.nonzero _ B.stable B.full)
      intro T _ z h
      exact first _ B.quotientOp (fun x => Nat.lt_succ_iff.mp (B.quotientSize x)) B.quotientWNU
        (preservesPin _ _ B.quotientWNU B.quotientPoly T z)
        (pinArity (P := quotient B.P B.L) B.arity ar T z) h

theorem question13_of_structural_inputs (groups : GroupInterface.DecisionStatement)
    (terms : CommonTerms) (reduce : StructuralAlternatives) : Question13Statement :=
  fixedTemplate (cardinalInduction groups terms reduce)

end
end Question13.Induction
