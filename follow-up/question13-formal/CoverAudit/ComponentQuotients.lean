import CoverAudit.ForkInterface

/-! Distinct row components can interact only through a proper monolith
quotient at an SI sort. A single component can own the full value at each
variable. A common quotient assignment with a genuine lift in each
component has a global lift with exactly the prescribed quotient values. -/
namespace Question13.Geometry.ForkComponents
open Coh Descent ComponentAssembly
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} [DecidableEq X]

def TightAt (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (S : Pieces (relativeFork P w poly sd rect)) (x : X) : Prop :=
  ∃ c ∈ S.1, ∃ h : x ∈ P.scope c, (forkCongruence P w poly sd c ⟨x,h⟩ (rect c _)).toSetoid = ⊥

omit [DecidableEq X] in
private theorem pieceOfRow {δ : (i : Node P) → Congruence (w i.1)}
    {S : Pieces δ} {c : P.C} (h : c ∈ S.1) : S.1 = piece δ c := by
  obtain ⟨d,e⟩ := S.2
  exact e.symm.trans (samePiece (e.symm ▸ h))

theorem uniqueTight (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (essential : ∀ c, EssentialTuple (P.rel c)) (x : X) {S T : Pieces (relativeFork P w poly sd rect)}
    (hs : TightAt poly sd rect S x) (ht : TightAt poly sd rect T x) : S = T := by
  obtain ⟨c,hc,atC,zeroC⟩ := hs
  obtain ⟨d,hd,atD,zeroD⟩ := ht
  have same (a b : D x) : Fork (P.rel c) ⟨x,atC⟩ a b ↔ Fork (P.rel d) ⟨x,atD⟩ a b := by
    change (forkCongruence P w poly sd c ⟨x,atC⟩ (rect c _)).toSetoid.r a b ↔
      (forkCongruence P w poly sd d ⟨x,atD⟩ (rect d _)).toSetoid.r a b
    rw [zeroC,zeroD]
  have edge := adjacentOfEqualFork poly sd rect x atC atD (essential c) same
  exact Subtype.ext ((pieceOfRow hc).trans ((samePiece (Relation.ReflTransGen.single edge)).trans (pieceOfRow hd).symm))

/-- Simultaneously change finitely many entries of a rectangular row.
The fork tests are on the original tuple, before any entry is changed. -/
theorem replaceRow (c : P.C) (rect : RectangularAtoms P) {t u : Local D (P.scope c)} (ht : t ∈ P.rel c)
    (edges : ∀ i, Fork (P.rel c) i (t i) (u i)) : u ∈ P.rel c := by
  classical
  let mix (S : Finset (P.scope c)) (i : P.scope c) := if i ∈ S then u i else t i
  have step (S : Finset (P.scope c)) : mix S ∈ P.rel c := by
    induction S using Finset.induction_on with
    | empty => simpa [mix] using ht
    | @insert i S out ih =>
      obtain ⟨a,ha,b,hb,ai,bi,same⟩ := edges i
      have atI : mix S i = a i := by simpa [mix,out] using ai.symm
      have repaired := rect c i (mix S) ih a ha b hb atI same
      have eq : Function.update (mix S) i (b i) = mix (insert i S) := by
        funext j
        by_cases e : j = i
        · subst j; simpa [mix] using bi
        · simp [mix,e]
      exact eq ▸ repaired
  simpa [mix] using step Finset.univ

/-- Quotient values are prescribed simultaneously, including on unused
variables. A sort which is already small can retain the equality congruence. -/
theorem liftComponentQuotients (poly : Preserves P w) (sd : SubdirectAtoms P)
    (rect : RectangularAtoms P) (essential : ∀ c, EssentialTuple (P.rel c)) (θ : (x : X) → Congruence (w x))
    (chosen : ∀ x, (θ x).toSetoid = ⊥ ∨ Monolith (θ x))
    (q : (x : X) → Quotient (θ x).toSetoid) :
    (∃ f ∈ P.Sol, ∀ x, (θ x).label (f x) = q x) ↔
    ∀ S : Pieces (relativeFork P w poly sd rect), ∃ g ∈ (subsystem P S.1).Sol,
      ∀ x, Active P S.1 x → (θ x).label (g x) = q x := by
  classical
  constructor
  · rintro ⟨f,global,reads⟩ S
    exact ⟨f,fun c => global c.1,fun x _ => reads x⟩
  intro piecesLift
  choose g solves reads using piecesLift
  let δ := relativeFork P w poly sd rect
  let Has (x : X) := ∃ S : Pieces δ, TightAt poly sd rect S x
  let f (x : X) := if h : Has x then g h.choose x else (q x).out
  have retains (x : X) : (θ x).label (f x) = q x := by
    by_cases h : Has x
    · obtain ⟨c,hc,hx,_⟩ := h.choose_spec
      simpa [f,h] using reads h.choose x ⟨c,hc,hx⟩
    · simp [f,h,Congruence.label]
  refine ⟨f,fun c => ?_,retains⟩
  let S : Pieces δ := ⟨piece δ c,c,rfl⟩
  have hc : c ∈ S.1 := Relation.ReflTransGen.refl
  apply replaceRow c rect (t := proj (P.scope c) (g S)) (solves S ⟨c,hc⟩)
  intro i
  let L := forkCongruence P w poly sd c i (rect c i)
  change L.r (g S i.1) (f i.1)
  have close : (θ i.1).r (g S i.1) (f i.1) :=
    Quotient.exact ((reads S i.1 ⟨c,hc,i.2⟩).trans (retains i.1).symm)
  rcases chosen i.1 with eq | mono
  · exact (show g S i.1 = f i.1 from (show (⊥ : Setoid (D i.1)).r _ _ from eq ▸ close)) ▸ L.refl _
  by_cases bottom : L.toSetoid = ⊥
  · have tight : TightAt poly sd rect S i.1 := ⟨c,hc,i.2,bottom⟩
    have any : Has i.1 := ⟨S,tight⟩
    have same := uniqueTight poly sd rect essential i.1 tight any.choose_spec
    have eq : f i.1 = g S i.1 := by simpa [f,any] using congrArg (fun U => g U i.1) same.symm
    exact eq ▸ L.refl _
  · exact mono.least L bottom close

omit [DecidableEq X] in
theorem monolithQuotientShrinks {A : Type} [Finite A] {op : (Fin s → A) → A}
    (θ : Congruence op) (m : Monolith θ) : Nat.card (Quotient θ.toSetoid) < Nat.card A := by
  have onto : Function.Surjective θ.label := Quotient.exists_rep
  apply lt_of_not_ge
  intro le
  have inj := (onto.bijective_of_nat_card_le le).1
  exact m.nonzero (le_antisymm (fun a b h => inj (Quotient.sound h)) bot_le)
end
end Question13.Geometry.ForkComponents
