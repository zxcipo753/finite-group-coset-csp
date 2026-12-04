import CoverAudit.MarkedAbsorptionDescent
import CoverAudit.TernaryRootReduction

/-! Two first-root steps with strict descent. The binary step takes the
smaller-domain alternatives only at the constructed hull. For a ternary
absorber the remaining test uses pairs of genuine marked solutions'
coordinates, including when the old private witness is outside the hull. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent Relational AbsorbingTrace TreeReduction TreeReduction.PairTrials
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

theorem rootHullStrict [Fintype X] [∀ x, Finite (D x)] (z : X) (B : Set (D z)) (outside : ∃ a, a ∉ B) :
    (∑ x, Nat.card (Hull P (rootBox z B) x)) < ∑ x, Nat.card (D x) := by
  classical
  let H := Hull P (rootBox z B)
  have le (x : X) : Nat.card (H x) ≤ Nat.card (D x) := Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨a,off⟩ := outside
  have missing (h : a ∈ H z) : False := off ((hull_le P _ z h) rfl)
  let _ := Fintype.ofFinite (D z)
  have lt : Nat.card (H z) < Nat.card (D z) := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt missing
  exact Finset.sum_lt_sum (fun x _ => le x) ⟨z,Finset.mem_univ _,lt⟩

private theorem rootClosed (z : X) (B : Set (D z))
    (closed : ∀ v, (∀ i, v i ∈ B) → w z v ∈ B) (poly : Preserves P w) :
    ∀ x v, (∀ i, v i ∈ Hull P (rootBox z B) x) → w x v ∈ Hull P (rootBox z B) x := by
  apply ClassGluing.hullMix poly (U := fun _ => rootBox z B)
  intro y v hv e
  subst y
  exact closed _ (fun i => hv i rfl)

theorem binaryRootRectangle [Fintype X] [DecidableEq X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (z : X) (B : Set (D z)) (ne : B.Nonempty)
    (proper : ∃ a, a ∉ B) (closed : ∀ v, (∀ i, v i ∈ B) → w z v ∈ B)
    (word : WTerm s (Fin 2)) (fromB : UnaryAbsorbs (w z) word B Set.univ)
    (smaller : let V := Hull P (rootBox z B)
      (∑ x, Nat.card (V x)) < (∑ x, Nat.card (D x)) →
      ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J → ¬ Nonempty (ProjectedFailure J) →
        OneConsistent J V → ¬ TrialSol J V → (∀ d, CriticalIn J w d V) →
        RectangularAtoms J ∧ (SolutionSubdirect J ∨ Nonempty (RelativeLinkedExpansion J w V))) :
    RectangularAtoms P := by
  classical
  let A := rootBox z B
  let V := Hull P A
  let f (x : X) (a b : D x) := word.eval (w x) ![a,b]
  have hp : Compatible₂ P f := by
    intro c a b ha hb
    have yes := word.preserves poly c ![a,b] (by intro i; fin_cases i <;> assumption)
    have eq : onScope (fun x => word.eval (w x)) ![a,b] = fun j => f j.val (a j) (b j) := by
      funext j
      apply congrArg (word.eval (w j.val))
      funext i; fin_cases i <;> rfl
    exact eq ▸ yes
  have absorbA : Absorbs₂ f A := by
    intro x a b hit e
    subst x
    rcases hit with ha | hb
    · apply fromB ![a,b] (fun _ => trivial) 1
      intro j ej; fin_cases j <;> first | exact ha rfl | contradiction
    · apply fromB ![a,b] (fun _ => trivial) 0
      intro j ej; fin_cases j <;> first | exact hb rfl | contradiction
  have nonempty (x : X) : (A x).Nonempty := by
    by_cases e : x = z
    · subst x
      obtain ⟨b,hb⟩ := ne
      exact ⟨b,fun _ => hb⟩
    · exact ⟨Classical.choice (inh x),fun h => (e h).elim⟩
  obtain ⟨_,one,survive,term⟩ := binaryAbsorbingHull sd hp absorbA nonempty
  have absorbs (x : X) : UnaryAbsorbs (w x) word (V x) Set.univ := by
    intro a _ j rest
    have repr : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
    have eq : word.eval (w x) a = f x (a 0) (a 1) := congrArg (word.eval (w x)) repr
    rw [eq]
    apply term x (a 0) (a 1)
    fin_cases j
    · exact Or.inr (rest 1 (by decide))
    · exact Or.inl (rest 0 (by decide))
  have blocked : ¬ TrialSol P V := fun ⟨a,yes,_⟩ => cr.2.1 ⟨a,yes⟩
  have step := smaller (rootHullStrict (P := P) z B proper)
  have all (c : P.C) : CriticalIn P w c V := by
    apply binaryRepairFromSmaller inh sd cc hw sp poly (fullCriticalRow cr c) blocked one survive
      (rootClosed z B closed poly) word absorbs
    intro J weak hpJ oc no crit _
    have composed : Paths.Weaker P id J := by
      intro d
      obtain ⟨e,ie,take⟩ := weak d
      obtain ⟨k,ik,base⟩ := markedWeaker (P := P) (w := w) c e
      exact ⟨k,fun i => ik ⟨i.val,ie i⟩,fun t ht => take _ (base t ht)⟩
    have exp : ExpandedAtoms P id J := fun d => Or.inr (composed d)
    exact (step J composed hpJ (exp.cycles inh cc) (exp.irreducible inh cc irr) oc no crit).2
  exact (step P (fun c => ⟨c,fun i => i.2,fun _ h => h⟩) poly cc irr one blocked all).1

/-- A first ternary-absorbing reduction leaves exactly a two-coordinate
test for the replacement of each private witness. Both hits must occur
in the same genuine solution of its marked weakening. -/
theorem ternaryRootRepair [Fintype X] [DecidableEq X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (poly : Preserves P w) (cr : Crucial P w) (z : X) (B : Set (D z)) (ne : B.Nonempty)
    (proper : ∃ a, a ∉ B) (word : WTerm s (Fin 3)) (absorb : UnaryAbsorbs (w z) word B Set.univ) :
    let V := Hull P (rootBox z B)
    (∑ x, Nat.card (V x)) < (∑ x, Nat.card (D x)) ∧ OneConsistent P V ∧ (∀ x, (V x).Nonempty) ∧
      ∀ c, CriticalIn P w c V ↔ ∀ x y, ∃ a ∈ (marked P w c).Sol, a x ∈ V x ∧ a y ∈ V y := by
  classical
  intro V
  obtain ⟨_,one,all,term⟩ := ternaryHull sd cc poly inh B ne word absorb
  refine ⟨rootHullStrict _ _ proper,one,all,fun c => ?_⟩
  have dead : ¬ TrialSol P V := fun ⟨a,yes,_⟩ => cr.2.1 ⟨a,yes⟩
  constructor
  · intro crit x y
    obtain ⟨a,ha,within⟩ := (criticalInIffMarked (fullCriticalRow cr c) dead).mp crit
    exact ⟨a,ha,within x,within y⟩
  · intro pairs
    apply (criticalInOfBoundedRepairs (by decide) word poly (fullCriticalRow cr c)
      (fun _ => Set.subset_univ _) dead (fun _ _ _ => trivial) term).mpr
    intro T size
    by_cases two : T.card = 2
    · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨a,yes,hx,hy⟩ := pairs x y
      refine ⟨a,yes,fun _ => trivial,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with e | h
      · exact e ▸ hx
      · exact (Finset.mem_singleton.mp h) ▸ hy
    · by_cases one : T.card = 1
      · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
        obtain ⟨a,yes,hx,_⟩ := pairs x x
        exact ⟨a,yes,fun _ => trivial,fun k hk => (Finset.mem_singleton.mp hk) ▸ hx⟩
      · have empty : T = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨a,yes,_,_⟩ := pairs z z
        exact ⟨a,yes,fun _ => trivial,by simp [empty]⟩

end
end Question13.Geometry.CriticalRectangles
