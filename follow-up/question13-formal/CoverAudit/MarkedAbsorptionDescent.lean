import CoverAudit.AbsorbingRepair
import CoverAudit.BinaryReduction

/-! The first binary-absorbing step of Zhuk's simultaneous induction.
The predecessor is the full domain. In the subdirect alternative,
different genuine solutions can hit the different unary restrictions.
In the linked-cover alternative, absorption contradicts failure in the
smaller trial. Neither argument pins the old private witness. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent Relational AbsorbingTrace TreeReduction
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {P F : Instance X D} {w : Operation D (Fin s)}

/-- The data of the linked smaller-domain alternative used for solution
preservation. Only one occurrence of its connected subsystem is needed. -/
structure RelativeLinkedExpansion (F : Instance X D) (w : Operation D (Fin s)) (V : Restriction D) where
  Y : Type
  [finiteY : Finite Y]
  [decY : DecidableEq Y]
  parent : Y → X
  J : Instance Y (D ∘ parent)
  expanded : ExpandedAtoms F parent J
  poly : Preserves J (fun y => w (parent y))
  dead : ¬ TrialSol J (fun y => V (parent y))
  rows : Set J.C
  component : ConnectedForks (subsystem J rows) (fun y => w (parent y))
  c : rows
  i : J.scope c.1
  linked : ∀ a b : D (parent i.val), ∃ p : Paths.Pattern (subsystem J rows) i.val i.val,
    Paths.Realizes p a b
  critical : ∀ d : rows, CriticalIn J (fun y => w (parent y)) d.val (fun y => V (parent y))
attribute [instance] RelativeLinkedExpansion.finiteY RelativeLinkedExpansion.decY

private theorem mapSolution {p : Y → X} {K : Instance Y (D ∘ p)} (exp : ExpandedAtoms P p K)
    {f : Assign D} (hf : f ∈ P.Sol) : (fun y => f (p y)) ∈ K.Sol := by
  intro d
  rcases exp d with ⟨_,diag⟩ | ⟨c,_,take⟩
  · exact diag f
  · exact take (proj _ f) (hf c)

theorem linkedAlternativeImpossible [Finite X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (exp : ExpandedAtoms P id F) {U V : Restriction D} (inc : V ≤ U)
    (small : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (big : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (each : ∀ x, ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w x) t (V x) (U x))
    (large : TrialSol F U) (E : RelativeLinkedExpansion F w V) : False := by
  let finiteD (y : E.Y) : Finite ((D ∘ E.parent) y) := inferInstanceAs (Finite (D (E.parent y)))
  have eK : ExpandedAtoms P E.parent (subsystem E.J E.rows) := fun d => (exp.compose E.expanded) d.val
  obtain ⟨a,ha,within⟩ := large
  apply E.dead
  exact connectedAbsorbingLift E.J (fun y => w (E.parent y)) E.rows E.component E.c E.i
    (hw _) (sp _) E.poly (eK.subdirect inh sd) (eK.cycles inh cc) E.linked
    (fun y => inc (E.parent y)) (fun y => small (E.parent y)) (fun y => big (E.parent y))
    (fun y => each (E.parent y)) E.critical ⟨_,mapSolution E.expanded ha,fun y => within (E.parent y)⟩

private theorem weakOneConsistent (weak : Paths.Weaker P id F) {V : Restriction D}
    (one : OneConsistent P V) : OneConsistent F V := by
  intro d i a inside
  obtain ⟨c,inc,takes⟩ := weak d
  obtain ⟨u,hu,eq,rest⟩ := one c ⟨i.val,inc i⟩ a inside
  exact ⟨_,takes u hu,eq,fun j => rest ⟨j.val,inc j⟩⟩

private theorem composeWeak {J K : Instance X D} (base : Paths.Weaker P id J)
    (child : Paths.Weaker J id K) : Paths.Weaker P id K := by
  intro d
  obtain ⟨j,ij,tj⟩ := child d
  obtain ⟨c,ic,tc⟩ := base j
  exact ⟨c,fun i => ic ⟨i.val,ij i⟩,fun t ht => tj _ (tc t ht)⟩

/-- If moving the private witness fails, an actual smaller-trial
critical weakening is satisfiable on the full domains, misses an entire
nonempty unary restriction there, and rules out a blocked linked cover. -/
theorem binaryRepairFailure [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    {c : P.C} (old : CriticalIn P w c (fun _ => Set.univ)) {V : Restriction D}
    (dead : ¬ TrialSol P V) (one : OneConsistent P V) (ne : ∀ x, (V x).Nonempty)
    (closed : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (word : WTerm s (Fin 2)) (absorb : ∀ x, UnaryAbsorbs (w x) word (V x) Set.univ)
    (failed : ¬ CriticalIn P w c V) :
    ∃ J : Instance X D, Paths.Weaker (marked P w c) id J ∧ Paths.Weaker P id J ∧ Preserves J w ∧
      OneConsistent J V ∧ ¬ TrialSol J V ∧ (∀ d, CriticalIn J w d V) ∧ J.Sol.Nonempty ∧
      (∃ x, (V x).Nonempty ∧ ∀ a ∈ J.Sol, a x ∉ V x) ∧ ¬ Nonempty (RelativeLinkedExpansion J w V) := by
  classical
  let M := marked P w c
  have missed : ¬ TrialSol M V := fun h => failed ((criticalInIffMarked old dead).mpr h)
  obtain ⟨I,_,children,qualities,cover,privateTrial⟩ := simultaneousCrucialWeakening M w inh
    (markedPreserves poly c) (fun _ : Unit => V) (fun _ => missed)
  obtain ⟨b,blocked⟩ := cover ()
  obtain ⟨_,_,each,_⟩ := privateTrial b
  let J := children b
  have weakM : Paths.Weaker M id J := (qualities b).1
  have weak := composeWeak (markedWeaker (P := P) (w := w) c) weakM
  have exp : ExpandedAtoms P id J := fun d => Or.inr (weak d)
  obtain ⟨a,_,others,_,all⟩ := old.witness
  have initial : a ∈ M.Sol := (markedSol c a).mpr ⟨others,all⟩
  have live : a ∈ J.Sol := mapSolution (p := id) (fun d => Or.inr (weakM d)) initial
  have polyJ : Preserves J w := (qualities b).2
  let f (x : X) (b k : D x) := word.eval (w x) ![b,k]
  have binary : Compatible₂ J f := by
    intro d b k hb hk
    have h := word.preserves polyJ d ![b,k] (by intro j; fin_cases j <;> assumption)
    have eq : onScope (fun x => word.eval (w x)) ![b,k] = fun j => f j.val (b j) (k j) := by
      funext j
      apply congrArg (word.eval (w j.val))
      funext i; fin_cases i <;> rfl
    exact eq ▸ h
  have absorbs : Absorbs₂ f V := by
    intro x b k h
    rcases h with hb | hk
    · apply absorb x ![b,k] (fun _ => trivial) 1
      intro j ne; fin_cases j <;> simp_all
    · apply absorb x ![b,k] (fun _ => trivial) 0
      intro j ne; fin_cases j <;> simp_all
  have lost : ¬ ∀ x, ∃ g ∈ J.Sol, g x ∈ V x := fun hits =>
    blocked ((binarySolutionCriterion binary absorbs ⟨a,live⟩).mpr hits)
  obtain ⟨x,out⟩ := Classical.not_forall.mp lost
  refine ⟨J,weakM,weak,polyJ,weakOneConsistent weak one,blocked,each,⟨a,live⟩,
    ⟨x,ne x,fun g hg hV => out ⟨g,hg,hV⟩⟩,?_⟩
  rintro ⟨E⟩
  exact linkedAlternativeImpossible inh sd cc hw sp exp (fun _ => Set.subset_univ _) closed
    (fun _ _ _ => trivial) (fun x => ⟨2,word,absorb x⟩) ⟨a,live,fun _ => trivial⟩ E

/-- The (1b)/(1c) alternatives at the smaller trial suffice, even if
the original private witness lies outside the absorbing domain. -/
theorem binaryRepairFromSmaller [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    {c : P.C} (old : CriticalIn P w c (fun _ => Set.univ)) {V : Restriction D}
    (dead : ¬ TrialSol P V) (one : OneConsistent P V) (ne : ∀ x, (V x).Nonempty)
    (closed : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (word : WTerm s (Fin 2)) (absorb : ∀ x, UnaryAbsorbs (w x) word (V x) Set.univ)
    (smaller : ∀ J : Instance X D, Paths.Weaker (marked P w c) id J → Preserves J w →
      OneConsistent J V → ¬ TrialSol J V → (∀ d, CriticalIn J w d V) → J.Sol.Nonempty →
      SolutionSubdirect J ∨ Nonempty (RelativeLinkedExpansion J w V)) : CriticalIn P w c V := by
  classical
  by_contra failed
  obtain ⟨J,weak,_,hp,oc,no,crit,live,⟨x,⟨b,hb⟩,out⟩,noCover⟩ :=
    binaryRepairFailure inh sd cc hw sp poly old dead one ne closed word absorb failed
  rcases smaller J weak hp oc no crit live with full | cover
  · obtain ⟨g,hg,e⟩ := full x b
    exact out g hg (e ▸ hb)
  · exact noCover cover

end
end Question13.Geometry.CriticalRectangles
