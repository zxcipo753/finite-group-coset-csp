import CoverAudit.StrongLinearTrials

/-! Lift an actual expanded covering and its missing subsystem value
through an absorbing domain step. Only the domain of cruciality changes. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace CriticalRectangles TreeReduction
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {P : Instance X D}
  {w : Operation D (Fin s)} {U V : Restriction D}

structure TrialCover (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    extends RelativeLinkedExpansion P w U where
  everyRow : ∀ d, CriticalIn J (fun y => w (parent y)) d (fun y => U (parent y))
  linkedAt : ∀ (j : Node (subsystem J rows)) (a b : D (parent j.1)),
    ∃ p : Paths.Pattern (subsystem J rows) j.1 j.1, Paths.Realizes p a b
  missingSort : Y
  value : D (parent missingSort)
  missing : ∀ f ∈ (subsystem J rows).Sol, f missingSort ≠ value

theorem criticalLarger (inc : V ≤ U) {c : P.C} (row : CriticalIn P w c V) : CriticalIn P w c U := by
  obtain ⟨a,ha,other,miss,all⟩ := row.witness
  exact ⟨row.essential,a,fun x => inc x (ha x),other,miss,all⟩

omit [DecidableEq X] in
theorem TrialCover.enlarge [Finite X] [∀ x, Finite (D x)] (E : TrialCover P w V)
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (big : ClosedBox w U) (each : ∀ x, UnaryStep (w x) (U x) (V x)) :
    Nonempty (TrialCover P w U) := by
  let smallInc (y : E.Y) := (each (E.parent y)).le
  have largeRow (c : E.J.C) := criticalLarger smallInc (E.everyRow c)
  have no : ¬ TrialSol E.J (fun y => U (E.parent y)) := by
    intro large
    have sub : ExpandedAtoms P E.parent (subsystem E.J E.rows) := fun c => E.expanded c.1
    let finiteD (y : E.Y) : Finite ((D ∘ E.parent) y) := inferInstanceAs (Finite (D (E.parent y)))
    apply E.dead
    exact connectedAbsorbingLift E.J (fun y => w (E.parent y)) E.rows E.component E.c E.i
      (hw _) (sp _) E.poly (sub.subdirect inh sd) (sub.cycles inh cc) E.linked smallInc
      (fun y => (each (E.parent y)).closed) (fun y => big (E.parent y))
      (fun y => (each (E.parent y)).absorber) E.critical large
  exact ⟨{ E with dead := no, critical := fun c => largeRow c.val, everyRow := largeRow }⟩

private theorem essentialScope [Finite X] {c : P.C} (row : CriticalIn P w c U) :
    essential (cylinder P c) = P.scope c := by
  classical
  obtain ⟨anchor,_,_,_,_⟩ := row.witness
  let extend (t : Local D (P.scope c)) (x : X) := if h : x ∈ P.scope c then t ⟨x,h⟩ else anchor x
  have hit (t : Local D (P.scope c)) (j : P.scope c) : extend t j.1 = t j := by simp [extend,j.2]
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,b,miss⟩ := mem_essential.mp h
    by_contra absent
    have unchanged : proj (P.scope c) (Function.update a x b) = proj (P.scope c) a :=
      funext fun j => Function.update_of_ne (show j.val ≠ x from fun eq => absent (eq ▸ j.2)) _ _
    exact miss ((congrArg (· ∈ P.rel c) unchanged).mpr ha)
  · intro hx
    let i : P.scope c := ⟨x,hx⟩
    obtain ⟨t,ht,b,hb⟩ := row.essential i
    refine mem_essential.mpr ⟨extend t,(congrArg (· ∈ P.rel c) (funext (hit t))).mpr ht,b,?_⟩
    have eq : proj (P.scope c) (Function.update (extend t) x b) = Function.update t i b := by
      funext j
      by_cases h : j = i
      · subst j; exact (show Function.update (extend t) x b x = b from Function.update_self ..).trans
          (show Function.update t i b i = b from Function.update_self ..).symm
      · exact (Function.update_of_ne (fun e => h (Subtype.ext e)) _ _).trans
          ((hit t j).trans (Function.update_of_ne h _ _).symm)
    exact fun h => hb ((congrArg (· ∈ P.rel c) eq).mp h)

/-- Membership of a global weakening depends only on the essential
coordinates. Change the other coordinates one at a time. -/
private theorem determinedBy [Finite X] (S : Set (Assign D)) (K : Finset X) (inc : essential S ⊆ K)
    {a b : Assign D} (ha : a ∈ S) (eq : proj K a = proj K b) : b ∈ S := by
  classical
  let _ := Fintype.ofFinite X
  let mix (T : Finset X) (x : X) := if x ∈ T then b x else a x
  have reach (T : Finset X) : mix T ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa [mix] using ha
    | @insert x T off ih =>
      have next : Function.update (mix T) x (b x) = mix (insert x T) := by
        funext y
        by_cases h : y = x
        · subst y; simp [mix]
        · simp [mix,h]
      rw [← next]
      by_cases member : x ∈ essential S
      · have e := congrFun eq ⟨x,inc member⟩
        have keep : b x = mix T x := by simpa [mix,off,proj] using e.symm
        simpa only [keep,Function.update_eq_self] using ih
      · exact Classical.byContradiction fun no => member (mem_essential.mpr ⟨_,ih,_,no⟩)
  simpa [mix] using reach Finset.univ

/-- Relative critical rows on the full box imply the cylinder-based
definition of cruciality used by the cover theorem. -/
theorem fullTrialCrucial [Finite X] (nc : Nonempty P.C) (dead : ¬ TrialSol P (fun _ => Set.univ))
    (all : ∀ c, CriticalIn P w c (fun _ => Set.univ)) : Crucial P w := by
  classical
  refine ⟨nc,fun ⟨a,sol⟩ => dead ⟨a,sol,fun _ => trivial⟩,fun c => essentialScope (all c),?_⟩
  intro c
  obtain ⟨a,_,others,miss,weak⟩ := (all c).witness
  refine ⟨a,miss,others,?_⟩
  intro S supp closed strict
  let read := proj (P.scope c) (D := D)
  let L := read '' S
  have lift (t : Local D (P.scope c)) : ∃ f, read f = t := by
    let f (x : X) := if h : x ∈ P.scope c then t ⟨x,h⟩ else a x
    exact ⟨f,funext fun j => by simp [f,read,proj,j.2]⟩
  have into : P.rel c ⊆ L := by
    intro t ht
    obtain ⟨f,eq⟩ := lift t
    exact ⟨f,strict.le ((congrArg (· ∈ P.rel c) eq).mpr ht),eq⟩
  have proper : P.rel c ⊂ L := into.ssubset_of_ne (by
    intro same
    apply strict.not_ge
    intro f hf
    exact same.ge (show read f ∈ L from ⟨f,hf,rfl⟩))
  have legal (u : Fin s → Local D (P.scope c)) (h : ∀ j, u j ∈ L) : onScope w u ∈ L := by
    choose f hf eq using h
    exact ⟨_,closed f hf,funext fun i => congrArg (w i.val) (funext fun j => congrFun (eq j) i)⟩
  obtain ⟨f,hf,eq⟩ := weak L proper legal
  exact determinedBy S _ supp hf eq

omit [DecidableEq X] in
theorem TrialCover.atFull (E : TrialCover P w (fun _ => Set.univ)) : Nonempty (CrucialExpansion P w) := by
  exact ⟨{
    Y := E.Y
    p := E.parent
    J := E.J
    expanded := E.expanded
    compatible := E.poly
    crucial := fullTrialCrucial ⟨E.c.val⟩ E.dead E.everyRow
    selected := E.rows
    algebraic := E.component
    linked := E.linkedAt
    y := E.missingSort
    a := E.value
    missing := E.missing }⟩

end
end Question13.Geometry.LinearDescent.Fibres

