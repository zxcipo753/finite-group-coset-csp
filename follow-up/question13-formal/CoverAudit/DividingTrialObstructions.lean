import CoverAudit.MarkedDividingTrial

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P J : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D}

structure CoverTrial (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D) : Prop where
  poly : Preserves P w
  atoms : ∀ c, (P.rel c).Nonempty
  subdirect : SubdirectAtoms P
  cycles : ClosedPaths P
  irreducible : ¬ Nonempty (ProjectedFailure P)
  strong : ∀ x, Strong (w x) (U x)
  live : ∀ x, (U x).Nonempty
  one : OneConsistent P U
  blocked : ¬ TrialSol P U
  rows : ∀ c, CriticalIn P w c U

omit [∀ x, Finite (D x)] in
theorem CoverTrial.weaken (T : CoverTrial P w U) (inh : ∀ x, Nonempty (D x)) (weak : Paths.Weaker P id J)
    (poly : Preserves J w) (strong : ∀ x, Strong (w x) (V x)) (live : ∀ x, (V x).Nonempty)
    (one : OneConsistent J V) (dead : ¬ TrialSol J V) (rows : ∀ c, CriticalIn J w c V) : CoverTrial J w V := by
  have exp : ExpandedAtoms P id J := fun d => Or.inr (weak d)
  have atoms (d : J.C) : (J.rel d).Nonempty := by
    obtain ⟨c,_,take⟩ := weak d
    obtain ⟨a,ha⟩ := T.atoms c
    exact ⟨_,take _ ha⟩
  exact ⟨poly,atoms,exp.subdirect inh T.subdirect,exp.cycles inh T.cycles,
    exp.irreducible inh T.cycles T.irreducible,strong,live,one,dead,rows⟩

/-- Either the marked row becomes empty, or all rows have tuples and
one of their unary projections misses an allowed value. -/
def RowProjectionLoss (P : Instance X D) (V : Restriction D) (c : P.C) : Prop :=
  (¬ ∃ t ∈ P.rel c, ∀ i, t i ∈ V i.val) ∨
  ((∀ d, ∃ t ∈ P.rel d, ∀ i, t i ∈ V i.val) ∧ ∃ (d : P.C) (i : P.scope d) (b : D i.val), b ∈ V i.val ∧
    ¬ ∃ t ∈ P.rel d, t i = b ∧ ∀ j, t j ∈ V j.val)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
theorem rowProjectionLoss {a : Assign D} {c : P.C} (inside : Inside V a)
    (other : ∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) (failed : ¬ OneConsistent P V) : RowProjectionLoss P V c := by
  classical
  by_cases atC : ∃ t ∈ P.rel c, ∀ i, t i ∈ V i.val
  · refine Or.inr ⟨fun d => ?_,?_⟩
    · by_cases eq : d = c
      · exact eq ▸ atC
      · exact ⟨proj (P.scope d) a,other d eq,fun j => inside _⟩
    · by_contra none
      apply failed
      intro d i b hb
      by_contra no
      exact none ⟨d,i,b,hb,no⟩
  · exact Or.inl atC

def NonrectangularLoss (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D) : Prop :=
  ∃ (c : P.C) (i : P.scope c) (a : Assign D), let V := divisorBox w U a
    ¬ Rectangular (P.rel c) i ∧ (∀ x, a x ∈ V x) ∧ domainSize V < domainSize U ∧
    (∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧ RowProjectionLoss P V c

/-- A smaller, one-consistent marked child carries a genuine failure at
the same sort. If every smaller trial has its structural outcome, this
leaves only an actual row-projection obstruction at the marked box. -/
theorem nonrectangularLossOfSmaller (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (nontrivial : ∃ x, ¬ (U x).Subsingleton) (nonrect : ¬ RectangularAtoms P)
    (smaller : ∀ (J : Instance X D) (V : Restriction D), domainSize V < domainSize U →
      CoverTrial J w V → TrialOutcome J w V) : NonrectangularLoss P w U := by
  classical
  obtain ⟨c,i,bad⟩ : ∃ (c : P.C) (i : P.scope c), ¬ Rectangular (P.rel c) i := by
    simpa only [RectangularAtoms,not_forall] using nonrect
  obtain ⟨a,within,prior,lt,_,other,J,weak,poly,dead,rows,transfer,d,j,_,fails⟩ :=
    markedDividingTrial inh hw sp T.poly T.strong free nontrivial T.blocked (T.rows c) i bad
  let V := divisorBox w U a
  have no : ¬ OneConsistent P V := by
    intro yes
    have tJ := T.weaken inh weak poly prior (fun x => ⟨_,within x⟩) (transfer yes) dead rows
    exact fails ((smaller J V lt tJ).1 d j)
  exact ⟨c,i,a,bad,within,lt,other,rowProjectionLoss within other no⟩

end
end Question13.Geometry.LinearDescent.Fibres

