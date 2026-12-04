import CoverAudit.MarkedCornerRows
import CoverAudit.MarkedDivisorRowSupport
import CoverAudit.ResidualDivisorTrials

/-! Complete the nonrectangular alternative in the simultaneous trial
induction. Criticality is used in the smaller marked box itself. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D}

/-- If the marked critical row has a missing corner, every row of the
marked trial has a real tuple. All rows other than the distinguished one
are witnessed by the same critical assignment. -/
theorem criticalMarkedRows (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (strong : ∀ x, Strong (w x) (U x))
    (live : ∀ x, (U x).Nonempty) (one : OneConsistent P U) {a : Assign D} {c : P.C}
    (critical : CriticalIn P w c (divisorBox w U a)) (i : P.scope c) (bad : ¬ Rectangular (P.rel c) i) :
    ∀ d, ∃ t ∈ P.rel d, ∀ j, t j ∈ divisorBox w U a j.val := by
  classical
  obtain ⟨v,inside,other,_,corner⟩ := commonCorners critical poly
  have fails : ¬ corners (P.rel c) {i} ⊆ P.rel c := fun h => bad ((cornersSingleton _ _).mp h)
  obtain ⟨q,hq⟩ := live i.val
  obtain ⟨r,hr,_,bound⟩ := one c i q hq
  intro d
  by_cases eq : d = c
  · subst d
    exact markedCornerRows (w := fun j : P.scope c => w j.val) (fun j => hw j.val) (fun j => sp j.val)
      (P.rel c) (poly c) (sd c) (U := fun j => U j.val) (fun j => strong j.val) ⟨r,hr,bound⟩ {i}
      (a := fun j => a j.val) (corner {i} fails) (fun j => inside j.val)
  · exact ⟨proj _ v,other d eq,fun j => inside j.val⟩

/-- A putative nonrectangular free trial has a strictly smaller
one-consistent critical weakening, with nonrectangularity at the same sort. -/
theorem smallerNonrectangularTrial (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (nontrivial : ∃ x, ¬ (U x).Subsingleton) {c : P.C} (i : P.scope c) (bad : ¬ Rectangular (P.rel c) i) :
    ∃ a : Assign D, ∃ J : Instance X D, let V := divisorBox w U a
      domainSize V < domainSize U ∧ Paths.Weaker P id J ∧ CoverTrial J w V ∧
      ∃ (d : J.C) (j : J.scope d), j.val = i.val ∧ ¬ Rectangular (J.rel d) j := by
  classical
  obtain ⟨a,inside,prior,smaller,_,_,J,weak,poly,dead,rows,_,d,j,port,failed⟩ :=
    markedDividingTrial inh hw sp T.poly T.strong free nontrivial T.blocked (T.rows c) i bad
  have expanded : ExpandedAtoms P id J := fun e => Or.inr (weak e)
  have one : OneConsistent J U := by
    intro e h b hb
    obtain ⟨c,inc,read⟩ := weak e
    obtain ⟨r,hr,eq,rt⟩ := T.one c ⟨h.val,inc h⟩ b hb
    exact ⟨_,read _ hr,eq,fun k => rt ⟨k.val,inc k⟩⟩
  have sd := expanded.subdirect inh T.subdirect
  have all := criticalMarkedRows hw sp poly sd T.strong T.live one (rows d) j failed
  have marked := oneConsistentMarkedDivisorBox hw sp poly sd T.strong free one all
  exact ⟨a,J,smaller,weak,T.weaken inh weak poly prior (fun x => ⟨a x,inside x⟩) marked dead rows,d,j,port,failed⟩

theorem rectangularOfSmallerTrials (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (nontrivial : ∃ x, ¬ (U x).Subsingleton)
    (smaller : ∀ J : Instance X D, ∀ V, domainSize V < domainSize U → CoverTrial J w V → RectangularAtoms J) :
    RectangularAtoms P := by
  classical
  intro c i
  by_contra bad
  obtain ⟨_,J,lt,_,trial,d,j,_,failed⟩ := smallerNonrectangularTrial inh hw sp T free nontrivial i bad
  exact failed (smaller J _ lt trial d j)

end
end Question13.Geometry.LinearDescent.Fibres
