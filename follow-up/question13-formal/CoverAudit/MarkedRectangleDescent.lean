import CoverAudit.CriticalRectangles

/-! Carry a nonrectangular marked occurrence through a trial chosen
around its own private assignment. The child relations are defined on
the original sorts, so the inherited failure is an absolute one. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent AbsorbingTrace
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P F : Instance X D} {w : Operation D (Fin s)}
  {V : Restriction D}

/-- A genuine critical weakening in this trial retains a failed corner
at the very same variable. This uses injectivity only for the relabeling
of a single coordinate, not for the value maps of a quotient. -/
theorem retainedNonrectangular [DecidableEq X] {c : P.C} (i : P.scope c)
    (bad : ¬ Rectangular (P.rel c) i) (critical : CriticalIn P w c V)
    (weak : Paths.Weaker P id F) (hp : Preserves F w) (dead : ¬ TrialSol F V) :
    ∃ (d : F.C) (j : F.scope d), j.val = i.val ∧ ¬ Rectangular (F.rel d) j := by
  classical
  have expanded : ExpandedAtoms P id F := fun d => Or.inr (weak d)
  obtain ⟨d,inc,surj,exactRow⟩ := criticalPullback critical expanded hp dead
  let key (j : F.scope d) : P.scope c := ⟨j.val,inc j⟩
  obtain ⟨j,hj⟩ := surj i
  change key j = i at hj
  subst i
  have inj : Function.Injective key := fun _ _ e =>
    Subtype.ext (congrArg (fun z : P.scope c => z.val) e)
  refine ⟨d,j,rfl,fun rect => bad ?_⟩
  intro a ha u hu v hv hit off
  let read (t : Local D (P.scope c)) : Local D (F.scope d) := fun k => t (key k)
  have atJ : read a j = read u j := hit
  have elsewhere (k : F.scope d) (ne : k ≠ j) : read u k = read v k :=
    off _ fun e => ne (inj e)
  have h := rect (read a) ((exactRow a).mpr ha) (read u) ((exactRow u).mpr hu)
    (read v) ((exactRow v).mpr hv) atJ elsewhere
  apply (exactRow _).mp
  have same : (fun k => Function.update a (key j) (v (key j)) (key k)) = Function.update (read a) j (read v j) := by
    funext k
    by_cases e : k = j
    · subst k
      simp only [Function.update_self,read]
    · have distinct : key k ≠ key j := fun h => e (inj h)
      simp only [Function.update_of_ne distinct,Function.update_of_ne e,read]
  exact same ▸ h

/-- The assignment is chosen before the new domain box. For every
smaller trial containing it there exists an actual critical weakening
with a nonrectangular row at the marked variable. -/
theorem nonrectangularTrial [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w) (dead : ¬ TrialSol P V)
    {c : P.C} (critical : CriticalIn P w c V) (i : P.scope c) (bad : ¬ Rectangular (P.rel c) i) :
    ∃ a : Assign D, (∀ x, a x ∈ V x) ∧ a ∉ cylinder P c ∧
      ∀ U : Restriction D, U ≤ V → (∀ x, a x ∈ U x) →
        ∃ J : Instance X D, Paths.Weaker P id J ∧ Preserves J w ∧ ¬ TrialSol J U ∧
          (∀ d, CriticalIn J w d U) ∧
          ∃ (d : J.C) (j : J.scope d), j.val = i.val ∧ ¬ Rectangular (J.rel d) j := by
  classical
  obtain ⟨a,within,other,miss,all⟩ := critical.witness
  refine ⟨a,within,miss,?_⟩
  intro U inc inside
  have no : ¬ TrialSol P U := fun ⟨v,hv,hU⟩ => dead ⟨v,hv,fun x => inc x (hU x)⟩
  have marked : CriticalIn P w c U := ⟨critical.essential,a,inside,other,miss,all⟩
  obtain ⟨I,_,K,props,covered,privateTrial⟩ := simultaneousCrucialWeakening P w inh poly
    (fun _ : Unit => U) (fun _ => no)
  obtain ⟨idx,empty⟩ := covered ()
  obtain ⟨_,_,each,_⟩ := privateTrial idx
  exact ⟨K idx,(props idx).1,(props idx).2,empty,each,
    retainedNonrectangular i bad marked (props idx).1 (props idx).2 empty⟩

end
end Question13.Geometry.CriticalRectangles
