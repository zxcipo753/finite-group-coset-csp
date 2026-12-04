import CoverAudit.CentralDomainHull
import CoverAudit.TerminalForkGeometry

/-! Describe the terminal trials left by the simultaneous induction. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}

private theorem univImage {A : Type} (S : Set A) :
    Subtype.val '' (Set.univ : Set ↥S) = S :=
  Set.Subset.antisymm (fun _ ⟨x,_,eq⟩ => eq ▸ x.property) (fun x hx => ⟨⟨x,hx⟩,trivial,rfl⟩)

/-- A nontrivial central cut is impossible in a terminal trial whose
restricted instance retains cycle consistency. Unary cuts on subtype
domains push to actual cuts in the original sorts. -/
theorem nestedTerminalFree (hw : ∀ x, WNU (w x)) (poly : Preserves P w) (cl : ClosedBox w U)
    (live : ∀ x, (U x).Nonempty) (one : OneConsistent P U) (cc : ClosedPaths (trialInstance P U))
    (endHere : ∀ V, ¬ Admissible P w U V) : ∀ x, Free (w x) (U x) := by
  classical
  let A (x : X) := ↥(U x)
  let J := trialInstance P U
  let v : Operation A (Fin s) := fun x a => ⟨w x (fun j => (a j).val),cl x _ (fun j => (a j).property)⟩
  have hv (x : X) : WNU (v x) := by
    refine ⟨(hw x).1,fun a => Subtype.ext ((hw x).2.1 a.val),fun a b j k => Subtype.ext ?_⟩
    have eq (l : Fin s) : (fun i => ((Function.update (fun _ => a) l b i) : D x)) =
        Function.update (fun _ => a.val) l b.val := by
      funext i; by_cases h : i = l <;> simp [h]
    exact (congrArg (w x) (eq j)).trans (((hw x).2.2 _ _ j k).trans (congrArg (w x) (eq k)).symm)
  have hp : Preserves J v := fun c a h => poly c (fun j i => (a j i).val) h
  have sd : SubdirectAtoms J := by
    intro c i a
    obtain ⟨t,ht,eq,inside⟩ := one c i a.val a.property
    exact ⟨fun j => ⟨t j,inside j⟩,ht,Subtype.ext eq⟩
  have none (W : Restriction A) (step : Admissible J v (fun _ => Set.univ) W) : False := by
    obtain ⟨lt,ne,oc,cuts⟩ := step
    let V (x : X) := Subtype.val '' W x
    have size (T : Restriction A) : domainSize (fun x => Subtype.val '' T x) = domainSize T := by
      apply Finset.sum_congr rfl
      exact fun x _ => Set.ncard_image_of_injective (T x) Subtype.val_injective
    have up : (fun x => Subtype.val '' (Set.univ : Set (A x))) = U := funext fun x => univImage (U x)
    have strict : domainSize V < domainSize U := by
      calc
        domainSize V = domainSize W := size W
        _ < domainSize (fun x => (Set.univ : Set (A x))) := lt
        _ = domainSize U := (size (fun _ => Set.univ)).symm.trans (congrArg domainSize up)
    apply endHere V
    refine ⟨strict,fun x => (ne x).image Subtype.val,?_,?_⟩
    · rintro c i _ ⟨a,ha,rfl⟩
      obtain ⟨t,ht,eq,small⟩ := oc c i a ha
      exact ⟨fun j => (t j).val,ht,congrArg Subtype.val eq,fun j => ⟨t j,small j,rfl⟩⟩
    · intro x
      have out := (cuts x).image (U := (Set.univ : Set (A x))) (hv x).2.1 Subtype.val
        (w := v x) (v := w x) (fun _ => rfl) (fun _ _ => trivial)
      rw [univImage] at out
      exact out
  have free := fullTerminalFree (P := J) (fun x => (live x).to_subtype) hv hp sd cc none
  intro x B ne step
  apply Set.Subset.antisymm step.le
  intro a ha
  let pre : Set (A x) := {u | u ∈ (Set.univ : Set (A x)) ∧ u.val ∈ B}
  have cut : UnaryStep (v x) Set.univ pre := UnaryStep.filter (op := v x) (R := Set.univ)
    (fun _ _ => trivial) Subtype.val (fun _ => rfl) (fun u _ => u.property) step
  obtain ⟨b,hb⟩ := ne
  have all := free x pre ⟨⟨b,step.le hb⟩,trivial,hb⟩ cut
  have inside : (⟨a,ha⟩ : A x) ∈ pre := all.ge (Set.mem_univ _)
  exact inside.2

/-- Sufficient residual of Theorem 41. All surviving hypotheses describe
the current trial, its actual domains, or its original row components. -/
def TerminalForkCases : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ poly : Preserves P w, (∀ c, (P.rel c).Nonempty) → ∀ sd : SubdirectAtoms P,
    ClosedPaths P → ¬ Nonempty (ProjectedFailure P) → (∀ x, Strong (w x) (U x)) →
    (∀ x, (U x).Nonempty) → OneConsistent P U → ¬ TrialSol P U → (∀ c, CriticalIn P w c U) →
    (∃ x, ¬ (U x).Subsingleton) → ¬ Nonempty (BinaryRoot w U) → (∀ V, ¬ Admissible P w U V) →
    (ClosedPaths (trialInstance P U) → ∀ x, Free (w x) (U x)) →
    (¬ RectangularAtoms P ∨ ∃ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c))) ∧
      ¬ (SolutionSubdirect P ∧ LinkedSite P w poly sd rect)) → TrialOutcome P w U

theorem terminalCasesOfForks (left : TerminalForkCases) : TerminalTrialCases := by
  intro X _ _ D _ s w P U inh hw sp poly atoms sd cc irr strong live oc dead each noBinary endHere
  rcases terminalGeometry inh hw sp poly atoms sd cc irr dead each with done | forks
  · exact done
  · exact left w P U inh hw sp poly atoms sd cc irr strong live oc dead each
      (nonsingletonTrial atoms live oc dead) noBinary endHere
      (fun innerCC => nestedTerminalFree hw poly (fun x => (strong x).closed (hw x)) live oc innerCC endHere) forks

theorem remainingCoverOfTerminalForks (left : TerminalForkCases) : RemainingCover41 :=
  remainingCoverOfTerminal (terminalCasesOfForks left)

theorem question13OfTerminalForks (left : TerminalForkCases) : Question13General :=
  question13General_of_remainingCover41 (remainingCoverOfTerminalForks left)

end
end Question13.Geometry.LinearDescent.Fibres

