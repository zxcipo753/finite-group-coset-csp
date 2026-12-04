import CoverAudit.MarkedDivisorClasses
import CoverAudit.MarkedRectangleDescent

/-! Choose the domain box after fixing the private assignment of the
nonrectangular row. All other rows retain their actual witness. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}

def divisorBox (w : Operation D (Fin s)) (U : Restriction D) (a : Assign D) (x : X) :=
  markedClass (U x) {δ | Divides (w x) (U x) δ} (a x)

theorem markedDividingTrial (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (prior : ∀ x, Strong (w x) (U x)) (free : ∀ x, Free (w x) (U x))
    (nontrivial : ∃ x, ¬ (U x).Subsingleton) (blocked : ¬ TrialSol P U)
    {c : P.C} (critical : CriticalIn P w c U) (i : P.scope c) (bad : ¬ Rectangular (P.rel c) i) :
    ∃ a : Assign D, let V := divisorBox w U a
      (∀ x, a x ∈ V x) ∧ (∀ x, Strong (w x) (V x)) ∧ domainSize V < domainSize U ∧
      (∀ x, ¬ (U x).Subsingleton → V x ⊂ U x) ∧
      (∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧
      ∃ J : Instance X D, Paths.Weaker P id J ∧ Preserves J w ∧ ¬ TrialSol J V ∧
        (∀ d, CriticalIn J w d V) ∧ (OneConsistent P V → OneConsistent J V) ∧
        ∃ (d : J.C) (j : J.scope d), j.val = i.val ∧ ¬ Rectangular (J.rel d) j := by
  classical
  obtain ⟨a,within,other,miss,weaken⟩ := critical.witness
  let V := divisorBox w U a
  have mem (x) : a x ∈ V x := ⟨within x,fun δ _ => δ.refl _⟩
  have le : V ≤ U := fun _ _ h => h.1
  have good (x) : Strong (w x) (V x) := strongAfterMarked (prior x)
    (markedClassChain (hw x) (sp x) (prior x) {δ | Divides (w x) (U x) δ} (fun _ h => h) (within x))
  have shrink (x) (n : ¬ (U x).Subsingleton) : V x ⊂ U x := markedClassProper (hw x) (sp x) (prior x) (free x) n (a x)
  obtain ⟨z,hz⟩ := nontrivial
  have no : ¬ TrialSol P V := fun ⟨f,hf,v⟩ => blocked ⟨f,hf,fun x => le x (v x)⟩
  have marked : CriticalIn P w c V := ⟨critical.essential,a,mem,other,miss,weaken⟩
  obtain ⟨_,_,F,props,kills,witness⟩ := simultaneousCrucialWeakening P w inh poly (fun _ : Unit => V) (fun _ => no)
  obtain ⟨j,dead⟩ := kills ()
  let J := F j
  have weak : Paths.Weaker P id J := (props j).1
  obtain ⟨_,_,each,_⟩ := witness j
  have one (oc : OneConsistent P V) : OneConsistent J V := by
    intro d k b hb
    obtain ⟨e,inc,read⟩ := weak d
    obtain ⟨t,legal,eq,bounds⟩ := oc e ⟨k.val,inc k⟩ b hb
    exact ⟨_,read _ legal,eq,fun v => bounds ⟨v.val,inc v⟩⟩
  exact ⟨a,mem,good,strictSize le z (shrink z hz),shrink,other,J,weak,(props j).2,dead,each,one,
    retainedNonrectangular i bad marked weak (props j).2 dead⟩

end
end Question13.Geometry.LinearDescent.Fibres

