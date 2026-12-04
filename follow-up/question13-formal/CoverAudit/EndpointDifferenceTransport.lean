import CoverAudit.ReflexiveTraceBlocks

/-! Transport a proper blockwise difference layer across a bridge whose
two endpoint diagonals are present. Its image can have several blocks.
No field chart on the whole sort is needed. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}
    {δ : Congruence w} {γ : Congruence v}

theorem differenceAcrossEndpoints [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    (ir : IrreducibleFork δ) (other : IrreducibleFork γ) (T : Bridge δ γ) (ends : BridgeEndpoints T)
    (L : DifferenceLayer v) (kernel : ∀ a b, L.lower.r a b ↔ γ.r a b)
    (apart : ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b) :
    ∃ M : DifferenceLayer w, M.lower = δ ∧ ∃ a b, M.upper.r a b ∧ ¬ δ.r a b := by
  obtain ⟨S,includes⟩ := selfBridgeOfDifference L kernel apart
  let U : AnchorRelation γ := {
    rel := L.upper.r
    closed := fun _ _ h => L.upper.stable h
    saturated := fun h l r => L.upper.trans (L.upper.symm (L.le ((kernel _ _).mpr l)))
      (L.upper.trans h (L.le ((kernel _ _).mpr r)))
    diagonal := L.upper.refl
    off := apart.imp (fun a => Exists.imp (fun b h => ⟨h.1,fun hit => h.2 ((kernel a b).mpr hit)⟩)) }
  let H := T.comp S other
  let R := H.comp T.flip other
  have take {a d : A} {b c : B} (ab : T.trace a b) (bc : L.upper.r b c) (dc : T.trace d c) : R.trace a d :=
    H.joinTrace T.flip other (T.joinTrace S other ab (includes b c bc)) dc
  obtain ⟨b,c,up,⟨a,d,row⟩,off⟩ := other U T.flip.left
  obtain ⟨left,right⟩ := ends row
  apply differenceOfStrictSelfTrace hw sp ir R _ ⟨a,d,take left up right,fun eq => off ((T.reflects row).mp eq)⟩
  intro x
  obtain ⟨y,edge⟩ := T.leftDiag x
  exact take edge (L.upper.refl y) edge

end
end Question13.Geometry.LinearDescent.Fibres
