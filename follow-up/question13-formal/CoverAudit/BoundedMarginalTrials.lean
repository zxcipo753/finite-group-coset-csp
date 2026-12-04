import CoverAudit.CentralMarginalBoundary

/-! One expansion per congruence class realized in the predecessor
suffices to obstruct every common signed marginal and retain every
critical row. The index bound is independent of the number of variables. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X I : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)}

omit [DecidableEq X] in
theorem rootClassCount [Finite (D z)] :
    Nat.card (RootClasses δ U) ≤ Nat.card (U z) :=
  Nat.card_le_card_of_surjective (rootBlockClass δ U) (fun q => ⟨q.out,Quotient.out_eq q⟩)

def IndexedMarginalTrials (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) : Prop :=
  ∃ A : RootClasses δ U → MarginalTrial P w U,
    (∀ b : U z, let R := A (rootBlockClass δ U b)
      ¬ TrialSol R.J (fun y => inClass z δ.toSetoid U b.val (R.parent y))) ∧
    (∀ ν : RootClasses δ U →₀ ℤ, ∃ q, ¬ CommonRootMarginal (A q).parent (A q).J U z δ ν) ∧
    ∀ c, ∃ q, (A q).retains c

theorem indexMarginalTrials (T : CoverTrial P w U) (hw : ∀ x, WNU (w x)) (sp : Special.IsSpecial (w z))
    (cen : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ)
    (F : I → MarginalTrial P w U)
    (reject : ∀ b, ∃ i, ¬ TrialSol (F i).J (fun y => inClass z δ.toSetoid U b ((F i).parent y))) :
    IndexedMarginalTrials P w U z δ := by
  classical
  let A (q : RootClasses δ U) := F (reject q.out.val).choose
  have no (b : U z) :
      ¬ TrialSol (A (rootBlockClass δ U b)).J (fun y => inClass z δ.toSetoid U b.val ((A (rootBlockClass δ U b)).parent y)) := by
    let q := rootBlockClass δ U b
    have ab : δ.r q.out.val b.val :=
      @Quotient.exact (U z) (Setoid.comap Subtype.val δ.toSetoid) q.out b (Quotient.out_eq q)
    rintro ⟨f,sol,within⟩
    exact (reject q.out.val).choose_spec ⟨f,sol,fun y => ⟨(within y).1,fun e => δ.trans ab ((within y).2 e)⟩⟩
  refine ⟨A,no,?_,?_⟩
  · intro ν
    obtain ⟨b,inside,decode⟩ := rootClassOfMarginal (hw z) sp (fun x => (T.strong x).closed (hw x)) cen (T.live z) ν
    let q := rootBlockClass δ U ⟨b,inside⟩
    exact ⟨q,fun h => no ⟨b,inside⟩ (decode (A q).parent (A q).J (A q).poly h)⟩
  · intro c
    obtain ⟨a,inside,others,miss,all⟩ := (T.rows c).witness
    let b : U z := ⟨a z,inside z⟩
    let q := rootBlockClass δ U b
    let R := A q
    have crucial : CriticalIn P w c (inClass z δ.toSetoid U b.val) :=
      ⟨(T.rows c).essential,a,fun x => ⟨inside x,fun e => by cases e; exact δ.refl _⟩,others,miss,all⟩
    obtain ⟨d,inc,sur,keep⟩ := criticalPullback crucial R.expansion R.poly (no b)
    have inj := R.distinct d ⟨a,fun ok => miss ((keep (proj _ a)).mp ok)⟩
    exact ⟨q,d,inc,⟨fun _ _ e => inj (congrArg Subtype.val e),sur⟩,keep⟩

theorem CentralMarginalCountertrial.indexed (T : CentralMarginalCountertrial) :
    Nat.card (RootClasses T.δ T.U) ≤ Nat.card (T.U T.z) ∧ IndexedMarginalTrials T.P T.w T.U T.z T.δ := by
  let _ := T.decideX
  let _ := T.finiteD
  exact ⟨rootClassCount,indexMarginalTrials T.trial T.hw (T.sp T.z) T.central T.expansions T.rejectsClass⟩

end
end Question13.Geometry.LinearDescent.Fibres
