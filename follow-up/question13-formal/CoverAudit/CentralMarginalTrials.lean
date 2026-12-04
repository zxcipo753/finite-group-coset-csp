import CoverAudit.SignedRootProfiles

/-! On a central quotient a common class marginal is equivalent to a
common realizable root class across an arbitrary family. Its members
may use different signed measures. The finite families used in the
covering induction give actual expansions to which the equivalence applies. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D}
  {U : Restriction D} {z : X} {δ : Congruence (w z)}

theorem commonMarginalOfClass {Y : Type} {p : Y → X} {J : Instance Y (D ∘ p)}
    (b : U z) (hit : TrialSol J (fun y => inClass z δ.toSetoid U b.val (p y))) :
    CommonRootMarginal p J U z δ (Finsupp.single (rootBlockClass δ U b) 1) := by
  obtain ⟨f,sol,legal⟩ := hit
  let g : RestrictedSolutions p J U := ⟨f,sol,fun y => (legal y).1⟩
  refine ⟨Finsupp.single g 1,by simp [mass],fun y e => ?_⟩
  have rel := (legal y).2 e
  have eq : rootBlockClass δ U (rootEntry e (g.property.2 y)) = rootBlockClass δ U b := by
    apply Quotient.sound
    cases e
    exact δ.symm rel
  simp only [Finsupp.mapDomain_single,eq]

theorem commonMarginalIffCommonClass {I : Type} {Y : I → Type} (p : ∀ i, Y i → X)
    (J : ∀ i, Instance (Y i) (D ∘ p i)) (hp : ∀ i, Preserves (J i) (fun y => w (p i y)))
    (hw : WNU (w z)) (sp : Special.IsSpecial (w z)) (cl : ∀ x, Closed (w x) (U x))
    (cen : BlockCentral (w z) (U z) (cl z) δ) (live : (U z).Nonempty) :
    (∃ ν : RootClasses δ U →₀ ℤ, ∀ i, CommonRootMarginal (p i) (J i) U z δ ν) ↔
      ∃ b ∈ U z, ∀ i, TrialSol (J i) (fun y => inClass z δ.toSetoid U b (p i y)) := by
  constructor
  · rintro ⟨ν,all⟩
    obtain ⟨b,inside,reads⟩ := rootClassOfMarginal hw sp cl cen live ν
    exact ⟨b,inside,fun i => reads (p i) (J i) (hp i) (all i)⟩
  · rintro ⟨b,inside,all⟩
    exact ⟨_,fun i => commonMarginalOfClass ⟨b,inside⟩ (all i)⟩

structure MarginalTrial (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D) where
  Y : Type
  [finiteY : Finite Y]
  parent : Y → X
  J : Instance Y (D ∘ parent)
  expansion : ExpandedAtoms P parent J
  poly : Preserves J (fun y => w (parent y))
  full : SolutionSubdirect J
  live : TrialSol J (fun y => U (parent y))
  distinct : ∀ c, (∃ f : Assign D, proj (J.scope c) (fun y => f (parent y)) ∉ J.rel c) →
    Function.Injective (fun i : J.scope c => parent i.val)

attribute [instance] MarginalTrial.finiteY

def MarginalTrial.retains (A : MarginalTrial P w U) (c : P.C) : Prop :=
  ∃ d : A.J.C, ∃ inc : ∀ i : A.J.scope d, A.parent i.val ∈ P.scope c,
    Function.Bijective (fun i : A.J.scope d => (⟨A.parent i.val,inc i⟩ : P.scope c)) ∧
    ∀ t : Local D (P.scope c), (fun i : A.J.scope d => t ⟨A.parent i.val,inc i⟩) ∈ A.J.rel d ↔ t ∈ P.rel c

variable [Fintype X] [DecidableEq X] [∀ x, Finite (D x)]

private theorem attachHullMember {F : Instance X D} (T : CoverTrial P w U) (weak : Paths.Weaker P id F)
    (hp : Preserves F w) (sd : SolutionSubdirect F) (base : TrialSol F U) :
    ∃ A : MarginalTrial P w U, ∀ V : Restriction D, TrialSol A.J (fun y => V (A.parent y)) ↔ TrialSol F (Hull P V) := by
  classical
  obtain ⟨trees,fin,exp,test⟩ := attachUniversalTrees P id F (fun d => Or.inr (weak d))
  let Q (x : X) := Query.compile (trees x)
  let K := Attachment.instanceOf Q F
  have hit (V : Restriction D) : TrialSol K (fun y => V (Attachment.parent Q y)) ↔ TrialSol F (Hull P V) := by
    constructor
    · rintro ⟨f,sol,bounds⟩
      let a (x : X) := f (Attachment.base Q x)
      have h := (test V a).mpr ⟨f,sol,fun _ => rfl,bounds⟩
      exact ⟨a,h.1,h.2⟩
    · rintro ⟨a,sol,bounds⟩
      obtain ⟨f,good,_,within⟩ := (test V a).mp ⟨sol,bounds⟩
      exact ⟨f,good,within⟩
  obtain ⟨g,sol,inside⟩ := base
  refine ⟨⟨Attachment.Vertex Q,Attachment.parent Q,K,exp,Attachment.preserves Q F w T.poly hp,
    Attachment.subdirect Q F sd (fun x => Query.fullTreeVertex T.subdirect (trees x)),
    (hit U).mpr ⟨g,sol,fun x => le_hull_of_consistent le_rfl T.one x (inside x)⟩,
    Attachment.distinctParents Q F (fun _ _ _ _ h => Subtype.ext h)⟩,hit⟩

omit [Fintype X] [∀ x, Finite (D x)] in
private theorem retainedInFamily {I : Type} (A : I → MarginalTrial P w U) (T : CoverTrial P w U)
    (reject : ∀ b, ∃ i, ¬ TrialSol (A i).J (fun y => inClass z δ.toSetoid U b ((A i).parent y))) :
    ∀ c, ∃ i, (A i).retains c := by
  intro c
  obtain ⟨a,inU,others,miss,all⟩ := (T.rows c).witness
  let b := a z
  have crucial : CriticalIn P w c (inClass z δ.toSetoid U b) :=
    ⟨(T.rows c).essential,a,fun x => ⟨inU x,fun e => by cases e; exact δ.refl _⟩,others,miss,all⟩
  obtain ⟨i,no⟩ := reject b
  let R := A i
  obtain ⟨d,inc,sur,keep⟩ := criticalPullback crucial R.expansion R.poly no
  have inj := R.distinct d ⟨a,fun ok => miss ((keep (proj _ a)).mp ok)⟩
  exact ⟨i,d,inc,⟨fun _ _ e => inj (congrArg Subtype.val e),sur⟩,keep⟩

theorem marginalTrialsOfCentralFamily (T : CoverTrial P w U) (hw : ∀ x, WNU (w x))
    (sp : Special.IsSpecial (w z)) (cen : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ)
    (family : PrimeRootFamily P w U z δ) :
    ∃ (I : Type) (_ : Finite I) (A : I → MarginalTrial P w U),
      (∀ b, ∃ i, ¬ TrialSol (A i).J (fun y => inClass z δ.toSetoid U b ((A i).parent y))) ∧
      (∀ ν : RootClasses δ U →₀ ℤ, ∃ i, ¬ CommonRootMarginal (A i).parent (A i).J U z δ ν) ∧
      ∀ c, ∃ i, (A i).retains c := by
  classical
  obtain ⟨I,fin,F,data,dead,_⟩ := family
  choose A lifts using fun i : I => attachHullMember T (data i).1 (data i).2.1 (data i).2.2.1 (data i).2.2.2.1
  have reject (b : D z) : ∃ i, ¬ TrialSol (A i).J (fun y => inClass z δ.toSetoid U b ((A i).parent y)) := by
    obtain ⟨i,no⟩ := dead b
    exact ⟨i,fun h => no ((lifts i _).mp h)⟩
  refine ⟨I,fin,A,reject,?_,retainedInFamily A T reject⟩
  intro ν
  obtain ⟨b,_,decode⟩ := rootClassOfMarginal (hw z) sp (fun x => (T.strong x).closed (hw x)) cen (T.live z) ν
  obtain ⟨i,no⟩ := reject b
  exact ⟨i,fun h => no (decode (A i).parent (A i).J (A i).poly h)⟩

end
end Question13.Geometry.LinearDescent.Fibres
