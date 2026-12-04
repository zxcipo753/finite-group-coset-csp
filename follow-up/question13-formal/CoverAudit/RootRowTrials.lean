import CoverAudit.PrivateTrialRetention

/-! For each critical parent row choose its own witness and the dividing
class of its root. A single tree-augmented weak instance is satisfiable
in the predecessor and globally solution-subdirect. After weakening in
that one class its surviving rows are critical, and an actual occurrence
of the marked parent row remains, with a bijection on its variables. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P F : Instance X D} {U : Restriction D}

structure RootRowTrial (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) (c : P.C) where
  value : D z
  inside : value ∈ U z
  Y : Type
  [finiteY : Finite Y]
  [decidableY : DecidableEq Y]
  parent : Y → X
  J : Instance Y (D ∘ parent)
  expanded : ExpandedAtoms P parent J
  compatible : Preserves J (fun y => w (parent y))
  subdirect : SolutionSubdirect J
  large : TrialSol J (fun y => U (parent y))
  blocked : ¬ TrialSol J (fun y => inClass z δ.toSetoid U value (parent y))
  critical : ∀ d, CriticalIn J (fun y => w (parent y)) d (fun y => inClass z δ.toSetoid U value (parent y))
  row : J.C
  into : ∀ i : J.scope row, parent i.val ∈ P.scope c
  ports : Function.Bijective (fun i : J.scope row => (⟨parent i.val,into i⟩ : P.scope c))
  exactRow : ∀ t : Local D (P.scope c), (fun j : J.scope row => t ⟨parent j.val,into j⟩) ∈ J.rel row ↔ t ∈ P.rel c

attribute [instance] RootRowTrial.finiteY RootRowTrial.decidableY

private theorem weakSol {Y : Type} {E : Y → Type} {L J : Instance Y E} (wk : Paths.Weaker L id J)
    {f : Assign E} (sol : f ∈ L.Sol) : f ∈ J.Sol := by
  intro c
  obtain ⟨d,inc,take⟩ := wk c
  exact take _ (sol d)

theorem rootRowTrial (T : CoverTrial P w U) (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w))
    (z : X) (δ : Congruence (w z)) (family : SubdirectRootFamily P w U z δ) (c : P.C) :
    Nonempty (RootRowTrial P w U z δ c) := by
  classical
  obtain ⟨a,inU,other,miss,all⟩ := (T.rows c).witness
  let b := a z
  let V := inClass z δ.toSetoid U b
  have pin : CriticalIn P w c V :=
    ⟨(T.rows c).essential,a,fun x => ⟨inU x,fun e => by cases e; exact δ.refl _⟩,other,miss,all⟩
  obtain ⟨I,fin,L,props,kills,privateB⟩ := family
  obtain ⟨i,no⟩ := kills b
  obtain ⟨wk,poly,sd,lin⟩ := props i
  obtain ⟨_,_,crit,_⟩ := privateB i
  obtain ⟨g,sol,good⟩ := privateMemberSolvesPredecessor T.rows T.live residual wk poly crit sd lin
  obtain ⟨trees,_,exp,test⟩ := attachUniversalTrees P id (L i) (fun j => Or.inr (wk j))
  let Q (x : X) := Query.compile (trees x)
  let Y := Attachment.Vertex Q
  let parent := Attachment.parent Q
  let A := Attachment.instanceOf Q (L i)
  have finY : Finite Y := inferInstanceAs (Finite (Attachment.Vertex Q))
  let finiteD (y : Y) : Finite ((D ∘ parent) y) := inferInstanceAs (Finite (D (parent y)))
  have ap : Preserves A (fun y => w (parent y)) := Attachment.preserves Q (L i) w T.poly poly
  have sub : SolutionSubdirect A := Attachment.subdirect Q (L i) sd (fun x => Query.fullTreeVertex T.subdirect (trees x))
  have inj := Attachment.distinctParents Q (L i) (fun _ _ _ _ h => Subtype.ext h)
  have ne : TrialSol A (fun y => U (parent y)) := by
    obtain ⟨h,ok,_,old⟩ := (test U g).mp ⟨sol,fun x => le_hull_of_consistent le_rfl T.one x (good x)⟩
    exact ⟨h,ok,old⟩
  have unsat : ¬ TrialSol A (fun y => V (parent y)) := by
    rintro ⟨h,ok,within⟩
    let f (x : X) := h (Attachment.base Q x)
    have read := (test V f).mpr ⟨h,ok,fun _ => rfl,within⟩
    exact no ⟨f,read.1,read.2⟩
  let W (_ : Unit) (y : Y) := V (parent y)
  obtain ⟨K,_,F,props,blocks,priv⟩ := simultaneousCrucialWeakening A _ (fun y => (T.live (parent y)).nonempty)
    ap W (fun _ => unsat)
  obtain ⟨k,blocked⟩ := blocks ()
  obtain ⟨_,_,rows,_⟩ := priv k
  obtain ⟨weak,hp⟩ := props k
  have expanded := exp.compose (p := parent) (q := id) (fun d => Or.inr (weak d))
  obtain ⟨d,into,sur,read⟩ := criticalPullback pin expanded hp blocked
  obtain ⟨e,inc,take⟩ := weak d
  have inj' := inj e ⟨a,fun h => miss ((read (proj _ a)).mp (take _ h))⟩
  have bij : Function.Bijective (fun j : (F k).scope d => (⟨parent j.val,into j⟩ : P.scope c)) := by
    refine ⟨fun j l eq => ?_,sur⟩
    have hit := inj' (a₁ := ⟨j.val,inc j⟩) (a₂ := ⟨l.val,inc l⟩) (congrArg Subtype.val eq)
    exact Subtype.ext (congrArg (fun v : A.scope e => v.val) hit)
  refine ⟨{
    value := b
    inside := inU z
    Y := Y
    parent := parent
    J := F k
    expanded := expanded
    compatible := hp
    subdirect := ?_
    large := ?_
    blocked := blocked
    critical := rows
    row := d
    into := into
    ports := bij
    exactRow := read }⟩
  · intro x u
    obtain ⟨h,ok,hit⟩ := sub x u
    exact ⟨h,weakSol weak ok,hit⟩
  · obtain ⟨h,ok,within⟩ := ne
    exact ⟨h,weakSol weak ok,within⟩

end
end Question13.Geometry.LinearDescent.Fibres
