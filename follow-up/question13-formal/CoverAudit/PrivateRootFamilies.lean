import CoverAudit.PrivateChildConnectivity

/-! Private members selected in the finite class sweep can be taken
algebraically connected. If every represented root class is already
one-consistent, retaining parent rows inside those members forces all
parent forks to be linked by common-root paths. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}
    {z : X} {δ : Congruence (w z)}

def ConnectedRootFamily (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) : Prop :=
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  ∃ (I : Type) (_ : Finite I) (F : I → Instance X D),
    (∀ i, Weaker P id (F i) ∧ Preserves (F i) w ∧ SolutionSubdirect (F i) ∧
      (Nonempty (F i).C → LinearOccurrence (F i) w) ∧ Nonempty (ConnectedForks (F i) w) ∧ TrialSol (F i) U) ∧
    (∀ b, ∃ i, ¬ TrialSol (F i) (H b)) ∧ ∀ i, ∃ b, ¬ TrialSol (F i) (H b) ∧
      (∀ c, CriticalIn (F i) w c (H b)) ∧ ∀ j, j ≠ i → TrialSol (F j) (H b)

theorem connectedRootFamilyOfSmaller (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (absent : ¬ Nonempty (MissingCover P w))
    (smaller : ∀ J : Instance X D, ∀ V, domainSize V < domainSize U → Weaker P id J →
      CoverTrial J w V → TrialOutcome J w V) (d : Divides (w z) (U z) δ)
    (apart : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) : ConnectedRootFamily P w U z δ := by
  classical
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  have no (b : D z) : ¬ TrialSol P (H b) := fun ⟨g,ok,within⟩ =>
    T.blocked ⟨g,ok,fun x => (hull_le P _ x (within x)).1⟩
  obtain ⟨I,fin,F,props,kills,priv⟩ := simultaneousCrucialWeakening P w inh T.poly H no
  refine ⟨I,fin,F,fun i => ?_,kills,priv⟩
  obtain ⟨weak,poly⟩ := props i
  obtain ⟨a,dead,crit,_⟩ := priv i
  have basic : RectangularAtoms (F i) ∧ SolutionSubdirect (F i) ∧ (Nonempty (F i).C → LinearOccurrence (F i) w) := by
    by_cases live : ∀ x, (H a x).Nonempty
    · obtain ⟨strong,one,lt⟩ := rootDivisorHullTrial hw sp T.poly T.subdirect T.strong free T.one z δ d apart a live
      have trial := T.weaken inh weak poly strong live (weakOneConsistent weak one) dead crit
      obtain ⟨rect,yes | cover⟩ := smaller _ _ lt weak trial
      · exact ⟨rect,yes.1,fun _ => yes.2⟩
      · obtain ⟨M⟩ := cover.some.missingCoverAtParent inh trial.subdirect trial.cycles trial.irreducible
        exact (absent ⟨M.overExpansion (p := id) (fun c => Or.inr (weak c))⟩).elim
    · have empty (c : (F i).C) : False := by
        obtain ⟨g,within,_⟩ := (crit c).witness
        exact live (fun x => ⟨g x,within x⟩)
      exact ⟨fun c => (empty c).elim,fun x v => ⟨Function.update (fun j => (inh j).some) x v,
        fun c => (empty c).elim,Function.update_self ..⟩,fun ⟨c⟩ => (empty c).elim⟩
  obtain ⟨rect,full,linear⟩ := basic
  have large := privateMemberSolvesPredecessor T.rows T.live bad weak poly crit full linear
  exact ⟨weak,poly,full,linear,privateChildConnected hw sp T d weak poly full rect large dead crit,large⟩

omit [Fintype X] [∀ x, Finite (D x)] in
theorem ConnectedRootFamily.subdirect (fam : ConnectedRootFamily P w U z δ) : SubdirectRootFamily P w U z δ := by
  obtain ⟨I,fin,F,props,kill,priv⟩ := fam
  exact ⟨I,fin,F,fun i => ⟨(props i).1,(props i).2.1,(props i).2.2.1,(props i).2.2.2.1⟩,kill,priv⟩

private def carriedRow (r : (S : Finset X) × Set (Local D S)) : Prop :=
  ∀ i : r.1, ∃ γ : Congruence (w i.val), (∀ a b, γ.r a b ↔ Fork r.2 i a b) ∧ CarriesPath P δ γ

private theorem sameCongruence {B : Type} {v : (Fin s → B) → B} {α β : Congruence v}
    (read : ∀ a b, α.r a b ↔ β.r a b) : α = β := by
  have eq := Setoid.ext read
  cases α; cases β; cases eq; rfl

/-- No use of a path between the base variables is made until a private
member has supplied an actual bridge. The current restrictions need only
be one-consistent for classes that meet the predecessor. -/
theorem pathsOfConsistentClasses (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (rect : RectangularAtoms P) (fam : ConnectedRootFamily P w U z δ)
    (one : ∀ a ∈ U z, OneConsistent P (inClass z δ.toSetoid U a)) (c : P.C) (i : P.scope c) :
    CarriesPath P δ (relativeFork P w T.poly T.subdirect rect (node P c i)) := by
  classical
  let V (a : D z) := inClass z δ.toSetoid U a
  have same {a b : D z} (eq : δ.r a b) : V a = V b := by
    funext x; ext v
    exact ⟨fun h => ⟨h.1,fun e => δ.trans (δ.symm eq) (h.2 e)⟩,
      fun h => ⟨h.1,fun e => δ.trans eq (h.2 e)⟩⟩
  have factor (a : D z) : V a = fibre U z δ a := by
    funext x; ext v
    constructor <;> intro h <;> refine ⟨h.1,fun e => ?_⟩ <;> cases e <;> exact δ.symm (h.2 rfl)
  have tight (a : D z) (ha : a ∈ U z) : Hull P (V a) = V a :=
    le_antisymm (hull_le P (V a)) (le_hull_of_consistent le_rfl (one a ha))
  obtain ⟨I,_,F,props,kills,priv⟩ := fam
  obtain ⟨a,inU,others,miss,pres⟩ := (T.rows c).witness
  let b := a z
  obtain ⟨j,dead⟩ := kills b
  obtain ⟨weak,poly,full,_,⟨H⟩,large⟩ := props j
  have crit : CriticalIn P w c (V b) := ⟨(T.rows c).essential,a,
    fun x => ⟨inU x,fun e => by cases e; exact δ.refl _⟩,others,miss,pres⟩
  obtain ⟨k,retained⟩ := retainedTypedRow weak poly (tight b (inU z) ▸ dead) crit
  obtain ⟨u,no,each,_⟩ := priv j
  obtain ⟨g,inside,_⟩ := (each k).witness
  have chosen := hull_le P (V u) z (inside z)
  let v := g z
  have eq : δ.r u v := chosen.2 rfl
  have box : Hull P (V u) = fibre U z δ v := (congrArg (Hull P) (same eq)).trans ((tight v chosen.1).trans (factor v))
  have atChild : carriedRow (P := P) (δ := δ) (typedRow (F j) k) := by
    intro l
    exact ⟨H.δ (node (F j) k l),H.fork k l,
      pathsOfSingleRootFailure inh weak hw sp H poly full T.strong div chosen.1 large (box ▸ no)
        (le_of_eq box) each k l⟩
  obtain ⟨γ,read,path⟩ := (show carriedRow (P := P) (δ := δ) (typedRow P c) from retained ▸ atChild) i
  have ident : γ = relativeFork P w T.poly T.subdirect rect (node P c i) := sameCongruence read
  exact ident ▸ path

end
end Question13.Geometry.LinearDescent.Fibres
