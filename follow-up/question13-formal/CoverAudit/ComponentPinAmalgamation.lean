import CoverAudit.NestedLinearForks
import CoverAudit.ComponentQuotients

/-! At one variable, a minimal conflict between classes from different
components gives a reflexive bridge: all ports are projections of a
single ambient scalar. Independently chosen component solutions in a
strong box therefore glue if each incidence fork divides that box. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents
noncomputable section

theorem glueClassPins {I A J : Type} [Fintype I] [Finite A] {s : ℕ} {w : (Fin s → A) → A}
    (hw : WNU w) (sp : Special.IsSpecial w) {U : Set A} (strong : Strong w U) (ne : U.Nonempty)
    (δ : I → Congruence w) (div : ∀ i, Divides w U (δ i)) (group : I → J) (a : I → A)
    (localHit : ∀ i, ∃ x ∈ U, ∀ j, group j = group i → (δ j).r x (a j))
    (separate : ∀ i j, group i ≠ group j → ¬ ∃ B : Bridge (δ i) (δ j), ∀ x, B.trace x x) :
    ∃ x ∈ U, ∀ i, (δ i).r x (a i) := by
  classical
  let bad (S : Finset I) := ¬ ∃ x ∈ U, ∀ i ∈ S, (δ i).r x (a i)
  by_contra no
  obtain ⟨K,minimal⟩ := exists_minimalFor_of_wellFoundedLT bad id
    (show ∃ S, bad S from ⟨Finset.univ,fun ⟨x,h,all⟩ => no ⟨x,h,fun i => all i (Finset.mem_univ _)⟩⟩)
  have blocked : bad K := minimal.prop
  obtain ⟨i,hi⟩ : K.Nonempty := by
    by_contra empty
    obtain ⟨x,hx⟩ := ne
    exact blocked ⟨x,hx,fun j m => (empty ⟨j,m⟩).elim⟩
  obtain ⟨j,hj,diff⟩ : ∃ j ∈ K, group i ≠ group j := by
    by_contra! same
    obtain ⟨x,h,all⟩ := localHit i
    exact blocked ⟨x,h,fun j m => all j (same j m).symm⟩
  let R : Set (I → A) := {f | ∃ x, f = fun _ => x}
  have closed : GloballyClosed (fun _ : I => w) R := by
    intro f h
    choose x eq using h
    exact ⟨w x,funext (fun j => congrArg w (funext (fun k => congrFun (eq k) j)))⟩
  have onto (k : I) (u : A) : ∃ f ∈ R, f k = u := ⟨fun _ => u,⟨u,rfl⟩,rfl⟩
  let l : K := ⟨i,hi⟩
  let r : K := ⟨j,hj⟩
  have apart : l ≠ r := fun e => diff (congrArg (fun k : K => group k.val) e)
  obtain ⟨B,trace⟩ := bridgesOfMinimalPins (fun _ : I => hw) (fun _ => sp) R closed onto (fun _ => U)
    (fun _ => strong) K (fun n => δ n.val) (fun n => a n.val) (fun n => div n.val) (by
      rintro ⟨f,⟨x,rfl⟩,within,pins⟩
      exact blocked ⟨x,within i,fun k m => pins ⟨k,m⟩⟩) (by
      intro t
      have live : ¬ bad (K.erase t.val) := fun fails =>
        Finset.notMem_erase t.val K (minimal.le_of_le fails (Finset.erase_subset ..) t.property)
      obtain ⟨x,inU,pins⟩ := Classical.not_not.mp live
      exact ⟨fun _ => x,⟨x,rfl⟩,fun _ => inU,fun n e =>
        pins n.val (Finset.mem_erase.mpr ⟨fun h => e (Subtype.ext h),n.property⟩)⟩) apart
  exact separate i j diff ⟨B,fun x => (trace x x).mpr ⟨fun _ => x,⟨x,rfl⟩,(δ i).refl _,(δ j).refl _⟩⟩

variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D}

omit [Fintype X] in
theorem solveByComponentPins (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (strong : ∀ x, Strong (w x) (U x)) (ne : ∀ x, (U x).Nonempty)
    (div : ∀ (c : P.C) (i : P.scope c), Divides (w i.val) (U i.val) (forkCongruence P w poly sd c i (rect c i)))
    (live : ∀ c, TrialSol (subsystem P (piece (relativeFork P w poly sd rect) c)) U) : TrialSol P U := by
  classical
  let θ := relativeFork P w poly sd rect
  have obtainSol (S : Pieces θ) : TrialSol (subsystem P S.val) U := by
    obtain ⟨c,e⟩ := S.property
    exact e ▸ live c
  choose g sol within using obtainSol
  let block (c : P.C) : Pieces θ := ⟨piece θ c,c,rfl⟩
  have chooseValue (x : X) : ∃ a ∈ U x, ∀ (c : P.C) (h : x ∈ P.scope c),
      (θ (node P c ⟨x,h⟩)).r a (g (block c) x) := by
    let I := {c : P.C // x ∈ P.scope c}
    let _ : Fintype I := Fintype.ofFinite I
    let fork (c : I) := θ (node P c.val ⟨x,c.property⟩)
    obtain ⟨a,inU,pins⟩ := glueClassPins (hw x) (sp x) (strong x) (ne x) fork
      (fun c => div c.val ⟨x,c.property⟩) (fun c : I => block c.val) (fun c => g (block c.val) x)
      (fun c => ⟨g (block c.val) x,within _ _,fun j eq => eq ▸ (fork j).refl _⟩) (by
        intro i j apart
        rintro ⟨B,all⟩
        have edge : Adjacent θ i.val j.val := ⟨x,i.property,j.property,B,all⟩
        exact apart (Subtype.ext (samePiece (Relation.ReflTransGen.single edge))))
    exact ⟨a,inU,fun c h => pins ⟨c,h⟩⟩
  choose f bounded hit using chooseValue
  refine ⟨f,fun c => replaceRow c rect (t := proj _ (g (block c))) (sol (block c) ⟨c,Relation.ReflTransGen.refl⟩)
    (fun i => (θ (node P c i)).symm (hit i.val c i.property)),bounded⟩

omit [Fintype X] in
theorem someForkDoesNotDivide (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (rect : RectangularAtoms P)
    (pieces : ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c)))
    (missing : ¬ SolutionSubdirect P) :
    ∃ (c : P.C) (i : P.scope c), ¬ Divides (w i.val) (U i.val) (forkCongruence P w T.poly T.subdirect c i (rect c i)) := by
  classical
  by_contra! all
  apply T.blocked
  apply solveByComponentPins hw sp T.poly T.subdirect rect T.strong T.live all
  intro c
  let S := piece (relativeFork P w T.poly T.subdirect rect) c
  obtain ⟨d,away⟩ : ∃ d : P.C, d ∉ S := by
    by_contra! covers
    apply missing
    intro x a
    obtain ⟨g,sol,atX⟩ := pieces c x a
    exact ⟨g,fun d => sol ⟨d,covers d⟩,atX⟩
  obtain ⟨g,within,other,_⟩ := (T.rows d).witness
  exact ⟨g,fun r => other r.val (fun eq => away (eq ▸ r.property)),within⟩

omit [Fintype X] in
/-- Freeness and irreducibility place the failure strictly above the
primitive fork, at the very same variable. The new quotient still
distinguishes two values in the predecessor. -/
theorem largerDivisorAtFailedPort (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x)) (rect : RectangularAtoms P)
    (pieces : ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c)))
    (missing : ¬ SolutionSubdirect P) :
    ∃ (c : P.C) (i : P.scope c) (α : Congruence (w i.val)),
      let γ := forkCongruence P w T.poly T.subdirect c i (rect c i)
      γ.toSetoid < α.toSetoid ∧ Divides (w i.val) (U i.val) α ∧
        (∃ a ∈ U i.val, ∃ b ∈ U i.val, ¬ α.r a b) ∧
        ∃ a ∈ U i.val, ∃ b ∈ U i.val, ∃ R : AnchorRelation γ, ¬ R.rel a b := by
  classical
  obtain ⟨c,i,no⟩ := someForkDoesNotDivide hw sp T rect pieces missing
  let γ := forkCongruence P w T.poly T.subdirect c i (rect c i)
  have ir := irreducibleOfOutside T.poly T.subdirect c i (rect c i) (outsideOfCriticalIn (T.rows c))
  have image := freeImage (classMap_op γ) ((T.strong i.val).closed (hw _)) (free _)
  obtain ⟨a,ha,b,hb,R,absent⟩ : ∃ a ∈ U i.val, ∃ b ∈ U i.val, ∃ R : AnchorRelation γ, ¬ R.rel a b := by
    by_contra! whole
    exact no ⟨ir,whole,image⟩
  have split : ¬ γ.r a b := fun h => absent (R.saturated (R.diagonal a) (γ.refl _) h)
  obtain ⟨α,above,d,live⟩ := divisorAboveFreeQuotient (hw _) (sp _) (T.strong _) γ image ⟨a,ha,b,hb,split⟩
  have ne : γ.toSetoid ≠ α.toSetoid := by
    intro same
    have ext {κ μ : Congruence (w i.val)} (e : κ.toSetoid = μ.toSetoid) : κ = μ := by
      cases κ; cases μ; cases e; rfl
    apply no
    change Divides (w i.val) (U i.val) γ
    rw [ext same]; exact d
  exact ⟨c,i,α,lt_of_le_of_ne above ne,d,live,a,ha,b,hb,R,absent⟩

end
end Question13.Geometry.LinearDescent.Fibres
