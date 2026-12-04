import CoverAudit.TwoCopiesDifference
import CoverAudit.NoncentralDivisorTrees

/-! A single tree that rejects a prescribed dividing class certifies a
blockwise difference on the root. Cycle consistency supplies the two
equal leaf values on one unrestricted realization, and one-consistency
supplies each single value inside the predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction TreeReduction.PairTrials ClassGluing
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {x z : X} {δ : Congruence (w z)}

private def profileInstance {I : Type} [Fintype I] {E : I → Type} (R : Set (Assign E)) : Instance I E where
  C := Unit
  scope _ := Finset.univ
  rel _ u := (fun j => u ⟨j,Finset.mem_univ _⟩) ∈ R

theorem differenceOfFailedTree (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (trial : CoverTrial P w U) (div : Divides (w z) (U z) δ) (b : D z) (atZ : b ∈ U z)
    (T : Tree P x) (dead : ∀ a, ¬ Realizes (inClass z δ.toSetoid U b) T a) :
    ∃ L : DifferenceLayer (w z), L.lower = δ ∧ ∃ a b, L.upper.r a b ∧ ¬ δ.r a b := by
  classical
  let I := (y : X) × Marks y T
  let _ : Fintype I := Fintype.ofFinite I
  let p (j : I) := j.1
  let E := D ∘ p
  let table (f : Assign E) : LeafTable T := fun y j => f ⟨y,j⟩
  let flatten (f : LeafTable T) : Assign E := fun j => f j.1 j.2
  let R : Set (Assign E) := {f | ∃ a, AllProfile T a (table f)}
  let J := profileInstance R
  have read (f : Assign E) : f ∈ J.Sol ↔ f ∈ R := ⟨fun h => h (),fun t _ => t⟩
  have poly : Preserves J (fun j => w (p j)) := by
    intro c u hu
    choose a fit using hu
    exact ⟨_,allProfileMix w trial.poly T a (fun k => table (fun j => u k ⟨j,Finset.mem_univ _⟩)) fit⟩
  have full : OneConsistent P (fun _ => Set.univ) := by
    intro c i a _
    obtain ⟨f,row,eq⟩ := trial.subdirect c i a
    exact ⟨f,row,eq,fun _ => trivial⟩
  have sub : SolutionSubdirect J := by
    intro j a
    obtain ⟨c,_,f,fit,_,eq⟩ := tableAtLeaf full T j.2 a trivial
    exact ⟨flatten f,(read _).mpr ⟨c,fit⟩,eq⟩
  obtain ⟨u,hu⟩ := trial.live x
  obtain ⟨f,fit,within⟩ := (allProfile_iff U T u).mp (le_hull_of_consistent (le_refl U) trial.one x hu T)
  have large : TrialSol J (fun i => U (p i)) :=
    ⟨flatten f,(read _).mpr ⟨u,fit⟩,fun i => within i.1 i.2⟩
  have small : ¬ TrialSol J (fun j => inClass z δ.toSetoid U b (p j)) := by
    rintro ⟨a,sol,limits⟩
    obtain ⟨v,good⟩ := (read a).mp sol
    exact dead v ((allProfile_iff _ T v).mpr ⟨table a,good,fun y j => limits ⟨y,j⟩⟩)
  obtain ⟨K⟩ := minimalRootPins (p := p) (δ := δ) (U := U) (J := J) b large small
  have single (j : I) (e : p j = z) : ∃ g ∈ J.Sol, (∀ i, g i ∈ U (p i)) ∧ (e ▸ g j) = b := by
    obtain ⟨y,m⟩ := j
    change y=z at e
    subst y
    obtain ⟨c,_,g,hg,small,eq⟩ := tableAtLeaf trial.one T m b atZ
    exact ⟨flatten g,(read _).mpr ⟨c,hg⟩,fun i => small _ _,eq⟩
  have pair (i j : I) (e : p i=z) (h : p j=z) (a : D z) :
      ∃ f ∈ J.Sol, (e ▸ f i) = a ∧ (h ▸ f j) = a := by
    obtain ⟨y,m⟩ := i; obtain ⟨v,n⟩ := j
    change y=z at e; change v=z at h
    subst y; subst v
    obtain ⟨c,g,portion,atI,atJ⟩ := pairOfMarks trial.subdirect trial.cycles T m n a
    obtain ⟨r,profile,keep⟩ := extendMarkedProfile T portion
    exact ⟨flatten r,(read _).mpr ⟨c,profile⟩,(keep m).trans atI,(keep n).trans atJ⟩
  exact K.differenceOfTwoCopies hw sp trial.strong div poly sub (fun i => single i.val (K.owned i))
    (fun i j => pair i.val j.val (K.owned i) (K.owned j))

end
end Question13.Geometry.LinearDescent.Fibres
