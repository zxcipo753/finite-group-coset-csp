import CoverAudit.NoncentralDivisorPairs
import CoverAudit.FullTreeProfiles
import CoverAudit.DivisorTrialHulls

/-! Cycle consistency synchronizes two marked leaves of a tree in the
unrestricted profile relation. One-consistency handles one marked leaf
and any other predecessor restriction. The noncentral dividing-class
test then applies to all leaves of the same tree. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction TreeReduction.PairTrials ClassGluing
noncomputable section
variable {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {x z : X} {U : Domains D}

theorem noncentralRootTree (hw : ∀ y, WNU (w y)) (sp : ∀ y, Special.IsSpecial (w y)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (one : OneConsistent P U) (prior : ∀ y, Strong (w y) (U y))
    (lx : (U x).Nonempty) (δ : Congruence (w z)) (div : Divides (w z) (U z) δ)
    (nc : ¬ BlockCentral (w z) (U z) ((prior z).closed (hw z)) δ) (b : D z) (atRoot : b ∈ U z)
    (T : Tree P x) : ∃ a, Realizes (Function.update U z (cutClass (U z) δ b)) T a := by
  classical
  let B := cutClass (U z) δ b
  let I := (y : X) × Marks y T
  let E (i : I) := D i.1
  let box (i : I) := U i.1
  let S := Function.update U z B
  let cut (i : I) := S i.1
  let table (a : Assign E) : LeafTable T := fun y j => a ⟨y,j⟩
  let flatten (f : LeafTable T) : Assign E := fun i => f i.1 i.2
  let R : Set (Assign E) := {f | ∃ a, AllProfile T a (table f)}
  have cl : GloballyClosed (fun i : I => w i.1) R := by
    intro f good
    choose a fit using good
    exact ⟨_,allProfileMix w poly T a (fun n => table (f n)) fit⟩
  have full : OneConsistent P (fun _ => Set.univ) := by
    intro c i b _
    obtain ⟨t,ht,eq⟩ := sd c i b
    exact ⟨t,ht,eq,fun _ => trivial⟩
  have onto (i : I) (b : E i) : ∃ f ∈ R, f i = b := by
    obtain ⟨a,_,g,hg,_,eq⟩ := tableAtLeaf full T i.2 b trivial
    exact ⟨flatten g,⟨a,hg⟩,eq⟩
  have base : ∃ f ∈ R, Inside box f := by
    obtain ⟨a,ha⟩ := lx
    obtain ⟨f,hf,bound⟩ := (allProfile_iff U T a).mp (le_hull_of_consistent (le_refl U) one x ha T)
    exact ⟨flatten f,⟨a,hf⟩,fun i => bound _ _⟩
  have hb : b ∈ B := ⟨atRoot,rfl⟩
  have bb : b ∈ S z := by simpa [S] using hb
  have both (i j : Marks z T) : ∃ f ∈ R, f ⟨z,i⟩ ∈ S z ∧ f ⟨z,j⟩ ∈ S z := by
    obtain ⟨a,g,fit,ei,ej⟩ := pairOfMarks sd cc T i j b
    obtain ⟨h,all,reads⟩ := extendMarkedProfile T fit
    exact ⟨flatten h,⟨a,all⟩,show h z i ∈ S z from ((reads i).trans ei).symm ▸ bb,
      show h z j ∈ S z from ((reads j).trans ej).symm ▸ bb⟩
  have mixed (i : Marks z T) (y : X) (j : Marks y T) (ne : y ≠ z) :
      ∃ f ∈ R, f ⟨z,i⟩ ∈ S z ∧ f ⟨y,j⟩ ∈ S y := by
    obtain ⟨a,_,g,fit,bounds,eq⟩ := tableAtLeaf one T i b atRoot
    exact ⟨flatten g,⟨a,fit⟩,show g z i ∈ S z from eq.symm ▸ bb,by simpa [S,ne] using bounds y j⟩
  have pairs (i j : I) : ∃ f ∈ R, f i ∈ cut i ∧ f j ∈ cut j := by
    obtain ⟨y,m⟩ := i
    obtain ⟨v,n⟩ := j
    by_cases first : y = z
    · subst y
      by_cases second : v = z
      · subst v; exact both m n
      · exact mixed m v n second
    · by_cases second : v = z
      · subst v
        obtain ⟨f,rf,hn,hm⟩ := mixed n y m first
        exact ⟨f,rf,hm,hn⟩
      · obtain ⟨f,rf,ok⟩ := base
        exact ⟨f,rf,by simpa [cut,S,box,first] using ok ⟨y,m⟩,
          by simpa [cut,S,box,second] using ok ⟨v,n⟩⟩
  have each (i : I) : cut i = box i ∨ ∃ γ,
      (¬ BlockCentral (w i.1) (box i) ((prior i.1).closed (hw i.1)) γ) ∧
      PinAt (fun k : I => w k.1) box cut i γ := by
    obtain ⟨y,m⟩ := i
    by_cases eq : y = z
    · subst y
      exact Or.inr ⟨δ,nc,div,b,atRoot,by simp [cut,box,S,B]⟩
    · exact Or.inl (by simp [cut,S,box,eq])
  obtain ⟨f,⟨a,fit⟩,inside⟩ := noncentralDivisorPairs (fun i : I => hw i.1) (fun i => sp i.1) R cl onto
    box cut (fun i => prior i.1) each base (fun i j _ => pairs i j)
  exact ⟨a,(allProfile_iff S T a).mpr ⟨_,fit,fun y j => inside ⟨y,j⟩⟩⟩

theorem noncentralClassHullLive (hw : ∀ y, WNU (w y)) (sp : ∀ y, Special.IsSpecial (w y))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P) (one : OneConsistent P U)
    (prior : ∀ y, Strong (w y) (U y)) (live : ∀ y, (U y).Nonempty) (δ : Congruence (w z))
    (div : Divides (w z) (U z) δ) (nc : ¬ BlockCentral (w z) (U z) ((prior z).closed (hw z)) δ)
    (b : D z) (hb : b ∈ U z) (y : X) : (Hull P (inClass z δ.toSetoid U b) y).Nonempty := by
  classical
  let S := Function.update U z (cutClass (U z) δ b)
  have eq : S = inClass z δ.toSetoid U b := by
    funext t; ext a
    by_cases e : t = z
    · subst t
      simp only [S,Function.update_self,cutClass,Set.mem_inter_iff,Set.mem_ofPred_eq,inClass]
      exact ⟨fun h => ⟨h.1,fun _ => δ.symm (Quotient.exact h.2)⟩,
        fun h => ⟨h.1,Quotient.sound (δ.symm (h.2 trivial))⟩⟩
    · rw [show S t = U t from Function.update_of_ne e ..]
      exact ⟨fun h => ⟨h,fun no => (e no).elim⟩,fun h => h.1⟩
  obtain ⟨T,all⟩ := uniformTree (P := P) (fun _ : Unit => S) y
  obtain ⟨a,ok⟩ := noncentralRootTree hw sp poly sd cc one prior (live y) δ div nc b hb T
  rw [← eq]
  exact ⟨a,(all () a).mp ok⟩

end
end Question13.Geometry.LinearDescent.Fibres
