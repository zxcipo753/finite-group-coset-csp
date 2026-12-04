import CoverAudit.ClassGluing
import CoverAudit.InheritedCover

/-! The nonempty-class construction of Theorem 41 with actual finite
weak instances and a single expanded instance. The same pieces witness
the private trial, the empty common projection, and the assembled CSP. -/
namespace Question13.Geometry.ClassGluing
open Coh Descent AbsorbingTrace TreeReduction
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ}

theorem privateClassFamily [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (P : Instance X D) (w : Operation D (Fin s)) (z : X) (ρ : Congruence (w z))
    (U : Domains D) (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w)
    (blocked : ¬ TrialSol P U)
    (possible : ∃ b, ∀ x, (Hull P (inClass z ρ.toSetoid U b) x).Nonempty) :
    let trial := fun b => Hull P (inClass z ρ.toSetoid U b)
    ∃ (I : Type) (_ : Finite I) (J : I → Instance X D),
      (∀ i, Paths.Weaker P id (J i) ∧ Preserves (J i) w) ∧
      (∀ b, (∀ x, (trial b x).Nonempty) → ∃ i, ¬ TrialSol (J i) (trial b)) ∧
      (∀ i, ∃ b, (∀ x, (trial b x).Nonempty) ∧
        ¬ TrialSol (J i) (trial b) ∧ (∀ c, CriticalIn (J i) w c (trial b)) ∧
        ∀ j, j ≠ i → TrialSol (J j) (trial b)) ∧
      ∃ (Y : Type) (_ : Finite Y) (p : Y → X) (K : Instance Y (D ∘ p)) (r : Y) (e : p r = z),
        ExpandedAtoms P p K ∧ Preserves K (fun y => w (p y)) ∧
        (¬ TrialSol K (fun y => U (p y))) ∧ ∀ V b,
          (∃ f ∈ K.Sol, (e ▸ f r) = b ∧ ∀ y, f y ∈ V (p y)) ↔
            b ∈ V z ∧ ∀ i, TrialSol (J i) (Hull P (inClass z ρ.toSetoid V b)) := by
  let trial := fun b => Hull P (inClass z ρ.toSetoid U b)
  have no (b : D z) : ¬ TrialSol P (trial b) := by
    rintro ⟨a,sol,legal⟩
    exact blocked ⟨a,sol,fun x => (hull_le P _ x (legal x)).1⟩
  let B := {b : D z // ∀ x, (trial b x).Nonempty}
  obtain ⟨I,fin,J,data,dead,privateB⟩ :=
    simultaneousCrucialWeakening (B := B) P w inh poly (fun b => trial b.1) (fun b => no b.1)
  let owners (_ : I) := id (α := X)
  have copied (i : I) : ExpandedAtoms P (owners i) (J i) := fun c => Or.inr ((data i).1 c)
  obtain ⟨Y,finiteY,p,K,r,e,expand,preserves,projection⟩ :=
    assembleHulls z owners J ρ poly copied (fun i => (data i).2)
  refine ⟨I,fin,J,data,fun b ok => dead ⟨b,ok⟩,?_,Y,finiteY,p,K,r,e,expand,preserves,?_,projection⟩
  · intro i
    obtain ⟨b,h⟩ := privateB i
    exact ⟨b.1,b.2,h⟩
  rintro ⟨f,hf,inside⟩
  let b : D z := e ▸ f r
  have live := ((projection U b).mp ⟨f,hf,rfl,inside⟩).2
  obtain ⟨b₀,ok₀⟩ := possible
  obtain ⟨j,_⟩ := dead ⟨b₀,ok₀⟩
  obtain ⟨u,_,legal⟩ := live j
  obtain ⟨i,h⟩ := dead ⟨b,fun x => ⟨u x,legal x⟩⟩
  exact h (live i)

end
end Question13.Geometry.ClassGluing
