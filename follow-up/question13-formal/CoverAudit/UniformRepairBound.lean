import CoverAudit.AbsorbingRepair

/-! Choose the absorption arity before the instance. Only the finite
operation table and the two marked unary subsets at a sort enter the
catalogue. Repeating a sort cannot increase the boundary bound. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent AbsorbingTrace
noncomputable section

private abbrev Data (s : ℕ) (A : Type) := ((Fin s → A) → A) × Set A × Set A
private abbrev closed {A : Type} {s : ℕ} (w : (Fin s → A) → A) (B : Set A) :=
  ∀ v, (∀ i, v i ∈ B) → w v ∈ B
private def eligible {s : ℕ} {A : Type} (d : Data s A) : Prop :=
  closed d.1 d.2.1 ∧ closed d.1 d.2.2 ∧
    ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs d.1 t d.2.1 d.2.2
private abbrev Catalogue (n s : ℕ) :=
  (k : Fin (n+1)) × {d : Data s (Fin k.val) // eligible d}

private theorem termVariable {s m : ℕ} (hs : 0 < s) (t : WTerm s (Fin m)) : 0 < m := by
  induction t with
  | var i => exact Nat.zero_lt_of_lt i.isLt
  | node _ ih => exact ih ⟨0,hs⟩

private theorem evalMap {A B I : Type} {s : ℕ} (t : WTerm s I) (f : A → B)
    (u : (Fin s → A) → A) (w : (Fin s → B) → B)
    (hom : ∀ v, f (u v) = w (f ∘ v)) (v : I → A) :
    f (t.eval u v) = t.eval w (f ∘ v) := by
  induction t with
  | var i => rfl
  | node args ih =>
    exact (hom _).trans (congrArg w (funext ih))

theorem uniformAbsorber (n s : ℕ) (hs : 0 < s) :
    ∃ m, 0 < m ∧ ∃ t : WTerm s (Fin m), ∀ (A : Type) [Finite A] (w : (Fin s → A) → A)
      (V U : Set A), Nat.card A ≤ n → (∀ v, (∀ i, v i ∈ V) → w v ∈ V) →
      (∀ v, (∀ i, v i ∈ U) → w v ∈ U) →
      (∃ a, ∃ u : WTerm s (Fin a), UnaryAbsorbs w u V U) → UnaryAbsorbs w t V U := by
  classical
  let Y := Catalogue n s
  let D (y : Y) := Fin y.1.val
  let wY : Operation D (Fin s) := fun y => y.2.1.1
  let small (y : Y) := y.2.1.2.1
  let big (y : Y) := y.2.1.2.2
  obtain ⟨m,t,all⟩ := commonAbsorber (w := wY) (V := small) (U := big)
    (fun y => y.2.2.1) (fun y => y.2.2.2.1) (fun y => y.2.2.2.2)
  refine ⟨m,termVariable hs t,t,?_⟩
  intro A _ w V U bound cv cu someTerm
  let e := Finite.equivFin A
  let w' (v : Fin s → Fin (Nat.card A)) := e (w (e.symm ∘ v))
  have hom (v) : e.symm (w' v) = w (e.symm ∘ v) := e.symm_apply_apply _
  let V' := e.symm ⁻¹' V
  let U' := e.symm ⁻¹' U
  have cg {B : Set A} (h : closed w B) : closed w' (e.symm ⁻¹' B) := by
    intro v hv
    change e.symm (w' v) ∈ B
    rw [hom]
    exact h (e.symm ∘ v) hv
  have valid : eligible (s := s) (w',V',U') := by
    obtain ⟨a,u,good⟩ := someTerm
    refine ⟨cg cv,cg cu,a,u,?_⟩
    intro v allowed j rest
    change e.symm (u.eval w' v) ∈ V
    rw [evalMap u e.symm w' w hom v]
    exact good _ allowed j rest
  let y : Y := ⟨⟨Nat.card A,Nat.lt_succ_of_le bound⟩,(w',V',U'),valid⟩
  have good : UnaryAbsorbs w' t V' U' := all y
  intro v hU j hV
  have allowed (i) : e (v i) ∈ U' := by simpa [U'] using hU i
  have rest (i) (ne : i ≠ j) : e (v i) ∈ V' := by simpa [V'] using hV i ne
  have inV := good (e ∘ v) allowed j rest
  change e.symm (t.eval w' (e ∘ v)) ∈ V at inV
  rw [evalMap t e.symm w' w hom] at inV
  simpa [Function.comp_def] using inV

/-- The boundary number precedes X, its sorts, every relation, both
reductions and the private witness. These tests concern actual solutions
of the marked weakening in U. -/
theorem uniformCriticalRepair (n s : ℕ) (hs : 0 < s) :
    ∃ m, 0 < m ∧ ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
      (P : Instance X D) (w : Operation D (Fin s)) (U V : Restriction D) (c : P.C),
      (∀ x, Nat.card (D x) ≤ n) → Preserves P w → CriticalIn P w c U → V ≤ U → ¬ TrialSol P V →
      (∀ x v, (∀ i, v i ∈ V x) → w x v ∈ V x) → (∀ x v, (∀ i, v i ∈ U x) → w x v ∈ U x) →
      (∀ x, ∃ a, ∃ u : WTerm s (Fin a), UnaryAbsorbs (w x) u (V x) (U x)) →
      (CriticalIn P w c V ↔ ∀ T : Finset X, T.card < m →
        ∃ g ∈ (marked P w c).Sol, (∀ x, g x ∈ U x) ∧ ∀ x ∈ T, g x ∈ V x) := by
  obtain ⟨m,pos,t,all⟩ := uniformAbsorber n s hs
  refine ⟨m,pos,?_⟩
  intro X _ _ D _ P w U V c size poly crit inc dead cv cu terms
  exact criticalInOfBoundedRepairs pos t poly crit inc dead cu
    (fun x => all (D x) (w x) _ _ (size x) (cv x) (cu x) (terms x))

end
end Question13.Geometry.CriticalRectangles
