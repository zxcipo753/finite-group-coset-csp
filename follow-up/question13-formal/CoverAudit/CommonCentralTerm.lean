import CoverAudit.CentralCutIntersection

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {I A : Type} {s : ℕ} {w : (Fin s → A) → A}

/-- One ternary term absorbs every central cut in a finite family, even
when the initial absorbing terms and their arities differ. -/
theorem commonCentralTerm [Finite A] [Finite I] (hw : WNU w) (U V : I → Set A)
    (cl : ∀ i, Closed w (U i)) (live : ∀ i, (V i).Nonempty) (cuts : ∀ i, CentralCut w (U i) (V i)) :
    ∃ t : WTerm s (Fin 3), ∀ i, UnaryAbsorbs w t (V i) (U i) := by
  classical
  let Q (G : I → Set A) : Set (I → A) := {a | ∀ i, a i ∈ G i}
  have closed (G : I → Set A) (mix : ∀ i, Closed w (G i)) : Closed (powerOp w) (Q G) :=
    fun a good i => mix i _ (fun j => good j i)
  have sep : Separated (powerOp w) (Q V) (Q U) := by
    intro a ha off
    obtain ⟨i,bad⟩ := Classical.not_forall.mp (show ¬ ∀ i, a i ∈ V i from off)
    obtain ⟨R,mix,axes,no⟩ := (cuts i).separated (a i) (ha i) bad
    exact ⟨fun x y => R (x i) (y i),fun x y h => mix _ _ h,fun x h => axes _ (h i),no⟩
  obtain ⟨m,t,abs⟩ := (AbsorbingStep.ofSorts (w := fun _ : I => w) (fun i => (cuts i).le) cl
    (fun i => (cuts i).closed) (fun i => (cuts i).term)).term
  have product : UnaryAbsorbs (powerOp w) t (Q V) (Q U) := by
    intro a big j rest i
    rw [evalMap (fun f : I → A => f i) (show ∀ f, (powerOp w f) i = w (fun j => f j i) from fun _ => rfl) t a]
    exact abs i _ (fun k => big k i) j (fun k ne => rest k ne i)
  obtain ⟨q,uniform⟩ := ternaryCenterTerm (powerWNU hw) (closed _ cl) (closed _ (fun i => (cuts i).closed))
    (fun a h i => (cuts i).le (h i)) sep ⟨m,t,product⟩
  choose fill fits using live
  refine ⟨q,?_⟩
  intro i a big j rest
  let rows k := Function.update fill i (a k)
  have large (k) : rows k ∈ Q U := by
    intro l
    by_cases eq : l = i
    · simpa [rows,eq] using big k
    · simpa [rows,eq] using (cuts l).le (fits l)
  have good (k) (ne : k ≠ j) : rows k ∈ Q V := by
    intro l
    by_cases eq : l = i
    · simpa [rows,eq] using rest k ne
    · simpa [rows,eq] using fits l
  have hit := uniform rows large j good i
  change q.eval (powerOp w) rows i ∈ V i at hit
  rw [evalMap (fun f : I → A => f i) (show ∀ f, (powerOp w f) i = w (fun j => f j i) from fun _ => rfl) q rows] at hit
  simpa [rows] using hit

end
end Question13.Geometry.LinearDescent.Fibres

