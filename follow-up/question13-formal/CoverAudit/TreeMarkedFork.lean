import CoverAudit.CriticalForkSelection
import CoverAudit.TreeAttachment

/-! Attaching independent restriction trees preserves both sides of a
split at a base constraint, including the original value at every base
variable. The replacement value occurs only in the marked constraint. -/
namespace Question13.Geometry.TreeReduction.Attachment
open Coh Descent Relational AbsorbingTrace LinearDescent
noncomputable section
variable {X : Type} [Finite X] [DecidableEq X] {D : X → Type} {P : Instance X D}
    (Q : (x : X) → Query P x) (F : Instance X D)

abbrev markedRow (c : F.C) : (instanceOf (p := id) Q F).C := ⟨none,c⟩

abbrev markedPort (c : F.C) (i : F.scope c) : (instanceOf (p := id) Q F).scope (markedRow Q F c) := by
  classical
  letI : DecidableEq (Vertex (p := id) Q) := Classical.decEq _
  exact ⟨base (p := id) Q i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩

private theorem readPatch (c : F.C) (i : F.scope c) (f : Assign (D ∘ parent (p := id) Q))
    (v : D i.val) [DecidableEq ((instanceOf (p := id) Q F).scope (markedRow Q F c))] :
    Function.update (proj _ f) (markedPort Q F c i) v ∈ (instanceOf (p := id) Q F).rel (markedRow Q F c) ↔
      Function.update (proj _ (fun x => f (base (p := id) Q x))) i v ∈ F.rel c := by
  change (fun j : F.scope c => Function.update (proj _ f) (markedPort Q F c i) v (markedPort Q F c j)) ∈ F.rel c ↔ _
  apply iff_of_eq
  apply congrArg (· ∈ F.rel c)
  funext j
  by_cases eq : j=i
  · subst j
    exact (Function.update_self (β := fun t : (instanceOf (p := id) Q F).scope (markedRow Q F c) => D (parent Q t.val))
      (markedPort Q F c i) v (proj _ f)).trans (Function.update_self i v (fun j => f (base (p := id) Q j.val))).symm
  · have apart : markedPort Q F c j ≠ markedPort Q F c i := fun h =>
      eq (Subtype.ext (congrArg (fun k : (instanceOf (p := id) Q F).scope _ => k.val.1) h))
    exact (Function.update_of_ne (β := fun t : (instanceOf (p := id) Q F).scope (markedRow Q F c) => D (parent Q t.val))
      apart v (proj _ f)).trans (Function.update_of_ne eq v (fun j => f (base (p := id) Q j.val))).symm

omit [DecidableEq X] in
private theorem treeRow (c d : F.C) (h : d ≠ c) :
    markedRow Q F d ≠ markedRow Q F c := by
  intro e
  exact h (eq_of_heq (Sigma.mk.inj e).2)

theorem readSplit (c : F.C) (i : F.scope c)
    [DecidableEq ((instanceOf (p := id) Q F).scope (markedRow Q F c))]
    {f : Assign (D ∘ parent (p := id) Q)} {v : D i.val}
    (split : SplitAt (P := instanceOf (p := id) Q F) (markedRow Q F c) (markedPort Q F c i) f v) :
    SplitAt (P := F) c i (fun x => f (base (p := id) Q x)) v :=
  ⟨fun d ne => split.1 (markedRow Q F d) (treeRow Q F c d ne),(readPatch Q F c i f v).mp split.2⟩

theorem healsAfterAttachment (c : F.C) (i : F.scope c)
    [DecidableEq ((instanceOf (p := id) Q F).scope (markedRow Q F c))]
    {s : ℕ} {w : Operation D (Fin s)} (γ : Congruence (w i.val))
    (heal : ∀ {f b}, SplitAt (P := F) c i f b → γ.r (f i.val) b → f ∈ F.Sol)
    {f : Assign (D ∘ parent (p := id) Q)} {v : D i.val}
    (split : SplitAt (P := instanceOf (p := id) Q F) (markedRow Q F c) (markedPort Q F c i) f v)
    (eq : γ.r (f (base (p := id) Q i.val)) v) : f ∈ (instanceOf (p := id) Q F).Sol := by
  intro d
  by_cases same : d = markedRow Q F c
  · subst d; exact heal (readSplit Q F c i split) eq c
  · exact split.1 d same

theorem liftSplit (c : F.C) (i : F.scope c)
    [DecidableEq ((instanceOf (p := id) Q F).scope (markedRow Q F c))]
    (V : Domains D) (f : Assign D) (v : D i.val) (split : SplitAt (P := F) c i f v)
    (accept : ∀ x, (Q x).acceptsRoot V (f x)) :
    ∃ h : Assign (D ∘ parent (p := id) Q), Inside (fun y => V (parent Q y)) h ∧
      (∀ x, h (base (p := id) Q x) = f x) ∧
      SplitAt (P := instanceOf (p := id) Q F) (markedRow Q F c) (markedPort Q F c i) h v := by
  classical
  let loose : Instance X D := { F with rel := fun d => { t | d = c ∨ t ∈ F.rel d } }
  have legal : f ∈ loose.Sol := by
    intro d
    by_cases e : d=c
    · exact Or.inl e
    · exact Or.inr (split.1 d e)
  obtain ⟨h,sol,atBase,small⟩ := (lifts (p := id) Q loose V f).mp ⟨legal,accept⟩
  have whole : (fun x => h (base (p := id) Q x)) = f := funext atBase
  refine ⟨h,small,atBase,?_,?_⟩
  · rintro ⟨q,d⟩ ne
    cases q with
    | none =>
      change proj (F.scope d) (fun x => h (base (p := id) Q x)) ∈ F.rel d
      rw [whole]
      exact split.1 d (fun e => ne (congrArg (markedRow Q F) e))
    | some y => exact sol ⟨some y,d⟩
  · exact (readPatch Q F c i h v).mpr (whole.symm ▸ split.2)

end
end Question13.Geometry.TreeReduction.Attachment
