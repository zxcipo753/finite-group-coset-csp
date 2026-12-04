import CoverAudit.CentralBoxIntersection

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

theorem CentralCut.preimage {A E : Type} {u : (Fin s → E) → E} {v : (Fin s → A) → A}
    {f : E → A} (hom : OpHom f u v) {U V : Set A} (c : CentralCut v U V) :
    CentralCut u (f ⁻¹' U) (f ⁻¹' V) := by
  obtain ⟨m,t,term⟩ := c.term
  refine ⟨Set.preimage_mono c.le,closedPreimage hom c.closed,⟨m,t,?_⟩,?_⟩
  · intro a big k rest
    change f (t.eval u a) ∈ V
    rw [evalMap f hom t a]
    exact term _ big k rest
  · intro a ha off
    obtain ⟨R,mix,axes,no⟩ := c.separated (f a) ha off
    refine ⟨fun x y => R (f x) (f y),fun x y good => ?_,fun b h => axes _ h,no⟩
    change R (f (u x)) (f (u y))
    rw [hom,hom]
    exact mix _ _ good

/-- Apply the intersection theorem to the algebra of genuine tuples.
The pair witnesses may be unrestricted tuples. The predecessor box must
contain at least one tuple. -/
theorem centralBoxOnRows [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ f ∈ R, f i = b) (U V : Restriction D) (prior : ∀ i, Strong (w i) (U i))
    (cut : ∀ i, V i = U i ∨ CentralCut (w i) (U i) (V i)) (base : ∃ f ∈ R, Inside U f)
    (pairs : ∀ i j, ∃ f ∈ R, f i ∈ V i ∧ f j ∈ V j) : ∃ f ∈ R, Inside V f := by
  classical
  by_cases empty : IsEmpty I
  · obtain ⟨f,rf,_⟩ := base
    exact ⟨f,rf,fun i => (empty.false i).elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  let E := {f : Assign D // f ∈ R}
  let op (a : Fin s → E) : E := ⟨fun i => w i (fun k => (a k).val i),closed _ (fun k => (a k).property)⟩
  let port (i : I) (f : E) := f.val i
  have hom (i : I) : OpHom (port i) op (w i) := fun _ => rfl
  have map (i : I) : Function.Surjective (port i) := by
    intro b
    obtain ⟨f,rf,eq⟩ := onto i b
    exact ⟨⟨f,rf⟩,eq⟩
  have exc (a b : E) (k : Fin s) (i : I) :
      port i (op (Function.update (fun _ => a) k b)) = w i (Function.update (fun _ => port i a) k (port i b)) := by
    apply congrArg (w i); funext j; by_cases eq : j = k <;> simp [eq,port]
  have wn : WNU op := by
    refine ⟨(hw i₀).1,fun a => Subtype.ext (funext fun i => (hw i).2.1 _),?_⟩
    intro a b k l
    exact Subtype.ext (funext fun i => (exc a b k i).trans (((hw i).2.2 _ _ k l).trans (exc a b l i).symm))
  have special : Special.IsSpecial op := by
    intro a b k
    apply Subtype.ext; funext i
    have law := sp i (port i a) (port i b) k
    simp only [Special.except_eq] at law ⊢
    change port i (op (Function.update (fun _ => a) k (op (Function.update (fun _ => a) k b)))) =
      port i (op (Function.update (fun _ => a) k b))
    simpa only [exc] using law
  obtain ⟨f,good⟩ := centralBoxIntersection wn special (fun i => port i ⁻¹' U i) (fun i => port i ⁻¹' V i)
    (fun i => (prior i).preimage (hom i) (map i) wn (hw i)) (fun i =>
      (cut i).elim (fun e => Or.inl (congrArg (Set.preimage (port i)) e)) (fun c => Or.inr (c.preimage (hom i))))
    (by obtain ⟨a,ra,big⟩ := base; exact ⟨⟨a,ra⟩,big⟩)
    (by intro i j; obtain ⟨a,ra,hi,hj⟩ := pairs i j; exact ⟨⟨a,ra⟩,hi,hj⟩)
  exact ⟨f.val,f.property,good⟩

end
end Question13.Geometry.LinearDescent.Fibres

