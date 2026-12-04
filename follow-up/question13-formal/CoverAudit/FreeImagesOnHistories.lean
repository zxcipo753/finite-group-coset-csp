import CoverAudit.DivisorTraceExtension

/-! Freeness descends through a factor on the restricted image. A
maximal separating quotient of a strong domain divides it whenever the
specified starting quotient is unary-free on that domain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {E A B : Type} {s : ℕ} {op : (Fin s → E) → E} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

theorem freeOfRestrictedFactor [Finite E] (idem : ∀ x, op (fun _ => x) = x) {H : Set E}
    (closed : Closed op H) {f : E → A} {g : E → B} (hf : OpHom f op w) (hg : OpHom g op v)
    (factor : ∀ a ∈ H, ∀ b ∈ H, f a = f b → g a = g b) (free : Free w (f '' H)) :
    Free v (g '' H) := by
  intro C ne cut
  let T := {a | a ∈ H ∧ g a ∈ C}
  obtain ⟨b,hb⟩ := ne
  obtain ⟨e,he,rfl⟩ := cut.le hb
  have step : UnaryStep op H T := UnaryStep.filter (U := g '' H) closed g hg (fun x h => ⟨x,h,rfl⟩) cut
  have live : (f '' T).Nonempty := ⟨f e,e,⟨he,hb⟩,rfl⟩
  have all := free (f '' T) live (step.image idem f hf closed)
  apply Set.Subset.antisymm cut.le
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨u,hu,eq⟩ := all.ge (Set.mem_image_of_mem f hr)
  exact factor u hu.1 r hr eq ▸ hu.2

theorem divisorAboveFreeQuotient [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {U : Set A} (strong : Strong w U) (θ : Congruence w)
    (free : Free (classOperation θ) (classMap θ '' U))
    (split : ∃ a ∈ U, ∃ b ∈ U, ¬ θ.r a b) :
    ∃ δ : Congruence w, θ.toSetoid ≤ δ.toSetoid ∧ Divides w U δ ∧ ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b := by
  classical
  let Z : Set (Congruence w) := {γ | θ.toSetoid ≤ γ.toSetoid ∧ ∃ a ∈ U, ∃ b ∈ U, ¬ γ.r a b}
  obtain ⟨δ,⟨base,a,ha,b,hb,off⟩,maximal⟩ := Set.Finite.exists_maximalFor
    Congruence.toSetoid Z (Set.toFinite _) (show Z.Nonempty from ⟨θ,le_rfl,split⟩)
  have fr : Free (classOperation δ) (classMap δ '' U) := freeOfRestrictedFactor hw.2.1
    (strong.closed hw) (classMap_op θ) (classMap_op δ)
    (fun _ _ _ _ same => Quotient.sound (base (Quotient.exact same))) free
  have square (R : AnchorRelation δ) : ∀ x ∈ U, ∀ y ∈ U, R.rel x y := by
    let γ := linkCongruence R.rel R.diagonal R.closed
    have le : δ.toSetoid ≤ γ.toSetoid := fun {x y} h => ⟨0,R.saturated (R.diagonal x) (δ.refl x) h⟩
    have linked (x) (hx : x ∈ U) (y) (hy : y ∈ U) : γ.r x y := by
      by_contra missed
      obtain ⟨r,t,rt,no⟩ := R.off
      exact no (maximal (show γ ∈ Z from ⟨base.trans le,x,hx,y,hy,missed⟩) le (show γ.r r t from ⟨0,rt⟩))
    have all := linkedQuotientSquare hw sp strong ⟨a,ha⟩ δ fr R.rel R.diagonal R.closed (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨x,hx,y,hy,linked x hx y hy,rfl,rfl⟩)
    intro x hx y hy
    obtain ⟨r,_,t,_,edge,l,k⟩ := all _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact R.saturated edge (Quotient.exact l) (Quotient.exact k)
  exact ⟨δ,base,⟨fun R S => ⟨a,b,square R a ha b hb,square S a ha b hb,off⟩,
    fun x hx y hy R => square R x hx y hy,fr⟩,a,ha,b,hb,off⟩

end
end Question13.Geometry.LinearDescent.Fibres
