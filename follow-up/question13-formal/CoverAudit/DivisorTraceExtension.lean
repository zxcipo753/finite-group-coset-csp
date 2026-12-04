import CoverAudit.LinkedQuotientSquare
import CoverAudit.DivisorOnFreeDomain

/-! Extend a dividing congruence across a projection kernel without
changing its equivalence classes on the strong predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem historyLeOfMissingSquare [Finite A] (hw : WNU w) {H L} (p : History w H L)
    (live : H.Nonempty) {σ : Congruence w} (d : Divides w H σ) (θ : Congruence w)
    (missing : ¬ LabelSquare σ H θ.r) : (commonCong θ (historyCong L)).toSetoid ≤ σ.toSetoid := by
  classical
  let κ := commonCong θ (historyCong L)
  by_contra off
  obtain ⟨_,all⟩ := coverAtEnd hw p live κ σ d (fun e he _ _ h => h.2 e he) off (selfIntersection hw p σ)
  apply missing
  intro q hq r hr
  obtain ⟨a,ha,ca,qa⟩ := all q hq
  obtain ⟨b,hb,cb,rb⟩ := all r hr
  exact ⟨a,ha,b,hb,(show κ.r a b from Quotient.exact (ca.trans cb.symm)).1,qa,rb⟩

/-- The generated congruence contains the prescribed kernel everywhere
and agrees with the dividing congruence on pairs from the predecessor. -/
theorem extendDivisorTrace [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) {H L}
    (p : History w H L) {σ : Congruence w} (d : Divides w H σ) (κ : Congruence w)
    (small : (commonCong κ (historyCong L)).toSetoid ≤ σ.toSetoid)
    (split : ∃ a ∈ H, ∃ b ∈ H, ¬ σ.r a b) :
    ∃ θ : Congruence w, κ.toSetoid ≤ θ.toSetoid ∧
      (commonCong σ (historyCong L)).toSetoid ≤ θ.toSetoid ∧
      ∀ x ∈ H, ∀ y ∈ H, θ.r x y ↔ σ.r x y := by
  obtain ⟨u,hu,v,hv,diff⟩ := split
  let ω := historyCong L
  let T (x y : A) := ∃ z, κ.r x z ∧ σ.r z y ∧ ω.r z y
  have diag (x : A) : T x x := ⟨x,κ.refl _,σ.refl _,ω.refl _⟩
  have mix (a b) (h : ∀ j, T (a j) (b j)) : T (w a) (w b) := by
    choose z k q o using h
    exact ⟨w z,κ.stable k,σ.stable q,ω.stable o⟩
  let θ := linkCongruence T diag mix
  have agrees (x) (hx : x ∈ H) (y) (hy : y ∈ H) (edge : T x y) : σ.r x y := by
    obtain ⟨z,xz,zy,oz⟩ := edge
    exact σ.trans (small (show (commonCong κ ω).r x z from
      ⟨xz,ω.trans (p.same hx hy) (ω.symm oz)⟩)) zy
  have missing : ¬ LabelSquare σ H θ.r := by
    intro square
    have orig := linkedQuotientSquare hw sp p.strong ⟨u,hu⟩ σ d.free T diag mix square
    obtain ⟨x,hx,y,hy,e,q,r⟩ := orig _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact diff (σ.trans (σ.symm (Quotient.exact q)) (σ.trans (agrees _ hx _ hy e) (Quotient.exact r)))
  have upper := historyLeOfMissingSquare hw p ⟨u,hu⟩ d θ missing
  refine ⟨θ,fun {x y} h => ⟨0,y,h,σ.refl _,ω.refl _⟩,
    fun {x y} h => ⟨0,x,κ.refl _,h.1,h.2⟩,fun x hx y hy => ⟨?_,?_⟩⟩
  · exact fun h => upper (show (commonCong θ ω).r x y from ⟨h,p.same hx hy⟩)
  · exact fun h => ⟨0,x,κ.refl _,h,p.same hx hy⟩

/-- A maximal extension of a given congruence that still separates
points of a free strong domain divides that domain. -/
theorem divisorAboveSeparating [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) {U : Set A}
    (strong : Strong w U) (free : Free w U) (θ : Congruence w)
    (split : ∃ a ∈ U, ∃ b ∈ U, ¬ θ.r a b) :
    ∃ δ : Congruence w, θ.toSetoid ≤ δ.toSetoid ∧ Divides w U δ ∧ ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b := by
  classical
  let Z : Set (Congruence w) := {γ | θ.toSetoid ≤ γ.toSetoid ∧ ∃ a ∈ U, ∃ b ∈ U, ¬ γ.r a b}
  obtain ⟨δ,⟨base,a,ha,b,hb,off⟩,maximal⟩ := Set.Finite.exists_maximalFor
    Congruence.toSetoid Z (Set.toFinite _) (show Z.Nonempty from ⟨θ,le_rfl,split⟩)
  have square (R : AnchorRelation δ) : ∀ x ∈ U, ∀ y ∈ U, R.rel x y := by
    apply linkedFreeBlock hw sp strong ⟨a,ha⟩ free R.rel R.diagonal R.closed
    intro x hx y hy
    let γ := linkCongruence R.rel R.diagonal R.closed
    have le : δ.toSetoid ≤ γ.toSetoid :=
      fun {r t} same => ⟨0,R.saturated (R.diagonal r) (δ.refl _) same⟩
    by_contra missed
    obtain ⟨r,t,rt,no⟩ := R.off
    exact no (maximal (show γ ∈ Z from ⟨base.trans le,x,hx,y,hy,missed⟩) le (show γ.r r t from ⟨0,rt⟩))
  exact ⟨δ,base,⟨fun R S => ⟨a,b,square R a ha b hb,square S a ha b hb,off⟩,
    fun x hx y hy R => square R x hx y hy,freeImage (classMap_op δ) (strong.closed hw) free⟩,a,ha,b,hb,off⟩

end
end Question13.Geometry.LinearDescent.Fibres
