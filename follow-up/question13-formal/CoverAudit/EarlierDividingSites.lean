import CoverAudit.DivisorCoverSweep

/-! The earlier-site cases of Zhuk's Lemma 77. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def reach (θ : Congruence w) (H D : Set A) : Set A := {x | x ∈ D ∧ ∃ a ∈ H, θ.r a x}

def siteShape (θ : Congruence w) (H : Set A) (e : Site w) :=
  Shape (classMap e.γ '' reach θ H e.domain) (classMap e.γ '' e.domain)

theorem reachMono (θ : Congruence w) (D : Set A) {U V : Set A} (inc : V ⊆ U) :
    reach θ V D ⊆ reach θ U D := fun _ ⟨h,a,ha,rel⟩ => ⟨h,a,inc ha,rel⟩

theorem active_eq_reach (θ γ : Congruence w) (H D : Set A) :
    activeClasses θ γ (Set.univ ∩ D) (classMap θ '' H) = classMap γ '' reach θ H D := by
  apply congrArg (Set.image (classMap γ))
  ext x
  constructor
  · rintro ⟨⟨_,hx⟩,a,ha,eq⟩
    exact ⟨hx,a,ha,Quotient.exact eq⟩
  · rintro ⟨hx,a,ha,ax⟩
    exact ⟨⟨trivial,hx⟩,a,ha,Quotient.sound ax⟩

private def pairs (θ : Congruence w) (U D : Set A) : Set (A × A) := {p | p.1 ∈ U ∧ p.2 ∈ D ∧ θ.r p.1 p.2}

private theorem readPairs (θ δ : Congruence w) (U D : Set A) :
    (fun p : A × A => classMap δ p.2) '' pairs θ U D = classMap δ '' reach θ U D := by
  ext q
  constructor
  · rintro ⟨⟨a,x⟩,⟨ha,hx,ax⟩,rfl⟩
    exact ⟨x,⟨hx,a,ha,ax⟩,rfl⟩
  · rintro ⟨x,⟨hx,a,ha,ax⟩,rfl⟩
    exact ⟨(a,x),⟨ha,hx,ax⟩,rfl⟩

theorem unaryReach [Finite A] (hw : WNU w) (θ : Congruence w) (e : Site w)
    (ce : Closed w e.domain) {U V : Set A} (cu : Closed w U) (step : UnaryStep w U V)
    (inc : U ⊆ e.domain) (ne : V.Nonempty) (old : siteShape θ U e) :
    classMap e.γ '' reach θ V e.domain = classMap e.γ '' reach θ U e.domain := by
  let mix (a : Fin s → A × A) := (w (fun j => (a j).1),w (fun j => (a j).2))
  have cl : Closed mix (pairs θ U e.domain) := fun _ h =>
    ⟨cu _ (fun j => (h j).1),ce _ (fun j => (h j).2.1),θ.stable (fun j => (h j).2.2)⟩
  have pre := UnaryStep.filter cl Prod.fst (fun _ => rfl) (fun _ h => h.1) step
  have iden : {p | p ∈ pairs θ U e.domain ∧ p.1 ∈ V} = pairs θ V e.domain := by
    ext p; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨step.le h.1,h.2⟩,h.1⟩⟩
  rw [iden] at pre
  have t := pre.image (fun a => Prod.ext (hw.2.1 a.1) (hw.2.1 a.2))
    (fun p => classMap e.γ p.2) (fun a => classMap_op e.γ (fun j => (a j).2)) cl
  rw [readPairs,readPairs] at t
  obtain ⟨a,ha⟩ := ne
  exact freeChain e.divides.free old (.single t) ⟨_,a,⟨inc (step.le ha),a,ha,θ.refl _⟩,rfl⟩

theorem dividingReach [Finite A] (hw : WNU w) (θ : Congruence w) (e : Site w)
    (ce : Closed w e.domain) {U : Set A} (cu : Closed w U) (inc : U ⊆ cutClass e.domain e.γ e.b)
    (γ : Congruence w) (d : Divides w U γ) (b : A) (ne : (cutClass U γ b).Nonempty)
    (old : siteShape θ U e) : siteShape θ (cutClass U γ b) e := by
  rcases old with single | all
  · exact Or.inl (single.anti (Set.image_mono (reachMono θ _ Set.inter_subset_left)))
  right
  let R (q : Quotient e.γ.toSetoid) (g : Quotient γ.toSetoid) :=
    ∃ a ∈ U, ∃ x ∈ e.domain, θ.r a x ∧ classMap e.γ x = q ∧ classMap γ a = g
  have compat (q g) (edge : ∀ j, R (q j) (g j)) : R (classOperation e.γ q) (classOperation γ g) := by
    choose a ha x hx ax xq ag using edge
    exact ⟨w a,cu _ ha,w x,ce _ hx,θ.stable ax,(classMap_op e.γ x).trans (congrArg _ (funext xq)),
      (classMap_op γ a).trans (congrArg _ (funext ag))⟩
  have rows : ∀ q ∈ classMap e.γ '' e.domain, ∃ g ∈ classMap γ '' U, R q g := by
    intro q h
    obtain ⟨x,⟨hx,a,ha,ax⟩,eq⟩ := all.symm ▸ h
    exact ⟨classMap γ a,⟨a,ha,rfl⟩,a,ha,x,hx,ax,eq,rfl⟩
  obtain ⟨z,hz⟩ := ne
  have full : ∃ q ∈ classMap e.γ '' e.domain, ∀ g ∈ classMap γ '' U, R q g := by
    refine ⟨classMap e.γ e.b,⟨z,(inc hz.1).1,(inc hz.1).2⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha,a,(inc ha).1,θ.refl a,(inc ha).2,rfl⟩
  have whole := fullRectangle (quotientWNU hw e.γ) (quotientWNU hw γ)
    (imageClosed _ (classMap_op _) ce) (imageClosed _ (classMap_op _) cu) e.divides.free d.free R compat rows full
  refine Set.Subset.antisymm (Set.image_mono (fun _ h => h.1)) (fun q hq => ?_)
  obtain ⟨a,ha,x,hx,ax,eq,ag⟩ := whole q hq (classMap γ b) ⟨z,hz.1,hz.2⟩
  exact ⟨x,⟨hx,a,⟨ha,ag⟩,ax⟩,eq⟩

end
end Question13.Geometry.LinearDescent.Fibres

