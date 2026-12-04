import CoverAudit.LinkedMarkedIntersection

/-! Bridge two dividing congruences whose specified classes are
incompatible on a strong predecessor. The trace remembers the whole
ambient relation between the two homomorphic images. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B} {op : (Fin s → E) → E}

private theorem recordOtherCut [Finite E] (hw : WNU op) (sp : Special.IsSpecial op)
    {H L} (p : History op H L) {δ γ : Congruence op} (d : Divides op H δ) (g : Divides op H γ)
    {a b : E} (ha : a ∈ H) (hb : b ∈ H) (miss : ∀ t ∈ H, δ.r t a → ¬ γ.r t b) :
    (commonCong γ (historyCong L)).toSetoid ≤ δ.toSetoid := by
  have proper : cutClass H γ b ⊂ H := Set.inter_subset_left.ssubset_of_ne (fun eq =>
    miss a ha (δ.refl a) (Quotient.exact (show a ∈ cutClass H γ b from eq.ge ha).2))
  have live : (cutClass H γ b).Nonempty := ⟨b,hb,rfl⟩
  let q := p.dividing γ g b proper live
  have hit : (H ∩ cutClass H γ b).Nonempty := ⟨b,hb,hb,rfl⟩
  have off : ¬ δ.r b a := fun e => miss b hb e (γ.refl b)
  have separates : ¬ (classMap δ '' H).Subsingleton := fun one =>
    off (Quotient.exact (one ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩))
  have one := (strongQuotientShape hw H (cutClass H γ b) p.strong q.strong hit δ d).resolve_right (by
    intro full
    obtain ⟨x,hx,eq⟩ := (show classMap δ a ∈ classMap δ '' (H ∩ cutClass H γ b) from full.symm ▸ ⟨a,ha,rfl⟩)
    exact miss x hx.1 (Quotient.exact eq) (Quotient.exact hx.2.2))
  have recd := singletonRecordsDivisors hw sp p q hit d separates one
  intro x y edge
  apply recd
  refine ⟨edge.2,fun k mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | tail
  · exact edge.1
  · exact edge.2 k tail

def BridgeEndpoints {δ : Congruence w} {γ : Congruence v} (T : Bridge δ γ) : Prop :=
  ∀ {a a' b b'}, T.rel a a' b b' → T.trace a b ∧ T.trace a' b'

/-- Equal traces on the kernel of a strong history produce a proper
bridge. Each unrestricted pair of images of one source point remains
in its trace, with the exact two congruence saturations. -/
theorem bridgeOfCommonRestriction {f : E → A} {g : E → B}
    (hf : OpHom f op w) (hg : OpHom g op v) (fo : Function.Surjective f) (go : Function.Surjective g)
    (δ : Congruence w) (γ : Congruence v) (ω : Congruence op)
    (agree : ∀ x y, ω.r x y → (δ.r (f x) (f y) ↔ γ.r (g x) (g y)))
    (off : ∃ x y, ω.r x y ∧ ¬ δ.r (f x) (f y)) :
    ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ a b, T.trace a b ↔ ∃ x, δ.r (f x) a ∧ γ.r (g x) b := by
  let S (a a' : A) (b b' : B) := ∃ x y, ω.r x y ∧ δ.r (f x) a ∧ δ.r (f y) a' ∧ γ.r (g x) b ∧ γ.r (g y) b'
  have point (x : E) : S (f x) (f x) (g x) (g x) :=
    ⟨x,x,ω.refl x,δ.refl _,δ.refl _,γ.refl _,γ.refl _⟩
  let T : Bridge δ γ := {
    rel := S
    op a a' b b' edges := by
      choose x y xy l l' r r' using edges
      exact ⟨op x,op y,ω.stable xy,hf x ▸ δ.stable l,hf y ▸ δ.stable l',
        hg x ▸ γ.stable r,hg y ▸ γ.stable r'⟩
    changeL := fun ⟨x,y,h,l,l',r,r'⟩ a b => ⟨x,y,h,δ.trans l a,δ.trans l' b,r,r'⟩
    changeR := fun ⟨x,y,h,l,l',r,r'⟩ a b => ⟨x,y,h,l,l',γ.trans r a,γ.trans r' b⟩
    reflects := by
      rintro a a' b b' ⟨x,y,h,l,l',r,r'⟩
      exact ⟨fun e => γ.trans (γ.symm r) (γ.trans ((agree x y h).mp (δ.trans l (δ.trans e (δ.symm l')))) r'),
        fun e => δ.trans (δ.symm l) (δ.trans ((agree x y h).mpr (γ.trans r (γ.trans e (γ.symm r')))) l')⟩
    leftDiag := fun a => by obtain ⟨x,rfl⟩ := fo a; exact ⟨_,point x⟩
    rightDiag := fun b => by obtain ⟨x,rfl⟩ := go b; exact ⟨_,point x⟩
    proper := by
      obtain ⟨x,y,h,n⟩ := off
      exact ⟨_,_,_,_,⟨x,y,h,δ.refl _,δ.refl _,γ.refl _,γ.refl _⟩,n⟩ }
  refine ⟨T,?_,fun a b => ⟨fun ⟨x,_,_,l,_,r,_⟩ => ⟨x,l,r⟩,
    fun ⟨x,l,r⟩ => ⟨x,x,ω.refl x,l,l,r,r⟩⟩⟩
  rintro a a' b b' ⟨x,y,_,l,l',r,r'⟩
  exact ⟨⟨x,x,ω.refl x,l,l,r,r⟩,⟨y,y,ω.refl y,l',l',r',r'⟩⟩

/-- A pair of incompatible last cuts on the same strong domain
produces a bridge on the original target sorts. -/
theorem bridgeOfConflictingDivisors [Finite E] (hw : WNU op) (sp : Special.IsSpecial op)
    {H : Set E} (strong : Strong op H) {f : E → A} {g : E → B} (hf : OpHom f op w) (hg : OpHom g op v)
    (fo : Function.Surjective f) (go : Function.Surjective g) (δ : Congruence w) (γ : Congruence v)
    (d : Divides op H (pullCongr hf δ)) (e : Divides op H (pullCongr hg γ))
    {a b : E} (ha : a ∈ H) (hb : b ∈ H) (miss : ∀ t ∈ H, δ.r (f t) (f a) → ¬ γ.r (g t) (g b)) :
    ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ x y, T.trace x y ↔ ∃ t, δ.r (f t) x ∧ γ.r (g t) y := by
  obtain ⟨L,p⟩ := existsHistory strong
  have right := recordOtherCut hw sp p d e ha hb miss
  have left := recordOtherCut hw sp p e d hb ha (fun x hx r l => miss x hx l r)
  apply bridgeOfCommonRestriction hf hg fo go δ γ (historyCong L)
  · intro x y h
    exact ⟨fun l => left (show (commonCong (pullCongr hf δ) (historyCong L)).r x y from ⟨l,h⟩),
      fun r => right (show (commonCong (pullCongr hg γ) (historyCong L)).r x y from ⟨r,h⟩)⟩
  · exact ⟨b,a,p.same hb ha,fun l => miss b hb l (γ.refl _)⟩

end
end Question13.Geometry.LinearDescent.Fibres
