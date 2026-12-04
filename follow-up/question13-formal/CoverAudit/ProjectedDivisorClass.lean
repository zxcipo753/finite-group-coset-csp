import CoverAudit.DivisorTraceExtension

/-! Project one dividing class through a surjective homomorphism. If
its image is proper in a free strong target domain, an ambient target
divisor recovers exactly the original labels on every tuple. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}

private theorem congruenceOnImage {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (θ : Congruence v) (kernel : ∀ {x y}, f x = f y → θ.r x y) :
    ∃ τ : Congruence w, ∀ x y, τ.r (f x) (f y) ↔ θ.r x y := by
  let S (x y : A) := ∃ a b, f a = x ∧ f b = y ∧ θ.r a b
  have refl (x) : S x x := by obtain ⟨a,rfl⟩ := onto x; exact ⟨a,a,rfl,rfl,θ.refl _⟩
  have sym {x y} : S x y → S y x := by rintro ⟨a,b,ha,hb,ab⟩; exact ⟨b,a,hb,ha,θ.symm ab⟩
  have trans {x y z} : S x y → S y z → S x z := by
    rintro ⟨a,b,ha,hb,ab⟩ ⟨c,d,hc,hd,cd⟩
    exact ⟨a,d,ha,hd,θ.trans ab (θ.trans (kernel (hb.trans hc.symm)) cd)⟩
  let τ : Congruence w := {
    r := S
    iseqv := ⟨refl,sym,trans⟩
    stable := by
      intro a b h
      choose x y left right edge using h
      exact ⟨v x,v y,(hom _).trans (congrArg _ (funext left)),(hom _).trans (congrArg _ (funext right)),θ.stable edge⟩ }
  refine ⟨τ,fun x y => ⟨?_,fun edge => ⟨x,y,rfl,rfl,edge⟩⟩⟩
  rintro ⟨a,b,ax,by',ab⟩
  exact θ.trans (kernel ax.symm) (θ.trans ab (kernel by'))

private theorem fullImageFromCommonFibre [Finite E] {f : E → A} (hom : OpHom f v w)
    (hv : WNU v) (hw : WNU w) {H : Set E} (cl : Closed v H) (free : Free w (f '' H))
    {σ : Congruence v} (d : Divides v H σ) {a : E} (ha : a ∈ H)
    (fibre : ∃ b ∈ f '' H, ∀ q ∈ classMap σ '' H, ∃ z ∈ H, f z = b ∧ classMap σ z = q) :
    f '' cutClass H σ a = f '' H := by
  let S (b : A) (q : Quotient σ.toSetoid) := ∃ z ∈ H, f z = b ∧ classMap σ z = q
  have mix (b q) (h : ∀ j, S (b j) (q j)) : S (w b) (classOperation σ q) := by
    choose z hz left right using h
    exact ⟨v z,cl _ hz,(hom _).trans (congrArg _ (funext left)),(classMap_op σ _).trans (congrArg _ (funext right))⟩
  have rows (x) (hx : x ∈ f '' H) : ∃ q ∈ classMap σ '' H, S x q := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨_,⟨z,hz,rfl⟩,z,hz,rfl,rfl⟩
  have all := fullRectangle hw (quotientWNU hv σ) (imageClosed f hom cl) (imageClosed _ (classMap_op σ) cl)
    free d.free S mix rows fibre
  refine Set.Subset.antisymm (Set.image_mono Set.inter_subset_left) (fun b hb => ?_)
  obtain ⟨z,hz,out,same⟩ := all b hb _ ⟨a,ha,rfl⟩
  exact ⟨z,⟨hz,same⟩,out⟩

theorem projectedDivisorClass [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w) {H : Set E}
    (strong : Strong v H) (target : Strong w (f '' H)) (free : Free w (f '' H)) {σ : Congruence v}
    (d : Divides v H σ) {a : E} (ha : a ∈ H) :
    f '' cutClass H σ a = f '' H ∨ ∃ γ : Congruence w, Divides w (f '' H) γ ∧
      ∀ x ∈ H, ∀ y ∈ H, σ.r x y ↔ γ.r (f x) (f y) := by
  classical
  by_cases full : f '' cutClass H σ a = f '' H
  · exact Or.inl full
  right
  obtain ⟨L,p⟩ := existsHistory strong
  let κ := pullCongr hom (Congruence.equality w)
  let K := commonCong κ (historyCong L)
  have small : K.toSetoid ≤ σ.toSetoid := by
    by_contra off
    obtain ⟨c,cover⟩ := coverAtEnd hv p ⟨a,ha⟩ K σ d (fun e he _ _ h => h.2 e he) off (selfIntersection hv p σ)
    obtain ⟨z,hz,cz,_⟩ := cover _ ⟨a,ha,rfl⟩
    apply full
    apply fullImageFromCommonFibre hom hv hw (strong.closed hv) free d ha
    refine ⟨f z,⟨z,hz,rfl⟩,fun q hq => ?_⟩
    obtain ⟨t,ht,ct,qt⟩ := cover q hq
    exact ⟨t,ht,(show K.r t z from Quotient.exact (ct.trans cz.symm)).1,qt⟩
  have split : ∃ x ∈ H, ∃ y ∈ H, ¬ σ.r x y := by
    by_contra no
    apply full
    apply Set.Subset.antisymm (Set.image_mono Set.inter_subset_left)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx,Quotient.sound (by by_contra n; exact no ⟨x,hx,a,ha,n⟩)⟩,rfl⟩
  obtain ⟨θ,ker,_,trace⟩ := extendDivisorTrace hv sv p d κ small split
  obtain ⟨τ,read⟩ := congruenceOnImage hom onto θ (fun eq => ker (show κ.r _ _ from eq))
  obtain ⟨x,hx,y,hy,off⟩ := split
  have splitT : ∃ b ∈ f '' H, ∃ c ∈ f '' H, ¬ τ.r b c :=
    ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,fun eq => off ((trace x hx y hy).mp ((read x y).mp eq))⟩
  obtain ⟨γ,larger,div,b,⟨u,hu,rfl⟩,c,⟨z,hz,rfl⟩,diff⟩ := divisorAboveSeparating hw sw target free τ splitT
  let lifted := pullCongr hom γ
  have contains (r) (hr : r ∈ H) (t) (ht : t ∈ H) (same : σ.r r t) : lifted.r r t :=
    larger ((read r t).mpr ((trace r hr t ht).mpr same))
  have missing : ¬ LabelSquare σ H lifted.r := by
    intro all
    obtain ⟨r,hr,t,ht,edge,ru,tz⟩ := all _ ⟨u,hu,rfl⟩ _ ⟨z,hz,rfl⟩
    exact diff (lifted.trans (lifted.symm (contains r hr u hu (Quotient.exact ru)))
      (lifted.trans edge (contains t ht z hz (Quotient.exact tz))))
  have upper := historyLeOfMissingSquare hv p ⟨a,ha⟩ d lifted missing
  exact ⟨γ,div,fun r hr t ht => ⟨contains r hr t ht,
    fun edge => upper (show (commonCong lifted (historyCong L)).r r t from ⟨edge,p.same hr ht⟩)⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres
