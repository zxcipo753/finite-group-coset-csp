import CoverAudit.StrongDomainGeometry
import StructuralSupports

/-! Strong cuts lift along a surjective homomorphism. On a pulled-back
divisor the induced map between quotient carriers is injective. This
allows the intersection tests to be applied inside a relation algebra. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}
variable {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
include hom

theorem closedPreimage {U : Set A} (cl : Closed w U) : Closed v (f ⁻¹' U) :=
  fun a h => show f (v a) ∈ U from (hom a) ▸ cl _ h

private theorem sepPreimage {U C : Set A} (sep : Separated w C U) : Separated v (f ⁻¹' C) (f ⁻¹' U) := by
  intro e h off
  obtain ⟨R,closed,cross,no⟩ := sep (f e) h off
  refine ⟨fun a b => R (f a) (f b),fun a b m => ?_,fun c h => cross _ h,no⟩
  change R (f (v a)) (f (v b))
  rw [hom,hom]
  exact closed _ _ m

private theorem absorbsPreimage {m : ℕ} {t : WTerm s (Fin m)} {U C : Set A}
    (ab : UnaryAbsorbs w t C U) : UnaryAbsorbs v t (f ⁻¹' C) (f ⁻¹' U) :=
  fun a h i rest => show f (t.eval v a) ∈ C from (evalMap f hom t a) ▸ ab _ h i rest

theorem UnaryStep.preimage {U C : Set A} (cut : UnaryStep w U C) :
    UnaryStep v (f ⁻¹' U) (f ⁻¹' C) := by
  refine ⟨Set.preimage_mono cut.le,closedPreimage hom cut.closed,?_⟩
  rcases cut.kind with ⟨t,h⟩ | ⟨⟨m,t,h⟩,sep⟩
  · exact Or.inl ⟨t,absorbsPreimage hom h⟩
  · exact Or.inr ⟨⟨m,t,absorbsPreimage hom h⟩,sepPreimage hom sep⟩

theorem CommonCore.preimage {U C : Set A} (core : CommonCore w C U) :
    CommonCore v (f ⁻¹' C) (f ⁻¹' U) := by
  obtain ⟨t,absorb⟩ := core.binary
  exact ⟨Set.preimage_mono core.le,closedPreimage hom core.closed,
    ⟨t,absorbsPreimage hom absorb⟩,sepPreimage hom core.separated⟩

include onto in
private def pushAnchor (δ : Congruence w) (R : AnchorRelation (pullCongr hom δ)) : AnchorRelation δ where
  rel a b := ∃ x y, R.rel x y ∧ f x = a ∧ f y = b
  closed a b h := by
    choose x y r left right using h
    exact ⟨v x,v y,R.closed _ _ r,(hom _).trans (congrArg w (funext left)),
      (hom _).trans (congrArg w (funext right))⟩
  saturated := by
    rintro a b c d ⟨x,y,r,rfl,rfl⟩ ac bd
    obtain ⟨z,rfl⟩ := onto c
    obtain ⟨u,rfl⟩ := onto d
    exact ⟨z,u,R.saturated r ac bd,rfl,rfl⟩
  diagonal a := by obtain ⟨x,rfl⟩ := onto a; exact ⟨x,x,R.diagonal _,rfl,rfl⟩
  off := by obtain ⟨x,y,r,diff⟩ := R.off; exact ⟨_,_,⟨x,y,r,rfl,rfl⟩,diff⟩

private theorem recoverAnchor (δ : Congruence w) (R : AnchorRelation (pullCongr hom δ)) {x y : E}
    (h : (pushAnchor hom onto δ R).rel (f x) (f y)) : R.rel x y := by
  obtain ⟨a,b,row,ax,by'⟩ := h
  exact R.saturated row (show δ.r (f a) (f x) from ax ▸ δ.refl _) (show δ.r (f b) (f y) from by' ▸ δ.refl _)

include onto in
theorem commonAnchor_preimage (δ : Congruence w) {x y : E} (h : commonAnchor δ (f x) (f y)) :
    commonAnchor (pullCongr hom δ) x y :=
  fun R => recoverAnchor hom onto δ R (h (pushAnchor hom onto δ R))

def pullClassMap (δ : Congruence w) : Quotient (pullCongr hom δ).toSetoid → Quotient δ.toSetoid :=
  Quotient.lift (fun x => classMap δ (f x)) (fun _ _ h => Quotient.sound h)

theorem pullClass_injective (δ : Congruence w) : Function.Injective (pullClassMap hom δ) := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
      exact fun eq => Quotient.sound (show δ.r (f x) (f y) from Quotient.exact eq)

theorem pullClass_image (δ : Congruence w) (H : Set E) :
    pullClassMap hom δ '' (classMap (pullCongr hom δ) '' H) = classMap δ '' (f '' H) := by
  ext a
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩; exact ⟨_,⟨x,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩; exact ⟨_,⟨x,h,rfl⟩,rfl⟩

private theorem pullClass_op (δ : Congruence w) (a : Fin s → Quotient (pullCongr hom δ).toSetoid) :
    pullClassMap hom δ (classOperation (pullCongr hom δ) a) =
      classOperation δ (fun j => pullClassMap hom δ (a j)) := by
  let t : Fin s → E := fun j => (a j).out
  change classMap δ (f (v t)) = _
  rw [hom,classMap_op]
  apply congrArg (classOperation δ)
  exact funext fun j => congrArg (pullClassMap hom δ) (Quotient.out_eq (a j))

include onto

theorem Divides.preimage [Finite E] {U : Set A} {δ : Congruence w} (hw : WNU v)
    (closed : Closed w U) (divisor : Divides w U δ) : Divides v (f ⁻¹' U) (pullCongr hom δ) := by
  classical
  let δ' := pullCongr hom δ
  let q := pullClassMap hom δ
  have idq (x : Quotient δ'.toSetoid) : classOperation δ' (fun _ => x) = x := by
    change classMap δ' (v (fun _ => x.out)) = x
    rw [hw.2.1]
    exact Quotient.out_eq _
  have domain : q '' (classMap δ' '' (f ⁻¹' U)) = classMap δ '' U := by
    rw [pullClass_image hom δ,Set.image_preimage_eq _ onto]
  refine ⟨?_,?_,?_⟩
  · intro L R
    obtain ⟨a,b,hL,hR,diff⟩ := divisor.irreducible (pushAnchor hom onto _ L) (pushAnchor hom onto _ R)
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact ⟨x,y,recoverAnchor hom onto _ L hL,recoverAnchor hom onto _ R hR,diff⟩
  · intro a ha b hb R
    exact recoverAnchor hom onto _ R (divisor.block (f a) ha (f b) hb (pushAnchor hom onto _ R))
  · intro B ne cut
    have cl := imageClosed (classMap δ') (classMap_op δ') (closedPreimage hom closed)
    have pushed := cut.image idq q (pullClass_op hom δ) cl
    rw [domain] at pushed
    have eq := divisor.free _ (ne.image q) pushed
    exact Set.image_injective.mpr (pullClass_injective hom δ) (eq.trans domain.symm)

theorem Strong.preimage [Finite E] (hw : WNU v) (ht : WNU w) {U : Set A} (path : Strong w U) :
    Strong v (f ⁻¹' U) := by
  have nonempty {B : Set A} (h : B.Nonempty) : (f ⁻¹' B).Nonempty := by
    obtain ⟨b,hb⟩ := h; obtain ⟨a,rfl⟩ := onto b; exact ⟨a,hb⟩
  have proper {B C : Set A} (h : C ⊂ B) : f ⁻¹' C ⊂ f ⁻¹' B :=
    ⟨Set.preimage_mono h.le,fun inc => h.not_ge (fun b hb => by obtain ⟨a,rfl⟩ := onto b; exact inc hb)⟩
  induction path with
  | refl => exact .refl
  | @tail B C orig cut ih =>
    apply ih.tail
    cases cut with
    | unary p n kind => exact .unary (proper p) (nonempty n) (kind.preimage hom)
    | intermediate p cl K ne core inc =>
      exact .intermediate (proper p) (closedPreimage hom cl) _ (nonempty ne) (core.preimage hom)
        (Set.preimage_mono inc)
    | dividing p n δ d b eq =>
      obtain ⟨b',rfl⟩ := onto b
      refine .dividing (proper p) (nonempty n) (pullCongr hom δ) (d.preimage hom onto hw (Strong.closed ht orig)) b' ?_
      rw [eq]
      ext x
      exact and_congr_right' ⟨fun h => Quotient.sound (Quotient.exact h : δ.r (f x) (f b')),
        fun h => congrArg (pullClassMap hom δ) h⟩

end
end Question13.Geometry.LinearDescent

