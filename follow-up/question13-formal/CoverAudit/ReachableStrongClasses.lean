import CoverAudit.StrongImagePropagation
import CoverAudit.DivisorRowAlgebra

/-! A nonempty restricted relation has a strongly attainable quotient
class in its true projection. The selected class comes with a chain on
the ambient quotient and a genuine tuple in the original strong box. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B : Type} {s : ℕ} {v : (Fin s → A) → A} {w : (Fin s → B) → B}

theorem reachableSingleton [Finite A] (hv : WNU v) (sv : Special.IsSpecial v) {H : Set A}
    (strong : Strong v H) (ne : H.Nonempty) :
    ∃ a ∈ H, Relation.ReflTransGen (StrongCut v) H {a} := by
  classical
  let possible (V : Set A) := Relation.ReflTransGen (StrongCut v) H V ∧ V.Nonempty
  obtain ⟨K,m⟩ := exists_minimalFor_of_wellFoundedLT possible (fun V => V.ncard)
    (show ∃ V, possible V from ⟨H,.refl,ne⟩)
  obtain ⟨path,live⟩ := m.prop
  have small {C : Set A} (proper : C ⊂ K) (inh : C.Nonempty) (step : StrongCut v K C) : False := by
    have lt := Set.ncard_lt_ncard proper
    exact lt.not_ge (m.le_of_le (show possible C from ⟨path.tail step,inh⟩) lt.le)
  have sk : Strong v K := strong.trans path
  have free : Free v K := by
    intro C inh step
    by_contra neq
    have lt := step.le.ssubset_of_ne neq
    exact small lt inh (.unary lt inh step)
  have single : K.Subsingleton := by
    by_contra several
    obtain ⟨δ,a,_,ha,lt,step⟩ := strictDividingClass hv sv sk free several
    exact small lt ⟨a,ha,rfl⟩ step
  obtain ⟨a,ha⟩ := live
  have eq : K = {a} := by
    ext x
    exact ⟨fun hx => single hx ha,fun h => (show x=a from h) ▸ ha⟩
  exact ⟨a,descending path ha,eq ▸ path⟩

theorem representativeInStrongImage [Finite A] [Finite B] {f : A → B} (hom : OpHom f v w)
    (onto : Function.Surjective f) (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w)
    (sw : Special.IsSpecial w) {H : Set A} (strong : Strong v H) (live : H.Nonempty) :
    ∃ a ∈ H, Strong w {f a} ∧ Relation.ReflTransGen (StrongCut w) (f '' H) {f a} := by
  have image := forwardStrong hom onto hv sv hw sw strong
  obtain ⟨b,⟨a,ha,rfl⟩,path⟩ := reachableSingleton hw sw image (live.image f)
  exact ⟨a,ha,image.trans path,path⟩

theorem strongObservedClass [Finite A] [Finite B] {f : A → B} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w)
    {H : Set A} (strong : Strong v H) (live : H.Nonempty) (γ : Congruence w) :
    ∃ a ∈ H, Strong (classOperation γ) {classMap γ (f a)} ∧ Strong w {b | γ.r b (f a)} := by
  have sur : Function.Surjective (classMap γ) := fun q => ⟨q.out,Quotient.out_eq _⟩
  have wn := quotientWNU hw γ
  have spec := specialImage (classMap_op γ) sur sw
  obtain ⟨a,ha,point,_⟩ := representativeInStrongImage (f := classMap γ ∘ f)
    (fun u => (congrArg (classMap γ) (hom u)).trans (classMap_op γ (f ∘ u)))
    (sur.comp onto) hv sv wn spec strong live
  have lift := point.preimage (classMap_op γ) sur hw wn
  have read : (classMap γ) ⁻¹' {classMap γ (f a)} = {b | γ.r b (f a)} := by
    ext b; exact ⟨Quotient.exact,Quotient.sound⟩
  exact ⟨a,ha,point,read ▸ lift⟩

variable {I : Type} {D : I → Type} {ops : Operation D (Fin s)} {R : Set (Assign D)}

theorem trueCoordinateStrong [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (ops i))
    (sp : ∀ i, Special.IsSpecial (ops i)) (closed : GloballyClosed ops R)
    (full : ∀ i b, ∃ t ∈ R, t i = b) (U : Restriction D) (strong : ∀ i, Strong (ops i) (U i))
    (live : ∃ t ∈ R, Inside U t) (i : I) :
    Strong (ops i) ((fun t => t i) '' {t | t ∈ R ∧ Inside U t}) := by
  let E := ↥R
  let op := DivisorRows.operation closed
  let f := DivisorRows.port (R := R)
  have hom := DivisorRows.portHom closed
  have sur := DivisorRows.portOnto full
  obtain ⟨wn,spec⟩ := DivisorRows.laws closed hw sp i
  obtain ⟨t,ht,inside⟩ := live
  have existsPoint : (⋂ j, f j ⁻¹' U j).Nonempty := ⟨⟨t,ht⟩,Set.mem_iInter.mpr inside⟩
  have domain := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn spec
    (fun j => f j ⁻¹' U j) (fun j => (strong j).preimage (hom j) (sur j) wn (hw j)) existsPoint
  have eq : f i '' (⋂ j, f j ⁻¹' U j) = (fun a => a i) '' {a | a ∈ R ∧ Inside U a} := by
    ext b
    exact ⟨fun ⟨a,ha,eq⟩ => ⟨a.val,⟨a.property,Set.mem_iInter.mp ha⟩,eq⟩,
      fun ⟨a,⟨ha,all⟩,eq⟩ => ⟨⟨a,ha⟩,Set.mem_iInter.mpr all,eq⟩⟩
  exact eq ▸ forwardStrong (hom i) (sur i) wn spec (hw i) (sp i) domain

end
end Question13.Geometry.LinearDescent.Fibres
