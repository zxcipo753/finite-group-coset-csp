import CoverAudit.PushFreeLabels

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E T : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E} {u : (Fin s → T) → T}

theorem freePulledLabels [Finite E] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (δ : Congruence w) {B : Set A} (cl : Closed w B)
    (fr : Free (classOperation δ) (classMap δ '' B)) :
    Free (classOperation (pullCongr hom δ)) (classMap (pullCongr hom δ) '' (f ⁻¹' B)) := by
  let γ := pullCongr hom δ
  let q := pullClassMap hom δ
  have op (a : Fin s → Quotient γ.toSetoid) : q (classOperation γ a) = classOperation δ (fun j => q (a j)) := by
    change classMap δ (f (v (fun i => (a i).out))) = _
    rw [hom,classMap_op]
    exact congrArg _ (funext fun i => congrArg q (Quotient.out_eq (a i)))
  have dom : q '' (classMap γ '' (f ⁻¹' B)) = classMap δ '' B := by
    rw [pullClass_image hom δ, Set.image_preimage_eq _ onto]
  intro C nonempty cut
  have proj := cut.image (quotientWNU hv γ).2.1 q op (imageClosed _ (classMap_op γ) (closedPreimage hom cl))
  rw [dom] at proj
  exact Set.image_injective.mpr (pullClass_injective hom δ) ((fr _ (nonempty.image q) proj).trans dom.symm)

/-- Zhuk's common-witness restriction, stated for the two projections
of a finite algebra. Only the quotient on the label side must be free. -/
theorem commonValueInStrong [Finite E] (hv : WNU v) (sp : Special.IsSpecial v)
    (hw : WNU w) (hu : WNU u) {f : E → A} {g : E → T} (hf : OpHom f v w) (hg : OpHom g v u)
    (ontoF : Function.Surjective f) (ontoG : Function.Surjective g) {B : Set A} {D : Set T}
    (sb : Strong w B) (sd : Strong u D) (δ : Congruence w) (free : Free (classOperation δ) (classMap δ '' B))
    (live : ∃ e, f e ∈ B ∧ g e ∈ D)
    (witness : ∃ c, ∀ q ∈ classMap δ '' B, ∃ e, f e ∈ B ∧ g e = c ∧ classMap δ (f e) = q) :
    ∃ c ∈ D, ∀ q ∈ classMap δ '' B, ∃ e, f e ∈ B ∧ g e = c ∧ classMap δ (f e) = q := by
  classical
  let γ := pullCongr hf δ
  let κ := pullCongr hg (Congruence.equality u)
  let F := f ⁻¹' B
  let H := g ⁻¹' D
  let qmap := pullClassMap hf δ
  have whole : qmap '' (classMap γ '' F) = classMap δ '' B := by
    rw [pullClass_image hf δ,Set.image_preimage_eq _ ontoF]
  obtain ⟨c,all⟩ := witness
  obtain ⟨e₀,ec⟩ := ontoG c
  have init : SameClassCover κ γ F (classMap γ '' F) := by
    refine ⟨classMap κ e₀,fun q hq => ?_⟩
    obtain ⟨e,eb,eg,label⟩ := all (qmap q) (whole ▸ Set.mem_image_of_mem qmap hq)
    exact ⟨e,eb,Quotient.sound (show g e = g e₀ from eg.trans ec.symm),pullClass_injective hf δ label⟩
  obtain ⟨L,p,refineKernel⟩ := kernelHistory hg ontoG hv hu sd
  obtain ⟨a,ab,ad⟩ := live
  obtain ⟨k,hit⟩ := pushFreeLabels hv sp κ γ (sb.preimage hf ontoF hv hw) p
    (fun e he x y rel => refineKernel e he x y rel) ⟨a,ab,ad⟩ (freePulledLabels hf ontoF hv δ (sb.closed hw) free) init
  obtain ⟨base,⟨_,gd⟩,key,_⟩ := hit (classMap γ a) ⟨a,ab,rfl⟩
  refine ⟨g base,gd,fun q hq => ?_⟩
  obtain ⟨r,hr,eq⟩ := whole.symm ▸ hq
  obtain ⟨e,⟨eb,_⟩,ge,label⟩ := hit r hr
  exact ⟨e,eb,Quotient.exact (ge.trans key.symm), (congrArg qmap label).trans eq⟩

end
end Question13.Geometry.LinearDescent.Fibres

