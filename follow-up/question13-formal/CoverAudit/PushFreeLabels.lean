import CoverAudit.GeneralDividingFibre
import CoverAudit.PulledStrongDomains

/-! Push a common witness for all the labels of a free quotient through
a strong domain. On a preimage, the kernel of the homomorphism refines
every divisor recorded by the lifted chain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}

theorem kernelHistory [Finite E] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (hw : WNU w) {B : Set A} (path : Strong w B) :
    ∃ L, History v (f ⁻¹' B) L ∧ ∀ e ∈ L, ∀ a b, f a = f b → e.γ.r a b := by
  have live {S : Set A} (n : S.Nonempty) : (f ⁻¹' S).Nonempty := by
    obtain ⟨b,hb⟩ := n; obtain ⟨a,rfl⟩ := onto b; exact ⟨a,hb⟩
  have strict {S T : Set A} (p : S ⊂ T) : f ⁻¹' S ⊂ f ⁻¹' T :=
    ⟨Set.preimage_mono p.le,fun back => p.not_ge (fun x h => by obtain ⟨a,rfl⟩ := onto x; exact back h)⟩
  induction path with
  | refl => exact ⟨[],.root,by simp⟩
  | @tail U V old step ih =>
    obtain ⟨L,history,kernel⟩ := ih
    cases step with
    | unary proper ne c => exact ⟨L,history.unary (strict proper) (live ne) (c.preimage hom),kernel⟩
    | intermediate proper cl C ne core sub =>
      exact ⟨L,history.intermediate (strict proper) (closedPreimage hom cl) _ (live ne) (core.preimage hom)
        (Set.preimage_mono sub),kernel⟩
    | dividing proper ne δ d b eq =>
      obtain ⟨q,rfl⟩ := onto b
      have eff : f ⁻¹' V = cutClass (f ⁻¹' U) (pullCongr hom δ) q := by
        rw [eq]
        ext a
        exact and_congr_right' ⟨fun label => Quotient.sound (Quotient.exact label : δ.r (f a) (f q)),
          fun label => congrArg (pullClassMap hom δ) label⟩
      let div := d.preimage hom onto hv (Strong.closed hw old)
      refine ⟨_,eff.symm ▸ history.dividing _ div q (eff ▸ strict proper) (eff ▸ live ne),?_⟩
      intro e he a b same
      rcases List.mem_cons.mp he with rfl | prev
      · change δ.r (f a) (f b)
        exact same ▸ δ.refl _
      · exact kernel e prev a b same

theorem pushFreeLabels [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) (κ δ : Congruence w)
    {F H : Set A} (left : Strong w F) {L} (p : History w H L)
    (refines : ∀ e ∈ L, κ.toSetoid ≤ e.γ.toSetoid) (hit : (F ∩ H).Nonempty)
    (free : Free (classOperation δ) (classMap δ '' F))
    (all : SameClassCover κ δ F (classMap δ '' F)) : SameClassCover κ δ (F ∩ H) (classMap δ '' F) := by
  obtain ⟨a,ha⟩ := hit
  refine coverSweep hw κ δ (imageClosed _ (classMap_op _) (left.closed hw)) free F (left.closed hw) all p refines ?_
    ⟨a,ha,a,ha.1,rfl⟩ ?_
  · intro e he
    have info := p.siteInfo e he
    have shape := strongQuotientShape hw e.domain F info.1 left ⟨a,(info.2 ha.2).1,ha.1⟩ e.γ e.divides
    have eq : activeClasses δ e.γ (F ∩ e.domain) (classMap δ '' F) = classMap e.γ '' (e.domain ∩ F) := by
      apply congrArg (Set.image (classMap e.γ))
      ext b
      exact ⟨fun h => ⟨h.1.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1⟩,b,h.2,rfl⟩⟩
    exact eq.symm ▸ shape
  · intro U strong proper _ C core ne
    obtain ⟨b,hc,hf⟩ := coreIntersection_of_divisor divisorIntersection hw sp strong left
      ⟨a,proper.le ha.2,ha.1⟩ core ne
    exact ⟨b,⟨hf,hc⟩,b,hf,rfl⟩

end
end Question13.Geometry.LinearDescent.Fibres

