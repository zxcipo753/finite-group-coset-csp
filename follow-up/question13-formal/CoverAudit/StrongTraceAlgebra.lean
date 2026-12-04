import CoverAudit.IntersectStrongDomains
import CoverAudit.PulledStrongDomains

/-! Apply the two intersection assertions to the algebra of tuples of
a subdirect relation, before projecting to the marked coordinate. This
removes the need for a theorem asserting strongness of projected images. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}

theorem imageTestsOnRelation [Finite E] (tests : StrongIntersections)
    (f : E → A) (hom : OpHom f v w) (onto : Function.Surjective f)
    (hE : WNU v) (special : Special.IsSpecial v) (hA : WNU w)
    {U : Set A} (strongU : Strong w U) {H : Set E} (strongH : Strong v H)
    (inc : H ⊆ f ⁻¹' U) (live : H.Nonempty) : ReachableTests w U (f '' H) := by
  have prior : Strong v (f ⁻¹' U) := strongU.preimage hom onto hE hA
  constructor
  · intro δ d
    have pulled := d.preimage hom onto hE (strongU.closed hA)
    rcases tests.divisor hE special prior strongH inc live _ pulled with singleton | whole
    · exact Or.inl (pullClass_image hom δ H ▸ singleton.image (pullClassMap hom δ))
    · apply Or.inr
      calc classMap δ '' (f '' H) = pullClassMap hom δ '' (classMap (pullCongr hom δ) '' H) :=
          (pullClass_image hom δ H).symm
        _ = pullClassMap hom δ '' (classMap (pullCongr hom δ) '' (f ⁻¹' U)) := by rw [whole]
        _ = classMap δ '' U := by rw [pullClass_image,Set.image_preimage_eq _ onto]
  · intro C core ne
    have pull := core.preimage hom
    obtain ⟨c,hc⟩ := ne
    obtain ⟨e,rfl⟩ := onto c
    obtain ⟨u,good,inside⟩ := tests.intermediate hE special prior strongH inc live pull ⟨e,hc⟩
    exact ⟨_,good,u,inside,rfl⟩

theorem strongImageTests_of_intersections (tests : StrongIntersections) : StrongImageTests := by
  intro I finiteI D finiteD s w hw sp R closed onto U paths j
  let T := {t : Assign D // t ∈ R}
  let mix (a : Fin s → T) : T := ⟨fun x => w x (fun k => (a k).val x),closed (fun k => (a k).val) (fun k => (a k).property)⟩
  let port (x : I) (t : T) : D x := t.val x
  have hom (x : I) : OpHom (port x) mix (w x) := fun _ => rfl
  have surjective (x : I) : Function.Surjective (port x) := by
    intro b; obtain ⟨a,h,eq⟩ := onto x b; exact ⟨⟨a,h⟩,eq⟩
  have exceptional (a b : T) (k : Fin s) (x : I) :
      port x (mix (Function.update (fun _ => a) k b)) =
        w x (Function.update (fun _ => port x a) k (port x b)) := by
    apply congrArg (w x)
    funext n; by_cases same : n = k <;> simp [same,port]
  have wm : WNU mix := by
    refine ⟨(hw j).1,fun a => Subtype.ext (funext fun x => (hw x).2.1 _),?_⟩
    intro a b k l
    apply Subtype.ext; funext x
    exact (exceptional a b k x).trans (((hw x).2.2 _ _ k l).trans (exceptional a b l x).symm)
  have sm : Special.IsSpecial mix := by
    intro a b k
    apply Subtype.ext; funext x
    have law := sp x (port x a) (port x b) k
    simp only [Special.except_eq] at law ⊢
    change port x (mix (Function.update (fun _ => a) k (mix (Function.update (fun _ => a) k b)))) =
      port x (mix (Function.update (fun _ => a) k b))
    simpa only [exceptional] using law
  dsimp only
  intro nonempty
  let F (x : I) := port x ⁻¹' U x
  let H : Set T := ⋂ x, F x
  have eq : port j '' H = (fun a : Assign D => a j) '' {a | a ∈ R ∧ Inside U a} := by
    ext b; constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨a.val,⟨a.property,Set.mem_iInter.mp ha⟩,rfl⟩
    · rintro ⟨a,⟨hr,hu⟩,rfl⟩; exact ⟨⟨a,hr⟩,Set.mem_iInter.mpr hu,rfl⟩
  have live : H.Nonempty := Set.image_nonempty.mp (eq.symm ▸ nonempty)
  have strong (x : I) : Strong mix (F x) := (paths x).preimage (hom x) (surjective x) wm (hw x)
  have hStrong := Strong.finiteIntersection tests wm sm F strong live
  exact eq ▸ imageTestsOnRelation tests (port j) (hom j) (surjective j) wm sm (hw j) (paths j) hStrong
    (fun _ h => Set.mem_iInter.mp h j) live

end
end Question13.Geometry.LinearDescent

