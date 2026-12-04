import CoverAudit.ProjectedDivisorClass
import CoverAudit.MarkedDivisorClasses

/-! Simultaneous lifting of a coordinate value through a family of
marked dividing classes. Full-image cuts are removed before combining
the proper-image cuts, so all tests use the same representative. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}

theorem dividesOnStrongSubset [Finite E] (hv : WNU v) (sv : Special.IsSpecial v)
    {H T : Set E} (hs : Strong v H) (ts : Strong v T) (inc : T ⊆ H) (live : T.Nonempty)
    {δ : Congruence v} (d : Divides v H δ) : Divides v T δ := by
  refine ⟨d.irreducible,fun x hx y hy => d.block x (inc hx) y (inc hy),?_⟩
  rcases (strongIntersections_of_divisor divisorIntersection).divisor hv sv hs ts inc live δ d with one | all
  · intro S ne cut
    obtain ⟨a,ha⟩ := ne
    exact Set.Subset.antisymm cut.le (fun b hb => one (cut.le ha) hb ▸ ha)
  · exact all ▸ d.free

/-- The image of a marked family is exactly one intersection of
ambient target dividing classes. Full-image cuts are processed first. -/
theorem imageMarkedDivisorFamily [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w)
    (onto : Function.Surjective f) (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w)
    {H : Set E} {U : Set A} (hs : Strong v H) (us : Strong w U) (free : Free w U) (image : f '' H = U)
    (F : Set (Congruence v)) (div : ∀ δ ∈ F, Divides v H δ) {a : E} (ha : a ∈ H) :
    ∃ G : Set (Congruence w), (∀ γ ∈ G, Divides w U γ) ∧
      f '' markedClass H F a = markedClass U G (f a) := by
  classical
  have walk (n : ℕ) : ∀ (S : Finset (Congruence v)) (T : Set E), S.card = n →
      Strong v T → f '' T = U → a ∈ T → (∀ δ ∈ S, Divides v T δ) →
      ∃ G : Set (Congruence w), (∀ γ ∈ G, Divides w U γ) ∧
        f '' markedClass T (S : Set (Congruence v)) a = markedClass U G (f a) := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro S T size st im mark each
      by_cases redundant : ∃ δ ∈ S, f '' cutClass T δ a = U
      · obtain ⟨δ,mem,full⟩ := redundant
        let V := cutClass T δ a
        have av : a ∈ V := ⟨mark,rfl⟩
        have vs : Strong v V := by
          by_cases eq : V = T
          · exact eq ▸ st
          · exact st.tail (.dividing (Set.inter_subset_left.ssubset_of_ne eq) ⟨a,av⟩ δ (each δ mem) a rfl)
        have smaller : (S.erase δ).card < n := size ▸ Finset.card_erase_lt_of_mem mem
        obtain ⟨G,g,eq⟩ := prev _ smaller (S.erase δ) V rfl vs full av
          (fun γ hγ => dividesOnStrongSubset hv sv st vs Set.inter_subset_left ⟨a,av⟩
            (each γ (Finset.mem_of_mem_erase hγ)))
        refine ⟨G,g,?_⟩
        rw [← eq]
        apply congrArg (Set.image f)
        ext z
        constructor
        · intro hz
          exact ⟨⟨hz.1,Quotient.sound (hz.2 δ mem)⟩,fun γ m => hz.2 γ (Finset.mem_of_mem_erase m)⟩
        · rintro ⟨hz,test⟩
          refine ⟨hz.1,fun γ m => ?_⟩
          by_cases e : γ = δ
          · exact e ▸ Quotient.exact hz.2
          · exact test γ (Finset.mem_erase.mpr ⟨e,m⟩)
      · let G := {γ : Congruence w | Divides w U γ ∧ ∃ δ ∈ S, ∀ x ∈ T, ∀ y ∈ T, δ.r x y ↔ γ.r (f x) (f y)}
        have lookup (δ) (m : δ ∈ S) : ∃ γ ∈ G, ∀ x ∈ T, ∀ y ∈ T, δ.r x y ↔ γ.r (f x) (f y) := by
          obtain ⟨γ,good,trace⟩ := (projectedDivisorClass hom onto hv sv hw sw st (im.symm ▸ us)
            (im.symm ▸ free) (each δ m) mark).resolve_left (fun full => redundant ⟨δ,m,full.trans im⟩)
          exact ⟨γ,⟨im ▸ good,δ,m,trace⟩,trace⟩
        refine ⟨G,fun γ m => m.1,?_⟩
        ext b
        constructor
        · rintro ⟨z,hz,rfl⟩
          refine ⟨im ▸ Set.mem_image_of_mem f hz.1,fun γ hγ => ?_⟩
          obtain ⟨δ,m,trace⟩ := hγ.2
          exact (trace z hz.1 a mark).mp (hz.2 δ m)
        · intro hb
          obtain ⟨z,hz,fz⟩ := (show b ∈ f '' T from im.symm ▸ hb.1)
          refine ⟨z,⟨hz,fun δ m => ?_⟩,fz⟩
          obtain ⟨γ,inG,trace⟩ := lookup δ m
          exact (trace z hz a mark).mpr (fz.symm ▸ hb.2 γ inG)
  let S := F.toFinite.toFinset
  have eq : (S : Set (Congruence v)) = F := by simp [S]
  exact eq ▸ walk S.card S H rfl hs image ha (fun δ m => div δ (by simpa [S] using m))

/-- Every value agreeing with the mark in all ambient target divisors
has a preimage that satisfies all the specified source divisions. -/
theorem liftMarkedDivisorFamily [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w)
    (onto : Function.Surjective f) (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w)
    {H : Set E} {U : Set A} (hs : Strong v H) (us : Strong w U) (free : Free w U) (image : f '' H = U)
    (F : Set (Congruence v)) (div : ∀ δ ∈ F, Divides v H δ) {a : E} (ha : a ∈ H) {b : A}
    (hb : b ∈ markedClass U {γ | Divides w U γ} (f a)) :
    ∃ z ∈ markedClass H F a, f z = b := by
  obtain ⟨G,good,eq⟩ := imageMarkedDivisorFamily hom onto hv sv hw sw hs us free image F div ha
  exact (show b ∈ f '' markedClass H F a from eq.symm ▸ ⟨hb.1,fun γ m => hb.2 γ (good γ m)⟩)

end
end Question13.Geometry.LinearDescent.Fibres
