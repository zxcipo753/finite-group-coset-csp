import CoverAudit.StrongDomainGeometry

/-! The division and common-core tests imply closure under all nonempty
finite intersections of strong subuniverses. Each intersected step takes
place in the previous intersection, in the same ambient algebra. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A I : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem restrictCore {U H C : Set A} (core : CommonCore w C U) (inc : H ⊆ U)
    (closed : Closed w H) : CommonCore w (C ∩ H) H := by
  obtain ⟨t,absorbs⟩ := core.binary
  refine ⟨Set.inter_subset_right,fun a h => ⟨core.closed a (fun j => (h j).1),closed a (fun j => (h j).2)⟩,
    ⟨t,?_⟩,?_⟩
  · intro a h j m
    exact ⟨absorbs a (fun j => inc (h j)) j (fun i ne => (m i ne).1),evalClosed t closed h⟩
  · intro a ha off
    obtain ⟨R,stable,cross,no⟩ := core.separated a (inc ha) (fun hc => off ⟨hc,ha⟩)
    exact ⟨R,stable,fun b h => cross b h.1,no⟩

theorem Strong.intersection [Finite A] (tests : StrongIntersections) (hw : WNU w) (sp : Special.IsSpecial w)
    {B T : Set A} (left : Strong w B) (right : Strong w T) (live : (B ∩ T).Nonempty) :
    Strong w (B ∩ T) := by
  classical
  induction right with
  | refl => simpa using left
  | @tail U V path cut ih =>
    let H := B ∩ U
    have below : B ∩ V ⊆ H := Set.inter_subset_inter_right B cut.le
    have hStrong : Strong w H := ih (live.mono below)
    by_cases same : B ∩ V = H
    · exact same ▸ hStrong
    have proper : B ∩ V ⊂ H := below.ssubset_of_ne same
    have hcl := hStrong.closed hw
    have hu : H ⊆ U := Set.inter_subset_right
    have hne := live.mono below
    apply hStrong.tail
    cases cut with
    | unary _ _ kind =>
      have filter := UnaryStep.filter hcl id (fun _ => rfl) (fun _ h => hu h) kind
      have eq : {a | a ∈ H ∧ id a ∈ V} = B ∩ V := by
        ext a; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,kind.le h.2⟩,h.2⟩⟩
      exact .unary proper live (eq ▸ filter)
    | intermediate _ cl C ne core cv =>
      have meet := tests.intermediate hw sp path hStrong hu hne core ne
      exact .intermediate proper (fun a h => ⟨left.closed hw a (fun j => (h j).1),cl a (fun j => (h j).2)⟩)
        (C ∩ H) meet (restrictCore core hu hcl) (fun _ h => ⟨h.2.1,cv h.1⟩)
    | dividing _ _ δ d b eq =>
      have shape := tests.divisor hw sp path hStrong hu hne δ d
      have free : Free (classOperation δ) (classMap δ '' H) := by
        rcases shape with singleton | equal
        · intro S ne cut
          obtain ⟨a,ha⟩ := ne
          exact Set.Subset.antisymm cut.le (fun b hb => singleton (cut.le ha) hb ▸ ha)
        · exact equal ▸ d.free
      refine .dividing proper live δ ⟨d.irreducible,fun a h b k => d.block a (hu h) b (hu k),free⟩ b ?_
      rw [eq]; exact (Set.inter_assoc ..).symm

theorem Strong.finiteIntersection [Finite A] [Finite I]
    (tests : StrongIntersections) (hw : WNU w) (sp : Special.IsSpecial w)
    (F : I → Set A) (strong : ∀ i, Strong w (F i)) (live : (⋂ i, F i).Nonempty) :
    Strong w (⋂ i, F i) := by
  classical
  let _ := Fintype.ofFinite I
  let S (T : Finset I) : Set A := {a | ∀ i ∈ T, a ∈ F i}
  obtain ⟨a,ha⟩ := live
  have long (T : Finset I) : Strong w (S T) := by
    induction T using Finset.induction_on with
    | empty => simpa [S] using (Relation.ReflTransGen.refl : Strong w (Set.univ : Set A))
    | @insert i T _ ih =>
      have eq : S (insert i T) = F i ∩ S T := by ext b; simp [S]
      rw [eq]
      exact (strong i).intersection tests hw sp ih ⟨a,Set.mem_iInter.mp ha i,fun j _ => Set.mem_iInter.mp ha j⟩
  simpa [S,Set.ofPred_forall] using long Finset.univ

end
end Question13.Geometry.LinearDescent

