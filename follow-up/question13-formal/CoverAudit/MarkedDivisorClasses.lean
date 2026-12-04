import CoverAudit.DivisorOnFreeDomain

/-! Intersect a prescribed family of dividing classes, keeping the same
marked point throughout. Each strict cut on the intersection is itself
a dividing step on its actual predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def markedClass (U : Set A) (F : Set (Congruence w)) (a : A) : Set A :=
  {b | b ∈ U ∧ ∀ δ ∈ F, δ.r b a}

def markedDivision (F : Set (Congruence w)) (a : A) (B C : Set A) : Prop :=
  ∃ δ ∈ F, Divides w B δ ∧ a ∈ B ∧ C = cutClass B δ a ∧ C ⊂ B

theorem markedDivision.step {F : Set (Congruence w)} {a : A} {B C : Set A}
    (h : markedDivision F a B C) : StrongCut w B C := by
  obtain ⟨δ,_,d,ha,rfl,proper⟩ := h
  exact .dividing proper ⟨a,ha,rfl⟩ δ d a rfl

theorem strongAfterMarked {F : Set (Congruence w)} {a : A} {U V : Set A} (su : Strong w U)
    (p : Relation.ReflTransGen (markedDivision F a) U V) : Strong w V := by
  induction p with
  | refl => exact su
  | tail _ last ih => exact ih.tail (markedDivision.step last)

theorem markedClassChain [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) {U : Set A} (strong : Strong w U)
    (F : Set (Congruence w)) (each : ∀ δ ∈ F, Divides w U δ) {a : A} (ha : a ∈ U) :
    Relation.ReflTransGen (markedDivision F a) U (markedClass U F a) := by
  classical
  let H (L : Finset (Congruence w)) := {b | b ∈ U ∧ ∀ δ ∈ L, δ.r b a}
  have walk (L : Finset (Congruence w)) (sub : ∀ δ ∈ L, δ ∈ F) :
      Relation.ReflTransGen (markedDivision F a) U (H L) := by
    induction L using Finset.induction_on with
    | empty =>
      have eq : H ∅ = U := by ext x; simp [H]
      exact eq.symm ▸ Relation.ReflTransGen.refl
    | @insert δ L absent prev =>
      have before := prev (fun e he => sub e (Finset.mem_insert_of_mem he))
      have reach : Strong w (H L) := strongAfterMarked strong before
      have mem : a ∈ H L := ⟨ha,fun e _ => e.refl a⟩
      have eq : H (insert δ L) = cutClass (H L) δ a := by
        ext b
        constructor
        · intro h
          exact ⟨⟨h.1,fun e he => h.2 e (Finset.mem_insert_of_mem he)⟩,
            Quotient.sound (h.2 δ (Finset.mem_insert_self ..))⟩
        · rintro ⟨⟨hu,others⟩,lab⟩
          refine ⟨hu,fun e he => ?_⟩
          rcases Finset.mem_insert.mp he with rfl | h
          · exact Quotient.exact lab
          · exact others e h
      by_cases same : H (insert δ L) = H L
      · exact same.symm ▸ before
      have inF := sub δ (Finset.mem_insert_self ..)
      have d := each δ inF
      have lo : H L ⊆ U := fun _ h => h.1
      have shape := (strongIntersections_of_divisor divisorIntersection).divisor hw sp strong reach lo ⟨a,mem⟩ δ d
      have full : classMap δ '' H L = classMap δ '' U := by
        rcases shape with single | all
        · apply False.elim; apply same
          rw [eq]
          exact Set.Subset.antisymm Set.inter_subset_left (fun b hb =>
            ⟨hb,single ⟨b,hb,rfl⟩ ⟨a,mem,rfl⟩⟩)
        · exact all
      have divides : Divides w (H L) δ := ⟨d.irreducible,fun b hb c hc => d.block b (lo hb) c (lo hc),full.symm ▸ d.free⟩
      have proper : H (insert δ L) ⊂ H L := (show H (insert δ L) ⊆ H L from eq ▸ Set.inter_subset_left).ssubset_of_ne same
      exact before.tail ⟨δ,inF,divides,mem,eq,proper⟩
  let S := F.toFinite.toFinset
  have e : H S = markedClass U F a := by ext x; simp [H,S,markedClass]
  exact e ▸ walk S (by simp [S])

theorem markedClassProper [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) {U : Set A} (strong : Strong w U)
    (free : Free w U) (n : ¬ U.Subsingleton) (a : A) :
    markedClass U {δ | Divides w U δ} a ⊂ U := by
  obtain ⟨δ,d,x,hx,y,hy,off⟩ := divisorOnFreeDomain hw sp strong free n
  refine ⟨fun _ h => h.1,fun rev => ?_⟩
  exact off (δ.trans ((rev hx).2 δ d) (δ.symm ((rev hy).2 δ d)))

end
end Question13.Geometry.LinearDescent.Fibres

