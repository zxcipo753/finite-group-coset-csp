import CoverAudit.IntersectStrongDomains
import Mathlib.Data.Set.Card

/-! Derive the common-core intersection assertion from the quotient
assertion alone by simultaneous induction on the two strong chains.
At an intermediate step the two chains exchange roles. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def intersectionSize (B T : Set A) : ℕ := Bᶜ.ncard + Tᶜ.ncard

def QuotientShape (w : (Fin s → A) → A) (B T : Set A) : Prop :=
  ∀ δ : Congruence w, Divides w B δ →
    (classMap δ '' (B ∩ T)).Subsingleton ∨ classMap δ '' (B ∩ T) = classMap δ '' B

/-- The nonempty singleton-or-full conclusion in Zhuk's Lemma 78(d).
No conclusion about a CSP or a projection of its solutions occurs here. -/
def DivisorIntersection : Prop :=
  ∀ {A : Type} [Finite A] {s : ℕ} {w : (Fin s → A) → A}, WNU w → Special.IsSpecial w →
    ∀ {B T : Set A}, Strong w B → Strong w T → (B ∩ T).Nonempty → QuotientShape w B T

theorem coreUnary {C U : Set A} (core : CommonCore w C U) : UnaryStep w U C :=
  ⟨core.le,core.closed,Or.inl core.binary⟩

theorem filterIntersection {B S J : Set A} (cl : Closed w (B ∩ S)) (cut : UnaryStep w S J) :
    UnaryStep w (B ∩ S) (B ∩ J) := by
  have pull := UnaryStep.filter cl id (fun _ => rfl) (fun _ h => h.2) cut
  have eq : {a | a ∈ B ∩ S ∧ id a ∈ J} = B ∩ J := by
    ext a; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cut.le h.2⟩,h.2⟩⟩
  exact eq ▸ pull

theorem coreIntersectionFromSmaller [Finite A]
    (hw : WNU w) {B T C : Set A}
    (left : Strong w B) (right : Strong w T) (live : (B ∩ T).Nonempty)
    (smaller : ∀ B' T', intersectionSize B' T' < intersectionSize B T → Strong w B' → Strong w T' →
      (B' ∩ T').Nonempty → QuotientShape w B' T')
    (core : CommonCore w C B) (ne : C.Nonempty) : (C ∩ T).Nonempty := by
  classical
  have recur (n : ℕ) : (∀ B' T' : Set A, intersectionSize B' T' < n → Strong w B' → Strong w T' →
      (B' ∩ T').Nonempty → QuotientShape w B' T') → ∀ B T : Set A, Strong w B → Strong w T →
      (B ∩ T).Nonempty → intersectionSize B T = n → ∀ C, CommonCore w C B → C.Nonempty → (C ∩ T).Nonempty := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro shapeBelow B T left right live index C core ne
      cases right with
      | refl => simpa using ne
      | @tail S T prior cut =>
        have proper : T ⊂ S := by cases cut <;> assumption
        have less : Sᶜ.ncard < Tᶜ.ncard := Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr proper)
        have small : intersectionSize B S < n := by rw [← index]; exact Nat.add_lt_add_left less _
        have swap : intersectionSize S B < n := by simpa [intersectionSize,Nat.add_comm] using small
        have sub {k} (sm : k < n) := prev k sm (fun X Y h => shapeBelow X Y (lt_trans h sm))
        have bs : (B ∩ S).Nonempty := live.mono (Set.inter_subset_inter_right _ proper.le)
        obtain ⟨c,hc,hs⟩ := sub small B S left prior bs rfl C core ne
        have cl : Closed w (B ∩ S) := fun a h =>
          ⟨left.closed hw a (fun j => (h j).1),Strong.closed hw prior a (fun j => (h j).2)⟩
        have hit : (C ∩ (B ∩ S)).Nonempty := ⟨c,hc,core.le hc,hs⟩
        have unary {J : Set A} (step : UnaryStep w S J) (meets : (B ∩ J).Nonempty) : (C ∩ J).Nonempty := by
          obtain ⟨a,ha,_,hj⟩ := commonCoreThroughChain hw.2.1 core Set.inter_subset_left cl hit
            (Relation.ReflTransGen.single (filterIntersection cl step)) meets
          exact ⟨a,ha,hj⟩
        cases cut with
        | unary _ _ term => exact unary term live
        | intermediate _ _ K kne inner into =>
          have together := sub swap S B prior left (Set.inter_comm B S ▸ bs) rfl K inner kne
          obtain ⟨a,ca,ka⟩ := unary (coreUnary inner) (Set.inter_comm K B ▸ together)
          exact ⟨a,ca,into ka⟩
        | dividing _ _ δ d b eq =>
          have shape := shapeBelow S B swap prior left (Set.inter_comm B S ▸ bs) δ d
          rw [Set.inter_comm S B] at shape
          have cut := coreUnary (restrictCore core Set.inter_subset_left cl)
          have projected := cut.image hw.2.1 (classMap δ) (classMap_op δ) cl
          have same := freeChain d.free shape (Relation.ReflTransGen.single projected) (hit.image (classMap δ))
          obtain ⟨a,ba,ta⟩ := live
          rw [eq] at ta
          have accessible : classMap δ a ∈ classMap δ '' (C ∩ (B ∩ S)) :=
            same.symm ▸ ⟨a,⟨ba,ta.1⟩,rfl⟩
          obtain ⟨z,hz,label⟩ := accessible
          exact ⟨z,hz.1,eq ▸ ⟨hz.2.2,label.trans ta.2⟩⟩
  exact recur _ smaller B T left right live rfl C core ne

theorem coreIntersection_of_divisor [Finite A] (divisor : DivisorIntersection)
    (hw : WNU w) (sp : Special.IsSpecial w) {B T C : Set A}
    (left : Strong w B) (right : Strong w T) (live : (B ∩ T).Nonempty)
    (core : CommonCore w C B) (ne : C.Nonempty) : (C ∩ T).Nonempty :=
  coreIntersectionFromSmaller hw left right live (fun _ _ _ => divisor hw sp) core ne

theorem strongIntersections_of_divisor (d : DivisorIntersection) : StrongIntersections := by
  constructor
  · intro A _ s w hw sp B H left right inc live δ divides
    have eq : B ∩ H = H := Set.inter_eq_self_of_subset_right inc
    simpa only [eq] using d hw sp left right (eq.symm ▸ live) δ divides
  · intro A _ s w hw sp B H C left right inc live core nonempty
    exact coreIntersection_of_divisor d hw sp left right (live.mono (fun a h => ⟨inc h,h⟩)) core nonempty

end
end Question13.Geometry.LinearDescent

