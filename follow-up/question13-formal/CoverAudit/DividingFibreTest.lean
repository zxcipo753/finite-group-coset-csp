import CoverAudit.StrongCoreIntersection

/-! A failure of the quotient intersection assertion first occurs when
two incomparable dividing congruences meet. Both quotient coordinates of
the preceding intersection must be full, and one fibre must have more
than one but fewer than all of the other quotient's values. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def cutClass (T : Set A) (γ : Congruence w) (b : A) : Set A :=
  T ∩ {x | classMap γ x = classMap γ b}

/-- A single remaining fibre test; all earlier domains may be arbitrary
strong chains. The two quotient maps have full image on the overlap. -/
def DividingFibreTest : Prop :=
  ∀ {A : Type} [Finite A] {s : ℕ} {w : (Fin s → A) → A}, WNU w → Special.IsSpecial w →
    ∀ {B S : Set A}, Strong w B → Strong w S → ∀ δ γ : Congruence w, Divides w B δ → Divides w S γ →
      (¬ δ.toSetoid ≤ γ.toSetoid) → (¬ γ.toSetoid ≤ δ.toSetoid) →
      classMap δ '' (B ∩ S) = classMap δ '' B → classMap γ '' (B ∩ S) = classMap γ '' S →
      ∀ b ∈ S, ¬(classMap δ '' (B ∩ cutClass S γ b)).Subsingleton →
        classMap δ '' (B ∩ cutClass S γ b) = classMap δ '' B

private def largerAnchor {δ γ : Congruence w} (le : δ.toSetoid ≤ γ.toSetoid) (off : ¬ γ.toSetoid ≤ δ.toSetoid) :
    AnchorRelation δ where
  rel := γ.r
  closed _ _ h := γ.stable h
  saturated h left right := γ.trans (γ.symm (le left)) (γ.trans h (le right))
  diagonal := γ.refl
  off := by
    by_contra! no
    exact off (fun a b h => no a b h)

theorem divisorIntersection_of_fibreTest (test : DividingFibreTest) : DivisorIntersection := by
  intro A _ s w hw sp
  classical
  have recur (n : ℕ) : ∀ B T : Set A, Strong w B → Strong w T → (B ∩ T).Nonempty →
      intersectionSize B T = n → QuotientShape w B T := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro B T left right live count
      cases right with
      | refl => intro δ _; exact Or.inr (by rw [Set.inter_univ])
      | @tail S T prior last =>
        have proper : T ⊂ S := by cases last <;> assumption
        have less : Sᶜ.ncard < Tᶜ.ncard := Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr proper)
        have sm : intersectionSize B S < n := by rw [← count]; exact Nat.add_lt_add_left less _
        have swap : intersectionSize S B < n := by simpa [intersectionSize,Nat.add_comm] using sm
        have earlier (B' T' : Set A) (h : intersectionSize B' T' < n) (b : Strong w B')
            (t : Strong w T') (hit : (B' ∩ T').Nonempty) := prev _ h B' T' b t hit rfl
        have below : B ∩ T ⊆ B ∩ S := Set.inter_subset_inter_right _ proper.le
        have bs := live.mono below
        intro δ d
        rcases earlier B S sm left prior bs δ d with one | whole
        · exact Or.inl (fun _ h _ k => one (Set.image_mono below h) (Set.image_mono below k))
        have cl : Closed w (B ∩ S) := fun a h =>
          ⟨left.closed hw a (fun j => (h j).1),Strong.closed hw prior a (fun j => (h j).2)⟩
        have invariant {J : Set A} (cut : UnaryStep w S J) (ne : (B ∩ J).Nonempty) :
            classMap δ '' (B ∩ J) = classMap δ '' B :=
          (freeChain d.free (Or.inr whole)
            (Relation.ReflTransGen.single ((filterIntersection cl cut).image hw.2.1 (classMap δ) (classMap_op δ) cl))
            (ne.image (classMap δ))).trans whole
        cases last with
        | unary _ _ kind => exact Or.inr (invariant kind live)
        | intermediate _ _ C ne core sub =>
          have meets := coreIntersectionFromSmaller hw prior left (Set.inter_comm B S ▸ bs)
            (fun X Y lt => earlier X Y (lt_trans lt swap)) core ne
          have all := invariant (coreUnary core) (Set.inter_comm C B ▸ meets)
          apply Or.inr; apply Set.Subset.antisymm (Set.image_mono Set.inter_subset_left)
          exact all ▸ Set.image_mono (Set.inter_subset_inter_right B sub)
        | dividing _ _ γ e b eq =>
          rcases live with ⟨z,bz,tz⟩
          have facts : z ∈ cutClass S γ b := by simpa only [eq,cutClass] using tz
          have sz : z ∈ S := facts.1
          have bz' : classMap γ z = classMap γ b := facts.2
          have target : T = cutClass S γ z := by
            rw [eq]; unfold cutClass; rw [bz']
          rw [target]
          have unchanged (all : ∀ a ∈ B ∩ S, classMap γ a = classMap γ z) :
              classMap δ '' (B ∩ cutClass S γ z) = classMap δ '' B := by
            have same : B ∩ cutClass S γ z = B ∩ S :=
              Set.Subset.antisymm (fun _ h => ⟨h.1,h.2.1⟩) (fun a h => ⟨h.1,h.2,all a h⟩)
            rwa [same]
          have rev := earlier S B swap prior left (Set.inter_comm B S ▸ bs) γ e
          rw [Set.inter_comm S B] at rev
          rcases rev with singleton | full
          · exact Or.inr (unchanged (fun a ha => singleton ⟨a,ha,rfl⟩ ⟨z,⟨bz,sz⟩,rfl⟩))
          by_cases gd : γ.toSetoid ≤ δ.toSetoid
          · left
            rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩
            exact Quotient.sound (gd (Quotient.exact (ha.2.2.trans hc.2.2.symm)))
          by_cases dg : δ.toSetoid ≤ γ.toSetoid
          · exact Or.inr (unchanged (fun a h => Quotient.sound (d.block a h.1 z bz (largerAnchor dg gd))))
          by_cases one : (classMap δ '' (B ∩ cutClass S γ z)).Subsingleton
          · exact Or.inl one
          · exact Or.inr (test hw sp left prior δ γ d e dg gd whole full z sz one)
  exact fun {B T} pb pt live => recur _ B T pb pt live rfl

theorem fibreTest_of_divisorIntersection (law : DivisorIntersection) : DividingFibreTest := by
  intro A _ s w hw sp B S left right δ γ d e _ _ _ _ b hb several
  classical
  let T := cutClass S γ b
  have bt : (B ∩ T).Nonempty := by
    by_contra empty
    apply several
    rintro _ ⟨x,h,_⟩; exact (empty ⟨x,h⟩).elim
  have inc : T ⊆ S := Set.inter_subset_left
  have st : Strong w T := by
    by_cases full : T = S
    · exact full ▸ right
    · exact right.tail (.dividing (inc.ssubset_of_ne full) (bt.mono Set.inter_subset_right) γ e b rfl)
  exact (law hw sp left st bt δ d).resolve_left several

theorem divisorIntersection_iff_fibreTest : DivisorIntersection ↔ DividingFibreTest :=
  ⟨fibreTest_of_divisorIntersection,divisorIntersection_of_fibreTest⟩

end
end Question13.Geometry.LinearDescent

