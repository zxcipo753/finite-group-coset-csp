import CoverAudit.DivisorSelfIntersection

/-! Intersection along two arbitrary strong chains (Zhuk, Lemma 78(d)).
The congruence recording the two histories is kept fixed in both sweeps. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

private theorem properSite {U L} (p : History w U L) : ∀ e ∈ L, U ⊂ e.domain := by
  induction p with
  | root => simp
  | unary _ proper _ _ ih | intermediate _ proper _ _ _ _ _ ih =>
    exact fun e mem => proper.trans (ih e mem)
  | dividing _ _ _ _ proper _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact proper
    · exact proper.trans (ih e earlier)

private theorem smallerRight [Finite A] (B : Set A) {T M : Set A} (p : T ⊂ M) :
    intersectionSize M B < intersectionSize B T := by
  have card := Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr p)
  unfold intersectionSize
  omega

private theorem overlapActive (δ γ : Congruence w) (B M : Set A) :
    activeClasses δ γ (B ∩ M) (classMap δ '' B) = classMap γ '' (M ∩ B) := by
  apply congrArg (Set.image (classMap γ))
  ext x
  exact ⟨fun h => ⟨h.1.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1⟩,x,h.2,rfl⟩⟩

theorem strongQuotientShape [Finite A] (hw : WNU w) (B T : Set A) (left : Strong w B)
    (right : Strong w T) (hit : (B ∩ T).Nonempty) : QuotientShape w B T := by
  classical
  have induct (n : ℕ) : ∀ B T : Set A, intersectionSize B T = n → Strong w B → Strong w T →
      (B ∩ T).Nonempty → QuotientShape w B T := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro B T eq left right hit δ d
      obtain ⟨LB,p⟩ := existsHistory left
      obtain ⟨LT,t⟩ := existsHistory right
      let κ := commonCong (historyCong LB) (historyCong LT)
      by_cases small : κ.toSetoid ≤ δ.toSetoid
      · left
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact Quotient.sound (small (show κ.r x y from ⟨p.same hx.1 hy.1,t.same hx.2 hy.2⟩))
      right
      obtain ⟨z,hz⟩ := hit
      have beginB := coverAtEnd hw p ⟨z,hz.1⟩ κ δ d (fun e m _ _ h => h.1 e m)
        small (selfIntersection hw p δ)
      have recur {M U : Set A} (lt : intersectionSize M U < intersectionSize B T)
          (hm : Strong w M) (hu : Strong w U) (ne : (M ∩ U).Nonempty) : QuotientShape w M U :=
        prev _ (eq ▸ lt) M U rfl hm hu ne
      have qs (e : Site w) (m : e ∈ LT) :
          Shape (activeClasses δ e.γ (B ∩ e.domain) (classMap δ '' B)) (classMap e.γ '' e.domain) := by
        rw [overlapActive]
        have info := t.siteInfo e m
        exact recur (smallerRight B (properSite t e m)) info.1 left ⟨z,(info.2 hz.2).1,hz.1⟩ e.γ e.divides
      have cores (M : Set A) (sm : Strong w M) (proper : T ⊂ M)
          (_ : Relation.ReflTransGen (StrongCut w) M T) (C : Set A)
          (core : CommonCore w C M) (ne : C.Nonempty) :
          ∃ x ∈ B ∩ C, classMap δ x ∈ classMap δ '' B := by
        have lt := smallerRight B proper
        obtain ⟨x,hc,hb⟩ := coreIntersectionFromSmaller hw sm left ⟨z,proper.le hz.2,hz.1⟩
          (fun _ _ le => recur (lt_trans le lt)) core ne
        exact ⟨x,⟨hb,hc⟩,x,hb,rfl⟩
      obtain ⟨_,all⟩ := coverSweep hw κ δ (imageClosed _ (classMap_op _) (left.closed hw)) d.free
        B (left.closed hw) beginB t (fun e m _ _ h => h.2 e m) qs ⟨z,hz,z,hz.1,rfl⟩ cores
      refine Set.Subset.antisymm (Set.image_mono Set.inter_subset_left) (fun q hq => ?_)
      obtain ⟨x,hx,_,eqx⟩ := all q hq
      exact ⟨x,hx,eqx⟩
  exact induct _ B T rfl left right hit

theorem divisorIntersection : DivisorIntersection :=
  by
    intro A _ s w hw _ B T left right hit
    exact strongQuotientShape hw B T left right hit

/-- Two distinct labels in the chosen fibre force every target label. -/
theorem dividingFibreTest : DividingFibreTest :=
  fibreTest_of_divisorIntersection divisorIntersection

end
end Question13.Geometry.LinearDescent.Fibres

