import CoverAudit.MarkedRectangleDescent

/-! Moving a private witness across a domain reduction. The intersection
of all strict compatible weakenings is itself one primitive relation.
A common absorbing term bounds the number of coordinates that can
witness failure to find a new solution of the marked weakening. -/
namespace Question13.Geometry.CriticalRectangles
open Coh Descent AbsorbingTrace
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ}

def upperRow (P : Instance X D) (w : Operation D (Fin s)) (c : P.C) : Set (Local D (P.scope c)) :=
  {t | ∀ L : Set (Local D (P.scope c)), P.rel c ⊂ L →
    (∀ a : Fin s → Local D (P.scope c), (∀ j, a j ∈ L) → onScope w a ∈ L) → t ∈ L}

def marked (P : Instance X D) (w : Operation D (Fin s)) (c : P.C) : Instance X D where
  C := P.C
  scope := P.scope
  rel d := by classical exact if d = c then upperRow P w d else P.rel d

variable {P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D}

theorem upperRowStrict [DecidableEq X] {c : P.C} (critical : CriticalIn P w c U) :
    P.rel c ⊂ upperRow P w c := by
  obtain ⟨a,_,_,miss,all⟩ := critical.witness
  exact lt_of_le_not_ge (fun _ ht _ larger _ => larger.le ht) (fun le => miss (le all))

theorem markedWeaker (c : P.C) : Paths.Weaker P id (marked P w c) := by
  classical
  intro d
  change P.C at d
  refine ⟨d,fun i => i.2,?_⟩
  intro t ht
  change t ∈ (if d = c then upperRow P w d else P.rel d)
  by_cases e : d = c
  · simpa only [ite_eq_left e] using
      (show t ∈ upperRow P w d from fun _ larger _ => larger.le ht)
  · simpa only [ite_eq_right e] using ht

theorem markedPreserves (poly : Preserves P w) (c : P.C) : Preserves (marked P w c) w := by
  classical
  intro d a ha
  change P.C at d
  by_cases e : d = c
  · simp only [marked,ite_eq_left e] at ha ⊢
    exact fun L larger closed => closed a (fun j => ha j L larger closed)
  · simp only [marked,ite_eq_right e] at ha ⊢
    exact poly d a ha

theorem markedSol (c : P.C) (a : Assign D) : a ∈ (marked P w c).Sol ↔
    (∀ d, d ≠ c → a ∈ cylinder P d) ∧ proj (P.scope c) a ∈ upperRow P w c := by
  classical
  change (∀ d : P.C, proj (P.scope d) a ∈ (if d = c then upperRow P w d else P.rel d)) ↔
    (∀ d : P.C, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧ proj (P.scope c) a ∈ upperRow P w c
  constructor
  · intro sol
    refine ⟨fun d ne => ?_,?_⟩
    · simpa [ne] using sol d
    · simpa using sol c
  · rintro ⟨others,here⟩ d
    by_cases e : d = c
    · subst d; simpa using here
    · simpa [e] using others d e

/-- This equivalence allows the new private witness to differ at every
variable from the one in U. One solution must pass all strict weakenings. -/
theorem criticalInIffMarked [DecidableEq X] {c : P.C} (critical : CriticalIn P w c U)
    (dead : ¬ TrialSol P V) : CriticalIn P w c V ↔ TrialSol (marked P w c) V := by
  constructor
  · rintro ⟨_,a,inside,others,_,all⟩
    exact ⟨a,(markedSol c a).mpr ⟨others,all⟩,inside⟩
  · rintro ⟨a,sol,inside⟩
    obtain ⟨others,all⟩ := (markedSol c a).mp sol
    refine ⟨critical.essential,a,inside,others,?_,all⟩
    exact fun yes => dead ⟨a,fun d => by
      by_cases e : d = c
      · exact e ▸ yes
      · exact others d e,inside⟩

/-- With an operation absorbing one exception, a minimal set of
simultaneously unattainable requirements has fewer than m coordinates. -/
theorem absorbingIntersection {A : Type} [Finite X] {m : ℕ} (pos : 0 < m)
    (R : Set A) (op : (Fin m → A) → A) (cl : ∀ v, (∀ j, v j ∈ R) → op v ∈ R)
    (H : X → A → Prop)
    (absorb : ∀ x v, (∀ j, v j ∈ R) → ∀ j, (∀ i, i ≠ j → H x (v i)) → H x (op v)) :
    (∃ a ∈ R, ∀ x, H x a) ↔
      ∀ T : Finset X, T.card < m → ∃ a ∈ R, ∀ x ∈ T, H x a := by
  classical
  constructor
  · rintro ⟨a,ha,all⟩ T _
    exact ⟨a,ha,fun x _ => all x⟩
  intro small
  have solve (T : Finset X) : ∃ a ∈ R, ∀ x ∈ T, H x a := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases size : T.card < m
      · exact small T size
      have le : m ≤ Fintype.card T := by simpa only [Fintype.card_coe] using Nat.le_of_not_gt size
      let pick : Fin m ↪ T := (Fin.castLEEmb le).trans (Fintype.equivFin T).symm.toEmbedding
      choose a ha hits using fun j : Fin m => ih (T.erase (pick j).val) (Finset.erase_ssubset (pick j).2)
      refine ⟨op a,cl a ha,?_⟩
      intro x hx
      by_cases e : ∃ j, (pick j).val = x
      · obtain ⟨j,rfl⟩ := e
        exact absorb _ a ha j fun i ne => hits i _ (Finset.mem_erase.mpr
          ⟨fun eq => ne (pick.injective (Subtype.ext eq.symm)),hx⟩)
      · exact absorb x a ha ⟨0,pos⟩ fun i _ => hits i x (Finset.mem_erase.mpr
          ⟨fun eq => e ⟨i,eq.symm⟩,hx⟩)
  let _ := Fintype.ofFinite X
  obtain ⟨a,ha,all⟩ := solve Finset.univ
  exact ⟨a,ha,fun x => all x (Finset.mem_univ x)⟩

private theorem termInside {A I : Type} (t : WTerm s I) (op : (Fin s → A) → A)
    {U : Set A} (closed : ∀ v, (∀ j, v j ∈ U) → op v ∈ U) (v : I → A) (inside : ∀ i, v i ∈ U) :
    t.eval op v ∈ U := by
  induction t with
  | var i => exact inside i
  | node _ ih => exact closed _ ih

/-- The smaller trial may exclude the supplied witness. Failure to
replace it produces a single joint obstruction in the genuine solution
set of the same marked weakening on the larger domains. -/
theorem criticalInOfBoundedRepairs [Finite X] [DecidableEq X] {m : ℕ} (pos : 0 < m)
    (t : WTerm s (Fin m)) (poly : Preserves P w) {c : P.C} (critical : CriticalIn P w c U)
    (inc : V ≤ U) (dead : ¬ TrialSol P V) (big : ∀ x v, (∀ j, v j ∈ U x) → w x v ∈ U x)
    (absorb : ∀ x, UnaryAbsorbs (w x) t (V x) (U x)) :
    CriticalIn P w c V ↔ ∀ T : Finset X, T.card < m →
      ∃ a ∈ (marked P w c).Sol, (∀ x, a x ∈ U x) ∧ ∀ x ∈ T, a x ∈ V x := by
  let R : Set (Assign D) := {a | a ∈ (marked P w c).Sol ∧ ∀ x, a x ∈ U x}
  let op (a : Fin m → Assign D) : Assign D := fun x => t.eval (w x) (fun i => a i x)
  have closed (a : Fin m → Assign D) (h : ∀ j, a j ∈ R) : op a ∈ R :=
    ⟨fun d => t.preserves (markedPreserves poly c) d (fun j => proj _ (a j)) (fun j => (h j).1 d),
      fun x => termInside t (w x) (big x) _ (fun j => (h j).2 x)⟩
  have all := absorbingIntersection pos R op closed (fun x a => a x ∈ V x)
    (fun x a h j small => absorb x _ (fun i => (h i).2 x) j small)
  rw [criticalInIffMarked critical dead]
  constructor
  · rintro ⟨a,ha,inside⟩ T _
    exact ⟨a,ha,fun x => inc x (inside x),fun x _ => inside x⟩
  · intro tests
    obtain ⟨a,ha,hV⟩ := all.mpr (fun T ht => by
      obtain ⟨g,ok,hU,hit⟩ := tests T ht
      exact ⟨g,⟨ok,hU⟩,hit⟩)
    exact ⟨a,ha.1,hV⟩

end
end Question13.Geometry.CriticalRectangles
