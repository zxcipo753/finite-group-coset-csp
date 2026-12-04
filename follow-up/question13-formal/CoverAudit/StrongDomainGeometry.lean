import CoverAudit.StrongLinearBoundary

/-! Strong predecessors in the sense of Zhuk, Section 2.2. A dividing
class only needs the common conditions for the PC and linear types.
The two algebraic inputs below concern subuniverses and projections of
subdirect relations, without a CSP instance or a solution predicate. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A X : Type} {D : X → Type} {s : ℕ} {w : (Fin s → A) → A}

def classMap (δ : Congruence w) (a : A) : Quotient δ.toSetoid := Quotient.mk _ a

def classOperation (δ : Congruence w) (a : Fin s → Quotient δ.toSetoid) : Quotient δ.toSetoid :=
  classMap δ (w (fun j => (a j).out))

theorem classMap_op (δ : Congruence w) (a : Fin s → A) :
    classMap δ (w a) = classOperation δ (fun j => classMap δ (a j)) :=
  Quotient.sound (δ.stable (fun j => Quotient.exact (Quotient.out_eq (classMap δ (a j))).symm))

structure Divides (w : (Fin s → A) → A) (U : Set A) (δ : Congruence w) : Prop where
  irreducible : IrreducibleFork δ
  block : ∀ a ∈ U, ∀ b ∈ U, commonAnchor δ a b
  free : Free (classOperation δ) (classMap δ '' U)

inductive StrongCut (w : (Fin s → A) → A) (U V : Set A) : Prop where
  | unary (proper : V ⊂ U) (nonempty : V.Nonempty) (kind : UnaryStep w U V)
  | intermediate (proper : V ⊂ U) (closed : Closed w V) (C : Set A) (ne : C.Nonempty)
      (core : CommonCore w C U) (cb : C ⊆ V)
  | dividing (proper : V ⊂ U) (nonempty : V.Nonempty) (δ : Congruence w) (divisor : Divides w U δ)
      (b : A) (eq : V = U ∩ {a | classMap δ a = classMap δ b})

abbrev Strong (w : (Fin s → A) → A) (U : Set A) := Relation.ReflTransGen (StrongCut w) Set.univ U

theorem StrongCut.le {U V : Set A} (cut : StrongCut w U V) : V ⊆ U := by
  cases cut <;> exact ‹V ⊂ U›.le

theorem StrongCut.closed {U V : Set A} (hw : WNU w) (cut : StrongCut w U V) (big : Closed w U) :
    Closed w V := by
  cases cut with
  | unary _ _ kind => exact kind.closed
  | intermediate _ h _ _ _ _ => exact h
  | dividing _ _ δ _ b eq =>
    rw [eq]
    intro a h
    refine ⟨big a (fun j => (h j).1),Quotient.sound ?_⟩
    have rel := δ.stable (fun j => Quotient.exact (show classMap δ (a j) = classMap δ b from (h j).2))
    exact hw.2.1 b ▸ rel

theorem Strong.closed {U : Set A} (hw : WNU w) (path : Strong w U) : Closed w U := by
  induction path with
  | refl => exact fun _ _ => trivial
  | tail _ cut ih => exact cut.closed hw ih

/-- The two tests on one actual coordinate image used by the CSP proof. -/
structure ReachableTests (w : (Fin s → A) → A) (B H : Set A) : Prop where
  divisor : ∀ δ : Congruence w, Divides w B δ →
    (classMap δ '' H).Subsingleton ∨ classMap δ '' H = classMap δ '' B
  intermediate : ∀ C : Set A, CommonCore w C B → C.Nonempty → (C ∩ H).Nonempty

def StrongImageTests : Prop :=
  ∀ {I : Type} [Finite I] {E : I → Type} [∀ i, Finite (E i)] {s : ℕ} (v : Operation E (Fin s)),
    (∀ i, WNU (v i)) → (∀ i, Special.IsSpecial (v i)) → ∀ R : Set (Assign E),
    GloballyClosed v R → (∀ i b, ∃ a ∈ R, a i = b) →
    ∀ U : Restriction E, (∀ i, Strong (v i) (U i)) → ∀ j,
      let S := (fun a : Assign E => a j) '' {a | a ∈ R ∧ Inside U a}
      S.Nonempty → ReachableTests (v j) (U j) S

/-- Nested-subuniverse cases (d) and (s) of Zhuk's Lemma 78. Only the
case where H is already contained in B is used. -/
structure StrongIntersections : Prop where
  divisor : ∀ {A : Type} [Finite A] {s : ℕ} {w : (Fin s → A) → A}, WNU w → Special.IsSpecial w →
    ∀ {B H : Set A}, Strong w B → Strong w H → H ⊆ B → H.Nonempty → ∀ δ : Congruence w,
      Divides w B δ → (classMap δ '' H).Subsingleton ∨ classMap δ '' H = classMap δ '' B
  intermediate : ∀ {A : Type} [Finite A] {s : ℕ} {w : (Fin s → A) → A}, WNU w → Special.IsSpecial w →
    ∀ {B H C : Set A}, Strong w B → Strong w H → H ⊆ B → H.Nonempty →
      CommonCore w C B → C.Nonempty → (C ∩ H).Nonempty

variable {op : Operation D (Fin s)} {P : Instance X D} (c : P.C) (i : P.scope c)
  [DecidableEq (P.scope c)] (L : DifferenceLayer (op i.val))

private def twice (D : X → Type) : X ⊕ X → Type
  | .inl x => D x
  | .inr x => D x

private def dup {F : (x : X) → Type} (a b : (x : X) → F x) : (j : X ⊕ X) → twice F j
  | .inl x => a x
  | .inr x => b x

/-- Realize the coupled spectrum as one coordinate of a genuinely
subdirect compatible relation. Diagonal genuine solutions witness
subdirectness at every position on both copies. -/
theorem spectrumTests [Finite X] [∀ x, Finite (D x)] (projection : StrongImageTests)
    (hw : ∀ x, WNU (op x)) (sp : ∀ x, Special.IsSpecial (op x)) (poly : Preserves P op)
    (full : SolutionSubdirect P) {W U : Restriction D} (left : ∀ x, Strong (op x) (W x))
    (right : ∀ x, Strong (op x) (U x)) (y : X) (live : (spectrum c i L W U y id).Nonempty) :
    ReachableTests (op y) (W y) (spectrum c i L W U y id) := by
  let F := twice D
  let inst (j : X ⊕ X) : Finite (F j) := by cases j <;> exact inferInstanceAs (Finite (D _))
  let v : Operation F (Fin s) := fun j => match j with | .inl x => op x | .inr x => op x
  let mask : Restriction F := fun j => match j with | .inl x => W x | .inr x => U x
  let encode (p : WitnessPair D i.val) := dup p.whole p.loose
  let R : Set (Assign F) := encode '' {p | Joined c i L p}
  have stable : GloballyClosed v R := by
    intro a h
    choose p hp eq using h
    refine ⟨WitnessPair.mix op p,joinedMix c i L poly _ hp,?_⟩
    funext j
    cases j with
    | inl x => exact congrArg (op x) (funext fun k => congrFun (eq k) (.inl x))
    | inr x => exact congrArg (op x) (funext fun k => congrFun (eq k) (.inr x))
  have diag (a : Assign D) (sol : a ∈ P.Sol) : dup a a ∈ R := by
    refine ⟨⟨a,a,a i.val⟩,⟨sol,⟨fun d _ => sol d,?_⟩,L.upper.refl _,L.lower.refl _⟩,rfl⟩
    simpa [proj] using sol c
  have onto (j : X ⊕ X) (b : F j) : ∃ a ∈ R, a j = b := by
    cases j with
    | inl x => obtain ⟨a,h,e⟩ := full x b; exact ⟨_,diag a h,e⟩
    | inr x => obtain ⟨a,h,e⟩ := full x b; exact ⟨_,diag a h,e⟩
  have reduced (j : X ⊕ X) : Strong (v j) (mask j) := by
    cases j with | inl x => exact left x | inr x => exact right x
  have eq : (fun a : Assign F => a (.inl y)) '' {a | a ∈ R ∧ Inside mask a} =
      spectrum c i L W U y id := by
    ext b; constructor
    · rintro ⟨a,⟨⟨p,h,rfl⟩,bound⟩,rfl⟩
      exact ⟨p,⟨⟨h,fun x => bound (.inl x)⟩,fun x => bound (.inr x)⟩,rfl⟩
    · rintro ⟨p,⟨⟨h,hW⟩,hU⟩,rfl⟩
      exact ⟨encode p,⟨⟨p,h,rfl⟩,fun j => by cases j with | inl x => exact hW x | inr x => exact hU x⟩,rfl⟩
  have result := projection v (fun j => by cases j <;> exact hw _) (fun j => by cases j <;> exact sp _)
    R stable onto mask reduced (.inl y)
  exact eq ▸ result (eq.symm ▸ live)

end
end Question13.Geometry.LinearDescent

