import CoverAudit.PrimeBridgeSeparation

/-! Carry a prime-valued observation through the maximal one-consistent
hull of a noncentral dividing class. The tagged relation may have any
arity. Each hull restriction is represented by its own finite tree. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s p : ℕ}
  [Fact p.Prime] {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem copyTest {x : X} (eq : x = z) (a : D x) (b : D z) :
    (copyDivisor eq δ).r a (eq.symm ▸ b) ↔ δ.r b (eq ▸ a) := by subst x; exact ⟨δ.symm,δ.symm⟩

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem copySeparation {x : X} (e : x = z) (none : ¬ AmbientPrime (w z) δ)
    (arity : (s : ZMod p) = 1) :
    ¬ ∃ T : Bridge (copyDivisor e δ) (Congruence.equality (primeSum p s)), BridgeEndpoints T := by
  cases e
  rintro ⟨T,_⟩
  exact none ⟨p,Fact.out,arity,⟨labelsFromPrimeBridge T⟩⟩

theorem primeFibreInUnlabelledHull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (one : OneConsistent P U) (strong : ∀ x, Strong (w x) (U x))
    (d : Divides (w z) (U z) δ) (unlabelled : ¬ AmbientPrime (w z) δ)
    (b : D z) (arity : (s : ZMod p) = 1) (R : Assign D → ZMod p → Prop)
    (closed : ∀ (f : Fin s → Assign D) (k : Fin s → ZMod p), (∀ i, R (f i) (k i)) →
      R (fun x => w x (fun i => f i x)) (∑ i, k i))
    (sdZero : ∀ x a, ∃ f, R f 0 ∧ f x = a) (range : ∀ k, ∃ f, R f k)
    (left : ∃ f k, R f k ∧ Inside (Hull P (inClass z δ.toSetoid U b)) f)
    (right : ∃ f, R f 0 ∧ Inside U f) :
    ∃ f, R f 0 ∧ Inside (Hull P (inClass z δ.toSetoid U b)) f := by
  classical
  choose tree cert using fun x => treeForAllDomains P x
  let Q (x : X) := Query.compile (tree x)
  let Y := (x : X) × (Q x).Vertex
  let parent (j : Y) := j.2.1
  let S := Option Y
  let E : S → Type | none => ZMod p | some y => D (parent y)
  let ops : Operation E (Fin s) | none => primeSum p s | some y => w (parent y)
  let box : Restriction E | none => Set.univ | some y => U (parent y)
  let finY : Fintype Y := Fintype.ofFinite ((x : X) × (Q x).Vertex)
  let fin (j : S) : Finite (E j) := by cases j with
    | none => exact inferInstanceAs (Finite (ZMod p))
    | some y => exact inferInstanceAs (Finite (D (parent y)))
  let read (t : Assign E) (x : X) := t (some ⟨x,(Q x).root⟩)
  let part (t : Assign E) (x : X) (u : (Q x).Vertex) := t (some ⟨x,u⟩)
  let pack (f : ∀ x, Assign (D ∘ (Q x).parent)) (k : ZMod p) : Assign E
    | none => k | some y => f y.1 y.2
  let rows : Set (Assign E) := {t | R (read t) (t none) ∧ ∀ x, part t x ∈ (Q x).toInstance.Sol}
  have stable : GloballyClosed ops rows := by
    intro t good
    refine ⟨closed _ _ (fun i => (good i).1),fun x c => ?_⟩
    exact poly ((Q x).source c) _ (fun i => (good i).2 x c)
  have build (f : ∀ x, Assign (D ∘ (Q x).parent)) (a : Assign D) (k : ZMod p)
      (fit : ∀ x, f x ∈ (Q x).toInstance.Sol) (roots : ∀ x, f x (Q x).root = a x)
      (hit : R a k) : pack f k ∈ rows := ⟨(congrArg (R · k) (funext roots)).mpr hit,fit⟩
  have onto (j : S) (a : E j) : ∃ t ∈ rows, t j = a := by
    cases j with
    | none =>
      obtain ⟨f,hit⟩ := range a
      choose u ok eq using fun x => fullTreeRoot P sd (tree x) (f x)
      exact ⟨_,build u f a ok eq hit,rfl⟩
    | some y =>
      obtain ⟨x,j⟩ := y
      obtain ⟨g,hg,atJ⟩ := Query.fullTreeVertex sd (tree x) j a
      obtain ⟨f,hit,atRoot⟩ := sdZero x (g (Q x).root)
      choose u ok eq using fun i => fullTreeRoot P sd (tree i) (f i)
      let t : ∀ i, Assign (D ∘ (Q i).parent) := Function.update u x g
      have tx : t x = g := Function.update_self ..
      have fits (i : X) : t i ∈ (Q i).toInstance.Sol ∧ t i (Q i).root = f i := by
        by_cases e : i = x
        · subst i; rw [tx]; exact ⟨hg,atRoot.symm⟩
        · rw [show t i = u i from Function.update_of_ne e ..]; exact ⟨ok i,eq i⟩
      exact ⟨_,build t f 0 (fun i => (fits i).1) (fun i => (fits i).2) hit,(congrFun tx j).trans atJ⟩
  have liftHull (V : Restriction D) (f : Assign D) (k : ZMod p) (hit : R f k) (inH : Inside (Hull P V) f) :
      ∃ t ∈ rows, t none = k ∧ ∀ y : Y, t (some y) ∈ V (parent y) := by
    choose u ok roots legal using fun x => ((Q x).root_projection V (f x)).mp
      ((Query.accepts_compile (tree x) V (f x)).mpr ((cert x V).1 (f x) |>.mpr (inH x)))
    exact ⟨_,build u f k ok roots hit,rfl,fun y => legal y.1 y.2⟩
  let V := inClass z δ.toSetoid U b
  obtain ⟨l,k,lk,lh⟩ := left
  obtain ⟨t,ht,_,tv⟩ := liftHull V l k lk lh
  obtain ⟨r,rh,ru⟩ := right
  obtain ⟨u,hu,zero,uu⟩ := liftHull U r 0 rh (fun x => le_hull_of_consistent le_rfl one x (ru x))
  let J := Option {y : Y // parent y = z}
  let port : J → S | none => none | some y => some y.val
  let θ : ∀ i : J, Congruence (ops (port i)) | none => Congruence.equality _ | some y => copyDivisor (w := w) y.property δ
  let target : ∀ i : J, E (port i) | none => 0 | some y => (show D (parent y.val) from y.property.symm ▸ b)
  obtain ⟨w0,s0⟩ := primeSumLaws (hw z).1 arity
  have wn (j : S) : WNU (ops j) := by cases j with | none => exact w0 | some y => exact hw _
  have spec (j : S) : Special.IsSpecial (ops j) := by cases j with | none => exact s0 | some y => exact sp _
  have prior (j : S) : Strong (ops j) (box j) := by cases j with | none => exact .refl | some y => exact strong _
  have div (j : J) : Divides (ops (port j)) (box (port j)) (θ j) := by cases j with
    | none => exact primeSumDivisor (hw z).1 arity
    | some y => exact copyDivides (w := w) (U := U) y.property d
  obtain ⟨h,ok,inside,pins⟩ := jointSeparatedPins (none : S) wn spec rows stable onto box prior port θ div target
    (fun j => j.isSome = true)
    (by rintro (_ | i) hit j skip
        · cases hit
        · cases j with
          | none => exact copySeparation (w := w) i.property unlabelled arity
          | some j => exact (skip rfl).elim)
    (by refine ⟨t,ht,?_,?_⟩
        · rintro (_ | y); exacts [trivial,(tv y).1]
        · rintro (_ | i) hit
          · cases hit
          · exact (copyTest (w := w) (δ := δ) i.property _ _).mpr ((tv i.val).2 i.property))
    (by refine ⟨u,hu,?_,?_⟩
        · rintro (_ | y); exacts [trivial,uu y]
        · rintro (_ | i) skip; exacts [zero,(skip rfl).elim])
  have bounds (y : Y) : h (some y) ∈ V (parent y) := by
    refine ⟨inside (some y),fun e => ?_⟩
    exact (copyTest (w := w) (δ := δ) e _ _).mp (pins (some ⟨y,e⟩))
  refine ⟨read h,(congrArg (R (read h)) (show h none = 0 from pins none)).mp ok.1,fun x => ?_⟩
  apply ((cert x V).1 _).mp
  apply (Query.accepts_compile (tree x) V _).mp
  exact ((Q x).root_projection V _).mpr ⟨part h x,ok.2 x,rfl,fun y => bounds ⟨x,y⟩⟩

theorem primeFibreInNoncentralHull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (one : OneConsistent P U) (strong : ∀ x, Strong (w x) (U x))
    (d : Divides (w z) (U z) δ) (nc : ¬ BlockCentral (w z) (U z) ((strong z).closed (hw z)) δ)
    (b : D z) (arity : (s : ZMod p) = 1) (R : Assign D → ZMod p → Prop)
    (closed : ∀ (f : Fin s → Assign D) (k : Fin s → ZMod p), (∀ i, R (f i) (k i)) →
      R (fun x => w x (fun i => f i x)) (∑ i, k i))
    (sdZero : ∀ x a, ∃ f, R f 0 ∧ f x = a) (range : ∀ k, ∃ f, R f k)
    (left : ∃ f k, R f k ∧ Inside (Hull P (inClass z δ.toSetoid U b)) f)
    (right : ∃ f, R f 0 ∧ Inside U f) :
    ∃ f, R f 0 ∧ Inside (Hull P (inClass z δ.toSetoid U b)) f :=
  primeFibreInUnlabelledHull hw sp poly sd one strong d (fun label => nc (centralOfAmbientPrime _ d label))
    b arity R closed sdZero range left right

end
end Question13.Geometry.LinearDescent.Fibres
