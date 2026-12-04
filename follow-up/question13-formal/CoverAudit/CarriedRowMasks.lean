import CoverAudit.LastMarkedPin

/-! Projection of a feasible row preserves class descriptions with
paths in the bridge traces. A nonconstant output class is separated
from a feasible wrong output by one indispensable input pin. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction Paths
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {z : X} {δ : Congruence (w z)}

def CarriedMask (P : Instance X D) (δ : Congruence (w z)) {x : X} (U V : Set (D x)) (a : D x) : Prop :=
  ∃ G : Set (Congruence (w x)), (∀ γ ∈ G, Divides (w x) U γ ∧ CarriesPath P δ γ) ∧ V = markedClass U G a

theorem carriedRowProjection [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) {U : Restriction D} (strong : ∀ x, Strong (w x) (U x))
    (free : ∀ x, Free (w x) (U x)) (one : OneConsistent P U) (c : P.C) (i : P.scope c)
    {V : (k : P.scope c) → Set (D k.val)} {a : Local D (P.scope c)} (row : a ∈ P.rel c)
    (au : ∀ j, a j ∈ U j.val) (masks : ∀ j : P.scope c, CarriedMask P δ (U j.val) (V j) (a j)) :
    CarriedMask P δ (U i.val) ((fun t => t i) '' {t | t ∈ P.rel c ∧ ∀ j, t j ∈ V j}) (a i) := by
  classical
  let op (j : P.scope c) := w j.val
  let W (j : P.scope c) := U j.val
  choose G data desc using masks
  have eqV : V = classBox (w := op) W G a := funext desc
  obtain ⟨L,div,shape⟩ := rowDivisorProjection (w := op) (fun j => hw j.val) (fun j => sp j.val)
    (P.rel c) (poly c) (sd c) (U := W) (V := V) (fun j => strong j.val) i (free i.val) (one c i) row au
    (fun j => ⟨G j,fun η q => (data j η q).1,desc j⟩)
  let needed (γ : Congruence (w i.val)) := ∃ b ∈ U i.val, ¬ γ.r b (a i)
  let out := {γ | γ ∈ L ∧ needed γ}
  refine ⟨out,fun γ m => ⟨div γ m.1,?_⟩,?_⟩
  · obtain ⟨v,hv,apart⟩ := m.2
    let wrong := {t : Local D (P.scope c) | t ∈ P.rel c ∧ γ.r (t i) v}
    obtain ⟨r,ok,atI,inside⟩ := one c i v hv
    have live : ∃ t ∈ wrong, Inside W t := ⟨r,⟨ok,atI ▸ γ.refl _⟩,inside⟩
    have dead : ¬ ∃ t ∈ wrong, Inside (classBox (w := op) W G a) t := by
      rintro ⟨t,⟨legal,bad⟩,inV⟩
      have q : t i ∈ markedClass (U i.val) L (a i) := shape ▸
        (show t i ∈ (fun t => t i) '' {t | t ∈ P.rel c ∧ ∀ j, t j ∈ V j} from ⟨t,⟨legal,eqV ▸ inV⟩,rfl⟩)
      exact apart (γ.trans (γ.symm bad) (q.2 γ m.1))
    obtain ⟨j,η,B,mem,below,bs,e,all,⟨f,⟨fh,atWrong⟩,inB⟩,stop⟩ := lastMarkedPin (w := op)
      (fun j => hw j.val) (fun j => sp j.val) (fun j => strong j.val) G (fun j η q => (data j η q).1)
      a au wrong live dead
    have mark : Inside (classBox (w := op) W G a) a := fun l => ⟨au l,fun κ _ => κ.refl _⟩
    have aa := insideFibre.mp (fun k => all k (mark k))
    have di := dividesOnStrongSubset (hw i.val) (sp i.val) (strong i.val) (bs i) (below i) ⟨_,inB i⟩ (div γ m.1)
    obtain ⟨T,trace⟩ := twoDividingPins (w := op) (fun k => hw k.val) (fun k => sp k.val) (P.rel c) (poly c)
      (sd c) B bs j i η γ e di (a j) v ⟨a,row,aa.1,η.refl _⟩ ⟨f,fh,inB,atWrong⟩
      (fun f hf bounds atJ hit => stop ⟨f,⟨hf,hit⟩,insideFibre.mpr ⟨bounds,atJ⟩⟩)
    apply (data j η mem).2.trans e.irreducible
    refine ⟨T,.snoc .nil c j.property i.property,?_⟩
    rintro l r ⟨t,ht,left,right⟩
    apply (trace l r).mpr
    exact ⟨t,ht,(show l=t j from left) ▸ η.refl _,right ▸ γ.refl _⟩
  · refine shape.trans (Set.ext (fun b => ?_))
    constructor
    · exact fun h => ⟨h.1,fun γ m => h.2 γ m.1⟩
    · rintro ⟨inside,pins⟩
      refine ⟨inside,fun γ m => ?_⟩
      by_contra off
      exact off (pins γ ⟨m,b,inside,off⟩)

end
end Question13.Geometry.LinearDescent.Fibres
