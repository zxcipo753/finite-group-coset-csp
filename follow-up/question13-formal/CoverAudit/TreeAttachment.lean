import CoverAudit.TreeInstance

/-! Attach one common restriction tree at each variable of an expanded
cover, as in the construction of ⊥(J) in the proof of Zhuk's Theorem 41.
All restrictions are imposed on the very same expanded instance. -/
namespace Question13.Geometry.TreeReduction
open Coh
noncomputable section
variable {X Y Z : Type} {D : X → Type} {P : Instance X D}

private structure Piece (Z : Type) (E : Z → Type) where
  V : Type
  emb : V → Z
  inst : Instance V (E ∘ emb)

namespace Piece
variable {E : Z → Type} {I : Type} [Finite I]

private def unionScope (F : I → Piece Z E) (i : I) (c : (F i).inst.C) : Finset Z := by
  classical exact ((F i).inst.scope c).image (F i).emb

private def slot (F : I → Piece Z E) (i : I) (c : (F i).inst.C) (j : (F i).inst.scope c) :
    unionScope F i c := by
  classical exact ⟨(F i).emb j.1,Finset.mem_image.mpr ⟨j.1,j.2,rfl⟩⟩

omit [Finite I] in
private theorem onto (F : I → Piece Z E) (i : I) (c : (F i).inst.C) :
    Function.Surjective (slot F i c) := by
  classical
  intro v
  obtain ⟨j,h,e⟩ := Finset.mem_image.mp v.2
  exact ⟨⟨j,h⟩,Subtype.ext e⟩

private def combine (F : I → Piece Z E) : Instance Z E where
  C := (i : I) × (F i).inst.C
  scope c := unionScope F c.1 c.2
  rel c := {a | (fun j => a (slot F c.1 c.2 j)) ∈ (F c.1).inst.rel c.2}

private theorem solutions (F : I → Piece Z E) (v : (z : Z) → E z) :
    v ∈ (combine F).Sol ↔ ∀ i, (fun x => v ((F i).emb x)) ∈ (F i).inst.Sol :=
  ⟨fun h i c => h ⟨i,c⟩,fun h c => h c.1 c.2⟩

private theorem expanded {p : Z → X} (F : I → Piece Z (D ∘ p))
    (H : ∀ i, ExpandedAtoms P (p ∘ (F i).emb) (F i).inst) :
    ExpandedAtoms P p (combine F) := by
  rintro ⟨i,c⟩
  rcases H i c with ⟨same,diag⟩ | ⟨d,inc,weak⟩
  · refine Or.inl ⟨?_,fun f => diag f⟩
    intro u v
    obtain ⟨j,rfl⟩ := onto F i c u
    obtain ⟨k,rfl⟩ := onto F i c v
    exact same j k
  · have mem (v : unionScope F i c) : p v.1 ∈ P.scope d := by
      obtain ⟨k,rfl⟩ := onto F i c v
      exact inc k
    exact Or.inr ⟨d,mem,fun t ht => weak t ht⟩
end Piece

namespace Attachment
variable {p : Y → X} (Q : (y : Y) → Query P (p y))

abbrev Vertex := (z : X) × ({y : Y // p y = z} ⊕ ((y : Y) × (Q y).V z))
abbrev parent (v : Vertex Q) : X := v.1
def base (y : Y) : Vertex Q := ⟨p y,.inl ⟨y,rfl⟩⟩

private def extend (y : Y) (v : (Q y).Vertex) : Vertex Q :=
  ⟨v.1, match v.2 with
    | .inl e => .inl ⟨y,e.down⟩
    | .inr b => .inr ⟨y,b⟩⟩

private def pieces (J : Instance Y (D ∘ p)) : Option Y → Piece (Vertex Q) (D ∘ parent Q)
  | none => ⟨Y,base Q,J⟩
  | some y => ⟨(Q y).Vertex,extend Q y,(Q y).toInstance⟩

def instanceOf [Finite Y] (J : Instance Y (D ∘ p)) : Instance (Vertex Q) (D ∘ parent Q) :=
  Piece.combine (pieces Q J)

theorem expanded [Finite Y] (J : Instance Y (D ∘ p)) (h : ExpandedAtoms P p J) :
    ExpandedAtoms P (parent Q) (instanceOf Q J) := by
  apply Piece.expanded
  intro i
  cases i with
  | none => exact h
  | some y => exact (Q y).expanded

private theorem solution_iff [Finite Y] (J : Instance Y (D ∘ p))
    (v : (z : Vertex Q) → D z.1) :
    v ∈ (instanceOf Q J).Sol ↔ (fun y => v (base Q y)) ∈ J.Sol ∧
      ∀ y, (fun b => v (extend Q y b)) ∈ (Q y).toInstance.Sol := by
  constructor
  · intro h
    have H := (Piece.solutions (pieces Q J) v).mp h
    exact ⟨H none,fun y => H (some y)⟩
  · rintro ⟨hbase,hchild⟩
    apply (Piece.solutions (pieces Q J) v).mpr
    rintro (_ | y)
    · exact hbase
    · exact hchild y

/-- Every prescribed assignment on the old variables lifts exactly when
each attached tree has a legal extension with that prescribed root. -/
theorem lifts [Finite Y] (J : Instance Y (D ∘ p)) (U : Domains D) (a : (y : Y) → D (p y)) :
    (a ∈ J.Sol ∧ ∀ y, (Q y).acceptsRoot U (a y)) ↔
      ∃ v ∈ (instanceOf Q J).Sol, (∀ y, v (base Q y) = a y) ∧
        ∀ z : Vertex Q, v z ∈ U z.1 := by
  constructor
  · rintro ⟨ha,h⟩
    choose s rows roots inside using fun y => ((Q y).root_projection U (a y)).mp (h y)
    let v (w : Vertex Q) : D w.1 := match w.2 with
      | .inl ⟨y,e⟩ => e ▸ a y
      | .inr ⟨y,b⟩ => s y ⟨w.1,.inr b⟩
    have baseEq (y : Y) : v (base Q y) = a y := rfl
    have childEq (y : Y) (z : (Q y).Vertex) : v (extend Q y z) = s y z := by
      obtain ⟨t,w⟩ := z
      cases w with
      | inl e => obtain ⟨rfl⟩ := e; exact (roots y).symm
      | inr => rfl
    refine ⟨v,(solution_iff Q J v).mpr ⟨ha,fun y =>
      (congrArg (· ∈ (Q y).toInstance.Sol) (funext (childEq y))).mpr (rows y)⟩,baseEq,?_⟩
    rintro ⟨t,w⟩
    cases w with
    | inl e => obtain ⟨y,rfl⟩ := e; exact (h y).1
    | inr b => obtain ⟨y,b⟩ := b; exact inside y ⟨t,.inr b⟩
  · rintro ⟨v,h,e,hU⟩
    obtain ⟨ha,rows⟩ := (solution_iff Q J v).mp h
    refine ⟨(funext e) ▸ ha,fun y => ((Q y).root_projection U (a y)).mpr ?_⟩
    exact ⟨fun b => v (extend Q y b),rows y,e y,fun b => hU (extend Q y b)⟩
end Attachment

/-- One finite expanded cover simultaneously represents restriction of an
arbitrary expanded covering to every greatest one-consistent reduction.
The equivalence preserves the whole assignment on its old variables. -/
theorem attachUniversalTrees [Finite X] [DecidableEq X] [∀ x, Finite (D x)] [Finite Y]
    (P : Instance X D) (p : Y → X) (J : Instance Y (D ∘ p)) (hJ : ExpandedAtoms P p J) :
    ∃ T : (y : Y) → Tree P (p y), let Q := fun y => Query.compile (T y)
      Finite (Attachment.Vertex Q) ∧ ExpandedAtoms P (Attachment.parent Q) (Attachment.instanceOf Q J) ∧
      ∀ (U : Domains D) (a : (y : Y) → D (p y)),
        (a ∈ J.Sol ∧ ∀ y, a y ∈ Hull P U (p y)) ↔
          ∃ v ∈ (Attachment.instanceOf Q J).Sol, (∀ y, v (Attachment.base Q y) = a y) ∧
            ∀ z : Attachment.Vertex Q, v z ∈ U z.1 := by
  choose T h using fun y => treeForAllDomains P (p y)
  let Q := fun y => Query.compile (T y)
  refine ⟨T, inferInstance, Attachment.expanded Q J hJ, fun U a => ?_⟩
  have H (y : Y) : (Q y).acceptsRoot U (a y) ↔ a y ∈ Hull P U (p y) :=
    (Query.accepts_compile (T y) U (a y)).trans ((h y U).1 (a y))
  exact (and_congr_right fun _ => forall_congr' fun y => (H y).symm).trans
    (Attachment.lifts Q J U a)

end
end Question13.Geometry.TreeReduction
