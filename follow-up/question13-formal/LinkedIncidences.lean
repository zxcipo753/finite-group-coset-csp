import RectangularBridge

/-! Paths in a linked, algebraically connected subsystem give a full-trace
self-bridge at every incidence. The only matrix information used of a
critical relation is an essential tuple and rectangularity. -/
namespace Question13.Geometry
open Coh Paths Descent
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D}

def appendPattern {x y : X} (p : Pattern P x y) {z : X} (q : Pattern P y z) : Pattern P x z := by
  induction q with
  | nil => exact p
  | snoc _ c h j ih => exact .snoc ih c h j

theorem dividePattern {x y z : X} (p : Pattern P x y) (q : Pattern P y z) {a : D x} {b : D z}
    (h : Realizes (appendPattern p q) a b) : ∃ v, Realizes p a v ∧ Realizes q v b := by
  induction q with
  | nil => exact ⟨b,h,rfl⟩
  | snoc path c _ _ ih =>
    obtain ⟨t,ht,h₁,h₂⟩ := h
    obtain ⟨v,pre,post⟩ := ih h₁
    exact ⟨v,pre,t,ht,post,h₂⟩

abbrev At (P : Instance X D) (x : X) := {c : P.C // x ∈ P.scope c}
abbrev Node (P : Instance X D) := Sigma (At P)
abbrev node (P : Instance X D) (c : P.C) (i : P.scope c) : Node P := ⟨i.1,⟨c,i.2⟩⟩

variable {s : ℕ} {w : Operation D (Fin s)}
def Adjacent (δ : ∀ i : Node P, Congruence (w i.1)) (c d : P.C) : Prop :=
  ∃ (x : X) (hc : x ∈ P.scope c) (hd : x ∈ P.scope d),
    ∃ B : Bridge (δ ⟨x,⟨c,hc⟩⟩) (δ ⟨x,⟨d,hd⟩⟩), ∀ a, B.trace a a

structure ConnectedForks (P : Instance X D) [DecidableEq X] (w : Operation D (Fin s)) where
  δ : ∀ i : Node P, Congruence (w i.1)
  fork : ∀ (c : P.C) (i : P.scope c) a b, (δ (node P c i)).r a b ↔ Fork (P.rel c) i a b
  rect : ∀ (c : P.C) (i : P.scope c), Rectangular (P.rel c) i
  irreducible : ∀ i, IrreducibleFork (δ i)
  connected : ∀ c d, Relation.ReflTransGen (Adjacent δ) c d

namespace ConnectedForks
variable [DecidableEq X] (H : ConnectedForks P w)

private theorem strict (needed : ∀ c, EssentialTuple (P.rel c)) (i : Node P) :
    ∃ a b, ¬ (H.δ i).r a b := by
  obtain ⟨x,c,hx⟩ := i
  let j : P.scope c := ⟨x,hx⟩
  obtain ⟨a,no,rep⟩ := needed c
  obtain ⟨t,ht,off⟩ := rep j
  refine ⟨t j,a j,fun h => ?_⟩
  obtain ⟨u,hu,v,hv,eu,ev,e⟩ := (H.fork c j _ _).mp h
  have ok := H.rect c j t ht u hu v hv eu.symm e
  have same : Function.update t j (v j) = a := by
    funext k
    by_cases p : k = j
    · subst k; simpa using ev
    · simpa [Function.update_of_ne p] using off k p
  exact no (same ▸ ok)

private theorem acrossAtom (poly : Preserves P w) (sd : SubdirectAtoms P)
    (needed : ∀ c, EssentialTuple (P.rel c)) (c : P.C) (i j : P.scope c) :
    ∃ T : Bridge (H.δ (node P c i)) (H.δ (node P c j)), ∀ t ∈ P.rel c, T.trace (t i) (t j) := by
  by_cases e : i = j
  · subst j
    exact ⟨Bridge.ident _ (H.strict needed _),fun t _ =>
      ⟨(H.δ (node P c i)).refl (t i),(H.δ (node P c i)).refl (t i)⟩⟩
  · exact bridgeAcross (P.rel c) (fun i : P.scope c => w i.1) (fun j => H.δ (node P c j))
      (H.rect c) (H.fork c) (poly c) (sd c) (needed c) i j e

private def Between (i j : Node P) : Prop :=
  ∃ T : Bridge (H.δ i) (H.δ j), ∃ p : Pattern P i.1 j.1, ∀ a b, Realizes p a b → T.trace a b

private theorem thenBetween {i j k : Node P} (first : H.Between i j) (second : H.Between j k) :
    H.Between i k := by
  obtain ⟨B,p,h⟩ := first
  obtain ⟨C,q,g⟩ := second
  refine ⟨B.comp C (H.irreducible j),appendPattern p q,fun a b r => ?_⟩
  obtain ⟨z,hz,gz⟩ := dividePattern p q r
  exact B.joinTrace C _ (h _ _ hz) (g _ _ gz)

private theorem within (poly : Preserves P w) (sd : SubdirectAtoms P)
    (needed : ∀ c, EssentialTuple (P.rel c)) (c : P.C) (i j : P.scope c) :
    H.Between (node P c i) (node P c j) := by
  obtain ⟨T,h⟩ := H.acrossAtom poly sd needed c i j
  refine ⟨T,.snoc .nil c i.2 j.2,?_⟩
  rintro a b ⟨t,ht,pre,post⟩
  change a = t i at pre
  exact pre ▸ post ▸ h t ht

private theorem swap (poly : Preserves P w) (sd : SubdirectAtoms P)
    (needed : ∀ c, EssentialTuple (P.rel c)) (cycles : ClosedPaths P) (x : X) (i j : At P x) :
    ∃ T : Bridge (H.δ ⟨x,i⟩) (H.δ ⟨x,j⟩), ∀ a, T.trace a a := by
  let start : Node P := ⟨x,i⟩
  have reach (c : P.C) (path : Relation.ReflTransGen (Adjacent H.δ) i.1 c) :
      ∀ z : P.scope c, H.Between start (node P c z) := by
    induction path with
    | refl => exact H.within poly sd needed i.1 ⟨x,i.2⟩
    | @tail d e _ edge ih =>
      obtain ⟨y,hd,he,B,reflB⟩ := edge
      have mid : H.Between (node P d ⟨y,hd⟩) (node P e ⟨y,he⟩) :=
        ⟨B,.nil,fun a b h => (show a = b from h) ▸ reflB a⟩
      exact fun z => H.thenBetween (H.thenBetween (ih ⟨y,hd⟩) mid) (H.within poly sd needed e ⟨y,he⟩ z)
  obtain ⟨T,p,h⟩ := reach j.1 (H.connected i.1 j.1) ⟨x,j.2⟩
  exact ⟨T,fun a => h a a (cycles x a p)⟩

private theorem forPattern (poly : Preserves P w) (sd : SubdirectAtoms P)
    (needed : ∀ c, EssentialTuple (P.rel c)) (cycles : ClosedPaths P)
    {x y : X} (p : Pattern P x y) (i : At P x) (j : At P y) :
    ∃ T : Bridge (H.δ ⟨x,i⟩) (H.δ ⟨y,j⟩), ∀ a b, Realizes p a b → T.trace a b := by
  induction p with
  | nil =>
    obtain ⟨T,tr⟩ := H.swap poly sd needed cycles x i j
    exact ⟨T,fun a b h => (show a = b from h) ▸ tr a⟩
  | @snoc y z pre c hy hz ih =>
    obtain ⟨A,pathA⟩ := ih ⟨c,hy⟩
    obtain ⟨B,atomB⟩ := H.acrossAtom poly sd needed c ⟨y,hy⟩ ⟨z,hz⟩
    obtain ⟨C,swapC⟩ := H.swap poly sd needed cycles z ⟨c,hz⟩ j
    let AB := A.comp B (H.irreducible _)
    refine ⟨AB.comp C (H.irreducible _),?_⟩
    rintro a b ⟨t,ht,walk,e⟩
    subst b
    exact AB.joinTrace C _ (A.joinTrace B _ (pathA _ _ walk) (atomB t ht)) (swapC _)

/-- Linkedness is needed only at the variable of the incidence in question. -/
theorem properTrace [∀ x, Finite (D x)] (poly : Preserves P w) (sd : SubdirectAtoms P)
    (needed : ∀ c, EssentialTuple (P.rel c)) (cycles : ClosedPaths P) (i : Node P)
    (linked : ∀ a b : D i.1, ∃ p : Pattern P i.1 i.1, Realizes p a b) :
    Nonempty (ProperTrace (w i.1) (H.δ i)) := by
  apply Bridge.collect (H.δ i) (H.irreducible i) (H.strict needed i)
  intro a b
  obtain ⟨p,walk⟩ := linked a b
  obtain ⟨T,h⟩ := H.forPattern poly sd needed cycles p i.2 i.2
  exact ⟨T,fun z => h z z (cycles i.1 z p),h a b walk⟩
end ConnectedForks
end
end Question13.Geometry
