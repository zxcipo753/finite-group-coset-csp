import LinkedIncidences
import CrucialCoverLinked

/-! Link the original fixed-template theorem to the full-domain case of
Zhuk's expanded-cover existence theorem. The structural input supplies a
crucial expanded covering and a linked connected subsystem missing a value.
It supplies no bridge for a prescribed path, defect table, or centralizer. -/
namespace Question13.Geometry
open Coh Descent Paths Relational
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ}

def ExpandedAtoms (P : Instance X D) (p : Y → X) (J : Instance Y (D ∘ p)) : Prop :=
  ∀ c : J.C,
    ((∀ i j : J.scope c, p i.1 = p j.1) ∧
      ∀ f : Assign D, proj (J.scope c) (fun y => f (p y)) ∈ J.rel c) ∨
    ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
      ∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c

def subsystem {V : Y → Type} (J : Instance Y V) (S : Set J.C) : Instance Y V where
  C := S
  scope c := J.scope c.1
  rel c := J.rel c.1

private def emptyPath {P : Instance X D} {x y : X} (e : x = y) : Pattern P x y := e ▸ Pattern.nil

private theorem sameEndpoint {P : Instance X D} {x y : X} (e : x = y) (f : Assign D)
    {a : D x} {b : D y} (start : f x = a) (h : Realizes (emptyPath (P := P) e) a b) :
    f y = b := by
  subst y
  exact start.trans h

private theorem edgeLift [DecidableEq X] {P : Instance X D} {p : Y → X} {J : Instance Y (D ∘ p)}
    (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x)) (c : J.C) (i j : J.scope c) :
    ∃ q : Pattern P (p i.1) (p j.1), ∀ a b, Realizes q a b →
      ∃ t ∈ J.rel c, t i = a ∧ t j = b := by
  classical
  rcases exp c with ⟨same,diag⟩ | ⟨d,inc,weak⟩
  · refine ⟨emptyPath (same i j),fun a b h => ?_⟩
    let f := Function.update (fun x => Classical.choice (inh x)) (p i.1) a
    have eq : f (p i.1) = a := Function.update_self ..
    exact ⟨_,diag f,eq,sameEndpoint (same i j) f eq h⟩
  · refine ⟨.snoc .nil d (inc i) (inc j),?_⟩
    rintro a b ⟨t,ht,h,e⟩
    exact ⟨_,weak t ht,(show a = _ from h).symm,e⟩

private theorem liftWalk [DecidableEq X] {P : Instance X D} {p : Y → X} {J : Instance Y (D ∘ p)}
    (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x)) {x y : Y} (t : Pattern J x y) :
    ∃ q : Pattern P (p x) (p y), ∀ a b, Realizes q a b → Realizes t a b := by
  induction t with
  | nil => exact ⟨.nil,fun _ _ h => h⟩
  | @snoc y z _ c hy hz ih =>
    obtain ⟨pre,lift⟩ := ih
    obtain ⟨edge,step⟩ := edgeLift exp inh c ⟨y,hy⟩ ⟨z,hz⟩
    refine ⟨appendPattern pre edge,fun a b h => ?_⟩
    obtain ⟨v,l,r⟩ := dividePattern pre edge h
    obtain ⟨u,hu,e,f⟩ := step _ _ r
    exact ⟨u,hu,e ▸ lift _ _ l,f⟩

private theorem expandedSubdirect [DecidableEq X] {P : Instance X D} {p : Y → X}
    {J : Instance Y (D ∘ p)} (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (sd : SubdirectAtoms P) : SubdirectAtoms J := by
  intro c i a
  rcases exp c with ⟨_,diag⟩ | ⟨d,inc,weak⟩
  · let f := Function.update (fun x => Classical.choice (inh x)) (p i.1) a
    exact ⟨_,diag f,Function.update_self ..⟩
  · obtain ⟨t,ht,e⟩ := sd d ⟨_,inc i⟩ a
    exact ⟨_,weak t ht,e⟩

/-- The subset of constraints is kept on the ambient variable type. All
linkedness requirements are restricted to variables occurring in the subset. -/
structure CrucialExpansion (P : Instance X D) (w : Operation D (Fin s)) where
  Y : Type
  [finY : Finite Y]
  [decY : DecidableEq Y]
  p : Y → X
  J : Instance Y (D ∘ p)
  expanded : ExpandedAtoms P p J
  compatible : Preserves J (fun y => w (p y))
  crucial : Crucial J (fun y => w (p y))
  selected : Set J.C
  algebraic : ConnectedForks (subsystem J selected) (fun y => w (p y))
  linked : ∀ (i : Node (subsystem J selected)) (a b : D (p i.1)),
    ∃ q : Pattern (subsystem J selected) i.1 i.1, Realizes q a b
  y : Y
  a : D (p y)
  missing : ∀ t ∈ (subsystem J selected).Sol, t y ≠ a
attribute [instance] CrucialExpansion.finY CrucialExpansion.decY

/-- Full-domain specialization of the expanded-cover existence assertion
in Zhuk's Theorem 41(1c). This is the external theorem still to prove. -/
def FullDomainCover41 : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → Crucial P w → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P →
    ¬ Nonempty (ProjectedFailure P) → Nonempty (CrucialExpansion P w)

theorem crucialCover_of_expansion (cover : FullDomainCover41) : CrucialCoverExistence := by
  intro X _ _ D _ s P w inh hw sp poly crucial nonemptyAtoms sd paths irr
  obtain ⟨E⟩ := cover P w inh hw sp poly crucial nonemptyAtoms sd paths irr
  let J := subsystem E.J E.selected
  let finiteDomain (y : E.Y) : Finite ((D ∘ E.p) y) := inferInstanceAs (Finite (D (E.p y)))
  have exp : ExpandedAtoms P E.p J := fun c => E.expanded c.1
  have jp : Preserves J (fun y => w (E.p y)) := fun c => E.compatible c.1
  have tuples (c : J.C) : EssentialTuple (J.rel c) := crucialTuple E.J _ E.compatible E.crucial c.1
  have cycles : ClosedPaths J := by
    intro y a t
    obtain ⟨q,lift⟩ := liftWalk exp inh t
    exact lift a a (paths _ a q)
  refine ⟨{
    Y := E.Y
    p := E.p
    J := J
    atoms := ?_
    y := E.y
    a := E.a
    missing := E.missing }⟩
  intro c
  rcases exp c with ⟨_,diag⟩ | ⟨d,inc,weak⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,weak,?_⟩
    intro i
    let z := node J c i
    exact ⟨E.algebraic.rect c i,E.algebraic.δ z,
      E.algebraic.properTrace jp (expandedSubdirect exp inh sd) tuples cycles z (E.linked z),
      E.algebraic.fork c i⟩

theorem structuralReduction_of_fullDomainCover41 (cover : FullDomainCover41) :
    Induction.WNUStructuralReduction :=
  Induction.structuralReduction_of_geometricCover (coverExistence_of_crucial (crucialCover_of_expansion cover))

theorem question13_of_fullDomainCover41 (cover : FullDomainCover41) : Question13Statement :=
  Induction.question13_of_cover_reduction (structuralReduction_of_fullDomainCover41 cover)

end
end Question13.Geometry
