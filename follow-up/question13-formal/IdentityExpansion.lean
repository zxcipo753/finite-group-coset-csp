import CriticalForks

/-! The alternative in which the input, with a subset of its atoms, already
serves as the expanded covering. Irreducibility forces the missing-value
subsystem to be linked; this is proved from paths on variable-value pairs. -/
namespace Question13.Geometry
open Coh Descent Paths Relational
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D}

private theorem joinReal {x y z : X} (p : Pattern P x y) (q : Pattern P y z)
    {a : D x} {b : D y} {c : D z} (h : Realizes p a b) (g : Realizes q b c) :
    Realizes (appendPattern p q) a c := by
  induction q with
  | nil => exact (show b = c from g) ▸ h
  | snoc _ _ _ _ ih =>
    obtain ⟨u,hu,pre,eq⟩ := g
    exact ⟨u,hu,ih pre,eq⟩

private def walks (P : Instance X D) (a b : Sigma D) : Prop :=
  ∃ p : Pattern P a.1 b.1, Realizes p a.2 b.2

private theorem backWalk {x y : X} (p : Pattern P x y) {a : D x} {b : D y} (h : Realizes p a b) :
    walks P ⟨y,b⟩ ⟨x,a⟩ := by
  induction p with
  | nil => exact ⟨.nil,(show a = b from h).symm⟩
  | @snoc u v path c hu hv ih =>
    obtain ⟨t,ht,pre,e⟩ := h
    obtain ⟨q,rev⟩ := ih pre
    let edge : Pattern P v u := .snoc .nil c hv hu
    exact ⟨appendPattern edge q,joinReal edge q (show Realizes edge b (t ⟨u,hu⟩) from ⟨t,ht,e.symm,rfl⟩) rev⟩

private def components (P : Instance X D) : Setoid (Sigma D) where
  r := walks P
  iseqv := ⟨fun _ => ⟨.nil,rfl⟩,fun ⟨p,h⟩ => backWalk p h,
    fun ⟨p,h⟩ ⟨q,g⟩ => ⟨appendPattern p q,joinReal p q h g⟩⟩

variable [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

omit [∀ x, Finite (D x)] in
private theorem linked_of_irreducible (P : Instance X D) (S : Set P.C)
    (conn : ∀ x y, Path (subsystem P S) x y) (z : X) (v : D z)
    (miss : ∀ t ∈ (subsystem P S).Sol, t z ≠ v) (irr : ¬ Nonempty (ProjectedFailure P)) :
    ∀ x (a b : D x), walks (subsystem P S) ⟨x,a⟩ ⟨x,b⟩ := by
  classical
  intro x a b
  by_contra no
  let J := subsystem P S
  apply irr
  refine ⟨{
    Y := X
    p := id
    injective := Function.injective_id
    J := J
    projected := ?_
    connected := conn
    component := components J
    respects := ?_
    notLinked := ⟨x,a,b,no⟩
    y := z
    a := v
    missing := miss }⟩
  · intro c
    refine ⟨c.1,fun i => i.2,?_⟩
    ext t
    exact ⟨fun h => ⟨t,h,rfl⟩,fun ⟨u,hu,e⟩ => e ▸ hu⟩
  · intro c t ht i j
    exact ⟨.snoc .nil c i.2 j.2,t,ht,rfl,rfl⟩

def IdentityCandidate (P : Instance X D) (w : Operation D (Fin s)) : Prop :=
  ∃ S : Set P.C, Nonempty (ConnectedForks (subsystem P S) w) ∧
    (∀ x y, Path (subsystem P S) x y) ∧ ∃ (z : X) (a : D z), ∀ t ∈ (subsystem P S).Sol, t z ≠ a

abbrev subsystemFork (P : Instance X D) (w : Operation D (Fin s)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (S : Set P.C) (rect : ∀ (c : S) (i : P.scope c.1), Rectangular (P.rel c.1) i)
    (z : Node (subsystem P S)) : Congruence (w z.1) :=
  forkCongruence P w poly sd z.2.1.1 ⟨z.1,z.2.2⟩ (rect z.2.1 ⟨z.1,z.2.2⟩)

omit [∀ x, Finite (D x)] in
theorem identityCandidate_of_rectangular (P : Instance X D) (w : Operation D (Fin s))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (crit : Crucial P w) (S : Set P.C)
    (rect : ∀ (c : S) (i : P.scope c.1), Rectangular (P.rel c.1) i)
    (graph : ∀ c d, Relation.ReflTransGen
      (Adjacent (P := subsystem P S) (subsystemFork P w poly sd S rect)) c d)
    (conn : ∀ x y, Path (subsystem P S) x y) (z : X) (a : D z)
    (miss : ∀ t ∈ (subsystem P S).Sol, t z ≠ a) : IdentityCandidate P w := by
  let H : ConnectedForks (subsystem P S) w := {
    δ := subsystemFork P w poly sd S rect
    fork := fun _ _ _ _ => Iff.rfl
    rect := rect
    irreducible := fun i => irreducibleCriticalFork P w poly sd crit i.2.1.1 ⟨i.1,i.2.2⟩
      (rect i.2.1 ⟨i.1,i.2.2⟩)
    connected := graph }
  exact ⟨S,⟨H⟩,conn,z,a,miss⟩

omit [∀ x, Finite (D x)] in
theorem identityExpansion (P : Instance X D) (w : Operation D (Fin s)) (hp : Preserves P w)
    (crucial : Crucial P w) (irr : ¬ Nonempty (ProjectedFailure P)) (candidate : IdentityCandidate P w) :
    Nonempty (CrucialExpansion P w) := by
  obtain ⟨S,⟨H⟩,conn,z,a,miss⟩ := candidate
  exact ⟨{
    Y := X
    p := id
    J := P
    expanded := fun c => Or.inr ⟨c,fun i => i.2,fun _ ht => ht⟩
    compatible := hp
    crucial := crucial
    selected := S
    algebraic := H
    linked := fun i => linked_of_irreducible P S conn z a miss irr i.1
    y := z
    a := a
    missing := miss }⟩

/-- Only instances without an identity-cover candidate need a construction.
All conditions still concern ordinary finite CSP instances. -/
def RemainingCover41 : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → Crucial P w → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P →
    ¬ Nonempty (ProjectedFailure P) → ¬ IdentityCandidate P w → Nonempty (CrucialExpansion P w)

theorem fullDomainCover41_of_remaining (remaining : RemainingCover41) : FullDomainCover41 := by
  classical
  intro X _ _ D _ s P w inh hw sp poly crit ne sd cc irr
  by_cases identity : IdentityCandidate P w
  · exact identityExpansion P w poly crit irr identity
  · exact remaining P w inh hw sp poly crit ne sd cc irr identity

theorem question13_of_remainingCover41 (remaining : RemainingCover41) : Question13Statement :=
  question13_of_fullDomainCover41 (fullDomainCover41_of_remaining remaining)
end
end Question13.Geometry
