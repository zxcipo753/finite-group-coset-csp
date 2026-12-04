import CoverAudit.RootBridges

/-! The cohomological descent can use the non-subdirect alternative of the
smaller-domain induction as soon as it is produced. Relative criticality
of the selected constraints is enough; the other rows may still admit
solutions in the full domains. -/
namespace Question13.Geometry
open Coh Descent Relational
noncomputable section
variable {X Y : Type} {D : X → Type} {P : Instance X D} {w : Operation D (Fin s)}
  {p : Y → X} {J : Instance Y (D ∘ p)}

/-- Missing covers compose across expansions, including extra constraints
on copies that every parent assignment satisfies. -/
def MissingCover.overExpansion (exp : ExpandedAtoms P p J)
    (M : MissingCover J (fun y => w (p y))) : MissingCover P w where
  Y := M.Y
  p := p ∘ M.p
  J := M.J
  y := M.y
  a := M.a
  missing := M.missing
  atoms c := by
    rcases M.atoms c with diag | ⟨d,inc,takes,forks⟩
    · exact Or.inl (fun f => diag (fun y => f (p y)))
    rcases exp d with ⟨_,parent⟩ | ⟨e,sub,lift⟩
    · exact Or.inl (fun f => takes _ (parent f))
    · exact Or.inr ⟨e,fun i => sub ⟨M.p i.1,inc i⟩,
        fun t ht => takes _ (lift t ht),forks⟩

/-- In a nested trial the connected component and its witness of failure
are on the original sorts. Its ambient instance need not be crucial in
the original domains. This suffices for an actual missing cover. -/
theorem inheritedRelativeCover [Finite X] [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (subdirect : SubdirectAtoms P) (cycles : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (poly : Preserves J (fun y => w (p y)))
    (S : Set J.C) (H : ConnectedForks (subsystem J S) (fun y => w (p y)))
    (crit : ∀ c : S, ∃ V, AbsorbingTrace.CriticalIn J (fun y => w (p y)) c.1 V)
    (y : Y) (a : D (p y)) (miss : ∀ t ∈ (subsystem J S).Sol, t y ≠ a) :
    Nonempty (MissingCover P w) := by
  let K := subsystem J S
  let finiteD (j : Y) : Finite ((D ∘ p) j) := inferInstanceAs (Finite (D (p j)))
  have expK : ExpandedAtoms P p K := fun c => exp c.1
  have ck := expK.cycles inh cycles
  have hp : Preserves K (fun y => w (p y)) := fun c => poly c.1
  have ess (c : K.C) : EssentialTuple (K.rel c) :=
    essentialOfOutside (J := J) (c := c.1) (outsideOfCriticalIn (crit c).choose_spec) poly
      (crit c).choose_spec.essential
  have linked := ActiveRows.linked S H (fun j => inh (p j)) (exp.cycles inh cycles)
    (exp.irreducible inh cycles irr) y a miss
  refine ⟨{Y := Y,p := p,J := K,y := y,a := a,missing := miss,atoms := ?_}⟩
  intro c
  rcases expK c with ⟨_,diag⟩ | ⟨d,inc,lift⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,lift,fun i => ?_⟩
    let atI := node K c i
    exact ⟨H.rect c i,H.δ atI,H.properTrace hp (expK.subdirect inh subdirect) ess ck atI (linked atI),
      H.fork c i⟩

end
end Question13.Geometry
