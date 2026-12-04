import CrucialWeakening
import CoverReductionLinked

/-! Passage to a crucial weakening preserves the inputs to the geometric
cover theorem. A projected failure of the weakening pulls back to the true
projections of the original atoms, on the same variable scopes. -/
namespace Question13.Geometry
open Coh Descent Relational
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P J : Instance X D}

private theorem weakenPattern (weak : Paths.Weaker P id J) {x y : X} (q : Paths.Pattern J x y) :
    ∃ t : Paths.Pattern P x y, ∀ a b, Paths.Realizes t a b → Paths.Realizes q a b := by
  induction q with
  | nil => exact ⟨.nil,fun _ _ h => h⟩
  | @snoc u v path c hu hv ih =>
    obtain ⟨t,lift⟩ := ih
    obtain ⟨d,inc,takes⟩ := weak c
    refine ⟨.snoc t d (inc ⟨u,hu⟩) (inc ⟨v,hv⟩),?_⟩
    rintro a b ⟨z,hz,h₁,h₂⟩
    exact ⟨_,takes z hz,lift _ _ h₁,h₂⟩

private theorem pullProjectedFailure (weak : Paths.Weaker P id J) (H : ProjectedFailure J) :
    Nonempty (ProjectedFailure P) := by
  choose d inc eq using H.projected
  choose orig sub takes using fun c => weak (d c)
  let incl (c : H.J.C) (i : H.J.scope c) : H.p i.1 ∈ P.scope (orig c) :=
    sub c ⟨H.p i.1,inc c i⟩
  let V : Instance H.Y (D ∘ H.p) := {
    C := H.J.C
    scope := H.J.scope
    rel c := (fun t : Local D (P.scope (orig c)) => fun i : H.J.scope c =>
      t ⟨H.p i.1,incl c i⟩) '' P.rel (orig c) }
  have stronger (c : V.C) : V.rel c ⊆ H.J.rel c := by
    rintro _ ⟨t,ht,rfl⟩
    rw [eq c]
    exact ⟨_,takes c t ht,rfl⟩
  exact ⟨{
    Y := H.Y
    p := H.p
    injective := H.injective
    J := V
    projected := fun c => ⟨orig c,incl c,rfl⟩
    connected := H.connected
    component := H.component
    respects := fun c t ht => H.respects c t (stronger c ht)
    notLinked := H.notLinked
    y := H.y
    a := H.a
    missing := fun t ht => H.missing t (fun c => stronger c (ht c)) }⟩

private theorem composeMissing {w : Operation D (Fin s)} (weak : Paths.Weaker P id J)
    (M : MissingCover J w) : Nonempty (MissingCover P w) := by
  refine ⟨{
    Y := M.Y
    p := M.p
    J := M.J
    atoms := ?_
    y := M.y
    a := M.a
    missing := M.missing }⟩
  intro c
  rcases M.atoms c with diag | ⟨d,inc,takes,forks⟩
  · exact Or.inl diag
  · obtain ⟨orig,sub,allowed⟩ := weak d
    exact Or.inr ⟨orig,fun i => sub ⟨M.p i.1,inc i⟩,fun t ht => takes _ (allowed t ht),forks⟩

/-- The full-domain, crucial case of the covering argument. The requested
output uses only the local data in Zhuk's perfect-linearity conclusion and
a missing child value. -/
def CrucialCoverExistence : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → Crucial P w → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P →
    ¬ Nonempty (ProjectedFailure P) → Nonempty (MissingCover P w)

theorem coverExistence_of_crucial (geometric : CrucialCoverExistence) : CoverExistence := by
  intro X _ _ D _ s P w inh hw sp poly no nonemptyAtoms sd cycles irr
  obtain ⟨J,weak,jp,critical⟩ := crucialWeakening P w inh poly no
  have subdirect : SubdirectAtoms J := by
    intro d i a
    obtain ⟨c,inc,takes⟩ := weak d
    obtain ⟨t,ht,eq⟩ := sd c ⟨i.1,inc i⟩ a
    exact ⟨_,takes t ht,eq⟩
  have nonemptyWeak (d : J.C) : (J.rel d).Nonempty := by
    obtain ⟨c,inc,takes⟩ := weak d
    obtain ⟨t,ht⟩ := nonemptyAtoms c
    exact ⟨_,takes t ht⟩
  have loops : ClosedPaths J := by
    intro x a q
    obtain ⟨t,lift⟩ := weakenPattern weak q
    exact lift a a (cycles x a t)
  have irred : ¬ Nonempty (ProjectedFailure J) := fun ⟨H⟩ => irr (pullProjectedFailure weak H)
  obtain ⟨M⟩ := geometric J w inh hw sp jp critical nonemptyWeak subdirect loops irred
  exact composeMissing weak M

theorem question13_of_crucialCover (geometric : CrucialCoverExistence) : Question13Statement :=
  Induction.question13_of_geometricCover (coverExistence_of_crucial geometric)
end
end Question13.Geometry
