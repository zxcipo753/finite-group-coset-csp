import CoverAudit.MarkedChild
import CoverAudit.RootBridges

/-! The root paths and bridges can be obtained at marked children in an
expanded weakening. Criticality recovers the parent row, and propagation
of parent paths through the expansion supplies the reflexive traces. -/
namespace Question13.Geometry
open Coh Descent Paths
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

private theorem parentRectangle {I K : Type} [DecidableEq I] [DecidableEq K] {E : I → Type}
    (k : K → I) (inj : Function.Injective k) (R : Set ((i : I) → E i))
    (S : Set ((j : K) → E (k j))) (rows : ∀ t, (fun j => t (k j)) ∈ S ↔ t ∈ R)
    (i : K) (rect : Rectangular S i) : Rectangular R (k i) := by
  intro t ht u hu v hv e others
  have h := rect _ ((rows t).mpr ht) _ ((rows u).mpr hu) _ ((rows v).mpr hv) e
    (fun j ne => others (k j) (fun eq => ne (inj eq)))
  apply (rows _).mp
  have eq : (fun j => Function.update t (k i) (v (k i)) (k j)) =
      Function.update (fun j => t (k j)) i (v (k i)) := by
    funext j
    by_cases same : j = i
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne same,Function.update_of_ne (fun eq => same (inj eq))]
  exact (congrArg (· ∈ S) eq).mpr h

private def rightCongruence {A B : Type} {v : (Fin s → A) → A} {u : (Fin s → B) → B}
    {ρ : Congruence v} {δ θ : Congruence u} (T : Bridge ρ δ) (eq : ∀ a b, δ.r a b ↔ θ.r a b) :
    Bridge ρ θ where
  rel := T.rel
  op := T.op
  changeL := T.changeL
  changeR h left right := T.changeR h ((eq _ _).mpr left) ((eq _ _).mpr right)
  reflects h := (T.reflects h).trans (eq _ _)
  leftDiag := T.leftDiag
  rightDiag := T.rightDiag
  proper := T.proper

/-- Rectangles, forks and paths are supplied only at the children of a
single inconsistent expansion. The resulting cover is on the parent
instance and is crucial in the full domains. -/
theorem expansionOfChildBridges [Finite X] [DecidableEq X] [DecidableEq Y] [∀ x, Finite (D x)]
    {p : Y → X} {J : Instance Y (D ∘ p)} (critical : Crucial P w) (poly : Preserves P w)
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (exp : ExpandedAtoms P p J)
    (jp : Preserves J (fun y => w (p y))) (unsat : ¬ J.Sol.Nonempty)
    (root : Y) (ρ : Congruence (w (p root))) (ir : IrreducibleFork ρ)
    (child : ∀ d : J.C, (∃ f : Assign D, proj (J.scope d) (fun y => f (p y)) ∉ J.rel d) →
      Function.Injective (fun i : J.scope d => p i.1) ∧
      ∀ i : J.scope d, Rectangular (J.rel d) i ∧ ∃ δ : Congruence (w (p i.1)),
        (∀ a b, δ.r a b ↔ Fork (J.rel d) i a b) ∧ ∃ T : Bridge ρ δ,
        ∃ q : Pattern J root i.1, ∀ a b, Realizes q a b → T.trace a b) :
    Nonempty (CrucialExpansion P w) := by
  classical
  choose d inc bij rows forks using fullMarkedChild critical exp jp unsat (fun e h => (child e h).1)
  let key (c : P.C) (j : J.scope (d c)) : P.scope c := ⟨p j.1,inc c j⟩
  have off (c : P.C) : ∃ f : Assign D, proj (J.scope (d c)) (fun y => f (p y)) ∉ J.rel (d c) := by
    obtain ⟨a,h,_,_⟩ := critical.2.2.2 c
    exact ⟨a,fun ht => h ((rows c (proj _ a)).mp ht)⟩
  have rect (c : P.C) (i : P.scope c) : Rectangular (P.rel c) i := by
    obtain ⟨j,rfl⟩ := (bij c).2 i
    exact parentRectangle (key c) (bij c).1 _ _ (rows c) j (((child _ (off c)).2 j).1)
  apply expansionOfRootPaths poly critical inh sd cc irr rect (p root) ρ ir
  intro c i
  obtain ⟨j,rfl⟩ := (bij c).2 i
  obtain ⟨δ,fork,T,q,cover⟩ := ((child _ (off c)).2 j).2
  let eq : ∀ a b, δ.r a b ↔ (relativeFork P w poly sd rect (node P c (key c j))).r a b :=
    fun a b => (fork a b).trans (forks c j a b)
  obtain ⟨q₀,back⟩ := exp.pullPattern inh q
  exact ⟨rightCongruence T eq,q₀,fun a b h => cover a b (back a b h)⟩
end
end Question13.Geometry
