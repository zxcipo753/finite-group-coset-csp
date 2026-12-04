import CoverAudit.ExpansionIrreducible
import CoverAudit.CriticalAbsorption
import CoverAudit.TemplateRetraction

/-! A linked missing value produced inside the smaller-domain induction
can be used directly in the quotient-pin argument. Criticality is needed
only for the individual rows, where it supplies a common outside tuple.
The variable domains of the expanded instance are the original domains. -/
namespace Question13.Geometry
open Coh Descent Paths Relational
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {P : Instance X D}

private def joined {E : Y → Type} (J : Instance Y E) (a b : Sigma E) : Prop :=
  ∃ t : Pattern J a.1 b.1, Realizes t a.2 b.2

private theorem joinWalk {E : Y → Type} {J : Instance Y E} {x y z : Y}
    (p : Pattern J x y) (q : Pattern J y z) {a : E x} {b : E y} {c : E z}
    (r : Realizes p a b) (t : Realizes q b c) : Realizes (appendPattern p q) a c := by
  induction q with
  | nil => exact (show b = c from t) ▸ r
  | snoc _ _ _ _ ih =>
    obtain ⟨v,hv,pre,eq⟩ := t
    exact ⟨v,hv,ih pre,eq⟩

private theorem reverseWalk {E : Y → Type} {J : Instance Y E} {x y : Y}
    (p : Pattern J x y) {a : E x} {b : E y} (h : Realizes p a b) : joined J ⟨y,b⟩ ⟨x,a⟩ := by
  induction p with
  | nil => exact ⟨.nil,(show a = b from h).symm⟩
  | @snoc u v pre c hu hv ih =>
    obtain ⟨t,ht,left,right⟩ := h
    obtain ⟨q,hq⟩ := ih left
    let e : Pattern J v u := .snoc .nil c hv hu
    exact ⟨appendPattern e q,joinWalk e q (show Realizes e b (t ⟨u,hu⟩) from ⟨t,ht,right.symm,rfl⟩) hq⟩

theorem ExpandedAtoms.linkedOfMissing [Finite X] {p : Y → X} {J : Instance Y (D ∘ p)}
    (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x)) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (connected : ∀ x y, Path J x y)
    (z : Y) (v : D (p z)) (miss : ∀ t ∈ J.Sol, t z ≠ v) (x : Y) (a b : D (p x)) :
    ∃ t : Pattern J x x, Realizes t a b := by
  let θ : Setoid (Sigma (D ∘ p)) := {
    r := joined J
    iseqv := ⟨fun _ => ⟨.nil,rfl⟩,fun ⟨q,hq⟩ => reverseWalk q hq,
      fun ⟨q,hq⟩ ⟨r,hr⟩ => ⟨appendPattern q r,joinWalk q r hq hr⟩⟩ }
  have same : SameComponent J θ := fun c t ht i j =>
    ⟨.snoc .nil c i.2 j.2,t,ht,rfl,rfl⟩
  exact Classical.byContradiction fun no =>
    irr (exp.foldFailure inh cc connected θ same ⟨x,a,b,no⟩ z v miss)

section Rows
variable {E : Y → Type} {J : Instance Y E} {w : Operation E (Fin s)} [DecidableEq Y]

/-- A single tuple rejected by the row and admitted by every strictly
larger compatible relation on that scope. -/
def OutsideTuple (c : J.C) (w : Operation E (Fin s)) : Prop :=
  ∃ a : Local E (J.scope c), a ∉ J.rel c ∧ ∀ L : Set (Local E (J.scope c)),
    J.rel c ⊂ L → (∀ u : Fin s → Local E (J.scope c), (∀ j, u j ∈ L) → onScope w u ∈ L) → a ∈ L

theorem outsideOfCriticalIn {c : J.C} {V : AbsorbingTrace.Restriction E}
    (h : AbsorbingTrace.CriticalIn J w c V) : OutsideTuple (J := J) c w := by
  obtain ⟨a,_,_,miss,lift⟩ := h.witness
  exact ⟨proj _ a,miss,lift⟩

theorem essentialOfOutside {c : J.C} (witness : OutsideTuple (J := J) c w) (poly : Preserves J w)
    (essential : ∀ i : J.scope c, ∃ t ∈ J.rel c, ∃ b, Function.update t i b ∉ J.rel c) :
    EssentialTuple (J.rel c) := by
  obtain ⟨a,miss,lift⟩ := witness
  refine ⟨a,miss,fun i => ?_⟩
  let L : Set (Local E (J.scope c)) := {u | ∃ t ∈ J.rel c, ∀ j, j ≠ i → t j = u j}
  have strict : J.rel c ⊂ L := by
    refine lt_of_le_not_ge (fun t ht => ⟨t,ht,fun _ _ => rfl⟩) ?_
    obtain ⟨t,ht,b,no⟩ := essential i
    exact fun back => no (back ⟨t,ht,fun j ne => (Function.update_of_ne ne _ _).symm⟩)
  apply lift L strict
  intro u hu
  choose t ht same using hu
  exact ⟨onScope w t,poly c t ht,fun j ne => congrArg (w j.1) (funext fun n => same n j ne)⟩

/-- The irreducible fork at a rectangular row is determined by its local
weakening witness. The ambient instance may have solutions. -/
theorem irreducibleOfOutside (poly : Preserves J w) (sd : SubdirectAtoms J)
    (c : J.C) (i : J.scope c) (rect : Rectangular (J.rel c) i)
    (witness : OutsideTuple (J := J) c w) : IrreducibleFork (forkCongruence J w poly sd c i rect) := by
  obtain ⟨a,miss,lift⟩ := witness
  let δ := forkCongruence J w poly sd c i rect
  have relaxed (T : AnchorRelation δ) :
      ∃ u ∈ J.rel c, T.rel (u i) (a i) ∧ ∀ j, j ≠ i → u j = a j := by
    let L : Set (Local E (J.scope c)) := {v | ∃ u ∈ J.rel c,
      T.rel (u i) (v i) ∧ ∀ j, j ≠ i → u j = v j}
    have strict : J.rel c ⊂ L := by
      refine lt_of_le_not_ge (fun u hu => ⟨u,hu,T.diagonal _,fun _ _ => rfl⟩) ?_
      obtain ⟨b,e,edge,off⟩ := T.off
      obtain ⟨u,hu,eq⟩ := sd c i b
      let v := Function.update u i e
      have vi : v i = e := Function.update_self ..
      have away : ∀ j, j ≠ i → u j = v j := fun j h => (Function.update_of_ne h _ _).symm
      have hv : v ∈ L := ⟨u,hu,eq.symm ▸ vi.symm ▸ edge,away⟩
      exact fun back => off ⟨u,hu,v,back hv,eq,vi,away⟩
    apply lift L strict
    intro v hv
    choose u hu edge away using hv
    exact ⟨onScope w u,poly c u hu,T.closed _ _ edge,
      fun j ne => congrArg (w j.1) (funext fun n => away n j ne)⟩
  intro L R
  obtain ⟨u,hu,ul,away⟩ := relaxed L
  obtain ⟨v,hv,vr,other⟩ := relaxed R
  have same : δ.r (v i) (u i) := ⟨v,hv,u,hu,rfl,rfl,fun j ne => (other j ne).trans (away j ne).symm⟩
  refine ⟨u i,a i,ul,R.saturated vr same (δ.refl _),?_⟩
  rintro ⟨r,hr,t,ht,e,f,off⟩
  have inRow := rect u hu r hr t ht e.symm off
  have eq : Function.update u i (t i) = a := by
    funext j
    by_cases ne : j = i
    · subst j; simpa using f
    · simpa [Function.update_of_ne ne] using away j ne
  exact miss ((congrArg (· ∈ J.rel c) eq).mp inRow)
end Rows

abbrev relativeFork {E : Y → Type} [DecidableEq Y] (J : Instance Y E) (w : Operation E (Fin s))
    (poly : Preserves J w) (sd : SubdirectAtoms J)
    (rect : ∀ (c : J.C) (i : J.scope c), Rectangular (J.rel c) i) (u : Node J) :=
  forkCongruence J w poly sd u.2.1 ⟨u.1,u.2.2⟩ (rect _ _)

/-- A connected relative critical component missing an unrestricted value
already supplies the finite covering needed by the cohomological descent.
Each selected row may have a different witnessing restriction. -/
theorem missingCoverOfRelativeRows [Finite X] [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    {p : Y → X} {J : Instance Y (D ∘ p)} {w : Operation D (Fin s)}
    (exp : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (poly : Preserves J (fun y => w (p y)))
    (rect : ∀ (c : J.C) (i : J.scope c), Rectangular (J.rel c) i)
    (each : ∀ c, ∃ V, AbsorbingTrace.CriticalIn J (fun y => w (p y)) c V)
    (graph : ∀ c d, Relation.ReflTransGen
      (Adjacent (relativeFork J _ poly (exp.subdirect inh sd) rect)) c d)
    (conn : ∀ i j, Path J i j) (z : Y) (a : D (p z))
    (miss : ∀ v ∈ J.Sol, v z ≠ a) : Nonempty (MissingCover P w) := by
  let sdJ := exp.subdirect inh sd
  let H : ConnectedForks J (fun y => w (p y)) := {
    δ := relativeFork J _ poly sdJ rect
    fork := fun _ _ _ _ => Iff.rfl
    rect := rect
    irreducible := fun u => irreducibleOfOutside poly sdJ _ _ (rect _ _) (outsideOfCriticalIn (each u.2.1).choose_spec)
    connected := graph }
  have essential (c : J.C) : EssentialTuple (J.rel c) :=
    essentialOfOutside (outsideOfCriticalIn (each c).choose_spec) poly (each c).choose_spec.essential
  let finiteDomain (y : Y) : Finite ((D ∘ p) y) := inferInstanceAs (Finite (D (p y)))
  refine ⟨{ Y := Y, p := p, J := J, y := z, a := a, missing := miss, atoms := ?_ }⟩
  intro c
  rcases exp c with ⟨_,diag⟩ | ⟨d,inc,takes⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,takes,fun i => ?_⟩
    let u := node J c i
    exact ⟨rect c i,H.δ u,H.properTrace poly sdJ essential (exp.cycles inh cc) u
      (exp.linkedOfMissing inh cc irr conn z a miss u.1),H.fork c i⟩
end
end Question13.Geometry
