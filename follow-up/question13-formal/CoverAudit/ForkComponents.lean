import CoverAudit.PrimeTrials

/-! Canonical components of rectangular critical rows. All forks, edges and
components are defined on the rows of the input. The argument also applies
to a child which is critical only in a proper restriction. -/
namespace Question13.Geometry
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def UniformForks (P : Instance X D) : Prop :=
  ∀ x (c d : At P x) a b,
    Fork (P.rel c.1) ⟨x,c.2⟩ a b ↔ Fork (P.rel d.1) ⟨x,d.2⟩ a b

def ZeroForks (P : Instance X D) : Prop :=
  ∀ (c : P.C) (i : P.scope c) a b, Fork (P.rel c) i a b → a = b

theorem zeroForkGeometry [DecidableEq X] (zero : ZeroForks P) (sd : SubdirectAtoms P) :
    RectangularAtoms P ∧ UniformForks P := by
  have diagonal (c : P.C) (i : P.scope c) (a : D i.1) : Fork (P.rel c) i a a := by
    obtain ⟨t,ht,e⟩ := sd c i a
    exact ⟨t,ht,t,ht,e,e,fun _ _ => rfl⟩
  refine ⟨?_,?_⟩
  · intro c i t ht u hu v hv hit away
    have same := zero c i _ _ ⟨u,hu,v,hv,rfl,rfl,away⟩
    have e : t i = v i := hit.trans same
    simpa only [← e,Function.update_eq_self] using ht
  · intro x c d a b
    exact ⟨fun h => (zero c.1 ⟨x,c.2⟩ a b h) ▸ diagonal d.1 ⟨x,d.2⟩ a,
      fun h => (zero d.1 ⟨x,d.2⟩ a b h) ▸ diagonal c.1 ⟨x,c.2⟩ a⟩

namespace ForkComponents
def piece (δ : (i : Node P) → Congruence (w i.1)) (c : P.C) : Set P.C :=
  {d | Relation.ReflTransGen (Adjacent δ) c d}

private abbrev restrictFork (δ : (i : Node P) → Congruence (w i.1)) (S : Set P.C)
    (i : Node (subsystem P S)) : Congruence (w i.1) :=
  δ ⟨i.1,⟨i.2.1.1,i.2.2⟩⟩

theorem adjacentSymm {δ : (i : Node P) → Congruence (w i.1)} {c d : P.C}
    (h : Adjacent δ c d) : Adjacent δ d c := by
  obtain ⟨x,hc,hd,T,refl⟩ := h
  exact ⟨x,hd,hc,T.flip,refl⟩

private theorem reverseWalk {I : Type} {R : I → I → Prop} (rev : ∀ {a b}, R a b → R b a)
    {c d : I} (h : Relation.ReflTransGen R c d) : Relation.ReflTransGen R d c := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single (rev e)).trans ih

theorem pieceConnected (δ : (i : Node P) → Congruence (w i.1)) (c : P.C)
    (a b : piece δ c) :
    Relation.ReflTransGen (Adjacent (P := subsystem P (piece δ c)) (restrictFork δ _)) a b := by
  let S := piece δ c
  have origin : c ∈ S := Relation.ReflTransGen.refl
  have lift {e : P.C} (q : Relation.ReflTransGen (Adjacent δ) c e) :
      Relation.ReflTransGen (Adjacent (P := subsystem P S) (restrictFork δ S)) ⟨c,origin⟩ ⟨e,q⟩ := by
    induction q with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨x,hx,hy,T,diag⟩ := step
      exact ih.tail ⟨x,hx,hy,T,diag⟩
  exact (reverseWalk adjacentSymm (lift a.2)).trans (lift b.2)

variable [DecidableEq X]
private theorem forkStrict (c : P.C) (i : P.scope c) (rect : Rectangular (P.rel c) i)
    (ess : EssentialTuple (P.rel c)) : ∃ a b, ¬ Fork (P.rel c) i a b := by
  obtain ⟨t,miss,rep⟩ := ess
  obtain ⟨u,hu,off⟩ := rep i
  refine ⟨u i,t i,?_⟩
  rintro ⟨v,hv,r,hr,ei,fi,e⟩
  have back := rect u hu v hv r hr ei.symm e
  have eq : Function.update u i (r i) = t := by
    funext j
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using fi
    · exact (Function.update_of_ne h ..).trans (off j h)
  exact miss (eq ▸ back)

private theorem congruenceEq {A : Type} {op : (Fin s → A) → A} {α β : Congruence op}
    (same : ∀ a b, α.r a b ↔ β.r a b) : α = β := by
  have eq : α.toSetoid = β.toSetoid := Setoid.ext same
  cases α; cases β; cases eq; rfl

theorem adjacentOfEqualFork (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    {c d : P.C} (x : X) (hc : x ∈ P.scope c) (hd : x ∈ P.scope d)
    (ess : EssentialTuple (P.rel c))
    (same : ∀ a b, Fork (P.rel c) ⟨x,hc⟩ a b ↔ Fork (P.rel d) ⟨x,hd⟩ a b) :
    Adjacent (relativeFork P w poly sd rect) c d := by
  let L := relativeFork P w poly sd rect (node P c ⟨x,hc⟩)
  let R := relativeFork P w poly sd rect (node P d ⟨x,hd⟩)
  have eq : L = R := congruenceEq same
  have link : ∃ T : Bridge L L, ∀ a, T.trace a a :=
    ⟨Bridge.ident L (forkStrict c ⟨x,hc⟩ (rect c _) ess),fun a => ⟨L.refl a,L.refl a⟩⟩
  exact ⟨x,hc,hd,show ∃ T : Bridge L R, ∀ a, T.trace a a from eq ▸ link⟩

def geometry (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (each : ∀ c, ∃ U, CriticalIn P w c U) (c : P.C) :
    ConnectedForks (subsystem P (piece (relativeFork P w poly sd rect) c)) w where
  δ := restrictFork _ _
  rect d i := rect d.1 i
  fork _ _ _ _ := Iff.rfl
  irreducible i := irreducibleOfOutside poly sd i.2.1.1 ⟨i.1,i.2.2⟩ (rect _ _)
    (outsideOfCriticalIn (each i.2.1.1).choose_spec)
  connected := pieceConnected _ _

theorem relativeRowsConnected {U : Restriction D} (dead : ¬ TrialSol P U)
    (each : ∀ c, CriticalIn P w c U) (c d : P.C) : Relation.ReflTransGen (RowMeeting P) c d := by
  classical
  by_contra apart
  obtain ⟨u,insideU,okU,_,_⟩ := (each c).witness
  obtain ⟨v,insideV,okV,_,_⟩ := (each d).witness
  let near (x : X) := ∃ e, Relation.ReflTransGen (RowMeeting P) c e ∧ x ∈ P.scope e
  let f (x : X) := if near x then v x else u x
  apply dead
  refine ⟨f,?_,fun x => by by_cases h : near x <;> simp [f,h,insideU,insideV]⟩
  intro e
  by_cases walk : Relation.ReflTransGen (RowMeeting P) c e
  · have same (i : P.scope e) : f i.1 = v i.1 := by
      have yes : near i.1 := ⟨e,walk,i.2⟩
      simp [f,yes]
    exact (congrArg (· ∈ P.rel e) (funext same)).mpr (okV e (fun h => apart (h ▸ walk)))
  · have same (i : P.scope e) : f i.1 = u i.1 := by
      have no : ¬ near i.1 := fun ⟨k,q,hit⟩ => walk (q.tail ⟨i.1,hit,i.2⟩)
      simp [f,no]
    exact (congrArg (· ∈ P.rel e) (funext same)).mpr (okU e (fun h => walk (h ▸ Relation.ReflTransGen.refl)))

theorem uniformPiece (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (uniform : UniformForks P) (ess : ∀ c, EssentialTuple (P.rel c)) {c d : P.C}
    (q : Relation.ReflTransGen (RowMeeting P) c d) : d ∈ piece (relativeFork P w poly sd rect) c := by
  induction q with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ edge ih =>
    obtain ⟨x,hc,hd⟩ := edge
    exact Relation.ReflTransGen.tail ih (adjacentOfEqualFork poly sd rect x hc hd (ess _) (uniform x ⟨_,hc⟩ ⟨_,hd⟩))

theorem fullOrMissing [Finite X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (poly : Preserves P w) (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P) :
    Nonempty (CrucialExpansion P w) ∨
    ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c)) := by
  by_contra! fail
  obtain ⟨c,h⟩ := fail.2
  obtain ⟨z,a,miss⟩ : ∃ z a, ∀ f ∈ (subsystem P (piece (relativeFork P w poly sd rect) c)).Sol, f z ≠ a := by
    simpa only [SolutionSubdirect,not_forall,not_exists,not_and] using h
  obtain ⟨E⟩ := expansionOfComponent w poly cr inh cc irr _
    (geometry poly sd rect (fun d => ⟨_,fullCriticalRow cr d⟩) c) z a miss
  exact fail.1.false E

omit [DecidableEq X] in
theorem nonemptySortOfUnsat (atoms : ∀ c, (P.rel c).Nonempty) (dead : ¬ P.Sol.Nonempty) : Nonempty X := by
  apply Classical.byContradiction
  intro none
  let f : Assign D := fun x => (none ⟨x⟩).elim
  refine dead ⟨f,fun c => ?_⟩
  obtain ⟨t,ht⟩ := atoms c
  have eq : t = proj (P.scope c) f := funext fun i => (none ⟨i.1⟩).elim
  exact eq ▸ ht

theorem expansionOfUniform [Finite X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (poly : Preserves P w) (cr : Crucial P w) (atoms : ∀ c, (P.rel c).Nonempty)
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (rect : RectangularAtoms P) (uniform : UniformForks P) : Nonempty (CrucialExpansion P w) := by
  rcases fullOrMissing inh poly cr sd cc irr rect with found | full
  · exact found
  · obtain ⟨c⟩ := cr.1
    obtain ⟨z⟩ := nonemptySortOfUnsat atoms cr.2.1
    obtain ⟨f,hf,_⟩ := full c z (Classical.choice (inh z))
    have contains (d : P.C) := uniformPiece poly sd rect uniform (crucialTuple P w poly cr)
      (crucialRowsConnected cr c d)
    exact (cr.2.1 ⟨f,fun d => hf ⟨d,contains d⟩⟩).elim

/-- Only relative criticality is required on a child. Equal raw forks
at shared variables suffice for the two alternatives of the induction. -/
theorem relativeUniformAlternative [Finite X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P) (uniform : UniformForks P)
    {U : Restriction D} (dead : ¬ TrialSol P U) (each : ∀ c, CriticalIn P w c U) :
    Nonempty (MissingCover P w) ∨ SolutionSubdirect P := by
  classical
  by_cases live : SolutionSubdirect P
  · exact Or.inr live
  left
  obtain ⟨z,a,miss⟩ : ∃ z a, ∀ f ∈ P.Sol, f z ≠ a := by
    simpa only [SolutionSubdirect,not_forall,not_exists,not_and] using live
  by_cases any : Nonempty P.C
  · obtain ⟨c⟩ := any
    let S := piece (relativeFork P w poly sd rect) c
    have ess (d : P.C) := essentialOfOutside (outsideOfCriticalIn (each d)) poly (each d).essential
    have contains (d : P.C) : d ∈ S :=
      uniformPiece poly sd rect uniform ess (relativeRowsConnected dead each c d)
    have exp : ExpandedAtoms P id P := fun d => Or.inr ⟨d,fun i => i.2,fun _ h => h⟩
    exact inheritedRelativeCover (w := w) exp inh sd cc irr poly S
      (geometry poly sd rect (fun d => ⟨_,each d⟩) c) (fun d => ⟨_,each d.1⟩)
      z a (fun f hf => miss f (fun d => hf ⟨d,contains d⟩))
  · let f : Assign D := Function.update (fun x => Classical.choice (inh x)) z a
    exact (miss f (fun d => (any ⟨d⟩).elim) (Function.update_self ..)).elim

theorem relativeZeroForkAlternative [Finite X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (zero : ZeroForks P)
    {U : Restriction D} (dead : ¬ TrialSol P U) (each : ∀ c, CriticalIn P w c U) :
    Nonempty (MissingCover P w) ∨ SolutionSubdirect P := by
  obtain ⟨rect,same⟩ := zeroForkGeometry zero sd
  exact relativeUniformAlternative inh poly sd cc irr rect same dead each

omit [DecidableEq X] in
theorem samePiece {δ : (i : Node P) → Congruence (w i.1)} {c d : P.C}
    (h : d ∈ piece δ c) : piece δ c = piece δ d := by
  ext e
  exact ⟨fun q => (reverseWalk adjacentSymm h).trans q,fun q => h.trans q⟩

/-- At a shared variable, distinct pieces necessarily have different raw
fork relations. This furnishes an actual pair of values distinguishing them. -/
theorem distinguishForks (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    {c d : P.C} (x : X) (hc : x ∈ P.scope c) (hd : x ∈ P.scope d)
    (ess : EssentialTuple (P.rel c))
    (apart : piece (relativeFork P w poly sd rect) c ≠ piece (relativeFork P w poly sd rect) d) :
    ∃ a b, ¬ (Fork (P.rel c) ⟨x,hc⟩ a b ↔ Fork (P.rel d) ⟨x,hd⟩ a b) := by
  apply Classical.byContradiction
  intro no
  have eq (a b : D x) : Fork (P.rel c) ⟨x,hc⟩ a b ↔ Fork (P.rel d) ⟨x,hd⟩ a b :=
    Classical.byContradiction fun h => no ⟨a,b,h⟩
  exact apart (samePiece (Relation.ReflTransGen.single (adjacentOfEqualFork poly sd rect x hc hd ess eq)))


end ForkComponents
end
end Question13.Geometry
