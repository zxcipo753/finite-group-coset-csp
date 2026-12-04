import CoverAudit.SplitAbsorption
import ZhukCoverLinked

/-! Assemble the split-occurrence argument from a constraint that is
crucial in a smaller reduction. Different finite sorts may initially have
different absorbing terms. -/
namespace Question13.Descent.AbsorbingTrace
open Coh Relational Special
noncomputable section
variable {X A : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def WTerm.subst {I J : Type} (a : I → WTerm s J) : WTerm s I → WTerm s J
  | .var i => a i
  | .node args => .node fun j => (args j).subst a

private theorem WTerm.eval_subst {I J : Type} (t : WTerm s I) (a : I → WTerm s J)
    (op : (Fin s → A) → A) (v : J → A) :
    (t.subst a).eval op v = t.eval op (fun i => (a i).eval op v) := by
  induction t with
  | var => rfl
  | node _ ih => exact congrArg op (funext ih)

private theorem WTerm.setClosed {I : Type} (t : WTerm s I) (op : (Fin s → A) → A)
    {B : Set A} (closed : ∀ u, (∀ j, u j ∈ B) → op u ∈ B)
    {v : I → A} (hv : ∀ j, v j ∈ B) : t.eval op v ∈ B := by
  induction t with
  | var j => exact hv j
  | node _ ih => exact closed _ ih

def UnaryAbsorbs {m : ℕ} (op : (Fin s → A) → A) (t : WTerm s (Fin m)) (V U : Set A) : Prop :=
  ∀ u, (∀ n, u n ∈ U) → ∀ j, (∀ n, n ≠ j → u n ∈ V) → t.eval op u ∈ V

private def block {m n : ℕ} (t : WTerm s (Fin m)) (u : WTerm s (Fin n)) :
    WTerm s (Fin (m*n)) :=
  t.subst fun i => u.subst fun j => .var (finProdFinEquiv (i,j))

private theorem block_absorbs {m n : ℕ} (t : WTerm s (Fin m)) (u : WTerm s (Fin n))
    (op : (Fin s → A) → A) {V U : Set A}
    (small : ∀ a, (∀ j, a j ∈ V) → op a ∈ V) (big : ∀ a, (∀ j, a j ∈ U) → op a ∈ U)
    (good : UnaryAbsorbs op t V U ∨ UnaryAbsorbs op u V U) : UnaryAbsorbs op (block t u) V U := by
  intro v hU e hV
  let row (i : Fin m) (j : Fin n) := v (finProdFinEquiv (i,j))
  let a := finProdFinEquiv.symm e
  have same : finProdFinEquiv a = e := finProdFinEquiv.apply_symm_apply e
  have bound (i : Fin m) : u.eval op (row i) ∈ U := u.setClosed op big (fun j => hU _)
  have smallRow (i : Fin m) (ne : i ≠ a.1) : u.eval op (row i) ∈ V := by
    apply u.setClosed op small
    exact fun j => hV _ (fun h => ne (congrArg Prod.fst (finProdFinEquiv.injective (h.trans same.symm))))
  have val : (block t u).eval op v = t.eval op (fun i => u.eval op (row i)) := by
    simp only [block,WTerm.eval_subst,WTerm.eval,row]
  rw [val]
  rcases good with h | h
  · exact h _ bound a.1 smallRow
  · apply t.setClosed op small
    intro i
    by_cases eq : i = a.1
    · subst i
      exact h _ (fun _ => hU _) a.2 (fun j ne => hV _ (fun e' =>
        ne (congrArg Prod.snd (finProdFinEquiv.injective (e'.trans same.symm)))))
    · exact smallRow i eq

/-- Finite simultaneous absorption by one term, obtained by substituting
fresh blocks of variables. No prior uniform bound on the arities is needed. -/
theorem commonAbsorber [Finite X] {V U : Restriction D}
    (small : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (big : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (each : ∀ x, ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w x) t (V x) (U x)) :
    ∃ m, ∃ t : WTerm s (Fin m), ∀ x, UnaryAbsorbs (w x) t (V x) (U x) := by
  classical
  let _ := Fintype.ofFinite X
  have part (F : Finset X) : ∃ m, ∃ t : WTerm s (Fin m),
      ∀ x ∈ F, UnaryAbsorbs (w x) t (V x) (U x) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,.var 0,by simp⟩
    | @insert x F _ ih =>
      obtain ⟨m,t,ht⟩ := ih
      obtain ⟨n,u,hu⟩ := each x
      refine ⟨m*n,block t u,fun y hy => block_absorbs t u (w y) (small y) (big y) ?_⟩
      rcases Finset.mem_insert.mp hy with e | mem
      · exact Or.inr (e ▸ hu)
      · exact Or.inl (ht y mem)
  obtain ⟨m,t,h⟩ := part Finset.univ
  exact ⟨m,t,fun x => h x (Finset.mem_univ x)⟩

/-- Consequence of cruciality in V used here. Every strictly weaker
compatible relation on this scope restores a solution in V. -/
def CriticalOccurrence (P : Instance X D) (w : Operation D (Fin s)) (c : P.C)
    (V : Restriction D) : Prop :=
  ∀ L : Set (Local D (P.scope c)), P.rel c ⊂ L →
    (∀ u : Fin s → Local D (P.scope c), (∀ j, u j ∈ L) → onScope w u ∈ L) →
    ∃ a : (x : X) → D x, (∀ x, a x ∈ V x) ∧
      (∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧ proj (P.scope c) a ∈ L

private theorem split_from_critical (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    {δ ν : Congruence (w i.1)} (poly : Preserves P w)
    (sd : ∀ b : D i.1, ∃ t ∈ P.rel c, t i = b)
    (fork : ∀ a b, Fork (P.rel c) i a b → δ.r a b)
    (off : ∃ a b, ν.r a b ∧ ¬ δ.r a b) {V : Restriction D}
    (crit : CriticalOccurrence P w c V) :
    ∃ a b, (a,b) ∈ splitPairs P c i V ∧ ν.r a b := by
  let L : Set (Local D (P.scope c)) := {t | ∃ b, ν.r (t i) b ∧ Function.update t i b ∈ P.rel c}
  have strict : P.rel c ⊂ L := by
    refine lt_of_le_not_ge (fun t ht => ⟨t i,ν.refl _,by simpa using ht⟩) ?_
    obtain ⟨a,b,ab,no⟩ := off
    obtain ⟨t,ht,eq⟩ := sd b
    let u := Function.update t i a
    have ui : u i = a := Function.update_self ..
    have back : Function.update u i b = t := by
      funext j
      by_cases h : j = i
      · subst j; simpa using eq.symm
      · simp [u,Function.update_of_ne h]
    have hu : u ∈ L := ⟨b,ui.symm ▸ ab,(congrArg (· ∈ P.rel c) back).mpr ht⟩
    exact fun h => no (fork a b ⟨u,h hu,t,ht,ui,eq,fun j ne => Function.update_of_ne ne _ _⟩)
  have closed (u : Fin s → Local D (P.scope c)) (h : ∀ j, u j ∈ L) : onScope w u ∈ L := by
    choose b rel rows using h
    refine ⟨w i.1 b,ν.stable rel,?_⟩
    have H := poly c (fun j => Function.update (u j) i (b j)) rows
    have e : onScope w (fun j => Function.update (u j) i (b j)) =
        Function.update (onScope w u) i (w i.1 b) := by
      funext j
      by_cases eq : j = i
      · subst j; simp [onScope]
      · simp [onScope,Function.update_of_ne eq]
    exact (congrArg (· ∈ P.rel c) e).mp H
  obtain ⟨a,hA,other,b,hit,row⟩ := crit L strict closed
  exact ⟨a i.1,b,⟨a,rfl,hA,other,row⟩,hit⟩

/-- The solution-preserving branch at a central critical occurrence.
Cruciality produces the relaxed solution, and the absorbing terms for the
different sorts are assembled internally. -/
theorem criticalAbsorbingLift [Finite X] (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    {δ ν : Congruence (w i.1)} (hw : WNU (w i.1)) (sp : IsSpecial (w i.1))
    (central : CentralMod (w i.1) ν.toSetoid δ.toSetoid)
    (poly : Preserves P w) (rect : Rectangular (P.rel c) i)
    (sd : ∀ b : D i.1, ∃ t ∈ P.rel c, t i = b)
    (fork : ∀ a b, δ.r a b ↔ Fork (P.rel c) i a b) (off : ∃ a b, ν.r a b ∧ ¬ δ.r a b)
    {V U : Restriction D} (inc : V ≤ U)
    (small : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (big : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (each : ∀ x, ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w x) t (V x) (U x))
    (crit : CriticalOccurrence P w c V) (large : ∃ v ∈ P.Sol, ∀ x, v x ∈ U x) :
    ∃ v ∈ P.Sol, ∀ x, v x ∈ V x := by
  obtain ⟨_,t,absorb⟩ := commonAbsorber small big each
  exact splitAbsorbingLift c i hw sp central poly rect (fun a b => (fork a b).mp)
    inc small t absorb large
    (split_from_critical c i poly sd (fun a b => (fork a b).mpr) off crit)

/-- A critical constraint in a restricted instance has no dummy positions
and one assignment satisfying all of its strict compatible weakenings
while still satisfying every other row. -/
structure CriticalIn (P : Instance X D) (w : Operation D (Fin s)) (c : P.C)
    [DecidableEq (P.scope c)] (V : Restriction D) : Prop where
  essential : ∀ i : P.scope c, ∃ t ∈ P.rel c, ∃ b, Function.update t i b ∉ P.rel c
  witness : ∃ a : (x : X) → D x, (∀ x, a x ∈ V x) ∧ (∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧
    proj (P.scope c) a ∉ P.rel c ∧ ∀ L : Set (Local D (P.scope c)), P.rel c ⊂ L →
      (∀ u : Fin s → Local D (P.scope c), (∀ j, u j ∈ L) → onScope w u ∈ L) →
      proj (P.scope c) a ∈ L

private theorem CriticalIn.occurrence {c : P.C} [DecidableEq (P.scope c)] {V : Restriction D}
    (H : CriticalIn P w c V) : CriticalOccurrence P w c V := by
  obtain ⟨a,inV,other,_,weak⟩ := H.witness
  exact fun L lt legal => ⟨a,inV,other,weak L lt legal⟩

private theorem CriticalIn.tuple {c : P.C} [DecidableEq (P.scope c)] {V : Restriction D}
    (H : CriticalIn P w c V) (poly : Preserves P w) : Geometry.EssentialTuple (P.rel c) := by
  obtain ⟨a,_,_,no,weak⟩ := H.witness
  refine ⟨proj _ a,no,fun i => ?_⟩
  let L : Set (Local D (P.scope c)) := {u | ∃ t ∈ P.rel c, ∀ j, j ≠ i → t j = u j}
  have lt : P.rel c ⊂ L := by
    refine lt_of_le_not_ge (fun t ht => ⟨t,ht,fun _ _ => rfl⟩) ?_
    obtain ⟨t,ht,b,miss⟩ := H.essential i
    exact fun le => miss (le ⟨t,ht,fun j ne => (Function.update_of_ne ne _ _).symm⟩)
  apply weak L lt
  intro u hu
  choose t ht same using hu
  exact ⟨onScope w t,poly c t ht,fun j ne => congrArg (w j.1) (funext fun n => same n j ne)⟩

/-- The linked connected alternative in the solution-preserving part of
Zhuk's induction. The ambient instance may itself be an expanded covering.
No central congruence, prime label, common absorbing term or relaxed
solution is supplied by the caller. -/
theorem connectedAbsorbingLift [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (P : Instance X D) (w : Operation D (Fin s)) (S : Set P.C)
    (H : Geometry.ConnectedForks (Geometry.subsystem P S) w)
    (c : S) (i : P.scope c.1) (hw : WNU (w i.1)) (sp : IsSpecial (w i.1))
    (poly : Preserves P w) (sd : Geometry.SubdirectAtoms (Geometry.subsystem P S))
    (cycles : Geometry.ClosedPaths (Geometry.subsystem P S))
    (linked : ∀ a b : D i.1, ∃ q : Paths.Pattern (Geometry.subsystem P S) i.1 i.1, Paths.Realizes q a b)
    {V U : Restriction D} (inc : V ≤ U)
    (small : ∀ x a, (∀ j, a j ∈ V x) → w x a ∈ V x)
    (big : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (each : ∀ x, ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w x) t (V x) (U x))
    (crit : ∀ d : S, CriticalIn P w d.1 V) (large : ∃ v ∈ P.Sol, ∀ x, v x ∈ U x) :
    ∃ v ∈ P.Sol, ∀ x, v x ∈ V x := by
  let z := Geometry.node (Geometry.subsystem P S) c i
  obtain ⟨trace⟩ := H.properTrace (fun d => poly d.1) sd (fun d => (crit d).tuple poly) cycles z linked
  obtain ⟨ν,strict,central⟩ := trace.largerCentral hw sp
  have off : ∃ a b, ν.r a b ∧ ¬ (H.δ z).r a b := by
    classical
    by_contra! no
    exact strict.not_ge (fun _ _ h => no _ _ h)
  exact criticalAbsorbingLift c.1 i hw sp central poly (H.rect c i) (sd c i) (H.fork c i)
    off inc small big each (crit c).occurrence large
end
end Question13.Descent.AbsorbingTrace
