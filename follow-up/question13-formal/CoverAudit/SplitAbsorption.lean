import CoverAudit.AbsorbingTrace

/-! The central-pair absorption lemma applied to an actual split occurrence
of a rectangular constraint. An absorbing restriction retains a solution
when the split instance has a restricted solution at a central relaxation. -/
namespace Question13.Descent.AbsorbingTrace
open Coh Relational Special
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
abbrev Restriction (D : X → Type) := (x : X) → Set (D x)

theorem WTerm.preserves {N : Type} (t : WTerm s N) (poly : Preserves P w) :
    Preserves P (fun x a => t.eval (w x) a) := by
  induction t with
  | var j => exact fun _ _ h => h j
  | node args ih =>
    intro c a h
    exact poly c (fun j => onScope (fun x u => (args j).eval (w x) u) a)
      (fun j => ih j c a h)

/-- The first entry is the original variable, the second is its copy at the
one distinguished occurrence. The old variables obey the unary restriction.
The new copy has its full sort in both trials, as in Theorem 41(2). -/
def splitPairs (P : Instance X D) (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    (U : Restriction D) : Set (D i.1 × D i.1) :=
  {p | ∃ a : (x : X) → D x, a i.1 = p.1 ∧ (∀ x, a x ∈ U x) ∧
    (∀ d, d ≠ c → proj (P.scope d) a ∈ P.rel d) ∧
      Function.update (proj (P.scope c) a) i p.2 ∈ P.rel c}

private theorem split_mono (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    {V U : Restriction D} (inc : V ≤ U) : splitPairs P c i V ⊆ splitPairs P c i U := by
  rintro p ⟨a,e,h,other,row⟩
  exact ⟨a,e,fun x => inc x (h x),other,row⟩

private theorem split_combine {N : Type} (op : Operation D N) (hp : Preserves P op)
    (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] {U : N → Restriction D} {V : Restriction D}
    (safe : ∀ x (u : N → D x), (∀ n, u n ∈ U n x) → op x u ∈ V x)
    (p : N → D i.1 × D i.1) (hit : ∀ n, p n ∈ splitPairs P c i (U n)) :
    (op i.1 (fun n => (p n).1),op i.1 (fun n => (p n).2)) ∈ splitPairs P c i V := by
  choose a e h other row using hit
  let v (x : X) := op x (fun n => a n x)
  refine ⟨v,congrArg (op i.1) (funext e),fun x => safe x _ (fun n => h n x),
    fun d ne => hp d (fun n => proj (P.scope d) (a n)) (fun n => other n d ne),?_⟩
  let t (n : N) := Function.update (proj (P.scope c) (a n)) i (p n).2
  have eq : onScope op t = Function.update (proj (P.scope c) v) i (op i.1 (fun n => (p n).2)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [t,onScope]
    · simp [t,onScope,v,proj,Function.update_of_ne hj]
  exact eq ▸ hp c t row

private theorem split_absorbs {m : ℕ} (t : WTerm s (Fin m)) (poly : Preserves P w)
    {V U : Restriction D} (inc : V ≤ U)
    (absorb : ∀ x (u : Fin m → D x), (∀ n, u n ∈ U x) → ∀ j,
      (∀ n, n ≠ j → u n ∈ V x) → t.eval (w x) u ∈ V x)
    (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] :
    AbsorbingTerm t (w i.1) (splitPairs P c i U) (splitPairs P c i V) := by
  classical
  intro p hp j each
  let B (n : Fin m) := if n = j then U else V
  have h (n : Fin m) : p n ∈ splitPairs P c i (B n) := by
    by_cases e : n = j
    · simpa [B,e] using hp n
    · simpa [B,e] using each n e
  apply split_combine (fun x u => t.eval (w x) u) (t.preserves poly) c i (U := B) _ p h
  intro x u hu
  refine absorb x u ?_ j ?_
  · intro n
    by_cases e : n = j
    · simpa [B,e] using hu n
    · exact inc x (by simpa [B,e] using hu n)
  · intro n e
    simpa [B,e] using hu n

private theorem unsplit (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    (rect : Rectangular (P.rel c) i) {V : Restriction D} {a b : D i.1}
    (pair : (a,b) ∈ splitPairs P c i V) (fork : Fork (P.rel c) i b a) :
    ∃ v ∈ P.Sol, ∀ x, v x ∈ V x := by
  obtain ⟨v,e,hV,other,row⟩ := pair
  obtain ⟨u,hu,z,hz,ub,za,same⟩ := fork
  let q := proj (P.scope c) v
  have h := rect (Function.update q i b) row u hu z hz ((Function.update_self ..).trans ub.symm) same
  have eq : Function.update (Function.update q i b) i (z i) = q := by
    funext j
    by_cases hj : j = i
    · subst j; simpa [q,proj] using za.trans e.symm
    · simp [Function.update_of_ne hj]
  refine ⟨v,fun d => ?_,hV⟩
  by_cases hd : d = c
  · subst d; exact (congrArg (· ∈ P.rel c) eq).mp h
  · exact other d hd

/-- Solvability across an absorbing domain restriction for a split
rectangular occurrence. The large solution supplies the diagonal. The small
split solution need only have its two copies related by ν. Recombining them
produces a genuine solution of the original instance inside V. -/
theorem splitAbsorbingLift {m : ℕ} (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    {δ ν : Congruence (w i.1)} (hw : WNU (w i.1)) (sp : IsSpecial (w i.1))
    (central : CentralMod (w i.1) ν.toSetoid δ.toSetoid)
    (poly : Preserves P w) (rect : Rectangular (P.rel c) i)
    (fork : ∀ a b, δ.r a b → Fork (P.rel c) i a b) {V U : Restriction D} (inc : V ≤ U)
    (closed : ∀ x (u : Fin s → D x), (∀ j, u j ∈ V x) → w x u ∈ V x)
    (t : WTerm s (Fin m))
    (absorb : ∀ x (u : Fin m → D x), (∀ n, u n ∈ U x) → ∀ j,
      (∀ n, n ≠ j → u n ∈ V x) → t.eval (w x) u ∈ V x)
    (large : ∃ v ∈ P.Sol, ∀ x, v x ∈ U x)
    (relaxed : ∃ a b, (a,b) ∈ splitPairs P c i V ∧ ν.r a b) :
    ∃ v ∈ P.Sol, ∀ x, v x ∈ V x := by
  obtain ⟨v,hv,hU⟩ := large
  have diag : (v i.1,v i.1) ∈ splitPairs P c i U := by
    refine ⟨v,rfl,hU,fun d _ => hv d,?_⟩
    simpa [proj] using hv c
  have comp : PairClosed (w i.1) (splitPairs P c i V) := by
    intro a b h
    exact split_combine w poly c i (U := fun _ => V) closed (fun j => (a j,b j)) h
  obtain ⟨a,b,pair,rel⟩ := meetsFork hw sp central (split_mono c i inc) comp ⟨_,diag⟩
    relaxed t (split_absorbs t poly inc absorb c i)
  exact unsplit c i rect pair (fork b a (δ.symm rel))
end
end Question13.Descent.AbsorbingTrace
