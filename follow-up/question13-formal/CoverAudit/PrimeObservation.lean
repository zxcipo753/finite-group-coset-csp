import CoverAudit.ScoredOccurrence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Separate an unrealizable vector of prime-field observations by one
affine functional. The vector records every root occurrence separately
before imposing a common class, so unrestricted solutions still supply
all diagonal pairs at a subdirect constraint position. -/
namespace Question13.Geometry
open Coh Descent Relational AbsorbingTrace
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s p : ℕ} [Fact p.Prime]
  {P : Instance X D} {w : Operation D (Fin s)} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

private theorem arityAction (h : (s : ZMod p) = 1) (a : V) : s • a = a := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),h,one_smul]

theorem sumTwoExceptions (h : (s : ZMod p) = 1) (i j : Fin s) (ne : i ≠ j) (x a b : V) :
    (∑ k : Fin s, if k = i then x else if k = j then b else a) = x-a+b := by
  have eq (k : Fin s) : (if k = i then x else if k = j then b else a) =
      a + (if k = i then x-a else 0) + (if k = j then b-a else 0) := by
    by_cases e : k = i
    · subst k; simp [ne]
    by_cases f : k = j
    · subst k; simp [ne.symm]
    · simp [e,f]
  simp only [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    arityAction h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  abel

private theorem sumCancel {G : Type} [AddCommGroup G] (i : Fin s) (a b : Fin s → G)
    (same : ∀ j, j ≠ i → a j = b j) (equal : ∑ j, a j = ∑ j, b j) : a i = b i := by
  have rest : (∑ j ∈ Finset.univ.erase i, a j) = ∑ j ∈ Finset.univ.erase i, b j :=
    Finset.sum_congr rfl (fun j h => same j (Finset.mem_erase.mp h).1)
  have eq := (Finset.sum_erase_add _ a (Finset.mem_univ i)).trans
    (equal.trans (Finset.sum_erase_add _ b (Finset.mem_univ i)).symm)
  rw [rest] at eq
  exact add_left_cancel eq

/-- Produce the score from the true solution set; no functional or
description of its affine span is supplied by the caller. -/
theorem primeObservationScore (hs : 2 ≤ s) (arity : (s : ZMod p) = 1)
    (hp : Preserves P w) (live : P.Sol.Nonempty) (read : Assign D → V)
    (linear : ∀ f : Fin s → Assign D, read (fun x => w x (fun n => f n x)) = ∑ n, read (f n))
    (target : V) (absent : target ∉ read '' P.Sol) :
    ∃ L : AssignmentScore w (ZMod p), L.op = (fun v => ∑ n, v n) ∧ L.zero = 0 ∧
      (∀ f ∈ P.Sol, L.score f = L.zero) ∧
      ∀ f, read f = target → L.score f ≠ L.zero := by
  classical
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let S := read '' P.Sol
  have heap {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : a-b+c ∈ S := by
    obtain ⟨f,hf,rfl⟩ := ha
    obtain ⟨g,hg,rfl⟩ := hb
    obtain ⟨v,hv,rfl⟩ := hc
    let t (k : Fin s) := if k = i then f else if k = j then v else g
    have good (n : Fin s) : t n ∈ P.Sol := by dsimp [t]; split_ifs <;> assumption
    refine ⟨_,(fun d => hp d (fun n => proj _ (t n)) (fun n => good n d)),(linear t).trans ?_⟩
    convert sumTwoExceptions arity i j ne (read f) (read g) (read v) using 1
    apply Finset.sum_congr rfl
    intro n _
    dsimp [t]
    split_ifs <;> rfl
  obtain ⟨base,hbase⟩ := live
  let o := read base
  have ho : o ∈ S := ⟨base,hbase,rfl⟩
  let H : AddSubgroup V := {
    carrier := {v | v+o ∈ S}
    zero_mem' := by simpa using ho
    add_mem' := fun {a b} ha hb => by
      have eq : (a+o)-o+(b+o) = a+b+o := by abel
      exact (congrArg (· ∈ S) eq).mp (heap ha ho hb)
    neg_mem' := fun {a} ha => by
      have eq : o-(a+o)+o = -a+o := by abel
      exact (congrArg (· ∈ S) eq).mp (heap ho ha ho) }
  let M : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p H
  have away : target-o ∉ M := by
    intro h
    exact absent (show target ∈ S by simpa using (show (target-o)+o ∈ S from h))
  obtain ⟨φ,nonzero,ann⟩ := M.exists_dual_map_eq_bot_of_notMem away inferInstance
  let L : AssignmentScore w (ZMod p) := {
    score := fun f => φ (read f-o)
    op := fun u => ∑ n, u n
    zero := 0
    zeroOp := by simp
    cancel := sumCancel
    mix := fun f => by
      rw [linear,← map_sum,Finset.sum_sub_distrib]
      simp [arityAction arity] }
  refine ⟨L,rfl,rfl,fun f hf => ?_,fun f e => ?_⟩
  · have inM : read f-o ∈ M := show (read f-o)+o ∈ S by simpa using (show read f ∈ S from ⟨f,hf,rfl⟩)
    have im : φ (read f-o) ∈ M.map φ := ⟨_,inM,rfl⟩
    exact (show φ (read f-o) ∈ (⊥ : Submodule (ZMod p) (ZMod p)) from ann ▸ im)
  · exact fun bad => nonzero ((congrArg (fun x => φ (x-o)) e).symm.trans bad)

/-- An actual missing vector at a prime affine quotient upgrades a
critical rectangular occurrence to a full-trace self-bridge. -/
theorem labelsOfPrimeObservation (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]
    {δ : Congruence (w i.1)} (hw : WNU (w i.1)) (arity : (s : ZMod p) = 1)
    (poly : Preserves P w) (subdirect : ∀ a : D i.1, ∃ f ∈ P.Sol, f i.1 = a)
    (rect : Rectangular (P.rel c) i) (fork : ∀ a b, Fork (P.rel c) i a b ↔ δ.r a b)
    (read : Assign D → V)
    (linear : ∀ f : Fin s → Assign D, read (fun x => w x (fun n => f n x)) = ∑ n, read (f n))
    {U : Restriction D} (crit : CriticalIn P w c U) (target : V)
    (trial : ∀ f, (∀ x, f x ∈ U x) → read f = target) (absent : target ∉ read '' P.Sol) :
    Nonempty (FaithfulLabels (w i.1) δ (fun v : Fin s → ZMod p => ∑ n, v n) 0) := by
  obtain ⟨f,_,_,_,_⟩ := crit.witness
  obtain ⟨g,hg,_⟩ := subdirect (f i.1)
  obtain ⟨L,sum,z,zero,nonzero⟩ := primeObservationScore (Nat.le_trans (by decide : 2 ≤ 3) hw.1)
    arity poly ⟨g,hg⟩ read linear target absent
  have labels := faithfulLabelsOfScore c i hw poly subdirect rect fork L zero crit (fun a h => nonzero a (trial a h))
  rwa [sum,z] at labels
end
end Question13.Geometry
