import RelationalQuestion
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Function.Iterate

/-! Uniform special-WNU preprocessing. All unary maps on all carriers of size
at most n have a common positive idempotent power. A complete operation tree
of that depth makes the one-exception unary maps idempotent. -/
namespace Question13.Special
open Coh Relational
noncomputable section

private theorem idempotentPower {A : Type} [Finite A] (f : A → A) :
    ∃ e : ℕ, 0 < e ∧ ∀ a, f^[e] (f^[e] a) = f^[e] a := by
  classical
  letI := Fintype.ofFinite A
  obtain ⟨i,j,eq,ne⟩ : ∃ i j : ℕ, f^[i] = f^[j] ∧ i ≠ j := by
    simpa [Function.Injective] using not_injective_infinite_finite (fun k : ℕ => f^[k])
  have ordered (i j : ℕ) (lt : i < j) (eq : f^[i] = f^[j]) :
      ∃ e : ℕ, 0 < e ∧ ∀ a, f^[e] (f^[e] a) = f^[e] a := by
    let d := j-i
    have hd : 0 < d := by dsimp [d]; omega
    have period (t : ℕ) (ht : i ≤ t) : f^[t+d] = f^[t] := by
      have h₁ : t+d = (t-i)+j := by dsimp [d]; omega
      have h₂ : t = (t-i)+i := by omega
      calc f^[t+d] = f^[(t-i)+j] := congrArg _ h₁
           _ = f^[(t-i)+i] := by simp only [Function.iterate_add,eq]
           _ = f^[t] := congrArg _ h₂.symm
    have many (t : ℕ) (ht : i ≤ t) (k : ℕ) : f^[t+d*k] = f^[t] := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ,← Nat.add_assoc,period _ (by omega),ih]
    let e := d*(i+1)
    have ei : i+1 ≤ e := by simpa [e] using Nat.mul_le_mul_right (i+1) hd
    refine ⟨e,by omega,fun a => ?_⟩
    rw [← Function.iterate_add_apply]
    exact congrFun (many e (by omega) (i+1)) a
  rcases lt_or_gt_of_ne ne with h | h
  · exact ordered i j h eq
  · exact ordered j i h eq.symm

private abbrev States (n : ℕ) := (k : Fin (n+1)) × ((Fin k.1 → Fin k.1) × Fin k.1)

theorem uniformPower (n : ℕ) : ∃ e : ℕ, 0 < e ∧
    ∀ (A : Type) [Finite A] (_ : Nat.card A ≤ n) (f : A → A) (a : A),
      f^[e] (f^[e] a) = f^[e] a := by
  classical
  let move (v : States n) : States n := ⟨v.1,v.2.1,v.2.1 v.2.2⟩
  obtain ⟨e,pos,h⟩ := idempotentPower move
  refine ⟨e,pos,?_⟩
  intro A _ hn f a
  let eq := Finite.equivFin A
  let k : Fin (n+1) := ⟨Nat.card A,by omega⟩
  let g (y : Fin k.1) := eq (f (eq.symm y))
  let tag (a : A) : States n := ⟨k,g,eq a⟩
  have inj : Function.Injective tag := by
    intro a b e
    exact eq.injective (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj e).2))
  have hom : Function.Semiconj tag f move := by
    intro b
    simp [tag,move,g]
  apply inj
  rw [hom.iterate_right e,hom.iterate_right e]
  exact h (tag a)

def Leaves (s : ℕ) : ℕ → Type
  | 0 => Unit
  | e+1 => Fin s × Leaves s e

instance leafFintype (s e : ℕ) : Fintype (Leaves s e) := by
  induction e with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ e ih => exact inferInstanceAs (Fintype (Fin s × Leaves s e))

def tree {s : ℕ} {A : Type} (w : (Fin s → A) → A) : (e : ℕ) → (Leaves s e → A) → A
  | 0, a => a ()
  | e+1, a => w (fun j => tree w e (fun i => a (j,i)))

theorem constant {s : ℕ} {A : Type} (w : (Fin s → A) → A) (h : WNU w) (e : ℕ) (a : A) :
    tree w e (fun _ => a) = a := by
  induction e with
  | zero => rfl
  | succ e ih => simpa only [tree,ih] using h.2.1 a

def exceptAt {I A : Type} (a b : A) (i : I) : I → A := by
  classical
  exact Function.update (fun _ => a) i b

theorem except_eq {I A : Type} [DecidableEq I] (a b : A) (i : I) :
    exceptAt a b i = Function.update (fun _ => a) i b := by
  funext j
  by_cases e : j = i <;> simp [exceptAt,Function.update_apply,e]

theorem single {s : ℕ} {A : Type} (w : (Fin s → A) → A) (h : WNU w) (zero : Fin s)
    (e : ℕ) (i : Leaves s e) (a b : A) :
    tree w e (exceptAt a b i) =
      (fun z => w (exceptAt a z zero))^[e] b := by
  classical
  induction e with
  | zero =>
    change exceptAt a b i (() : Leaves s 0) = b
    have same : (() : Leaves s 0) = i := by cases i; rfl
    rw [same, except_eq]
    exact Function.update_self _ _ _
  | succ e ih =>
    obtain ⟨q,i⟩ := i
    have part (j : Fin s) : tree w e (fun t : Leaves s e => exceptAt a b (q,i) (j,t)) =
        exceptAt a ((fun z => w (exceptAt a z zero))^[e] b) q j := by
      by_cases same : j = q
      · subst j
        have eq : (fun t : Leaves s e => exceptAt a b (q,i) (q,t)) = exceptAt a b i := by
          funext t; simp [exceptAt,Function.update_apply]
        rw [eq,ih]
        simp [exceptAt]
      · have eq : (fun t : Leaves s e => exceptAt a b (q,i) (j,t)) = (fun _ => a) := by
          funext t; simp [exceptAt,Function.update_apply,same]
        rw [eq,constant w h]
        simp [exceptAt,Function.update_apply,same]
    change w (fun j => tree w e (fun t : Leaves s e => exceptAt a b (q,i) (j,t))) = _
    rw [funext part,Function.iterate_succ_apply']
    simpa only [except_eq] using h.2.2 a ((fun z => w (exceptAt a z zero))^[e] b) q zero

theorem treePreserves {X : Type} {D : X → Type} {s : ℕ} (P : Instance X D)
    (w : Operation D (Fin s)) (h : Preserves P w) (e : ℕ) :
    Preserves P (fun x => tree (w x) e) := by
  intro c a ha
  induction e with
  | zero => exact ha ()
  | succ e ih =>
    exact h c (fun j => onScope (fun x => tree (w x) e) (fun t => a (j,t)))
      (fun j => ih (fun t => a (j,t)) (fun t => ha (j,t)))

def IsSpecial {s : ℕ} {A : Type} (w : (Fin s → A) → A) : Prop :=
  ∀ a b i, w (exceptAt a (w (exceptAt a b i)) i) = w (exceptAt a b i)

theorem preprocess (n s : ℕ) (hs : 3 ≤ s) : ∃ t : ℕ, 3 ≤ t ∧ ∀ {X : Type} {D : X → Type}
    [∀ x, Finite (D x)] (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nat.card (D x) ≤ n) → (∀ x, WNU (w x)) → Preserves P w →
    ∃ v : Operation D (Fin t), (∀ x, WNU (v x) ∧ IsSpecial (v x)) ∧ Preserves P v := by
  classical
  obtain ⟨e,pos,period⟩ := uniformPower n
  let t := Fintype.card (Leaves s e)
  let E := Fintype.equivFin (Leaves s e)
  have card (l : ℕ) : Fintype.card (Leaves s l) = s^l := by
    induction l with
    | zero => exact Fintype.card_unit
    | succ l ih =>
      change Fintype.card (Fin s × Leaves s l) = _
      simp [Fintype.card_prod,ih,pow_succ,Nat.mul_comm]
  have big : 3 ≤ t := by
    change 3 ≤ Fintype.card (Leaves s e)
    rw [card]
    obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [ej,pow_succ]
    exact hs.trans (by simpa using Nat.mul_le_mul_right s (Nat.pow_pos (by omega : 0<s) (n := j)))
  refine ⟨t,big,?_⟩
  intro X D _ P w size laws poly
  let v (x : X) (a : Fin t → D x) := tree (w x) e (a ∘ E)
  let zero : Fin s := ⟨0,by omega⟩
  have effect (x : X) (a b : D x) (i : Fin t) :
      v x (exceptAt a b i) = (fun z => w x (exceptAt a z zero))^[e] b := by
    unfold v
    have eq : exceptAt a b i ∘ E = exceptAt a b (E.symm i) := by
      funext j
      by_cases hit : E j = i
      · obtain rfl := hit; rw [E.symm_apply_apply]; simp [exceptAt,Function.comp_apply]
      · have ne : j ≠ E.symm i := fun h => hit (h ▸ E.apply_symm_apply i)
        simp [exceptAt,Function.comp_apply,Function.update_apply,hit,ne]
    rw [eq,single _ (laws x) zero]
  refine ⟨v,?_,?_⟩
  · intro x
    refine ⟨⟨big,constant (w x) (laws x) e,fun a b i j => by
      simpa only [except_eq] using (effect x a b i).trans (effect x a b j).symm⟩,?_⟩
    intro a b i
    simp only [effect]
    exact period _ (size x) _ b
  · intro c a ha
    exact treePreserves P w poly e c (fun j => a (E j)) (fun j => ha (E j))
end
end Question13.Special
