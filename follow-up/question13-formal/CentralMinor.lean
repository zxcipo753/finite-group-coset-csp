import SpecialWNU
import NoncentralCover
import CentralRetraction

/-! A weak difference term on the central fibres can be obtained directly
from a special WNU. If two congruent exceptional entries give equal outputs,
centrality lets us replace them in every surrounding tuple at every position.
Idempotency then forces the two exceptional entries to be equal. -/
namespace Question13.Special
open Coh Descent Relational
noncomputable section
variable {A : Type} {s : ℕ} (w : (Fin s → A) → A) (θ : Congruence w)

theorem fibreInject (hw : WNU w) (hc : CentralMod w θ.toSetoid ⊥) (a : A) (i : Fin s)
    {u v : A} (rel : θ.r u v) (same : w (exceptAt a u i) = w (exceptAt a v i)) : u = v := by
  classical
  have atPos (j : Fin s) : w (exceptAt a u j) = w (exceptAt a v j) := by
    simp only [except_eq] at same ⊢
    exact (hw.2.2 a u j i).trans (same.trans (hw.2.2 a v i j))
  have exchange (p : Fin s → A) (j : Fin s) :
      w (Function.update p j u) = w (Function.update p j v) := by
    have sq : Square w θ.toSetoid (w (exceptAt a u j)) (w (exceptAt a v j))
        (w (Function.update p j u)) (w (Function.update p j v)) := by
      apply Square.op
      intro t
      by_cases e : t = j
      · subst t
        simpa [exceptAt] using (Square.col (w := w) (θ := θ.toSetoid) rel)
      · simpa [exceptAt,Function.update_apply,e] using Square.row (w := w) (θ := θ.toSetoid) a (p t)
    exact hc sq (atPos j)
  let hybrid (S : Finset (Fin s)) (j : Fin s) := if j ∈ S then v else u
  have hval (S : Finset (Fin s)) : w (hybrid S) = u := by
    induction S using Finset.induction_on with
    | empty => simpa [hybrid] using hw.2.1 u
    | @insert j S hj ih =>
      have before : Function.update (hybrid S) j u = hybrid S := by
        funext z
        by_cases h : z = j
        · subst z; simp [hybrid,hj]
        · simp [Function.update_of_ne h]
      have after : Function.update (hybrid S) j v = hybrid (insert j S) := by
        funext z
        by_cases h : z = j
        · subst z; simp [hybrid]
        · simp [hybrid,Function.update_of_ne h,h]
      have eq := exchange (hybrid S) j
      rw [before,after] at eq
      exact eq.symm.trans ih
  exact (hval Finset.univ).symm.trans (by simpa [hybrid] using hw.2.1 v)

theorem exceptionOnClass (hw : WNU w) (spec : IsSpecial w) (central : CentralMod w θ.toSetoid ⊥)
    {a b : A} (related : θ.r a b) (i : Fin s) : w (exceptAt a b i) = b := by
  have pair : θ.r (w (exceptAt a b i)) (w (fun _ => b)) := by
    apply θ.stable
    intro j
    by_cases e : j = i
    · subst j
      rw [show exceptAt a b i i = b by simp [exceptAt]]
    · simpa [exceptAt,Function.update_apply,e] using related
  rw [hw.2.1 b] at pair
  exact fibreInject w θ hw central a i pair (spec a b i)

def triple {B : Type} (i j : Fin s) (a b c : B) (t : Fin s) : B :=
  if t = i then a else if t = j then c else b

def minor (i j : Fin s) (a b c : A) := w (triple i j a b c)

theorem minorLayer (hw : WNU w) (spec : IsSpecial w) (hc : CentralMod w θ.toSetoid ⊥)
    (i j : Fin s) (ne : i ≠ j) :
    ∃ L : Retraction.Layer A, L.η = θ.toSetoid ∧ L.d = minor w i j := by
  classical
  refine ⟨{d := minor w i j, η := θ.toSetoid, compatible := ?_, central := ?_, left := ?_, right := ?_},rfl,rfl⟩
  · intro a b c e f g ha hb hd
    apply θ.stable
    intro t
    unfold triple
    split_ifs <;> assumption
  · intro a b c d sq top
    apply hc _ top
    clear top
    induction sq with
    | row => exact Square.row _ _
    | col h => exact Square.col h
    | app _ _ _ ha hb hd =>
      apply Square.op
      intro t
      unfold triple
      split_ifs <;> assumption
  · intro a b rel
    have eq : triple i j a a b = exceptAt a b j := by
      funext t
      by_cases e : t = i
      · subst t; simp [triple,exceptAt,Function.update_apply,ne]
      · simp [triple,exceptAt,Function.update_apply,e]
    unfold minor
    rw [eq]
    exact exceptionOnClass w θ hw spec hc rel j
  · intro a b rel
    have eq : triple i j a b b = exceptAt b a i := by
      funext t; simp [triple,exceptAt,Function.update_apply]
    unfold minor
    rw [eq]
    exact exceptionOnClass w θ hw spec hc (θ.symm rel) i

theorem commonLayers {X : Type} {D : X → Type} (P : Instance X D) (w : Operation D (Fin s))
    (hs : 3 ≤ s) (h : ∀ x, WNU (w x)) (sp : ∀ x, IsSpecial (w x)) (poly : Preserves P w)
    (η : ∀ x, Congruence (w x)) (cent : ∀ x, CentralMod (w x) (η x).toSetoid ⊥) :
    ∃ L : ∀ x, Retraction.Layer (D x), (∀ x, (L x).η = (η x).toSetoid) ∧
      Retraction.Compatible P L := by
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have ne : i ≠ j := by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)
  choose L eq form using fun x => minorLayer (w x) (η x) (h x) (sp x) (cent x) i j ne
  refine ⟨L,eq,?_⟩
  intro c a b d ha hb hd
  have legal (t : Fin s) : triple i j a b d t ∈ P.rel c := by
    unfold triple
    split_ifs <;> assumption
  have eval : onScope w (triple i j a b d) =
      (fun z : P.scope c => (L z.1).d (a z) (b z) (d z)) := by
    funext z
    rw [form z.1]
    apply congrArg (w z.1)
    funext t
    simp only [triple]
    split_ifs <;> rfl
  exact eval ▸ poly c _ legal
end
end Question13.Special
