import NoncentralCover
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Basic

/-! A separating family of proper SI quotients for any nonsubdirectly
irreducible finite one-operation algebra. At most one factor is used per
ordered pair, with a bound independent of the input instance. -/
namespace Question13.Descent
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}
namespace Congruence

def equality (w : (Fin s → A) → A) : Congruence w where
  toSetoid := ⊥
  stable := fun h => congrArg w (funext h)

def separatedPair (w : (Fin s → A) → A) : Setoid A where
  r a b := ∀ θ : Congruence w, θ.toSetoid ≠ ⊥ → θ.r a b
  iseqv := ⟨fun a θ _ => θ.refl a,fun h θ n => θ.symm (h θ n),
    fun h h' θ n => θ.trans (h θ n) (h' θ n)⟩

theorem hasMonolith {a b : A} (ne : a ≠ b) (fixed : ∀ θ : Congruence w, θ.toSetoid ≠ ⊥ → θ.r a b) :
    ∃ θ : Congruence w, Monolith θ := by
  let θ : Congruence w := ⟨separatedPair w,fun h δ n => δ.stable (fun i => h i δ n)⟩
  refine ⟨θ,⟨?_,fun δ n _ _ h => h δ n⟩⟩
  intro bot
  have h : θ.toSetoid.r a b := fixed
  rw [bot] at h
  exact ne h

instance [Finite A] : Finite (Congruence w) := by
  classical
  letI := Fintype.ofFinite A
  let f (δ : Congruence w) : Set (A × A) := {p | δ.r p.1 p.2}
  have inj : Function.Injective f := by
    rintro ⟨α,hα⟩ ⟨β,hβ⟩ eq
    have e : α = β := Setoid.ext (fun a b => Set.ext_iff.mp eq (a,b))
    cases e
    rfl
  exact Finite.of_injective f inj

def label (δ : Congruence w) := Quotient.mk δ.toSetoid
def onQuotient (δ : Congruence w) (t : Fin s → Quotient δ.toSetoid) : Quotient δ.toSetoid :=
  δ.label (w (fun i => (t i).out))
theorem map_op (δ : Congruence w) (a : Fin s → A) :
    δ.label (w a) = δ.onQuotient (fun i => δ.label (a i)) :=
  Quotient.sound (δ.stable (fun i => Quotient.exact (Quotient.out_eq (δ.label (a i))).symm))

def pull (δ : Congruence w) (e : Congruence δ.onQuotient) : Congruence w where
  toSetoid := Setoid.comap δ.label e.toSetoid
  stable := by
    intro a b h
    change e.r (δ.label _) (δ.label _)
    rw [δ.map_op,δ.map_op]
    exact e.stable h

theorem properFactor [Finite A] (a b : A) (ne : a ≠ b)
    (notSI : ¬ ∃ θ : Congruence w, Monolith θ) :
    ∃ δ : Congruence w, δ.label a ≠ δ.label b ∧
      Nat.card (Quotient δ.toSetoid) < Nat.card A ∧
      ∃ μ : Congruence δ.onQuotient, Monolith μ := by
  classical
  let Z : Set (Congruence w) := {δ | ¬ δ.r a b}
  have has : Z.Nonempty := ⟨equality w,ne⟩
  obtain ⟨δ,hd,hmax⟩ := Set.Finite.exists_maximalFor Congruence.toSetoid Z (Set.toFinite _) has
  have maximal (e : Congruence w) (he : e ∈ Z) (le : δ.toSetoid ≤ e.toSetoid) :
      δ.toSetoid = e.toSetoid := le_antisymm le (hmax he le)
  have sep : δ.label a ≠ δ.label b := fun eq => hd (Quotient.exact eq)
  have nonzero : δ.toSetoid ≠ ⊥ := by
    intro bot
    apply notSI (hasMonolith ne ?_)
    intro e nontrivial
    by_contra omitted
    apply nontrivial
    exact ((maximal e omitted (bot ▸ bot_le)).symm.trans bot)
  have smaller : Nat.card (Quotient δ.toSetoid) < Nat.card A := by
    by_contra! h
    have inj := (show Function.Surjective δ.label from Quotient.exists_rep).bijective_of_nat_card_le h
    apply nonzero
    apply le_antisymm _ bot_le
    exact fun _ _ eq => inj.1 (Quotient.sound eq)
  refine ⟨δ,sep,smaller,hasMonolith sep ?_⟩
  intro e hn
  by_contra omitted
  have le : δ.toSetoid ≤ (δ.pull e).toSetoid := by
    intro x y h
    change e.r (δ.label x) (δ.label y)
    rw [show δ.label x = δ.label y from Quotient.sound h]
  have eq := maximal (δ.pull e) omitted le
  apply hn
  apply le_antisymm _ bot_le
  intro x y h
  obtain ⟨a,rfl⟩ := (Quotient.exists_rep x)
  obtain ⟨b,rfl⟩ := (Quotient.exists_rep y)
  have lift : (δ.pull e).toSetoid.r a b := h
  rw [← eq] at lift
  exact Quotient.sound lift

def Pairs (A : Type) := {p : A × A // p.1 ≠ p.2}

theorem factorCount [Finite A] : Nat.card (Pairs A) ≤ Nat.card A * Nat.card A := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (Subtype.val : Pairs A → A × A) Subtype.val_injective

theorem separating [Finite A] (notSI : ¬ ∃ θ : Congruence w, Monolith θ) :
    ∃ δ : Pairs A → Congruence w,
      Function.Injective (fun a i => (δ i).label a) ∧
      (∀ i, Nat.card (Quotient (δ i).toSetoid) < Nat.card A) ∧
      (∀ i, ∃ μ : Congruence (δ i).onQuotient, Monolith μ) := by
  choose δ sep small si using fun i : Pairs A => properFactor (w := w) i.1.1 i.1.2 i.2 notSI
  refine ⟨δ,?_,small,si⟩
  intro a b e
  by_contra ne
  let i : Pairs A := ⟨(a,b),ne⟩
  exact sep i (congrFun e i)
end Congruence
end
end Question13.Descent
