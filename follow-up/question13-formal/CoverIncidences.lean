import NoncentralCover

/-! From rectangular incidences, the term-condition centralizers and a
missing child value to an unsatisfiable pinned quotient at width k-1. -/
namespace Question13.Descent
open Coh
noncomputable section

variable {I : Type} {D : I → Type}
def Fork (R : Set ((i : I) → D i)) (i : I) (a b : D i) : Prop :=
  ∃ u ∈ R, ∃ v ∈ R, u i = a ∧ v i = b ∧ ∀ j, j ≠ i → u j = v j

/-- Rectangularity at coordinate i, written as exchange of the fourth corner. -/
def Rectangular [DecidableEq I] (R : Set ((i : I) → D i)) (i : I) : Prop :=
  ∀ a ∈ R, ∀ u ∈ R, ∀ v ∈ R, a i = u i →
    (∀ j, j ≠ i → u j = v j) → Function.update a i (v i) ∈ R

variable {X Y : Type} {A : X → Type} {s : ℕ} (w : ∀ x, (Fin s → A x) → A x)
variable (θ : ∀ x, Congruence (w x))

def Selection : Prop := ∀ x, (θ x).toSetoid = ⊥ ∨
  (Monolith (θ x) ∧ ¬ CentralMod (w x) (θ x).toSetoid ⊥)

variable (P : Instance X A) (p : Y → X) (J : Instance Y (fun y => A (p y)))
variable [DecidableEq Y]

def Incidences : Prop := ∀ c : J.C,
  (∀ a : (x : X) → A x, proj (J.scope c) (fun y => a (p y)) ∈ J.rel c) ∨
  ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
    (∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c) ∧
    ∀ i : J.scope c, Rectangular (J.rel c) i ∧
      ∃ δ ν : Congruence (w (p i.1)), δ.toSetoid < ν.toSetoid ∧
        CentralMod (w (p i.1)) ν.toSetoid δ.toSetoid ∧
        ∀ a b, δ.r a b ↔ Fork (J.rel c) i a b

theorem foldOfIncidences (sel : Selection w θ) (cert : Incidences w P p J) :
    Folded P p J (fun x => (θ x).toSetoid) := by
  classical
  intro c
  rcases cert c with h | ⟨d,inc,weak,H⟩
  · exact Or.inl h
  · refine Or.inr ⟨d,inc,weak,?_⟩
    intro a b ha rel
    apply saturate a b (J.rel c) (fun i => (θ (p i.1)).toSetoid) ha rel
    intro t ht i z hz
    obtain ⟨rect,δ,ν,lt,cent,fork⟩ := H i
    have incl : (θ (p i.1)).toSetoid ≤ δ.toSetoid := by
      rcases sel (p i.1) with e | ⟨m,nc⟩
      · rw [e]; exact bot_le
      · exact noncentralMonolith _ δ ν m nc lt cent
    obtain ⟨u,hu,v,hv,eq₁,eq₂,off⟩ := (fork _ _).mp (incl hz)
    rw [← eq₂]
    exact rect t ht u hu v hv eq₁.symm off

theorem onePinFromCover [DecidableEq X] (sel : Selection w θ) (cert : Incidences w P p J)
    (y : Y) (a : A (p y)) (missing : ∀ t ∈ J.Sol, t y ≠ a) {k l : ℕ} (budget : 1+l ≤ k)
    (F : Family P k) (u : Local A {p y}) (val : u ⟨p y,Finset.mem_singleton_self _⟩ = a)
    (hu : u ∈ F.kept ⟨{p y},by simp; omega⟩) :
    let label := π (fun x => (θ x).toSetoid)
    let Q := (P.image label).pin {p y} (point label u)
    accepts Q l ∧ ¬ Q.Sol.Nonempty :=
  missingPin P p J _ (foldOfIncidences w θ P p J sel cert) y a missing budget F u val hu
end
end Question13.Descent
