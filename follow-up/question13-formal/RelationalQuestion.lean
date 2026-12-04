import StableOperations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sigma

/-! The fixed-template, arbitrary-input quantifiers in MFCS 2022, Question 13.
An input relation occurrence is a tuple of variables. A repeated variable has
one value throughout its occurrence, including when a coordinate is repeated.
A nullary relation contributes a constraint on the empty set. -/
namespace Question13.Relational
open Coh
noncomputable section

structure Signature where
  Symbol : Type
  [finite : Finite Symbol]
  arity : Symbol → ℕ
attribute [instance] Signature.finite
abbrev Structure (σ : Signature) (A : Type) := (r : σ.Symbol) → Set (Fin (σ.arity r) → A)

def Hom {σ : Signature} {X A : Type} (I : Structure σ X) (B : Structure σ A) (f : X → A) : Prop :=
  ∀ r s, s ∈ I r → (f ∘ s) ∈ B r

def tupleScope {X : Type} [DecidableEq X] {r : ℕ} (t : Fin r → X) : Finset X :=
  Finset.univ.image t
def occurrence {X : Type} [DecidableEq X] {r : ℕ} (t : Fin r → X) (i : Fin r) : tupleScope t :=
  ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def toInstance {σ : Signature} {X A : Type} [Finite X] [DecidableEq X] (I : Structure σ X)
    (B : Structure σ A) : Instance X (fun _ => A) where
  C := (r : σ.Symbol) × (I r)
  finiteC := by
    classical
    letI := Fintype.ofFinite X
    letI := Fintype.ofFinite σ.Symbol
    letI (r : σ.Symbol) : Fintype (I r) := Fintype.ofFinite _
    exact Finite.of_fintype _
  scope c := tupleScope c.2.1
  rel c := {s | (s ∘ occurrence c.2.1) ∈ B c.1}

theorem sol_iff_hom {σ : Signature} {X A : Type} [Finite X] [DecidableEq X] (I : Structure σ X)
    (B : Structure σ A) (f : X → A) : f ∈ (toInstance I B).Sol ↔ Hom I B f :=
  ⟨fun h r t ht => h ⟨r,t,ht⟩,fun h c => h c.1 c.2.1 c.2.2⟩

/-- A local tuple is legal precisely when it is a partial homomorphism on
the substructure induced by its domain. -/
theorem legal_iff_partialHom {σ : Signature} {X A : Type} [Finite X] [DecidableEq X]
    (I : Structure σ X) (B : Structure σ A) {U : Finset X} (t : Local (fun _ => A) U) :
    (toInstance I B).Legal t ↔
      ∀ r (a : Fin (σ.arity r) → X), a ∈ I r → ∀ ha : ∀ j, a j ∈ U,
        (fun j => t ⟨a j,ha j⟩) ∈ B r := by
  constructor
  · intro legal r a ha inc
    have inside : tupleScope a ⊆ U := by
      intro x h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact inc j
    exact legal ⟨r,a,ha⟩ inside
  · rintro admissible ⟨r,a,ha⟩ inside
    exact admissible r a ha (fun j => inside (occurrence a j).2)

def bound (σ : Signature) : ℕ := by
  classical
  letI := Fintype.ofFinite σ.Symbol
  exact max 1 (Finset.univ.sup σ.arity)

theorem bound_ge_one (σ : Signature) : 1 ≤ bound σ := le_max_left _ _

theorem arity {σ : Signature} {X A : Type} [Finite X] [DecidableEq X] (I : Structure σ X)
    (B : Structure σ A) : (toInstance I B).Arity (bound σ) := by
  classical
  letI := Fintype.ofFinite σ.Symbol
  rintro ⟨r,t,ht⟩
  have h : (tupleScope t).card ≤ σ.arity r := by
    simpa [tupleScope] using (Finset.card_image_le (s := Finset.univ) (f := t))
  exact h.trans ((Finset.le_sup (f := σ.arity) (Finset.mem_univ r)).trans (le_max_right _ _))

def PreservesTemplate {σ : Signature} {A : Type} (B : Structure σ A) {s : ℕ}
    (w : (Fin s → A) → A) : Prop :=
  ∀ r (t : Fin s → Fin (σ.arity r) → A), (∀ j, t j ∈ B r) →
    (fun i => w (fun j => t j i)) ∈ B r
theorem preservesInput {σ : Signature} {X A : Type} [Finite X] [DecidableEq X] (I : Structure σ X)
    (B : Structure σ A) {s : ℕ} (w : (Fin s → A) → A) (hw : PreservesTemplate B w) :
    Coh.Preserves (toInstance I B) (fun _ => w) :=
  fun c t ht => hw c.1 (fun j => t j ∘ occurrence c.2.1) ht

def WNU {s : ℕ} {A : Type} (w : (Fin s → A) → A) : Prop :=
  3 ≤ s ∧ (∀ a, w (fun _ => a) = a) ∧ ∀ (a b : A) (i j : Fin s),
    w (Function.update (fun _ => a) i b) = w (Function.update (fun _ => a) j b)

def Question13Statement : Prop :=
  ∀ (σ : Signature) (A : Type) [Finite A] (B : Structure σ A),
    (∃ (s : ℕ) (w : (Fin s → A) → A), WNU w ∧ PreservesTemplate B w) →
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      accepts (toInstance I B) k ↔ ∃ f : X → A, Hom I B f

/-- Check the base case of cardinal induction on actual multisorted instances.
Empty domains are allowed. A surviving singleton supplies its value. -/
theorem subsingleton_decides {X : Type} {D : X → Type} [∀ x, Subsingleton (D x)]
    [DecidableEq X] (P : Instance X D) {r : ℕ} (hr : 1 ≤ r) (ar : P.Arity r) :
    accepts P r ↔ P.Sol.Nonempty := by
  constructor
  · intro h
    obtain ⟨F⟩ := (accepts_iff _ _).mp h
    let a (x : X) : D x :=
      (F.inhabited ⟨{x},by simpa using hr⟩).choose ⟨x,Finset.mem_singleton_self _⟩
    refine ⟨a,fun c => ?_⟩
    obtain ⟨t,ht⟩ := F.inhabited ⟨P.scope c,ar c⟩
    have eq : proj (P.scope c) a = t := funext fun _ => Subsingleton.elim _ _
    rw [eq]
    exact F.legal _ _ ht c (by rfl)
  · rintro ⟨a,ha⟩
    exact (accepts_iff _ _).mpr ⟨dirac a ha r⟩

theorem of_uniform_width (uniform : ∀ n s r : ℕ, ∃ k : ℕ, ∀ {X A : Type}
    [Finite X] [Finite A] [DecidableEq X] (P : Instance X (fun _ => A))
    (w : (Fin s → A) → A), Nat.card A ≤ n → WNU w → Coh.Preserves P (fun _ => w) →
    P.Arity r → accepts P k → P.Sol.Nonempty) : Question13Statement := by
  intro σ A _ B h
  obtain ⟨s,w,hw,hp⟩ := h
  obtain ⟨k,g⟩ := uniform (Nat.card A) s (bound σ)
  refine ⟨k,fun X _ _ I => ⟨?_,?_⟩⟩
  · intro accepted
    obtain ⟨f,hf⟩ := g (toInstance I B) w (le_refl _) hw (preservesInput I B w hp)
      (arity I B) accepted
    exact ⟨f,(sol_iff_hom I B f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact (accepts_iff _ _).mpr ⟨dirac f ((sol_iff_hom I B f).mpr hf) _⟩
end
end Question13.Relational
