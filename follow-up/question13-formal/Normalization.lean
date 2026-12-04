import StableOperations

/-! Tighten each sort and primitive relation to the actual support of the
greatest stable family. The resulting domains have full unary support and
inherit every specified polymorphism. -/
namespace Question13.Coh.Normalize
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {k : ℕ}
variable (F : Family P k) (hk : 1 ≤ k)

def unary (x : X) : Set (D x) := {a | ∃ s : Local D {x},
    s ∈ fixpoint P k ⟨{x},by simpa using hk⟩ ∧ s ⟨x,Finset.mem_singleton_self _⟩ = a}
abbrev Dom (x : X) : Type := ↥(unary (P := P) hk x)

include F in
theorem on_unary (U : Ctx X k) (s : Local D U.1) (hs : s ∈ fixpoint P k U)
    (i : U.1) : s i ∈ unary (P := P) hk i.1 := by
  have inc : {i.1} ⊆ U.1 := Finset.singleton_subset_iff.mpr i.2
  exact ⟨res inc s,F.greatest.down _ _ inc s hs,rfl⟩

include F in
def retract (x : X) (a : D x) : Dom (P := P) hk x := by
  classical
  by_cases ha : a ∈ unary (P := P) hk x
  · exact ⟨a,ha⟩
  · let n := F.inhabited ⟨{x},by simpa using hk⟩
    exact ⟨_,n.choose,⟨F,n.choose_spec⟩,rfl⟩

theorem retract_eq {x : X} {a : D x} (ha : a ∈ unary (P := P) hk x) :
    (retract F hk x a).1 = a := by simp [retract,ha]

def instanceOf (visible : P.Arity k) : Instance X (Dom (P := P) hk) where
  C := P.C
  scope := P.scope
  rel c := {t | point (fun _ => Subtype.val) t ∈ fixpoint P k ⟨P.scope c,visible c⟩}

theorem underlying (U : Ctx X k) (s : Local D U.1) (hs : s ∈ fixpoint P k U) :
    point (fun _ => Subtype.val) (point (retract F hk) s) = s :=
  funext (fun i => retract_eq F hk (on_unary F hk U s hs i))

def family (visible : P.Arity k) : Family (instanceOf (P := P) hk visible) k :=
  F.greatest.push _ (fun _ => point (retract F hk)) (fun _ _ _ _ => rfl) (by
    intro U s hs c h
    have h' := F.greatest.down ⟨P.scope c,visible c⟩ U h s hs
    change point (fun _ => Subtype.val) (point (retract F hk) (res h s)) ∈ fixpoint P k ⟨P.scope c,visible c⟩
    exact (congrArg (fun t : Local D (P.scope c) => t ∈ fixpoint P k ⟨P.scope c,visible c⟩)
      (underlying F hk ⟨P.scope c,visible c⟩ (res h s) h')).mpr h')

theorem full (visible : P.Arity k) (x : X) (a : Dom (P := P) hk x) :
    ∃ s : Local (Dom (P := P) hk) {x}, s ∈ (family F hk visible).kept ⟨{x},by simpa using hk⟩ ∧
      s ⟨x,Finset.mem_singleton_self _⟩ = a := by
  obtain ⟨v,hv,e⟩ := a.2
  exact ⟨point (retract F hk) v,⟨v,hv,rfl⟩,Subtype.ext
    ((congrFun (underlying F hk _ _ hv) ⟨x,Finset.mem_singleton_self _⟩).trans e)⟩

include F in
theorem decode (visible : P.Arity k) (a : ∀ x, Dom (P := P) hk x)
    (ha : a ∈ (instanceOf (P := P) hk visible).Sol) : (fun x => (a x).1) ∈ P.Sol :=
  fun c => F.greatest.legal ⟨P.scope c,visible c⟩ _ (ha c) c (by rfl)

variable [∀ x, Finite (D x)] {J : Type} [Fintype J]
def restrictOp (f : Operation D J) (hf : Preserves P f) : Operation (Dom (P := P) hk) J := by
  classical
  intro x a
  choose s hs e using fun j => (a j).2
  exact ⟨f x (fun j => (a j).1),onScope f s,fixpoint_closed f hf ⟨{x},by simpa using hk⟩ s hs,
    congrArg (f x) (funext e)⟩

theorem compatible (visible : P.Arity k) (f : Operation D J) (hf : Preserves P f) :
    Preserves (instanceOf (P := P) hk visible) (restrictOp hk f hf) := by
  intro c a ha
  exact fixpoint_closed f hf ⟨P.scope c,visible c⟩
    (fun j => point (fun _ => Subtype.val) (a j)) ha
end
end Question13.Coh.Normalize
