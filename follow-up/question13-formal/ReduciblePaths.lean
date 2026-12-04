import Normalization
import Pinning
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-! The reducible-subsystem step. A component is an equivalence relation
on labelled variable-value pairs that is constant along every primitive
tuple. At a missing unary value, fixing the pin confines every surviving
sort to one component, at the cost of one unit of width. -/
namespace Question13.Paths
open Coh
noncomputable section
variable {X : Type} {D : X → Type}

def Incident (P : Instance X D) (x y : X) : Prop :=
  ∃ c : P.C, x ∈ P.scope c ∧ y ∈ P.scope c
abbrev Path (P : Instance X D) := Relation.ReflTransGen (Incident P)

def SameComponent (P : Instance X D) (θ : Setoid (Sigma D)) : Prop :=
  ∀ c (t : Local D (P.scope c)), t ∈ P.rel c →
    ∀ i j : P.scope c, θ.r ⟨i.1,t i⟩ ⟨j.1,t j⟩

def Alive {P : Instance X D} {k : ℕ} (F : Family P k) (hk : 1 ≤ k) (x : X) (a : D x) : Prop :=
  ∃ u : Local D {x}, u ∈ F.kept ⟨{x},by simpa using hk⟩ ∧ u ⟨x,Finset.mem_singleton_self _⟩ = a

theorem across {P : Instance X D} {k : ℕ} (F : Family P k) (hk : 1 ≤ k) (vis : P.Arity k)
    {θ : Setoid (Sigma D)} (same : SameComponent P θ) {x y : X} (edge : Incident P x y)
    {a : D x} (alive : Alive F hk x a) : ∃ b : D y, Alive F hk y b ∧ θ.r ⟨x,a⟩ ⟨y,b⟩ := by
  obtain ⟨c,hx,hy⟩ := edge
  obtain ⟨u,hu,ea⟩ := alive
  let V : Ctx X k := ⟨P.scope c,vis c⟩
  have ix : {x} ⊆ P.scope c := Finset.singleton_subset_iff.mpr hx
  have iy : {y} ⊆ P.scope c := Finset.singleton_subset_iff.mpr hy
  obtain ⟨v,hv,eq⟩ := F.up ⟨{x},by simpa using hk⟩ V ix u hu
  have eqx : v ⟨x,hx⟩ = a := (congrFun eq ⟨x,Finset.mem_singleton_self _⟩).trans ea
  refine ⟨v ⟨y,hy⟩,⟨res iy v,F.down ⟨{y},by simpa using hk⟩ V iy v hv,rfl⟩,?_⟩
  rw [← eqx]
  exact same c v (F.legal _ _ hv c (by rfl)) ⟨x,hx⟩ ⟨y,hy⟩

theorem along {P : Instance X D} {k : ℕ} (F : Family P k) (hk : 1 ≤ k) (vis : P.Arity k)
    {θ : Setoid (Sigma D)} (same : SameComponent P θ) {x y : X} (path : Path P x y)
    {a : D x} (alive : Alive F hk x a) : ∃ b : D y, Alive F hk y b ∧ θ.r ⟨x,a⟩ ⟨y,b⟩ := by
  induction path with
  | refl => exact ⟨a,alive,θ.refl _⟩
  | tail _ step ih =>
    obtain ⟨b,hb,ab⟩ := ih
    obtain ⟨c,hc,bc⟩ := across F hk vis same step hb
    exact ⟨c,hc,θ.trans ab bc⟩

/-- A prescribed sequence retains the identity of every atom. -/
inductive Pattern (P : Instance X D) (x : X) : X → Type
  | nil : Pattern P x x
  | snoc {y z : X} (p : Pattern P x y) (c : P.C) (hy : y ∈ P.scope c) (hz : z ∈ P.scope c) :
      Pattern P x z

def Realizes {P : Instance X D} {x : X} {z : X} (p : Pattern P x z) (a : D x) (b : D z) : Prop :=
  match p with
  | .nil => a = b
  | .snoc p c hy hz => ∃ t ∈ P.rel c, Realizes p a (t ⟨_,hy⟩) ∧ t ⟨_,hz⟩ = b

theorem closedPattern [DecidableEq X] {P : Instance X D} {k l : ℕ} (F : Family P k)
    (hl : 1 ≤ l) (budget : 1+l ≤ k) (vis : P.Arity l) (x : X) (a : D x)
    (alive : Alive F (by omega) x a) (pattern : Pattern P x x) : Realizes pattern a a := by
  obtain ⟨u,hu,ea⟩ := alive
  let Q := P.pin {x} u
  let G := F.slice {x} (show ({x} : Finset X).card+l ≤ k by simpa using budget) u hu
  have pinned (b : D x) (h : Alive G hl x b) : b = a := by
    obtain ⟨t,ht,e⟩ := h
    have ok := G.legal _ _ ht (.inr ⟨x,Finset.mem_singleton_self _⟩) (by rfl)
    exact e.symm.trans (ok.trans ea)
  have start : Alive G hl x a := by
    obtain ⟨v,hv⟩ := G.inhabited ⟨{x},by simpa using hl⟩
    exact ⟨v,hv,pinned _ ⟨v,hv,rfl⟩⟩
  have walk {z : X} (p : Pattern P x z) : ∃ b, Realizes p a b ∧ Alive G hl z b := by
    induction p with
    | nil => exact ⟨a,rfl,start⟩
    | @snoc y z p c hy hz ih =>
      obtain ⟨b,hpath,t,ht,e⟩ := ih
      let W : Ctx X l := ⟨P.scope c,vis c⟩
      have iy := Finset.singleton_subset_iff.mpr hy
      have iz := Finset.singleton_subset_iff.mpr hz
      obtain ⟨v,hv,eq⟩ := G.up ⟨{y},by simpa using hl⟩ W iy t ht
      have first : v ⟨y,hy⟩ = b := (congrFun eq ⟨y,Finset.mem_singleton_self _⟩).trans e
      exact ⟨_,⟨v,G.legal W v hv (.inl c) (by rfl),first ▸ hpath,rfl⟩,
        ⟨res iz v,G.down ⟨{z},by simpa using hl⟩ W iz v hv,rfl⟩⟩
  obtain ⟨b,hp,hb⟩ := walk pattern
  exact pinned b hb ▸ hp

theorem reducibleSlice [DecidableEq X] [∀ x, Finite (D x)] (P : Instance X D)
    {k l : ℕ} (hl : 1 ≤ l) (budget : 1+l ≤ k) (arity : P.Arity l)
    (F : Family P k) (full : ∀ x a, Alive F (by omega) x a)
    (connected : ∀ x y, Path P x y) (θ : Setoid (Sigma D)) (same : SameComponent P θ)
    (unlinked : ∃ (x : X) (b c : D x), ¬ θ.r ⟨x,b⟩ ⟨x,c⟩)
    (x : X) (a : D x) (missing : ∀ t ∈ P.Sol, t x ≠ a) :
    ∃ (s : Local D {x}) (_ : Family (P.pin {x} s) l),
      ¬ (P.pin {x} s).Sol.Nonempty ∧
      ∀ z, Nat.card (Normalize.Dom (P := P.pin {x} s) hl z) < Nat.card (D z) := by
  classical
  obtain ⟨s,hs,value⟩ := full x a
  have bound : ({x} : Finset X).card+l ≤ k := by simpa using budget
  let Q := P.pin {x} s
  let G := F.slice {x} bound s hs
  have qarity : Q.Arity l := by
    rintro (c | i)
    · exact arity c
    · simpa [Q,Instance.pin] using hl
  have qsame : SameComponent Q θ := by
    rintro (c | i) t h j j'
    · exact same c t h j j'
    · have h' : j = j' := Subsingleton.elim (α := ↥({i.1} : Finset X)) j j'
      rw [h']
  have qpath (y z : X) : Path Q y z := by
    induction connected y z with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨c,hc,hc'⟩ := edge
      exact ih.tail ⟨.inl c,hc,hc'⟩
  have pinned (H : Family Q l) (b : D x) (hb : Alive H hl x b) : b = a := by
    obtain ⟨v,hv,eb⟩ := hb
    have hit := H.legal _ _ hv (.inr ⟨x,Finset.mem_singleton_self _⟩) (by rfl)
    exact eb.symm.trans (hit.trans value)
  have trapped (z : X) (b : D z) (hb : b ∈ Normalize.unary (P := Q) hl z) : θ.r ⟨z,b⟩ ⟨x,a⟩ := by
    obtain ⟨s,⟨H,hH⟩,e⟩ := hb
    obtain ⟨c,hc,bc⟩ := along H hl qarity qsame (qpath z x) (show Alive H hl z b from ⟨s,hH,e⟩)
    exact pinned H c hc ▸ bc
  obtain ⟨y,b,c,apart⟩ := unlinked
  have alt : ∃ d : D y, ¬ θ.r ⟨y,d⟩ ⟨x,a⟩ := by
    by_cases h : θ.r ⟨y,b⟩ ⟨x,a⟩
    · exact ⟨c,fun hc => apart (θ.trans h (θ.symm hc))⟩
    · exact ⟨b,h⟩
  obtain ⟨d,hd⟩ := alt
  refine ⟨s,G,?_,?_⟩
  · rintro ⟨q,hq⟩
    obtain ⟨orig,eq⟩ := Instance.sol_pin.mp hq
    exact missing q orig ((congrFun eq ⟨x,Finset.mem_singleton_self _⟩).trans value)
  · intro z
    have vis : P.Arity k := fun j => (arity j).trans (by omega)
    obtain ⟨v,_,related⟩ := along F (by omega) vis same (connected y z) (full y d)
    have absent : v ∉ Normalize.unary (P := Q) hl z :=
      fun hv => hd (θ.trans related (trapped z v hv))
    apply lt_of_not_ge
    intro le
    have onto := (Subtype.val_injective (p := fun v => v ∈ Normalize.unary (P := Q) hl z)
      ).bijective_of_nat_card_le le
    obtain ⟨b,eq⟩ := onto.2 v
    exact absent (eq ▸ b.2)

end
end Question13.Paths
