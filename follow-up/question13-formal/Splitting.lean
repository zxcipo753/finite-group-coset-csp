import StableOperations
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous splitting of sorts into separating coordinates. Many
new variables may have the same owner. Signed tables are read on the
set of owners of a child context, so the width is preserved exactly. -/
namespace Question13.Coh
noncomputable section

variable {X Y : Type} {D : X → Type} {E : Y → Type}

def owners [DecidableEq X] (p : Y → X) {k : ℕ} (U : Ctx Y k) : Ctx X k :=
  ⟨U.1.image p,Finset.card_image_le.trans U.2⟩
def copy [DecidableEq X] (p : Y → X) (g : (i : Y) → D (p i) → E i) {k : ℕ}
    (U : Ctx Y k) (s : Local D (owners p U).1) : Local E U.1 :=
  fun i => g i.1 (s ⟨_,Finset.mem_image_of_mem _ i.2⟩)

def Family.copies [DecidableEq X] {P : Instance X D} {k : ℕ}
    (F : Family P k) (Q : Instance Y E) (p : Y → X) (g : (i : Y) → D (p i) → E i)
    (leg : ∀ U s, s ∈ F.kept (owners p U) → Q.Legal (copy p g U s)) : Family Q k where
  kept U := copy p g U '' F.kept (owners p U)
  inhabited U := (F.inhabited _).image _
  legal := by rintro U _ ⟨a,ha,rfl⟩; exact leg U a ha
  down := by
    rintro U V h _ ⟨a,ha,rfl⟩
    exact ⟨res (Finset.image_subset_image h) a,F.down _ _ _ _ ha,rfl⟩
  up := by
    rintro U V h _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,e⟩ := F.up (owners p U) (owners p V) (Finset.image_subset_image h) a ha
    exact ⟨_,⟨b,hb,rfl⟩,congrArg (copy p g U) e⟩
  pinned := by
    classical
    rintro U _ ⟨a,ha,rfl⟩
    obtain ⟨w,hw,eq⟩ := F.pinned _ _ ha
    refine ⟨fun V => Finsupp.mapDomain (copy p g V) (w (owners p V)),⟨?_,?_,?_⟩,?_⟩
    · intro V s hs
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
      exact ⟨t,hw.support _ _ ht,e⟩
    · intro V
      unfold mass
      rw [← Finsupp.mapDomain_comp]
      exact hw.mass_one _
    · intro V W h
      rw [← hw.marginal (owners p V) (owners p W) (Finset.image_subset_image h),
        ← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
      rfl
    · exact (congrArg (Finsupp.mapDomain (copy p g U)) eq).trans Finsupp.mapDomain_single

namespace Split
variable {I : X → Type} [∀ x, Fintype (I x)] {K : (x : X) → I x → Type}
abbrev Copies (I : X → Type) := Sigma I
abbrev output (K : (x : X) → I x → Type) (y : Copies I) := K y.1 y.2

def scope (S : Finset X) : Finset (Copies I) := S.sigma fun _ => Finset.univ
theorem memScope {S : Finset X} {y : Copies I} : y ∈ scope S ↔ y.1 ∈ S := by
  simp [scope]
def read (g : (x : X) → (j : I x) → D x → K x j) (S : Finset X) (t : Local D S) :
    Local (output K) (scope S) := fun y => g y.1.1 y.1.2 (t ⟨_,memScope.mp y.2⟩)

def instanceOf [Finite X] (P : Instance X D) (g : (x : X) → (j : I x) → D x → K x j) :
    Instance (Copies I) (output K) where
  C := X ⊕ P.C
  finiteC := by
    classical
    letI := Fintype.ofFinite X
    letI := Fintype.ofFinite P.C
    exact Finite.of_fintype _
  scope
    | .inl x => scope {x}
    | .inr c => scope (P.scope c)
  rel c := match c with
    | .inl x => Set.range (read g {x})
    | .inr c => read g (P.scope c) '' P.rel c

theorem scope_bound {b : ℕ} (hb : ∀ x, Fintype.card (I x) ≤ b) (S : Finset X) :
    (scope (I := I) S).card ≤ S.card * b := by
  classical
  simp only [scope,Finset.card_sigma,Finset.card_univ]
  simpa using Finset.sum_le_sum (s := S) (fun x _ => hb x)

theorem arity [Finite X] (P : Instance X D) (g : (x : X) → (j : I x) → D x → K x j)
    {b r : ℕ} (hr : 1 ≤ r) (ar : P.Arity r) (hb : ∀ x, Fintype.card (I x) ≤ b) :
    (instanceOf P g).Arity (r*b) := by
  rintro (x | c)
  · exact (scope_bound hb {x}).trans (Nat.mul_le_mul_right b (by simpa using hr))
  · exact (scope_bound hb _).trans (Nat.mul_le_mul_right b (ar c))

theorem transfer [Finite X] [∀ x, Nonempty (I x)] (P : Instance X D)
    (g : (x : X) → (j : I x) → D x → K x j) {k : ℕ}
    (F : Family P k) : Nonempty (Family (instanceOf P g) k) := by
  classical
  refine ⟨F.copies _ Sigma.fst (fun y => g y.1 y.2) ?_⟩
  intro U s hs c h
  have incl (T : Finset X) (e : scope (I := I) T ⊆ U.1) : T ⊆ (owners Sigma.fst U).1 := by
    intro x hx
    let i := Classical.choice (inferInstance : Nonempty (I x))
    exact Finset.mem_image.mpr ⟨⟨x,i⟩,e (memScope.mpr hx),rfl⟩
  cases c with
  | inl x => exact ⟨res (incl _ h) s,rfl⟩
  | inr c => exact ⟨res (incl _ h) s,F.legal _ _ hs c (incl _ h),rfl⟩

theorem solutions [Finite X] (P : Instance X D) (g : (x : X) → (j : I x) → D x → K x j)
    (sep : ∀ x, Function.Injective (fun a j => g x j a)) :
    (instanceOf P g).Sol.Nonempty ↔ P.Sol.Nonempty := by
  classical
  constructor
  · rintro ⟨q,hq⟩
    have diag (x : X) : ∃ a : Local D {x}, read g {x} a = proj (scope {x}) q := hq (.inl x)
    choose a eq using diag
    let owner (x : X) := a x ⟨x,Finset.mem_singleton_self _⟩
    have evt (x : X) (j : I x) : g x j (owner x) = q ⟨x,j⟩ :=
      congrFun (eq x) ⟨⟨x,j⟩,memScope.mpr (Finset.mem_singleton_self x)⟩
    refine ⟨owner,fun c => ?_⟩
    obtain ⟨s,hs,e⟩ := hq (.inr c)
    have same : proj (P.scope c) owner = s := by
      funext x
      apply sep x.1
      funext j
      exact (evt x.1 j).trans (congrFun e ⟨⟨x.1,j⟩,memScope.mpr x.2⟩).symm
    exact same ▸ hs
  · rintro ⟨a,ha⟩
    refine ⟨fun y => g y.1 y.2 (a y.1),?_⟩
    rintro (x | c)
    · exact ⟨proj {x} a,rfl⟩
    · exact ⟨_,ha c,rfl⟩
end Split
end
end Question13.Coh
