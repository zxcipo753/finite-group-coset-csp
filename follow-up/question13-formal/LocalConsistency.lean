import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Card

/-! Finite-scope relational instances. A distinct integral system is required
for every pin. A witness has a table on every context of the specified width. -/
namespace Question13
namespace Coh
noncomputable section

variable {X : Type} {D E : X → Type}
abbrev Local (D : X → Type) (U : Finset X) := (i : U) → D i.1
abbrev Ctx (X : Type) (k : ℕ) := {U : Finset X // U.card ≤ k}
abbrev res {U V : Finset X} (h : U ⊆ V) (x : Local D V) : Local D U :=
  fun i => x ⟨i.1,h i.2⟩
abbrev proj (U : Finset X) (x : ∀ i, D i) : Local D U := fun i => x i.1
abbrev point (f : ∀ i, D i → E i) {U : Finset X} (x : Local D U) : Local E U :=
  fun i => f i.1 (x i)

structure Instance (X : Type) (D : X → Type) where
  C : Type
  [finiteC : Finite C]
  scope : C → Finset X
  rel : (c : C) → Set (Local D (scope c))
attribute [instance] Instance.finiteC

def Instance.Sol (P : Instance X D) : Set ((i : X) → D i) :=
  {a | ∀ c, proj (P.scope c) a ∈ P.rel c}
def Instance.Legal (P : Instance X D) {U : Finset X} (s : Local D U) : Prop :=
  ∀ c (h : P.scope c ⊆ U), res h s ∈ P.rel c
def Instance.Arity (P : Instance X D) (r : ℕ) : Prop := ∀ c, (P.scope c).card ≤ r

abbrev Kept (D : X → Type) (k : ℕ) := (U : Ctx X k) → Set (Local D U.1)
abbrev Weights (D : X → Type) (k : ℕ) := (U : Ctx X k) → (Local D U.1 →₀ ℤ)
abbrev mass {T : Type*} (w : T →₀ ℤ) := Finsupp.mapDomain (fun _ => ()) w

structure Witness {k : ℕ} (S : Kept D k) (w : Weights D k) : Prop where
  support : ∀ U t, t ∈ (w U).support → t ∈ S U
  mass_one : ∀ U, mass (w U) = Finsupp.single () 1
  marginal : ∀ (U V : Ctx X k) (h : U.1 ⊆ V.1), Finsupp.mapDomain (res h) (w V) = w U

structure Family (P : Instance X D) (k : ℕ) where
  kept : Kept D k
  inhabited : ∀ U, (kept U).Nonempty
  legal : ∀ U t, t ∈ kept U → P.Legal t
  down : ∀ (U V : Ctx X k) (h : U.1 ⊆ V.1) t, t ∈ kept V → res h t ∈ kept U
  up : ∀ (U V : Ctx X k) (h : U.1 ⊆ V.1) s, s ∈ kept U →
    ∃ t ∈ kept V, res h t = s
  pinned : ∀ U s, s ∈ kept U → ∃ w, Witness kept w ∧ w U = Finsupp.single s 1

def fixpoint (P : Instance X D) (k : ℕ) (U : Ctx X k) : Set (Local D U.1) :=
  {s | ∃ F : Family P k, s ∈ F.kept U}
def accepts (P : Instance X D) (k : ℕ) : Prop :=
  (fixpoint P k ⟨∅, by simp⟩).Nonempty
theorem accepts_iff (P : Instance X D) (k : ℕ) : accepts P k ↔ Nonempty (Family P k) := by
  constructor
  · rintro ⟨_,F,_⟩
    exact ⟨F⟩
  · rintro ⟨F⟩
    obtain ⟨s,hs⟩ := F.inhabited ⟨∅, by simp⟩
    exact ⟨s,F,hs⟩

def dirac {P : Instance X D} (a : ∀ i, D i) (ha : a ∈ P.Sol) (k : ℕ) : Family P k where
  kept U := {proj U.1 a}
  inhabited U := ⟨_,rfl⟩
  legal _ _ hs := by subst_vars; exact fun c _ => ha c
  down _ _ _ _ hs := by obtain rfl := hs; rfl
  up _ _ _ _ hs := by obtain rfl := hs; exact ⟨_,rfl,rfl⟩
  pinned U s hs := by
    obtain rfl := hs
    refine ⟨fun V => Finsupp.single (proj V.1 a) 1, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro V t h
      exact (Finsupp.single_apply_ne_zero.mp (Finsupp.mem_support_iff.mp h)).1
    · exact fun _ => Finsupp.mapDomain_single
    · exact fun _ _ _ => Finsupp.mapDomain_single

namespace Family
variable {P : Instance X D} {k : ℕ}

/-- Image of a stable family along partial-assignment maps. Legality is
tested only on retained sections. Commutation holds for restriction of
actual tuples, and the target family is defined as the image. -/
def push (F : Family P k) (Q : Instance X E)
    (f : (U : Ctx X k) → Local D U.1 → Local E U.1)
    (natural : ∀ (U V : Ctx X k) (h : U.1 ⊆ V.1) (t : Local D V.1),
      res h (f V t) = f U (res h t))
    (legalImage : ∀ U t, t ∈ F.kept U → Q.Legal (f U t)) : Family Q k where
  kept U := f U '' F.kept U
  inhabited U := (F.inhabited U).image _
  legal := by rintro U _ ⟨t,ht,rfl⟩; exact legalImage U t ht
  down := by
    rintro U V h _ ⟨t,ht,rfl⟩
    exact ⟨res h t,F.down U V h t ht,(natural U V h t).symm⟩
  up := by
    rintro U V h _ ⟨s,hs,rfl⟩
    obtain ⟨t,ht,e⟩ := F.up U V h s hs
    exact ⟨_,⟨t,ht,rfl⟩,by rw [natural U V h t, e]⟩
  pinned := by
    classical
    rintro U _ ⟨s,hs,rfl⟩
    obtain ⟨w,hw,hpin⟩ := F.pinned U s hs
    refine ⟨fun V => Finsupp.mapDomain (f V) (w V), ⟨?_,?_,?_⟩, ?_⟩
    · intro V t ht
      obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
      exact ⟨u,hw.support _ _ hu,e⟩
    · intro V
      unfold mass
      rw [← Finsupp.mapDomain_comp]
      exact hw.mass_one V
    · intro V W h
      rw [← hw.marginal V W h, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_congr (fun t _ => natural V W h t)
    · change Finsupp.mapDomain (f U) (w U) = _
      rw [hpin, Finsupp.mapDomain_single]

def lower (F : Family P k) {l : ℕ} (hl : l ≤ k) : Family P l where
  kept U := F.kept ⟨U.1, U.2.trans hl⟩
  inhabited U := F.inhabited ⟨U.1,U.2.trans hl⟩
  legal U := F.legal ⟨U.1,U.2.trans hl⟩
  down U V := F.down ⟨U.1,U.2.trans hl⟩ ⟨V.1,V.2.trans hl⟩
  up U V := F.up ⟨U.1,U.2.trans hl⟩ ⟨V.1,V.2.trans hl⟩
  pinned U s hs := by
    obtain ⟨w,hw,hpin⟩ := F.pinned ⟨U.1,U.2.trans hl⟩ s hs
    exact ⟨fun V => w ⟨V.1,V.2.trans hl⟩,
      ⟨fun V => hw.support ⟨V.1,V.2.trans hl⟩, fun V => hw.mass_one ⟨V.1,V.2.trans hl⟩,
        fun V W h => hw.marginal ⟨V.1,V.2.trans hl⟩ ⟨W.1,W.2.trans hl⟩ h⟩, hpin⟩
end Family

end
end Coh
end Question13
