import LocalConsistency
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-! A minimum simultaneous image of unary endomorphisms of a finite
many-sorted instance. Every endomorphism of the induced instance is a
permutation at every variable. The retraction fixes each point in its image. -/
namespace Question13.Coh
noncomputable section
variable {X : Type} {D : X → Type}

structure Endomorphism (P : Instance X D) where
  app : (x : X) → D x → D x
  preserves : ∀ c t, t ∈ P.rel c → point app t ∈ P.rel c

namespace Endomorphism
variable {P : Instance X D}
def identity (P : Instance X D) : Endomorphism P := ⟨fun _ a => a,fun _ _ h => h⟩

abbrev carrier (u : Endomorphism P) (x : X) : Type := ↥(Set.range (u.app x))
def enter (u : Endomorphism P) (x : X) (a : D x) : u.carrier x := ⟨_,a,rfl⟩
def induced (u : Endomorphism P) : Instance X u.carrier where
  C := P.C
  scope := P.scope
  rel c := {t | point (fun _ => Subtype.val) t ∈ P.rel c}

theorem enter_preserves (u : Endomorphism P) (c : P.C) (t : Local D (P.scope c))
    (ht : t ∈ P.rel c) : point u.enter t ∈ u.induced.rel c := u.preserves _ _ ht

variable [Finite X] [∀ x, Finite (D x)]

private def points (u : Endomorphism P) : Finset (Sigma D) := by
  classical
  letI := Fintype.ofFinite (Sigma D)
  exact Finset.univ.image (fun a : Sigma D => ⟨a.1,u.app a.1 a.2⟩)

private theorem mem_points (u : Endomorphism P) (x : X) (a : D x) :
    Sigma.mk x a ∈ points u ↔ a ∈ Set.range (u.app x) := by
  classical
  letI := Fintype.ofFinite (Sigma D)
  change (_ ∈ Finset.image _ _) ↔ _
  constructor
  · intro h
    obtain ⟨⟨y,b⟩,_,eq⟩ := Finset.mem_image.mp h
    obtain rfl := congrArg Sigma.fst eq
    exact ⟨b,eq_of_heq (Sigma.mk.inj eq).2⟩
  · rintro ⟨b,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨x,b⟩,Finset.mem_univ _,rfl⟩

private def lift (u : Endomorphism P) (f : Endomorphism u.induced) : Endomorphism P where
  app x a := (f.app x (u.enter x a)).1
  preserves c t ht := f.preserves c _ (u.enter_preserves c t ht)

private theorem minimum (P : Instance X D) :
    ∃ u : Endomorphism P, ∀ v : Endomorphism P, (points u).card ≤ (points v).card := by
  classical
  let N := fun n => ∃ u : Endomorphism P, (points u).card = n
  have h : ∃ n, N n := ⟨_,identity P,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec h
  exact ⟨u,fun v => hu.trans_le (Nat.find_min' h ⟨v,rfl⟩)⟩

private theorem core_bijective (u : Endomorphism P)
    (hmin : ∀ v : Endomorphism P, (points u).card ≤ (points v).card)
    (f : Endomorphism u.induced) (x : X) : Function.Bijective (f.app x) := by
  classical
  let v := lift u f
  have incl : points v ⊆ points u := by
    rintro ⟨y,b⟩ hb
    obtain ⟨a,rfl⟩ := (mem_points v y b).mp hb
    exact (mem_points u y _).mpr (f.app y (u.enter y a)).2
  have eq := Finset.eq_of_subset_of_card_le incl (hmin v)
  apply Finite.surjective_iff_bijective.mp
  intro b
  have hb := (mem_points u x b.1).mpr b.2
  rw [← eq] at hb
  obtain ⟨a,ha⟩ := (mem_points v x b.1).mp hb
  exact ⟨u.enter x a,Subtype.ext ha⟩

omit [Finite X] in
theorem inverse_preserves {E : X → Type} [∀ x, Finite (E x)] {T : Instance X E}
    (f : Endomorphism T) (hf : ∀ x, Function.Bijective (f.app x)) (c : T.C)
    (s : Local E (T.scope c)) (hs : s ∈ T.rel c) :
    point (fun x => (Equiv.ofBijective (f.app x) (hf x)).symm) s ∈ T.rel c := by
  classical
  letI (x : X) : Fintype (E x) := Fintype.ofFinite _
  letI : Fintype (Local E (T.scope c)) := (inferInstance : Fintype ((i : T.scope c) → E i.1))
  let R := T.rel c
  let step (a : R) : R := ⟨_,f.preserves c a.1 a.2⟩
  have inj : Function.Injective step := by
    intro a b h
    apply Subtype.ext
    funext i
    exact (hf i.1).1 (congrFun (congrArg Subtype.val h) i)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj ⟨s,hs⟩
  have hr : point (fun x => (Equiv.ofBijective (f.app x) (hf x)).symm) s = a.1 := by
    funext i
    apply (Equiv.ofBijective (f.app i.1) (hf i.1)).injective
    exact ((Equiv.ofBijective (f.app i.1) (hf i.1)).apply_symm_apply _).trans
      (congrFun (congrArg Subtype.val ha) i).symm
  exact hr ▸ a.2

end Endomorphism

/-- All three maps refer to the same induced instance and the same sets of points. -/
structure Core (P : Instance X D) where
  word : Endomorphism P
  retract : ∀ x, D x → word.carrier x
  fixes : ∀ x (a : word.carrier x), retract x a.1 = a
  preserves : ∀ c t, t ∈ P.rel c → point retract t ∈ word.induced.rel c
  bijective : ∀ (f : Endomorphism word.induced) x, Function.Bijective (f.app x)

def chooseCore [Finite X] [∀ x, Finite (D x)] (P : Instance X D) : Core P := by
  classical
  let u := (Endomorphism.minimum P).choose
  have hmin := (Endomorphism.minimum P).choose_spec
  let f : Endomorphism u.induced :=
    ⟨fun x a => u.enter x a.1,fun c t h => u.enter_preserves c _ h⟩
  let e (x : X) := Equiv.ofBijective (f.app x) (Endomorphism.core_bijective u hmin f x)
  refine ⟨u,fun x a => (e x).symm (u.enter x a),?_,?_,Endomorphism.core_bijective u hmin⟩
  · intro x a
    exact (e x).symm_apply_apply a
  · intro c t ht
    exact Endomorphism.inverse_preserves f _ c _ (u.enter_preserves c t ht)

def Core.transfer {P : Instance X D} (C : Core P) {k : ℕ} (F : Family P k) :
    Family C.word.induced k :=
  F.push _ (fun _ => point C.retract) (fun _ _ _ _ => rfl)
    (fun U t ht c h => C.preserves c (res h t) (F.legal U t ht c h))

theorem Core.decode {P : Instance X D} (C : Core P) (q : ∀ x, C.word.carrier x)
    (hq : q ∈ C.word.induced.Sol) : (fun x => (q x).1) ∈ P.Sol := hq
end
end Question13.Coh
