import CoverAudit.CentralWNUAddition
import CoverAudit.DivisorBlockCentral
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A central dividing quotient on a nested predecessor has additive
coordinates there. At the full domain every nonzero subgroup supplies
an ambient anchor, forcing the coordinate group to have prime order. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
open scoped BigOperators
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem blockAdditiveCoordinates {U : Set A} (cl : Closed w U) (hw : WNU w) (sp : Special.IsSpecial w)
    (δ : Congruence w) (hc : BlockCentral w U cl δ) (o : U) :
    ∃ (G : Type) (_ : AddCommGroup G) (π : U → G), Function.Surjective π ∧ π o = 0 ∧
      (∀ x y : U, δ.r x.val y.val ↔ π x = π y) ∧ ∀ a, π (blockOp U cl a) = ∑ i, π (a i) := by
  classical
  let u := blockOp U cl
  have hom : OpHom (fun x : U => x.val) u w := fun _ => rfl
  have laws : WNU u := by
    refine ⟨hw.1,fun a => Subtype.ext (hw.2.1 _),?_⟩
    have eval (a b : U) (j : Fin s) : (u (Function.update (fun _ => a) j b)).val =
        w (Function.update (fun _ => a.val) j b.val) := by
      apply congrArg w
      funext k
      by_cases eq : k = j <;> simp [eq]
    exact fun a b j k => Subtype.ext ((eval a b j).trans ((hw.2.2 a.val b.val j k).trans (eval a b k).symm))
  let θ := pullCongr hom δ
  let q := classMap θ
  have sur : Function.Surjective q := fun c => ⟨c.out,Quotient.out_eq c⟩
  have cent : CentralMod (classOperation θ) ⊤ ⊥ := by
    apply abelianImage (classMap_op θ) sur
    intro a b c d sq eq
    exact Quotient.sound (hc sq (Quotient.exact eq))
  have spec := specialImage (classMap_op θ) sur (specialSub hom Subtype.val_injective sp)
  obtain ⟨G,group,π,zero,law⟩ := abelianWnuSum (quotientWNU laws θ) spec cent (q o)
  refine ⟨G,group,π ∘ q,π.surjective.comp sur,zero,fun x y => ?_,fun a => ?_⟩
  · change θ.r x y ↔ π (classMap θ x) = π (classMap θ y)
    exact ⟨fun e => congrArg π (Quotient.sound e),fun e => (Quotient.exact (π.injective e) : θ.r x y)⟩
  · exact (congrArg π (classMap_op θ a)).trans (law _)

theorem primeOfDividingSum {G : Type} [AddCommGroup G] (hw : WNU w)
    (δ : Congruence w) (d : Divides w Set.univ δ) (π : A → G) (sur : Function.Surjective π)
    (read : ∀ a b, δ.r a b ↔ π a = π b) (sum : ∀ a, π (w a) = ∑ i, π (a i))
    (split : ∃ a b, ¬ δ.r a b) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : A → ZMod p, Function.Surjective f ∧ (s : ZMod p) = 1 ∧
      (∀ a, f (w a) = ∑ i, f (a i)) ∧ ∀ a b, δ.r a b ↔ f a = f b := by
  classical
  obtain ⟨a,b,off⟩ := split
  let _ : Nontrivial G := ⟨π a,π b,fun eq => off ((read _ _).mpr eq)⟩
  have dichotomy (K : AddSubgroup G) : K = ⊥ ∨ K = ⊤ := by
    by_cases bot : K = ⊥
    · exact Or.inl bot
    right
    obtain ⟨k,hk⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp bot
    have kn : k.val ≠ 0 := fun eq => hk (Subtype.ext eq)
    obtain ⟨x,xk⟩ := sur k.val
    obtain ⟨o,zero⟩ := sur 0
    let R : AnchorRelation δ := {
      rel a b := π a - π b ∈ K
      closed a b h := by
        rw [sum,sum,← Finset.sum_sub_distrib]
        exact K.sum_mem (fun j _ => h j)
      saturated := fun h l r => (read _ _).mp l ▸ (read _ _).mp r ▸ h
      diagonal := fun a => sub_self (π a) ▸ K.zero_mem
      off := ⟨x,o,by simp [xk,zero],fun eq => kn (xk.symm.trans (((read _ _).mp eq).trans zero))⟩ }
    apply top_unique
    intro t _
    obtain ⟨y,yt⟩ := sur t
    have mem : π y - π o ∈ K := d.block y trivial o trivial R
    simpa [yt,zero] using mem
  let _ : IsSimpleAddGroup G := {eq_bot_or_eq_top_of_normal := fun K _ => dichotomy K}
  let p := Nat.card G
  have pp : p.Prime := IsSimpleAddGroup.prime_card
  let iso : G ≃+ ZMod p := (zmodAddCyclicAddEquiv (G := G) inferInstance).symm
  let f := iso ∘ π
  have linear (u : Fin s → A) : f (w u) = ∑ i, f (u i) := (congrArg iso (sum u)).trans (map_sum ..)
  have onto := iso.surjective.comp sur
  obtain ⟨one,hit⟩ := onto 1
  have arity := linear (fun _ => one)
  change f one = 1 at hit
  rw [hw.2.1,hit] at arity
  refine ⟨p,pp,f,onto,by simpa using arity.symm,linear,fun u v =>
    (read u v).trans ⟨fun e => congrArg iso e,fun e => iso.injective e⟩⟩

theorem primeCoordinatesAtFull {δ : Congruence w} (hw : WNU w) (sp : Special.IsSpecial w)
    (d : Divides w Set.univ δ) (hc : BlockCentral w Set.univ (fun _ _ => trivial) δ)
    (split : ∃ x y, ¬ δ.r x y) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : A → ZMod p, Function.Surjective f ∧ (s : ZMod p) = 1 ∧
      (∀ a, f (w a) = ∑ i, f (a i)) ∧ ∀ a b, δ.r a b ↔ f a = f b := by
  let incl (x : A) : (Set.univ : Set A) := ⟨x,trivial⟩
  obtain ⟨a,b,apart⟩ := split
  obtain ⟨G,group,π,sur,_,kernel,sum⟩ := blockAdditiveCoordinates _ hw sp δ hc (incl a)
  exact primeOfDividingSum hw δ d (π ∘ incl) (fun g => by obtain ⟨x,h⟩ := sur g; exact ⟨x.val,h⟩)
    (fun x y => kernel (incl x) (incl y)) (fun t => sum (incl ∘ t)) ⟨a,b,apart⟩

end
end Question13.Geometry.LinearDescent.Fibres
