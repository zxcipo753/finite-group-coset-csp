import StructuralBoundary
import ProjectedSubsystem

/-! Algebraic laws under normalization and quotienting. A maximum-size
unary support is the whole original sort, so it preserves both the existence
of a monolith and the existence of a nonzero central congruence. -/
namespace Question13.Induction
open Coh Descent Relational Special
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

def OpHom (f : A → B) (w : (Fin s → A) → A) (v : (Fin s → B) → B) : Prop :=
  ∀ a, f (w a) = v (f ∘ a)

private theorem mapExcept (f : A → B) (a b : A) (i : Fin s) :
    f ∘ exceptAt a b i = exceptAt (f a) (f b) i := by
  classical
  funext j
  by_cases e : j = i <;> simp [Function.comp_apply,exceptAt,e]

private theorem preserveExcept {f : A → B} (hom : OpHom f w v) (a b : A) (i : Fin s) :
    f (w (exceptAt a b i)) = v (exceptAt (f a) (f b) i) := (hom _).trans (congrArg v (mapExcept ..))

theorem specialImage {f : A → B} (hom : OpHom f w v) (onto : Function.Surjective f)
    (sp : IsSpecial w) : IsSpecial v := by
  intro a b i
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  simpa only [preserveExcept hom] using congrArg f (sp a b i)

theorem specialSub {f : A → B} (hom : OpHom f w v) (inj : Function.Injective f)
    (sp : IsSpecial v) : IsSpecial w := by
  intro a b i
  apply inj
  simpa only [preserveExcept hom] using sp (f a) (f b) i

def pullCongr {f : A → B} (hom : OpHom f w v) (μ : Congruence v) : Congruence w where
  toSetoid := Setoid.comap f μ.toSetoid
  stable := by
    intro a b h
    change μ.r (f (w a)) (f (w b))
    rw [hom,hom]
    exact μ.stable h

theorem pullCentral {f : A → B} (hom : OpHom f w v) (inj : Function.Injective f)
    {μ : Congruence v} (hc : CentralMod v μ.toSetoid ⊥) :
    CentralMod w (pullCongr hom μ).toSetoid ⊥ := by
  intro a b c d sq top
  apply inj
  apply hc (a := f a) (b := f b) _ (congrArg f top)
  clear top
  induction sq with
  | row => exact Square.row _ _
  | col h => exact Square.col h
  | op _ ih => rw [hom,hom,hom,hom]; exact Square.op ih

def Apart (μ : Congruence w) := ∃ a b, a ≠ b ∧ μ.r a b

theorem apart_iff (μ : Congruence w) : Apart μ ↔ μ.toSetoid ≠ ⊥ := by
  constructor
  · rintro ⟨a,b,ne,h⟩ e
    change μ.toSetoid.r a b at h
    rw [e] at h
    exact ne h
  · intro h
    by_contra no
    exact h (le_antisymm (fun a b ab => by
      change a = b
      exact Classical.byContradiction (fun ne => no ⟨a,b,ne,ab⟩)) bot_le)

theorem pullApart {f : A → B} (hom : OpHom f w v) (onto : Function.Surjective f)
    {μ : Congruence v} (nz : Apart μ) : Apart (pullCongr hom μ) := by
  obtain ⟨a,b,ne,h⟩ := nz
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  exact ⟨a,b,fun e => ne (congrArg f e),h⟩

theorem inverseHom (e : A ≃ B) (hom : OpHom e w v) : OpHom e.symm v w := by
  intro b
  apply e.injective
  simpa [Function.comp_def] using (hom (e.symm ∘ b)).symm

theorem pullMonolith (e : A ≃ B) (hom : OpHom e w v) {μ : Congruence v} (mono : Monolith μ) :
    Monolith (pullCongr hom μ) := by
  refine ⟨(apart_iff _).mp (pullApart hom e.surjective ((apart_iff μ).mpr mono.nonzero)),?_⟩
  intro θ ne a b ab
  let α := pullCongr (inverseHom e hom) θ
  have nz : Apart α := pullApart _ e.symm.surjective ((apart_iff θ).mpr ne)
  have h : α.r (e a) (e b) := mono.least α ((apart_iff _).mp nz) ab
  change θ.r (e.symm (e a)) (e.symm (e b)) at h
  simpa using h

def HasCentral (w : (Fin s → A) → A) := ∃ μ : Congruence w, Apart μ ∧ CentralMod w μ.toSetoid ⊥
def HasMonolith (w : (Fin s → A) → A) := ∃ μ : Congruence w, Monolith μ

theorem centralEquality (w : (Fin s → A) → A) : CentralMod w (Congruence.equality w).toSetoid ⊥ := by
  intro a b c d sq top
  clear top
  induction sq with
  | row => rfl
  | col h => exact h
  | op _ ih => exact congrArg w (funext ih)

structure NormalObstruction (n s r k : ℕ) extends Obstruction n s r k where
  sp : ∀ x, IsSpecial (w x)
  positive : 1 ≤ k
  allAlive : ∀ x a, Paths.Alive stable positive x a

def normalize {n s r k : ℕ} (I : Obstruction n s r k) (sp : ∀ x, IsSpecial (I.w x))
    (hk : 1 ≤ k) (vis : I.P.Arity k) : NormalObstruction n s r k where
  X := I.X
  D := Normalize.Dom (P := I.P) hk
  P := Normalize.instanceOf hk vis
  w := Normalize.restrictOp hk I.w I.poly
  size x := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (I.size x)
  wnu := Paths.restrictedWNU I.P hk I.w I.wnu I.poly
  poly := Normalize.compatible hk vis I.w I.poly
  arity := I.arity
  stable := Normalize.family I.stable hk vis
  empty := fun ⟨a,h⟩ => I.empty ⟨_,Normalize.decode I.stable hk vis a h⟩
  sp x := specialSub (f := Subtype.val) (fun _ => rfl) Subtype.val_injective (sp x)
  positive := hk
  allAlive := Normalize.full I.stable hk vis

theorem normalizedMax {n s r k : ℕ} (I : Obstruction n s r k) (sp hk vis) (x : I.X)
    (maximal : Nat.card ((normalize I sp hk vis).D x) = n) :
    Nat.card (I.D x) = n ∧ Function.Bijective (Subtype.val : Normalize.Dom (P := I.P) hk x → I.D x) := by
  have inj := @Subtype.val_injective _ (fun a : I.D x => a ∈ Normalize.unary (P := I.P) hk x)
  have m : Nat.card (Normalize.Dom (P := I.P) hk x) = n := maximal
  have le := Nat.card_le_card_of_injective _ inj
  rw [m] at le
  exact ⟨le_antisymm (I.size x) le, inj.bijective_of_nat_card_le (m.symm ▸ I.size x)⟩

theorem normalizedMonolith {n s r k : ℕ} (I : Obstruction n s r k) (sp hk vis)
    (si : ∀ x, Nat.card (I.D x) = n → HasMonolith (I.w x)) :
    ∀ x, Nat.card ((normalize I sp hk vis).D x) = n → HasMonolith ((normalize I sp hk vis).w x) := by
  intro x maxSize
  obtain ⟨eq,bij⟩ := normalizedMax I sp hk vis x maxSize
  obtain ⟨μ,mono⟩ := si x eq
  let e := Equiv.ofBijective _ bij
  exact ⟨_,pullMonolith e (w := (normalize I sp hk vis).w x) (fun _ => rfl) mono⟩

/-- Tightening again after a pin may shrink some sorts. Every sort that
keeps the maximum size retains its nonzero central congruence. Singleton
supports survive any subsequent lowering to a positive width. -/
theorem centralAfterNormalize {n s r k l : ℕ} (I : Obstruction n s r k) (hs : 3 ≤ s)
    (sp : ∀ x, IsSpecial (I.w x)) (hk : 1 ≤ k) (vis : I.P.Arity k) (hl : 1 ≤ l) (le : l ≤ k)
    (cent : ∀ x, Nat.card (I.D x) = n → HasCentral (I.w x)) :
    Nonempty (CentralResidual n s r l) := by
  classical
  let N := normalize I sp hk vis
  have chooseCongr (x : N.X) : ∃ μ : Congruence (N.w x), CentralMod (N.w x) μ.toSetoid ⊥ ∧
      (Nat.card (N.D x) = n → Apart μ) := by
    by_cases mx : Nat.card (N.D x) = n
    · obtain ⟨eq,bij⟩ := normalizedMax I sp hk vis x mx
      obtain ⟨μ,nz,hc⟩ := cent x eq
      have hom : OpHom (Subtype.val : N.D x → I.D x) (N.w x) (I.w x) := fun _ => rfl
      exact ⟨_,pullCentral hom bij.1 hc,fun _ => pullApart hom bij.2 nz⟩
    · exact ⟨Congruence.equality _,centralEquality _,fun h => (mx h).elim⟩
  choose μ hc nz using chooseCongr
  exact ⟨⟨⟨N.X,N.D,N.P,N.w,N.size,N.wnu,N.poly,N.arity,N.stable.lower le,N.empty⟩,hs,N.sp,
    fun x a => ⟨by simpa using hl,N.allAlive x a⟩,μ,hc,nz⟩⟩
end
end Question13.Induction
