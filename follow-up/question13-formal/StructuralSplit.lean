import StructuralSupports

/-! Simultaneous replacement of non-SI sorts by separating proper factors,
including the bounded-arity constraints that enforce their diagonal image. -/
namespace Question13.Induction
open Coh Relational Descent
noncomputable section

structure SortFactors {A : Type} {s : ℕ} (w : (Fin s → A) → A) (n : ℕ) where
  J : Type
  [finiteJ : Fintype J]
  [hasIndex : Nonempty J]
  K : J → Type
  [finiteK : ∀ j, Finite (K j)]
  op : ∀ j, (Fin s → K j) → K j
  read : ∀ j, A → K j
  onto : ∀ j, Function.Surjective (read j)
  hom : ∀ j, OpHom (read j) w (op j)
  sep : Function.Injective (fun a j => read j a)
  count : Fintype.card J ≤ max 1 (n*n)
  size : ∀ j, Nat.card (K j) ≤ n
  maximalSI : ∀ j, Nat.card (K j) = n → HasMonolith (op j)
attribute [instance] SortFactors.finiteJ SortFactors.hasIndex SortFactors.finiteK

theorem chooseSortFactors {A : Type} [Finite A] {s n : ℕ} (w : (Fin s → A) → A)
    (hn : 2 ≤ n) (cap : Nat.card A ≤ n) : Nonempty (SortFactors w n) := by
  classical
  by_cases need : Nat.card A = n ∧ ¬ HasMonolith w
  · obtain ⟨θ,sep,strict,si⟩ := Congruence.separating need.2
    let J := Congruence.Pairs A
    let fp : Finite J := Finite.of_injective (Subtype.val : J → A × A) Subtype.val_injective
    let fj : Fintype J := Fintype.ofFinite _
    have : Nontrivial A := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
    obtain ⟨a,b,h⟩ := exists_pair_ne A
    have : Nonempty J := ⟨⟨(a,b),h⟩⟩
    refine ⟨{
      J := J
      finiteJ := fj
      K := fun j => Quotient (θ j).toSetoid
      op := fun j => (θ j).onQuotient
      read := fun j => (θ j).label
      onto := fun _ => Quotient.exists_rep
      hom := fun j => (θ j).map_op
      sep := sep
      count := ?_
      size := fun j => (strict j).le.trans cap
      maximalSI := fun j _ => si j }⟩
    rw [← Nat.card_eq_fintype_card]
    exact (Congruence.factorCount (A := A)).trans ((Nat.mul_le_mul cap cap).trans (le_max_right _ _))
  · exact ⟨{
      J := Unit
      K := fun _ => A
      op := fun _ => w
      read := fun _ => id
      onto := fun _ => Function.surjective_id
      hom := fun _ _ => rfl
      sep := fun _ _ e => congrFun e ()
      count := by simp
      size := fun _ => cap
      maximalSI := fun _ h => Classical.byContradiction (fun no => need ⟨h,no⟩) }⟩

private theorem preservesSplit {X : Type} {D : X → Type} [Finite X] {s n : ℕ}
    (P : Instance X D) (w : Operation D (Fin s)) (hp : Preserves P w)
    (E : ∀ x, SortFactors (w x) n) :
    Preserves (Split.instanceOf P (fun x => (E x).read)) (fun y => (E y.1).op y.2) := by
  let g (x : X) := (E x).read
  have natural (S : Finset X) (u : Fin s → Local D S) :
      Split.read g S (onScope w u) =
      onScope (fun y => (E y.1).op y.2) (fun j => Split.read g S (u j)) := by
    funext z
    exact (E z.1.1).hom z.1.2 _
  rintro (x | c) t ht
  · change ∀ j, t j ∈ Set.range (Split.read g {x}) at ht
    choose u eq using ht
    exact ⟨_,(natural {x} u).trans (congrArg _ (funext eq))⟩
  · change ∀ j, t j ∈ Split.read g (P.scope c) '' P.rel c at ht
    choose u hu eq using ht
    exact ⟨_,hp c u hu,(natural _ u).trans (congrArg _ (funext eq))⟩

theorem splitMaximalSorts {n s r k : ℕ} (I : Obstruction n s r k) (hn : 2 ≤ n)
    (sp : ∀ x, Special.IsSpecial (I.w x)) :
    ∃ J : Obstruction n s ((max 1 r) * max 1 (n*n)) k,
      (∀ x, Special.IsSpecial (J.w x)) ∧ (∀ x, Nat.card (J.D x) = n → HasMonolith (J.w x)) := by
  classical
  let E (x : I.X) := (chooseSortFactors (I.w x) hn (I.size x)).some
  let g (x : I.X) := (E x).read
  let P := Split.instanceOf I.P g
  let v (y : Split.Copies (fun x => (E x).J)) := (E y.1).op y.2
  obtain ⟨F⟩ := Split.transfer I.P g I.stable
  have ar := Split.arity I.P g (le_max_left 1 r) (fun c => (I.arity c).trans (le_max_right 1 r))
    (fun x => (E x).count)
  let J : Obstruction n s ((max 1 r) * max 1 (n*n)) k :=
    ⟨_,_,P,v,fun y => (E y.1).size y.2,
      fun y => imageWNU _ _ _ ((E y.1).onto y.2) ((E y.1).hom y.2) (I.wnu y.1),
      preservesSplit I.P I.w I.poly E,ar,F,fun h => I.empty ((Split.solutions I.P g (fun x => (E x).sep)).mp h)⟩
  exact ⟨J,fun y => specialImage ((E y.1).hom y.2) ((E y.1).onto y.2) (sp y.1),
    fun y => (E y.1).maximalSI y.2⟩
end
end Question13.Induction
