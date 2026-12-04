import GeometricCover
import StructuralSplit
import Question13Linked

/-! The finite geometric existence statement implies the exact structural
premise of the previously linked fixed-template theorem. All domain choices,
arity and width bounds in the conversion are uniform in the input. -/
namespace Question13.Induction
open Coh Descent Question13.Geometry Relational
noncomputable section

private theorem selectQuotient {A : Type} [Finite A] {s n : ℕ} (w : (Fin s → A) → A)
    (cap : Nat.card A ≤ n) (si : Nat.card A = n → HasMonolith w) :
    ∃ θ : Congruence w, ((θ.toSetoid = ⊥) ∨ (Monolith θ ∧ ¬ CentralMod w θ.toSetoid ⊥)) ∧
      (Nat.card (Quotient θ.toSetoid) = n → HasCentral θ.onQuotient) := by
  classical
  have whole (θ : Congruence w) (mx : Nat.card (Quotient θ.toSetoid) = n) :
      Nat.card A = n ∧ Function.Bijective θ.label := by
    have onto : Function.Surjective θ.label := Quotient.exists_rep
    have le := Nat.card_le_card_of_surjective θ.label onto
    rw [mx] at le
    exact ⟨le_antisymm cap le,onto.bijective_of_nat_card_le (cap.trans_eq mx.symm)⟩
  by_cases chooseNoncentral : Nat.card A = n ∧ ∃ μ : Congruence w,
      Monolith μ ∧ ¬ CentralMod w μ.toSetoid ⊥
  · obtain ⟨_,μ,mono,nc⟩ := chooseNoncentral
    refine ⟨μ,Or.inr ⟨mono,nc⟩,fun mx => ?_⟩
    obtain ⟨a,b,ne,e⟩ := (apart_iff μ).mpr mono.nonzero
    exact (ne ((whole μ mx).2.1 (Quotient.sound e))).elim
  · let θ := Congruence.equality w
    refine ⟨θ,Or.inl rfl,fun mx => ?_⟩
    obtain ⟨eq,bij⟩ := whole θ mx
    obtain ⟨μ,mono⟩ := si eq
    have center : CentralMod w μ.toSetoid ⊥ := by
      by_cases hc : CentralMod w μ.toSetoid ⊥
      · exact hc
      · exact (chooseNoncentral ⟨eq,μ,mono,hc⟩).elim
    let e := Equiv.ofBijective θ.label bij
    have inv := inverseHom e (w := w) (v := θ.onQuotient) θ.map_op
    exact ⟨_,pullApart inv e.symm.surjective ((apart_iff μ).mpr mono.nonzero),
      pullCentral inv e.symm.injective center⟩

private theorem pinCover {n s r k l c : ℕ} (N : NormalObstruction n s r k)
    (si : ∀ x, Nat.card (N.D x) = n → HasMonolith (N.w x)) (hs : 3 ≤ s)
    (hr : 1 ≤ r) (vis : r ≤ l) (budget : 1+l ≤ k) (pos : 1 ≤ c) (target : c ≤ l)
    (M : MissingCover N.P N.w) : Nonempty (CentralResidual n s r c) := by
  classical
  choose θ sel maxCenter using fun x => selectQuotient (N.w x) (N.size x) (si x)
  let D (x : N.X) := Quotient (θ x).toSetoid
  let label (x : N.X) := (θ x).label
  let w (x : N.X) := (θ x).onQuotient
  have onto (x : N.X) : Function.Surjective (label x) := Quotient.exists_rep
  have hw x := imageWNU _ _ _ (onto x) (θ x).map_op (N.wnu x)
  obtain ⟨u,hu,val⟩ := N.allAlive (M.p M.y) M.a
  let T := (N.P.image label).pin {M.p M.y} (point label u)
  have cert := onePinFromCover N.w θ N.P M.p M.J sel (M.incidences N.wnu N.sp)
    M.y M.a M.missing budget N.stable u val hu
  obtain ⟨F⟩ := (accepts_iff T l).mp cert.1
  have compat : Preserves (N.P.image label) w := by
    intro d t ht
    choose a ha eq using ht
    exact ⟨onScope N.w a,N.poly d a ha,funext fun i =>
      ((θ i.1).map_op _).trans (congrArg (w i.1) (funext fun j => congrFun (eq j) i))⟩
  let B : Obstruction n s r l := ⟨N.X,D,T,w,
    fun x => (Nat.card_le_card_of_surjective _ (onto x)).trans (N.size x),hw,
    preservesPin _ w hw compat _ _,Retraction.pinArity (P := N.P.image label) N.arity hr _ _,F,cert.2⟩
  exact centralAfterNormalize B hs (fun x => specialImage (θ x).map_op (onto x) (N.sp x))
    (hr.trans vis) (fun d => (B.arity d).trans vis) pos target maxCenter

private theorem geometricStep (cover : CoverExistence) {n s r k l q c : ℕ}
    (N : NormalObstruction (n+1) s r k) (hs : 3 ≤ s) (hr : 1 ≤ r) (vis : r ≤ l)
    (budget : 1+l ≤ k) (targetQ : q ≤ l) (pos : 1 ≤ c) (targetC : c ≤ l)
    (si : ∀ x, Nat.card (N.D x) = n+1 → HasMonolith (N.w x)) :
    Nonempty (Obstruction n s r q) ∨ Nonempty (CentralResidual (n+1) s r c) := by
  classical
  have visible : N.P.Arity k := fun d => (N.arity d).trans (by omega)
  by_cases allCentral : ∀ x, Nat.card (N.D x) = n+1 → HasCentral (N.w x)
  · exact Or.inr (centralAfterNormalize N.toObstruction hs N.sp N.positive visible pos
      (by omega) allCentral)
  by_cases reducible : Nonempty (ProjectedFailure N.P)
  · obtain ⟨H⟩ := reducible
    let finiteY (y : H.Y) : Finite ((N.D ∘ H.p) y) := N.finiteD (H.p y)
    let F := Paths.family N.P H.p H.J H.weaker visible N.stable
    obtain ⟨B⟩ := Paths.smallerObstruction H.J (fun y => N.w (H.p y)) (fun y => N.wnu (H.p y))
      (H.preserves N.w N.poly) (fun y => N.size (H.p y)) hr vis (H.arity N.arity) budget F
      (Paths.familyFull N.P H.p H.J H.weaker visible N.stable N.positive N.allAlive)
      H.connected H.component H.respects H.notLinked H.y H.a H.missing
    exact Or.inl ⟨⟨B.X,B.D,B.P,B.w,B.size,B.wnu,B.poly,B.arity,B.stable.lower targetQ,B.empty⟩⟩
  · have inhabited (x : N.X) : Nonempty (N.D x) := by
      obtain ⟨u,_⟩ := N.stable.inhabited ⟨{x},by simpa using N.positive⟩
      exact ⟨u ⟨x,Finset.mem_singleton_self _⟩⟩
    have cycles : ClosedPaths N.P := fun x a path =>
      Paths.closedPattern N.stable (hr.trans vis) budget (fun d => (N.arity d).trans vis)
        x a (N.allAlive x a) path
    have nonemptyAtoms (c : N.P.C) : (N.P.rel c).Nonempty := by
      obtain ⟨u,hu⟩ := N.stable.inhabited ⟨_,visible c⟩
      exact ⟨_,N.stable.legal _ _ hu c (by rfl)⟩
    obtain ⟨M⟩ := cover N.P N.w inhabited N.wnu N.sp N.poly N.empty nonemptyAtoms
      (subdirectOfAlive N.stable N.positive visible N.allAlive) cycles reducible
    exact Or.inr (pinCover N si hs hr vis budget pos targetC M)

private theorem positiveStep (cover : CoverExistence) (n s r : ℕ) (hs : 3 ≤ s) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ q c : ℕ, 1 ≤ c → ∃ k : ℕ, ∀ I : Obstruction (n+1) s r k,
      (∀ x, Special.IsSpecial (I.w x)) →
      Nonempty (Obstruction n s a q) ∨ Nonempty (CentralResidual (n+1) s a c) := by
  classical
  let a := (max 1 r) * max 1 ((n+1)*(n+1))
  have ar : 1 ≤ a := Nat.mul_pos (by omega : 0 < max 1 r) (by omega : 0 < max 1 ((n+1)*(n+1)))
  refine ⟨a,ar,fun q c pos => ?_⟩
  let l := max a (max q c)
  have vis : a ≤ l := le_max_left _ _
  have ql : q ≤ l := (le_max_left q c).trans (le_max_right _ _)
  have cl : c ≤ l := (le_max_right q c).trans (le_max_right _ _)
  by_cases hn : 2 ≤ n+1
  · refine ⟨1+l,fun I sp => ?_⟩
    obtain ⟨J,specialJ,si⟩ := splitMaximalSorts I hn sp
    have visible : J.P.Arity (1+l) := fun d => (J.arity d).trans (show a ≤ 1+l by omega)
    let N := normalize J specialJ (by omega : 1 ≤ 1+l) visible
    exact geometricStep cover N hs ar vis le_rfl ql pos cl (normalizedMonolith J specialJ _ visible si)
  · refine ⟨max 1 r,fun I _ => ?_⟩
    exact (I.empty (size_one s r I.P I.w (fun x => (I.size x).trans (by omega)) I.wnu I.poly I.arity
      ((accepts_iff _ _).mpr ⟨I.stable⟩))).elim

/-- Realize even the old interface's zero-width request. A central residual
requires a singleton context. When c=0, either a smaller obstruction exists
or the smaller solver and the imported group theorem exclude a sufficiently
wide central residual. -/
theorem structuralReduction_of_geometricCover (cover : CoverExistence) : WNUStructuralReduction := by
  classical
  intro n s r hs
  obtain ⟨a,ha,step⟩ := positiveStep cover n s r hs
  refine ⟨s,a,ha,fun q c => ?_⟩
  by_cases pos : 1 ≤ c
  · exact step q c pos
  by_cases small : Nonempty (Obstruction n s a q)
  · exact ⟨0,fun _ _ => Or.inl small⟩
  have first : Width n s a q := by
    intro X _ _ D _ P w size hw poly ar accepted
    obtain ⟨F⟩ := (accepts_iff _ _).mp accepted
    exact Classical.byContradiction (fun no => small ⟨⟨X,D,P,w,size,hw,poly,ar,F,no⟩⟩)
  obtain ⟨g,_,groups⟩ := GroupInterface.groupWidth_of_decides CosetCSP.AllGroups.decides (n+1).factorial a ha
  let target := max (1+q) (max (q+a) g)
  obtain ⟨k,go⟩ := step q target (show 1 ≤ target from (by omega : 1 ≤ 1+q).trans (le_max_left _ _))
  refine ⟨k,fun I sp => ?_⟩
  rcases go I sp with smaller | center
  · exact Or.inl smaller
  · obtain ⟨R⟩ := center
    exact (preventsCentral ha first groups (le_max_left _ _) (le_max_right _ _) R).elim

theorem question13_of_geometricCover (cover : CoverExistence) : Question13Statement :=
  question13_of_cover_reduction (structuralReduction_of_geometricCover cover)

end
end Question13.Induction
