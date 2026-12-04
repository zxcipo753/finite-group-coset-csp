import CoverAudit.FullFibreCores
import CoverAudit.FreeImagesOnHistories

/-! Direct images of arbitrary nested strong reductions. In the
dividing case a full label fibre supplies an actual common core.
Otherwise the projected kernel extends to an ambient dividing
congruence without changing its classes on the current domain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {E A : Type} {s : ℕ} {v : (Fin s → E) → E} {w : (Fin s → A) → A}

private theorem pushedCongruence {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (θ : Congruence v) (ker : ∀ {x y}, f x = f y → θ.r x y) :
    ∃ τ : Congruence w, ∀ x y, τ.r (f x) (f y) ↔ θ.r x y := by
  let p (a : A) := (onto a).choose
  have sectionEq (a : A) : f (p a) = a := (onto a).choose_spec
  have back (e : E) : θ.r (p (f e)) e := ker (sectionEq _)
  have liftOp (a : Fin s → A) : θ.r (p (w a)) (v (p ∘ a)) := ker
    ((sectionEq _).trans ((hom _).trans (congrArg w (funext fun i => sectionEq (a i)))).symm)
  let τ : Congruence w := {
    toSetoid := Setoid.comap p θ.toSetoid
    stable := fun {a b} h => θ.trans (liftOp a) (θ.trans (θ.stable h) (θ.symm (liftOp b))) }
  exact ⟨τ,fun x y => ⟨fun h => θ.trans (θ.symm (back x)) (θ.trans h (back y)),
    fun h => θ.trans (back x) (θ.trans h (θ.symm (back y)))⟩⟩

private theorem coreImage [Finite E] {f : E → A} (hom : OpHom f v w) (idem : ∀ x, v (fun _ => x) = x)
    {H K : Set E} (closed : Closed v H) (core : CommonCore v K H) : CommonCore w (f '' K) (f '' H) := by
  obtain ⟨t,term⟩ := core.binary
  refine ⟨Set.image_mono core.le,imageClosed f hom core.closed,⟨t,?_⟩,
    separatedImage idem f hom core.le closed core.separated⟩
  intro a ha i other
  have entry (j : Fin 2) : a j ∈ f '' (if j=i then H else K) := by
    by_cases eq : j=i
    · simpa only [ite_eq_left eq] using ha j
    · simpa only [ite_eq_right eq] using other j eq
  choose e mem read using entry
  have large (j) : e j ∈ H := by
    by_cases eq : j=i
    · simpa only [ite_eq_left eq] using mem j
    · exact core.le (by simpa only [ite_eq_right eq] using mem j)
  exact ⟨_,term e large i (fun j ne => by simpa only [ite_eq_right ne] using mem j),
    (evalMap f hom t e).trans (congrArg (fun a => t.eval w a) (funext read))⟩

theorem imageDividingStep [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w) {H : Set E}
    (strong : Strong v H) (target : Strong w (f '' H)) {σ : Congruence v} (div : Divides v H σ) {a : E} (ha : a ∈ H) :
    f '' cutClass H σ a = f '' H ∨ StrongCut w (f '' H) (f '' cutClass H σ a) := by
  classical
  let B := f '' H
  let C := f '' cutClass H σ a
  by_cases equal : C = B
  · exact Or.inl equal
  right
  have strict : C ⊂ B := (Set.image_mono (f := f) (show cutClass H σ a ⊆ H from Set.inter_subset_left)).ssubset_of_ne equal
  have ch := strong.closed hv
  let K := classMap σ '' H
  let hit (b : A) (q : Quotient σ.toSetoid) := ∃ e ∈ H, f e = b ∧ classMap σ e = q
  by_cases all : ∃ b ∈ B, ∀ q ∈ K, hit b q
  · have stable (b q) (h : ∀ j, hit (b j) (q j)) : hit (w b) (classOperation σ q) := by
      choose e he out read using h
      exact ⟨v e,ch _ he,(hom e).trans (congrArg w (funext out)),(classMap_op σ e).trans (congrArg _ (funext read))⟩
    have rows (b : A) (hb : b ∈ B) : ∃ q ∈ K, hit b q := by
      obtain ⟨e,he,rfl⟩ := hb
      exact ⟨_,⟨e,he,rfl⟩,e,he,rfl,rfl⟩
    have core := fullFibreCore hw (quotientWNU hv σ) (imageClosed f hom ch)
      (imageClosed _ (classMap_op σ) ch) div.free hit stable rows
    have closed : Closed v (cutClass H σ a) := fun u h =>
      ⟨ch u (fun j => (h j).1),Quotient.sound (hv.2.1 a ▸ σ.stable (fun j => Quotient.exact (h j).2))⟩
    apply StrongCut.intermediate strict (imageClosed f hom closed) (fullFibre hit B K) all core
    intro b hb
    obtain ⟨e,he,eq,label⟩ := hb.2 _ ⟨a,ha,rfl⟩
    exact ⟨e,⟨he,label⟩,eq⟩
  obtain ⟨L,path⟩ := existsHistory strong
  let κ := pullCongr hom (Congruence.equality w)
  let mask := commonCong κ (historyCong L)
  have small : mask.toSetoid ≤ σ.toSetoid := by
    by_contra off
    obtain ⟨c,cover⟩ := coverAtEnd hv path ⟨a,ha⟩ mask σ div (fun e he _ _ h => h.2 e he) off (selfIntersection hv path σ)
    obtain ⟨e,he,be,_⟩ := cover _ ⟨a,ha,rfl⟩
    apply all
    refine ⟨f e,⟨e,he,rfl⟩,fun q hq => ?_⟩
    obtain ⟨t,ht,ct,qt⟩ := cover q hq
    exact ⟨t,ht,(show mask.r t e from Quotient.exact (ct.trans be.symm)).1,qt⟩
  have split : ∃ x ∈ H, ∃ y ∈ H, ¬ σ.r x y := by
    by_contra no
    apply equal
    apply Set.Subset.antisymm strict.le
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx,Quotient.sound (by by_contra bad; exact no ⟨x,hx,a,ha,bad⟩)⟩,rfl⟩
  obtain ⟨θ,ker,_,read⟩ := extendDivisorTrace hv sv path div κ small split
  obtain ⟨τ,factor⟩ := pushedCongruence hom onto θ (fun eq => ker (show κ.r _ _ from eq))
  have same (x) (hx : x ∈ H) (y) (hy : y ∈ H) : τ.r (f x) (f y) ↔ σ.r x y := (factor _ _).trans (read _ hx _ hy)
  have fr : Free (classOperation τ) (classMap τ '' B) := by
    rw [show classMap τ '' B = (classMap τ ∘ f) '' H from Set.image_image _ _ _]
    exact freeOfRestrictedFactor hv.2.1 ch (classMap_op σ) (fun u =>
      (congrArg (classMap τ) (hom u)).trans (classMap_op τ (f ∘ u)))
      (fun x hx y hy h => Quotient.sound ((same x hx y hy).mpr (Quotient.exact h))) div.free
  obtain ⟨x,hx,y,hy,off⟩ := split
  obtain ⟨γ,larger,d,b,⟨u,hu,rfl⟩,c,⟨z,hz,rfl⟩,apart⟩ := divisorAboveFreeQuotient hw sw target τ fr
    ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,fun eq => off ((same x hx y hy).mp eq)⟩
  let lifted := pullCongr hom γ
  have forward (r) (hr : r ∈ H) (t) (ht : t ∈ H) (eq : σ.r r t) : lifted.r r t := larger ((same r hr t ht).mpr eq)
  have missing : ¬ LabelSquare σ H lifted.r := by
    intro full
    obtain ⟨r,hr,t,ht,edge,ru,tz⟩ := full _ ⟨u,hu,rfl⟩ _ ⟨z,hz,rfl⟩
    exact apart (lifted.trans (lifted.symm (forward r hr u hu (Quotient.exact ru)))
      (lifted.trans edge (forward t ht z hz (Quotient.exact tz))))
  have back := historyLeOfMissingSquare hv path ⟨a,ha⟩ div lifted missing
  refine StrongCut.dividing strict ⟨f a,a,⟨ha,rfl⟩,rfl⟩ γ d (f a) ?_
  ext b
  constructor
  · rintro ⟨t,⟨ht,eq⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,Quotient.sound (forward t ht a ha (Quotient.exact eq))⟩
  · rintro ⟨⟨t,ht,rfl⟩,eq⟩
    exact ⟨t,⟨ht,Quotient.sound (back (show (commonCong lifted (historyCong L)).r t a from
      ⟨(Quotient.exact eq : γ.r (f t) (f a)),path.same ht ha⟩))⟩,rfl⟩

theorem forwardStrongChain [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w) {H T : Set E}
    (start : Strong v H) (initial : Strong w (f '' H)) (path : Relation.ReflTransGen (StrongCut v) H T) :
    Relation.ReflTransGen (StrongCut w) (f '' H) (f '' T) := by
  induction path with
  | refl => exact .refl
  | @tail B C prev last ih =>
    have prior : Strong v B := start.trans prev
    by_cases eq : f '' C = f '' B
    · exact eq.symm ▸ ih
    have strict := (Set.image_mono (f := f) last.le).ssubset_of_ne eq
    cases last with
    | unary proper ne cut => exact ih.tail (.unary strict (ne.image f) (cut.image hv.2.1 f hom (prior.closed hv)))
    | intermediate proper cl K ne core inc => exact ih.tail (.intermediate strict (imageClosed f hom cl)
        (f '' K) (ne.image f) (coreImage hom hv.2.1 (prior.closed hv) core) (Set.image_mono inc))
    | dividing proper ne σ div b eff =>
      obtain ⟨a,ha⟩ := ne
      have inside : a ∈ cutClass B σ b := eff.le ha
      have switch : C = cutClass B σ a := by
        rw [eff]
        ext x
        exact and_congr_right' ⟨fun h => h.trans inside.2.symm,fun h => h.trans inside.2⟩
      rw [switch] at eq ⊢
      exact ih.tail ((imageDividingStep hom onto hv sv hw sw prior (initial.trans ih) div inside.1).resolve_left eq)

theorem forwardStrong [Finite E] [Finite A] {f : E → A} (hom : OpHom f v w) (onto : Function.Surjective f)
    (hv : WNU v) (sv : Special.IsSpecial v) (hw : WNU w) (sw : Special.IsSpecial w) {H : Set E}
    (strong : Strong v H) : Strong w (f '' H) := by
  have root : f '' (Set.univ : Set E) = Set.univ := Set.image_univ_of_surjective onto
  have start : Strong w (f '' (Set.univ : Set E)) := root.symm ▸ Relation.ReflTransGen.refl
  simpa only [Strong,root] using forwardStrongChain hom onto hv sv hw sw (.refl) start strong

end
end Question13.Geometry.LinearDescent.Fibres
