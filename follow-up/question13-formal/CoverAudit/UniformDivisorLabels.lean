import CoverAudit.DivisorFullRows

/-! A single witness for a whole finite set of quotient labels.
The pair hypothesis may use a different witness for each pair. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A E Q : Type} {s : ℕ} {w : (Fin s → A) → A}

/-- A shared witness for every pair extends to a shared witness for all
labels. In the induction, every label already adjoined is kept fixed. -/
theorem uniformLabels [Finite Q] {u : (Fin s → E) → E} {v : (Fin s → Q) → Q}
    (hv : WNU v) {K : Set Q} (closed : Closed v K) (free : Free v K) (live : K.Nonempty)
    (edge : E → Q → Prop) (stable : ∀ a b, (∀ j, edge (a j) (b j)) → edge (u a) (v b))
    (pair : ∀ x ∈ K, ∀ y ∈ K, ∃ c, edge c x ∧ edge c y) : ∃ c, ∀ z ∈ K, edge c z := by
  classical
  have extend (F : Finset Q) (sub : ∀ z ∈ F, z ∈ K) : ∀ x ∈ K, ∀ y ∈ K,
      ∃ c, (∀ z ∈ F, edge c z) ∧ edge c x ∧ edge c y := by
    induction F using Finset.induction_on with
    | empty =>
      intro x hx y hy
      obtain ⟨c,h⟩ := pair x hx y hy
      exact ⟨c,by simp,h⟩
    | @insert p F hp ih =>
      have hpK := sub p (Finset.mem_insert_self _ _)
      have prev := ih (fun z hz => sub z (Finset.mem_insert_of_mem hz))
      let R (x y : Q) := ∃ c, (∀ z ∈ insert p F, edge c z) ∧ edge c x ∧ edge c y
      have compat (a b : Fin s → Q) (h : ∀ j, R (a j) (b j)) : R (v a) (v b) := by
        choose c hc ha hb using h
        refine ⟨u c,?_,stable c a ha,stable c b hb⟩
        intro z hz
        simpa only [hv.2.1] using stable c (fun _ => z) (fun j => hc j z hz)
      have baseRow (x : Q) (hx : x ∈ K) : R x x ∧ R p x := by
        obtain ⟨c,hc,cp,cx⟩ := prev p hpK x hx
        have h (z : Q) (hz : z ∈ insert p F) : edge c z := by
          rcases Finset.mem_insert.mp hz with rfl | inside
          · exact cp
          · exact hc z inside
        exact ⟨⟨c,h,cx,cx⟩,⟨c,h,cp,cx⟩⟩
      exact fullRectangle hv hv closed closed free free R compat
        (fun a ha => ⟨a,ha,(baseRow a ha).1⟩) ⟨p,hpK,fun a ha => (baseRow a ha).2⟩
  let F := K.toFinite.toFinset
  obtain ⟨p,hp⟩ := live
  obtain ⟨c,hc,_,_⟩ := extend F (by simp [F]) p hp p hp
  exact ⟨c,fun z hz => hc z (by simpa [F] using hz)⟩

theorem quotientWNU (hw : WNU w) (δ : Congruence w) : WNU (classOperation δ) :=
  Induction.imageWNU _ _ (classMap δ) (fun x => ⟨x.out,Quotient.out_eq x⟩) (classMap_op δ) hw

def SameClassCover (κ δ : Congruence w) (W : Set A) (K : Set (Quotient δ.toSetoid)) : Prop :=
  ∃ c : Quotient κ.toSetoid, ∀ q ∈ K, ∃ x ∈ W, classMap κ x = c ∧ classMap δ x = q

theorem SameClassCover.mono {κ δ : Congruence w} {W U : Set A} {K : Set (Quotient δ.toSetoid)}
    (h : SameClassCover κ δ W K) (sub : W ⊆ U) : SameClassCover κ δ U K := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun q hq => ?_⟩
  obtain ⟨x,hx,eqs⟩ := hc q hq
  exact ⟨x,sub hx,eqs⟩

private def sandwich (κ δ : Congruence w) (off : ¬ κ.toSetoid ≤ δ.toSetoid) : AnchorRelation δ where
  rel a b := ∃ x y, δ.r a x ∧ κ.r x y ∧ δ.r y b
  closed a b h := by
    choose x y hx hxy hy using h
    exact ⟨w x,w y,δ.stable hx,κ.stable hxy,δ.stable hy⟩
  saturated := by
    rintro a b c d ⟨x,y,ax,xy,yb⟩ ac bd
    exact ⟨x,y,δ.trans (δ.symm ac) ax,xy,δ.trans yb bd⟩
  diagonal a := ⟨a,a,δ.refl _,κ.refl _,δ.refl _⟩
  off := by
    by_contra! no
    exact off (fun a b ab => no a b ⟨a,b,δ.refl _,ab,δ.refl _⟩)

/-- The nondiagonal case of Zhuk's Lemma 76. The representatives may
lie anywhere in the ambient algebra. -/
theorem ambientCover [Finite A] {B : Set A} (hw : WNU w) (closed : Closed w B)
    (live : B.Nonempty) {δ : Congruence w} (d : Divides w B δ) (κ : Congruence w)
    (off : ¬ κ.toSetoid ≤ δ.toSetoid) : SameClassCover κ δ Set.univ (classMap δ '' B) := by
  let edge (c : Quotient κ.toSetoid) (q : Quotient δ.toSetoid) :=
    ∃ a ∈ (Set.univ : Set A), classMap κ a = c ∧ classMap δ a = q
  have stable (u : Fin s → Quotient κ.toSetoid) (v : Fin s → Quotient δ.toSetoid)
      (h : ∀ i, edge (u i) (v i)) : edge (classOperation κ u) (classOperation δ v) := by
    choose a _ left right using h
    exact ⟨w a,Set.mem_univ _,(classMap_op κ a).trans (congrArg _ (funext left)),
      (classMap_op δ a).trans (congrArg _ (funext right))⟩
  apply uniformLabels (quotientWNU hw δ) (imageClosed _ (classMap_op δ) closed) d.free
    (live.image (classMap δ)) edge stable
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  obtain ⟨x,y,ax,xy,yb⟩ := d.block a ha b hb (sandwich κ δ off)
  exact ⟨classMap κ x,⟨x,Set.mem_univ _,rfl,Quotient.sound (δ.symm ax)⟩,
    ⟨y,Set.mem_univ _,Quotient.sound (κ.symm xy),Quotient.sound yb⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres

