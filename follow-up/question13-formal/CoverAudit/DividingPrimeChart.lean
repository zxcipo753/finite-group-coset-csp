import CoverAudit.PrimeBridgeSeparation

/-! A globally compatible prime-valued difference on an ambient
dividing congruence coordinatizes each splitting predecessor by a
single prime cyclic quotient. The coordinate map itself is defined
on the predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {A : Type} {s p : ℕ} {v : (Fin s → A) → A} {δ : Congruence v} {U : Set A}

private def primeSplitLabels (L : FaithfulLabels v δ (primeSum p s) 0) : SplitLabels v δ (ZMod p) where
  op := primeSum p s
  zero := 0
  zeroOp := by simp [primeSum]
  cancel i a b side eq := by
    have same : (∑ j ∈ Finset.univ.erase i, a j) = ∑ j ∈ Finset.univ.erase i, b j :=
      Finset.sum_congr rfl (fun j hj => side j (Finset.mem_erase.mp hj).1)
    have h := (Finset.sum_erase_add _ a (Finset.mem_univ i)).trans (eq.trans (Finset.sum_erase_add _ b (Finset.mem_univ i)).symm)
    rw [same] at h
    exact add_left_cancel h
  rel := L.rel
  stable := L.closed
  diagonal := L.diagonal
  glued := fun h e => (L.detects h).mp e
  saturateZero := fun h a b => L.saturate h a b

def DividingPrimeChart (v : (Fin s → A) → A) (U : Set A) (cl : Closed v U) (δ : Congruence v) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ ∃ L : FaithfulLabels v δ (primeSum p s) 0,
    ∀ o : U, ∃ f : U → ZMod p, Function.Surjective f ∧ f o = 0 ∧ (∀ x, L.rel o.val x.val (f x)) ∧
      (∀ x y : U, δ.r x.val y.val ↔ f x = f y) ∧ ∀ u, f (blockOp U cl u) = ∑ j, f (u j)

theorem chartOfAmbientPrime (hw : WNU v) (sp : Special.IsSpecial v) (cl : Closed v U) (d : Divides v U δ)
    (split : ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b) (tag : AmbientPrime v δ) : DividingPrimeChart v U cl δ := by
  classical
  have cen : BlockCentral v U cl δ := centralOfAmbientPrime cl d tag
  obtain ⟨p,pp,arity,⟨L⟩⟩ := tag
  let _ : Fact p.Prime := ⟨pp⟩
  let support : AnchorRelation δ := {
    rel x y := ∃ k, L.rel x y k
    closed a b h := by choose k ok using h; exact ⟨_,L.closed a b k ok⟩
    saturated := fun ⟨k,h⟩ l r => ⟨k,L.saturate h l r⟩
    diagonal a := ⟨0,L.diagonal a⟩
    off := by obtain ⟨a,b,k,h,off⟩ := L.nonzero; exact ⟨a,b,⟨k,h⟩,fun e => off ((L.detects h).mp e)⟩ }
  have existsLabel (u a : U) : ∃ k, L.rel u.val a.val k := d.block _ u.property _ a.property support
  refine ⟨p,pp,arity,L,fun o => ?_⟩
  choose f lab using existsLabel o
  have unique (x : U) {k : ZMod p} (h : L.rel o.val x.val k) : k = f x :=
    (primeSplitLabels L).uniqueOfReverse hw (existsLabel x o) h (lab x)
  have zero : f o = 0 := (L.detects (lab o)).mp (δ.refl _)
  have law (u : Fin s → U) : f (blockOp U cl u) = ∑ i, f (u i) := by
    apply Eq.symm
    apply unique
    change L.rel o.val (v (fun i => (u i).val)) (∑ i, f (u i))
    have e := L.closed (fun _ => o.val) (fun i => (u i).val) (fun i => f (u i)) (fun i => lab (u i))
    simpa only [hw.2.1,primeSum] using e
  obtain ⟨G,group,π,onto,base,ker,add⟩ := blockAdditiveCoordinates cl hw sp δ cen o
  let V := G × ZMod p
  let coord (x : U) : V := (π x,f x)
  let image := Set.range coord
  have action (g : V) : s • g = g := by
    apply Prod.ext
    · obtain ⟨a,ha⟩ := onto g.1
      have idem : blockOp U cl (fun _ => a) = a := Subtype.ext (hw.2.1 a.val)
      change s • g.1 = g.1
      rw [← ha]
      simpa [idem] using (add (fun _ => a)).symm
    · change s • g.2 = g.2
      simp [nsmul_eq_mul,arity]
  have mix (u : Fin s → V) (hu : ∀ j, u j ∈ image) : (∑ i, u i) ∈ image := by
    choose a h using hu
    refine ⟨blockOp U cl a,?_⟩
    rw [← funext h]
    apply Prod.ext
    · rw [Prod.fst_sum]; exact add a
    · rw [Prod.snd_sum]; exact law a
  have zeroVec : (0 : V) ∈ image := ⟨o,Prod.ext base zero⟩
  have detects (x y : U) : δ.r x.val y.val ↔ f x = f y := by
    constructor
    · intro e
      exact unique y (L.saturate (lab x) (δ.refl _) e)
    · intro e
      have diff := heapOfIdempotentSum (by have := hw.1; omega) action image mix
        (Set.mem_range_self x) (Set.mem_range_self y) zeroVec
      obtain ⟨t,atT⟩ := diff
      have second := congrArg Prod.snd atT
      change f t = (f x - f y) + 0 at second
      have hz : f t = 0 := by simpa [e] using second
      have kerT := (ker o t).mp ((L.detects (lab t)).mpr hz)
      have first := congrArg Prod.fst atT
      change π t = (π x - π y) + 0 at first
      apply (ker x y).mpr
      apply sub_eq_zero.mp
      simpa [coord,← kerT,base] using first.symm
  have imageClosed : Closed (primeSum p s) (Set.range f) := by
    intro u hu
    choose a h using hu
    exact ⟨blockOp U cl a,(law a).trans (Finset.sum_congr rfl (fun i _ => h i))⟩
  obtain ⟨a,ha,b,hb,off⟩ := split
  have all := (primeSumSubset (by have := hw.1; omega) arity imageClosed).resolve_left
    (fun one => off ((detects ⟨a,ha⟩ ⟨b,hb⟩).mpr (one (Set.mem_range_self _) (Set.mem_range_self _))))
  exact ⟨f,fun t => all.ge (Set.mem_univ t),zero,lab,detects,law⟩

end
end Question13.Geometry.LinearDescent.Fibres
