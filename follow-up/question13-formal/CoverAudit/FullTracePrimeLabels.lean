import CoverAudit.ParentPrimeObstruction
import CoverAudit.FiniteCharacterSeparation
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Recover a faithful global prime-valued difference from a proper
full trace. Use one upper class on the left, retain every diagonal on
the right, and restrict the attained differences to a prime subgroup. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {A G : Type} {s : ℕ} {w : (Fin s → A) → A} {δ : Congruence w}

/-- The prime is selected inside the subgroup of attained labels. A
character on the whole group need not separate a given element modulo a prime. -/
theorem primeSliceOfLabels [AddCommGroup G] [Finite G] (hs : 2 ≤ s) (arity : ∀ x : G, s • x = x)
    (L : FaithfulLabels w δ (fun u : Fin s → G => ∑ i, u i) 0) :
    ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ Nonempty (FaithfulLabels w δ (primeSum p s) 0) := by
  classical
  obtain ⟨x,y,v,represented,nz⟩ := L.nonzero
  let S : Set G := {g | ∃ a b, L.rel a b g}
  have zero : (0 : G) ∈ S := ⟨x,x,L.diagonal x⟩
  have closed (u : Fin s → G) (h : ∀ i, u i ∈ S) : (∑ i, u i) ∈ S := by
    choose a b ok using h
    exact ⟨w a,w b,L.closed a b u ok⟩
  have heap {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : a-b+c ∈ S :=
    heapOfIdempotentSum hs arity S closed ha hb hc
  let H : AddSubgroup G := {
    carrier := S
    zero_mem' := zero
    add_mem' := fun {a b} ha hb => by simpa using heap ha zero hb
    neg_mem' := fun {a} ha => by simpa using heap zero ha zero }
  have inH : v ∈ H := ⟨x,y,represented⟩
  let _ : Nontrivial H := ⟨⟨v,inH⟩,0,fun e => nz (congrArg Subtype.val e)⟩
  let n := Nat.card H
  let _ := Fintype.ofFinite H
  have big : 1 < n := by simpa [n,Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := H))
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨v₀,hv⟩ := exists_prime_addOrderOf_dvd_card' (G := H) p (Nat.minFac_dvd n)
  let K := AddSubgroup.zmultiples v₀
  have card : Nat.card K = p := (Nat.card_zmultiples _).trans hv
  have primeK : (Nat.card K).Prime := card ▸ prime
  let _ : Fact (Nat.card K).Prime := ⟨primeK⟩
  let e := zmodAddCyclicAddEquiv (G := K) inferInstance
  let emb : ZMod (Nat.card K) →+ G := H.subtype.comp (K.subtype.comp e.toAddMonoidHom)
  have inj : Function.Injective emb := Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  have atZero (k : ZMod (Nat.card K)) : emb k = 0 ↔ k = 0 :=
    ⟨fun eq => inj (eq.trans emb.map_zero.symm),fun eq => eq ▸ emb.map_zero⟩
  obtain ⟨a,b,one⟩ : ∃ a b, L.rel a b (emb 1) := (e 1).val.property
  refine ⟨Nat.card K,primeK,?_,⟨{
    rel a b k := L.rel a b (emb k)
    closed a b k h := (congrArg (L.rel (w a) (w b)) (map_sum emb k Finset.univ).symm).mp (L.closed a b _ h)
    diagonal a := by rw [emb.map_zero]; exact L.diagonal a
    saturate := fun h l r => L.saturate h l r
    detects := fun h => (L.detects h).trans (atZero _)
    nonzero := ⟨a,b,1,one,one_ne_zero⟩ }⟩⟩
  have h := inj ((map_nsmul emb s (1 : ZMod (Nat.card K))).trans (arity _))
  simpa using h

/-- Centrality modulo the fork on one entire upper class follows by
mapping the restricted term matrices into term matrices of the original operation. -/
private theorem centralOnClass (ν : Congruence w) (a : A) (B : Set A)
    (key : ∀ x, x ∈ B ↔ ν.r a x) (cl : Closed w B) (cen : CentralMod w ν.toSetoid δ.toSetoid) :
    BlockCentral w B cl δ := by
  intro x y z t sq same
  apply cen (a := x.val) (b := y.val) (c := z.val) (d := t.val) _ same
  clear same
  induction sq with
  | row => exact .row _ _
  | @col u v _ => exact .col (ν.trans (ν.symm ((key _).mp u.property)) ((key _).mp v.property))
  | op _ ih => exact .op ih

theorem primeLabelsOfFullTrace [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) (T : ProperTrace w δ) :
    ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ Nonempty (FaithfulLabels w δ (primeSum p s) 0) := by
  classical
  obtain ⟨o,v,⟨a,b,edge⟩,off⟩ := T.proper
  let ν := T.specialAnchor hw sp T.saturated
  let B : Set A := {t | ν.r o t}
  have origin : o ∈ B := ν.refl o
  have bv : v ∈ B := ⟨a,b,edge⟩
  have cl : Closed w B := by
    intro u hu
    change ν.r o (w u)
    simpa only [hw.2.1] using (show ν.r (w (fun _ => o)) (w u) from ν.stable hu)
  have central : BlockCentral w B cl δ := centralOnClass (δ := δ) ν o B (fun _ => Iff.rfl) cl (T.specialAnchorCentral hw sp T.saturated)
  obtain ⟨G,group,π,onto,atO,ker,sum⟩ := blockAdditiveCoordinates cl hw sp δ central ⟨o,origin⟩
  let _ : Finite G := Finite.of_surjective π onto
  have arity (k : G) : s • k = k := by
    obtain ⟨u,rfl⟩ := onto k
    have eq : blockOp B cl (fun _ => u) = u := Subtype.ext (hw.2.1 u.val)
    simpa [eq] using (sum (fun _ => u)).symm
  let rel (x y : A) (g : G) := ∃ (l r : B) (c d : A), T.rel l.val r.val c d ∧
    δ.r c x ∧ δ.r d y ∧ π l - π r = g
  let L : FaithfulLabels w δ (fun k : Fin s → G => ∑ i, k i) 0 := {
    rel := rel
    closed x y k h := by
      choose l r c d edge left right value using h
      refine ⟨blockOp B cl l,blockOp B cl r,w c,w d,T.closed _ _ _ _ edge,δ.stable left,δ.stable right,?_⟩
      rw [sum,sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => value j)
    diagonal x := ⟨⟨o,origin⟩,⟨o,origin⟩,x,x,T.trace o x,δ.refl x,δ.refl x,sub_self _⟩
    saturate := fun ⟨l,r,c,d,h,lc,rd,v⟩ i j => ⟨l,r,c,d,h,δ.trans lc i,δ.trans rd j,v⟩
    detects := by
      rintro x y g ⟨l,r,c,d,h,lc,rd,rfl⟩
      exact (show δ.r x y ↔ δ.r c d from
        ⟨fun eq => δ.trans lc (δ.trans eq (δ.symm rd)),fun eq => δ.trans (δ.symm lc) (δ.trans eq rd)⟩).trans
        ((T.reflects h).symm.trans ((ker l r).trans sub_eq_zero.symm))
    nonzero := ⟨a,b,_,⟨⟨o,origin⟩,⟨v,bv⟩,a,b,edge,δ.refl a,δ.refl b,rfl⟩,fun zero =>
      off ((ker ⟨o,origin⟩ ⟨v,bv⟩).mpr (sub_eq_zero.mp zero))⟩ }
  exact primeSliceOfLabels (by have := hw.1; omega) arity L

end
end Question13.Geometry.LinearDescent.Fibres
