import AlgebraicBridges
import CrucialWeakening

/-! Construction of the bridge across two distinct coordinates of a
rectangular critical atom. The same missing tuple witnesses strictness
at both coordinates. -/
namespace Question13.Geometry
open Coh Descent
noncomputable section
variable {I : Type} [DecidableEq I] {D : I → Type} {s : ℕ}
variable (R : Set ((i : I) → D i)) (w : ∀ i, (Fin s → D i) → D i)

def EssentialTuple : Prop := ∃ a, a ∉ R ∧ ∀ i, ∃ t ∈ R, ∀ k, k ≠ i → t k = a k

private def crossing (i j : I) (a b : D i) (c d : D j) : Prop :=
  ∃ t ∈ R, ∃ u ∈ R, t i = a ∧ u i = b ∧ t j = c ∧ u j = d ∧
    ∀ k, k ≠ i → k ≠ j → t k = u k

omit [DecidableEq I] in
private theorem swapCross (i j : I) {a b : D i} {c d : D j} :
    crossing R i j a b c d ↔ crossing R j i c d a b := by
  constructor <;> rintro ⟨t,ht,u,hu,e,f,g,h,eq⟩
  · exact ⟨t,ht,u,hu,g,h,e,f,fun k j i => eq k i j⟩
  · exact ⟨t,ht,u,hu,g,h,e,f,fun k i j => eq k j i⟩

variable (δ : ∀ i, Congruence (w i)) (rect : ∀ i, Rectangular R i)
  (fork : ∀ i a b, (δ i).r a b ↔ Fork R i a b)
include rect fork

private theorem switchEntry {t : (i : I) → D i} (ht : t ∈ R) (i : I) {b : D i}
    (h : (δ i).r (t i) b) : Function.update t i b ∈ R := by
  obtain ⟨u,hu,v,hv,e,f,eq⟩ := (fork i _ _).1 h
  rw [← f]
  exact rect i t ht u hu v hv e.symm eq

private theorem changeCross {i j : I} (ij : i ≠ j) {a b a' b' : D i} {c d : D j}
    (h : crossing R i j a b c d) (aa : (δ i).r a a') (bb : (δ i).r b b') :
    crossing R i j a' b' c d := by
  obtain ⟨t,ht,u,hu,rfl,rfl,rfl,rfl,eq⟩ := h
  exact ⟨_,switchEntry R w δ rect fork ht i aa,_,switchEntry R w δ rect fork hu i bb,
    Function.update_self ..,Function.update_self ..,Function.update_of_ne ij.symm ..,
    Function.update_of_ne ij.symm ..,fun k ni nj => by simpa [Function.update_of_ne ni] using eq k ni nj⟩

private theorem reflectCross {i j : I} (ij : i ≠ j) {a b : D i} {c d : D j}
    (h : crossing R i j a b c d) (ab : (δ i).r a b) : (δ j).r c d := by
  obtain ⟨t,ht,u,hu,rfl,rfl,rfl,rfl,eq⟩ := h
  apply (fork j _ _).2
  refine ⟨_,switchEntry R w δ rect fork ht i ab,u,hu,Function.update_of_ne ij.symm ..,rfl,?_⟩
  intro k nj
  by_cases e : k = i
  · subst k; simp
  · simpa [Function.update_of_ne e] using eq k e nj

theorem bridgeAcross (closed : ∀ t : Fin s → ((i : I) → D i), (∀ z, t z ∈ R) →
    (fun i => w i (fun z => t z i)) ∈ R) (sd : ∀ i a, ∃ t ∈ R, t i = a)
    (needed : EssentialTuple R) (i j : I) (ij : i ≠ j) :
    ∃ T : Bridge (δ i) (δ j), ∀ t ∈ R, T.trace (t i) (t j) := by
  let trace (t : (i : I) → D i) (ht : t ∈ R) : crossing R i j (t i) (t i) (t j) (t j) :=
    ⟨t,ht,t,ht,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨{
    rel := crossing R i j
    op := ?_
    changeL := changeCross R w δ rect fork ij
    changeR := fun h e f => (swapCross R i j).2 (changeCross R w δ rect fork ij.symm ((swapCross R i j).1 h) e f)
    reflects := fun h => ⟨reflectCross R w δ rect fork ij h,
      reflectCross R w δ rect fork ij.symm ((swapCross R i j).1 h)⟩
    leftDiag := ?_
    rightDiag := ?_
    proper := ?_ },trace⟩
  · intro a b c d ok
    choose t ht u hu aeq beq ceq deq eq using ok
    exact ⟨_,closed t ht,_,closed u hu,congrArg (w i) (funext aeq),congrArg (w i) (funext beq),
      congrArg (w j) (funext ceq),congrArg (w j) (funext deq),
      fun k ni nj => congrArg (w k) (funext fun z => eq z k ni nj)⟩
  · intro a
    obtain ⟨t,ht,rfl⟩ := sd i a
    exact ⟨t j,trace t ht⟩
  · intro a
    obtain ⟨t,ht,rfl⟩ := sd j a
    exact ⟨t i,trace t ht⟩
  · obtain ⟨a,no,one⟩ := needed
    obtain ⟨t,ht,tOff⟩ := one i
    obtain ⟨u,hu,uOff⟩ := one j
    refine ⟨t i,u i,t j,u j,⟨t,ht,u,hu,rfl,rfl,rfl,rfl,fun k ni nj =>
      (tOff k ni).trans (uOff k nj).symm⟩,?_⟩
    intro h
    have changed := switchEntry R w δ rect fork ht i h
    have eq : Function.update t i (u i) = a := by
      funext k
      by_cases e : k = i
      · subst k; simpa using uOff i ij
      · simpa [Function.update_of_ne e] using tOff k e
    exact no (eq ▸ changed)

omit rect fork
/- Each strict deletion of one essential coordinate is a compatible
weakening; cruciality furnishes one assignment meeting all of them. -/
theorem crucialTuple {X : Type} [Finite X] [DecidableEq X] {V : X → Type}
    (P : Instance X V) (op : Operation V (Fin s)) (poly : Preserves P op)
    (crit : Crucial P op) (c : P.C) : EssentialTuple (P.rel c) := by
  classical
  let S := cylinder P c
  obtain ⟨a,out,_,relax⟩ := crit.2.2.2 c
  refine ⟨proj _ a,out,?_⟩
  intro i
  let T : Set (Assign V) := {g | ∃ u ∈ S, ∀ x, x ∈ P.scope c → x ≠ i.1 → g x = u x}
  have le : S ⊆ T := fun u hu => ⟨u,hu,fun _ _ _ => rfl⟩
  have coordinates : essential T ⊆ P.scope c := by
    intro x hx
    obtain ⟨g,⟨u,hu,eq⟩,b,missing⟩ := mem_essential.mp hx
    by_contra h
    apply missing
    refine ⟨u,hu,fun y hy ni => ?_⟩
    have ne : y ≠ x := fun e => h (e ▸ hy)
    exact (Function.update_of_ne ne _ _).trans (eq y hy ni)
  have proper : S ⊂ T := by
    apply lt_of_le_not_ge le
    intro back
    have e : i.1 ∈ essential S := by rw [show essential S = P.scope c from crit.2.2.1 c]; exact i.2
    obtain ⟨u,hu,b,no⟩ := mem_essential.mp e
    exact no (back ⟨u,hu,fun y _ ne => Function.update_of_ne ne _ _⟩)
  have closed : GloballyClosed op T := by
    intro g hg
    choose u hu eq using hg
    exact ⟨_,poly c (fun z => proj _ (u z)) hu,fun x hx ne => congrArg (op x) (funext fun z => eq z x hx ne)⟩
  obtain ⟨u,hu,eq⟩ := relax T coordinates closed proper
  exact ⟨proj (P.scope c) u,hu,fun k ne => (eq k.1 k.2 (fun e => ne (Subtype.ext e))).symm⟩
end
end Question13.Geometry
