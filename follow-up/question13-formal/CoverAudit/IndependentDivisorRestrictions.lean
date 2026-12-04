import CoverAudit.EndpointQuotientIso
import CoverAudit.MixedDivisorConflicts

/-! Two feasible families of dividing-class restrictions amalgamate
when none of their cross pairs admits an endpoint-preserving bridge.
In particular arbitrary noncentral pins are independent of proper
linear dividing pins, on the same nested strong predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {I E : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)} {op : (Fin s → E) → E}

theorem jointDividingBlocks [Finite E] [Fintype I] (hw : WNU op) (sp : Special.IsSpecial op)
    {H : Set E} (strong : Strong op H) (f : ∀ i, E → D i) (hom : ∀ i, OpHom (f i) op (w i))
    (onto : ∀ i, Function.Surjective (f i)) (δ : ∀ i, Congruence (w i))
    (div : ∀ i, Divides op H (pullCongr (hom i) (δ i))) (anchor : I → E) (select : I → Prop)
    (separate : ∀ i, select i → ∀ j, ¬ select j → ¬ ∃ T : Bridge (δ i) (δ j), BridgeEndpoints T)
    (left : ∃ x ∈ H, ∀ i, select i → (δ i).r (f i x) (f i (anchor i)))
    (right : ∃ x ∈ H, ∀ i, ¬ select i → (δ i).r (f i x) (f i (anchor i))) :
    ∃ x ∈ H, ∀ i, (δ i).r (f i x) (f i (anchor i)) := by
  classical
  let hit (x : E) (i : I) := (δ i).r (f i x) (f i (anchor i))
  let fails (S : Finset I) := ¬ ∃ x ∈ H, ∀ i ∈ S, hit x i
  by_contra no
  obtain ⟨K,minimal⟩ := exists_minimalFor_of_wellFoundedLT fails id
    (show ∃ S, fails S from ⟨Finset.univ,fun ⟨x,h,all⟩ => no ⟨x,h,fun n => all n (Finset.mem_univ _)⟩⟩)
  have dead : fails K := minimal.prop
  have repair (i : I) (mem : i ∈ K) : ∃ x ∈ H, ∀ j ∈ K, j ≠ i → hit x j := by
    have live : ¬ fails (K.erase i) := fun bad => Finset.notMem_erase i K
      (minimal.le_of_le bad (Finset.erase_subset ..) mem)
    obtain ⟨x,h,all⟩ := Classical.not_not.mp live
    exact ⟨x,h,fun j hj ne => all j (Finset.mem_erase.mpr ⟨ne,hj⟩)⟩
  obtain ⟨l,hl,first⟩ := left
  obtain ⟨r,hr,second⟩ := right
  have hasI : ∃ i ∈ K, select i := by
    by_contra! none
    exact dead ⟨r,hr,fun k hk => second k (none k hk)⟩
  have hasJ : ∃ j ∈ K, ¬ select j := by
    by_contra! none
    exact dead ⟨l,hl,fun k hk => first k (none k hk)⟩
  obtain ⟨i,ki,si⟩ := hasI
  obtain ⟨j,kj,sj⟩ := hasJ
  have ne : i ≠ j := fun eq => sj (eq ▸ si)
  obtain ⟨x,hx,exceptJ⟩ := repair j kj
  obtain ⟨y,hy,exceptI⟩ := repair i ki
  let keep (k : I) := k ∈ K ∧ k ≠ i ∧ k ≠ j
  let part (k : I) := if keep k then cutClass H (pullCongr (hom k) (δ k)) (anchor k) else H
  let W := ⋂ k, part k
  have chart (k : I) (t : E) : t ∈ part k ↔ t ∈ H ∧ (keep k → hit t k) := by
    by_cases present : keep k
    · simp only [part,ite_eq_left present,cutClass,Set.mem_inter_iff,Set.mem_ofPred_eq,iff_true_intro present,true_implies]
      exact and_congr_right (fun _ => ⟨fun eq => (Quotient.exact eq : (pullCongr (hom k) (δ k)).r t (anchor k)),
        fun r => Quotient.sound (r : (pullCongr (hom k) (δ k)).r t (anchor k))⟩)
    · simp [part,present]
  have inW (t : E) : t ∈ W ↔ ∀ k, t ∈ part k := Set.mem_iInter
  have xW := (inW x).mpr (fun k => (chart k x).mpr ⟨hx,fun h => exceptJ k h.1 h.2.2⟩)
  have yW := (inW y).mpr (fun k => (chart k y).mpr ⟨hy,fun h => exceptI k h.1 h.2.1⟩)
  have path (k : I) : Strong op (part k) := by
    by_cases h : keep k
    · rw [show part k = _ from ite_eq_left h]
      exact strongClassCut strong (div k) _ ⟨x,by simpa [part,h] using (inW x).mp xW k⟩
    · simpa [part,h] using strong
  have str := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) hw sp part path ⟨x,xW⟩
  have sub : W ⊆ H := fun t h => ((chart i t).mp ((inW t).mp h i)).1
  have moved (k : I) := dividesOnStrongSubset hw sp strong str sub ⟨x,xW⟩ (div k)
  obtain ⟨T,ends,_⟩ := bridgeOfConflictingDivisors hw sp str (hom i) (hom j) (onto i) (onto j)
    (δ i) (δ j) (moved i) (moved j) xW yW (by
      intro t ht atI atJ
      apply dead
      refine ⟨t,sub ht,fun k m => ?_⟩
      by_cases ei : k = i
      · exact ei ▸ (δ i).trans atI (exceptJ i ki ne)
      by_cases ej : k = j
      · exact ej ▸ (δ j).trans atJ (exceptI j kj ne.symm)
      · exact ((chart k t).mp ((inW t).mp ht k)).2 ⟨m,ei,ej⟩)
  exact separate i si j sj ⟨T,ends⟩

/-- The two initial points may be different. The output is one actual
tuple of the subdirect relation satisfying all prescribed classes. -/
theorem jointNoncentralLinearPins [Fintype I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) (U : Restriction D) (strong : ∀ i, Strong (w i) (U i))
    {J : Type} [Fintype J] (portOf : J → I) (δ : ∀ j, Congruence (w (portOf j)))
    (div : ∀ j, Divides (w (portOf j)) (U (portOf j)) (δ j)) (a : ∀ j, D (portOf j)) (select : J → Prop)
    (nc : ∀ j, select j → ¬ BlockCentral (w (portOf j)) (U (portOf j)) ((strong (portOf j)).closed (hw _)) (δ j))
    (linear : ∀ j, ¬ select j → ∃ L : DifferenceLayer (w (portOf j)), (∀ u v, L.lower.r u v ↔ (δ j).r u v) ∧
      ∃ u v, L.upper.r u v ∧ ¬ L.lower.r u v)
    (left : ∃ f ∈ R, Inside U f ∧ ∀ i, select i → (δ i).r (f (portOf i)) (a i))
    (right : ∃ f ∈ R, Inside U f ∧ ∀ i, ¬ select i → (δ i).r (f (portOf i)) (a i)) :
    ∃ f ∈ R, Inside U f ∧ ∀ i, (δ i).r (f (portOf i)) (a i) := by
  classical
  obtain ⟨l,lr,lu,lh⟩ := left
  obtain ⟨r,rr,ru,rh⟩ := right
  by_cases empty : IsEmpty I
  · exact ⟨l,lr,lu,fun i => (empty.false (portOf i)).elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  let opR := DivisorRows.operation closed
  let port := DivisorRows.port (R := R)
  have hom (i : I) : OpHom (port i) opR (w i) := DivisorRows.portHom closed i
  have sur (i : I) : Function.Surjective (port i) := DivisorRows.portOnto onto i
  obtain ⟨wn,special⟩ := DivisorRows.laws closed hw sp i₀
  let box (i : I) := port i ⁻¹' U i
  let H := ⋂ i, box i
  have within (t : R) : t ∈ H ↔ Inside U t.val := Set.mem_iInter
  have pr (i : I) : Strong opR (box i) := (strong i).preimage (hom i) (sur i) wn (hw i)
  have live : H.Nonempty := ⟨⟨l,lr⟩,(within _).mpr lu⟩
  have predecessor := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn special box pr live
  have d (i : J) := dividesOnStrongSubset wn special (pr (portOf i)) predecessor (fun t h => (within t).mp h (portOf i)) live
    ((div i).preimage (hom (portOf i)) (sur (portOf i)) wn ((strong (portOf i)).closed (hw _)))
  let anchor (i : J) : R := if select i then ⟨l,lr⟩ else ⟨r,rr⟩
  have atA (i : J) : (δ i).r (port (portOf i) (anchor i)) (a i) := by
    by_cases c : select i
    · simpa [anchor,port,DivisorRows.port,c] using lh i c
    · simpa [anchor,port,DivisorRows.port,c] using rh i c
  have ok := jointDividingBlocks wn special predecessor (fun i => port (portOf i)) (fun i => hom (portOf i))
    (fun i => sur (portOf i)) δ d anchor select (fun i si j sj h => by
    obtain ⟨T,ends⟩ := h
    obtain ⟨L,ker,big⟩ := linear j sj
    exact noDifferenceEndpoint _ (div i) (nc i si) (div j).irreducible T ends L ker big)
    (show ∃ t ∈ H, ∀ i, select i → (δ i).r (port (portOf i) t) (port (portOf i) (anchor i)) from
      ⟨⟨l,lr⟩,(within _).mpr lu,fun i h => (δ i).trans (lh i h) ((δ i).symm (atA i))⟩)
    (show ∃ t ∈ H, ∀ i, ¬ select i → (δ i).r (port (portOf i) t) (port (portOf i) (anchor i)) from
      ⟨⟨r,rr⟩,(within _).mpr ru,fun i h => (δ i).trans (rh i h) ((δ i).symm (atA i))⟩)
  obtain ⟨t,inH,hit⟩ := ok
  exact ⟨t.val,t.property,(within t).mp inH,fun i => (δ i).trans (hit i) (atA i)⟩

end
end Question13.Geometry.LinearDescent.Fibres
