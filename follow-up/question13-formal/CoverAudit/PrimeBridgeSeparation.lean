import CoverAudit.ParentPrimeObstruction

/-! Any bridge to equality on a prime sum sort provides faithful
difference labels on its other endpoint. The incompatibility test below
uses this implication without assuming that the predecessor is noncentral. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {A I : Type} {D : I → Type} {s p : ℕ} {v : (Fin s → A) → A} {δ : Congruence v}
  {w : Operation D (Fin s)}

def AmbientPrime (v : (Fin s → A) → A) (δ : Congruence v) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ Nonempty (FaithfulLabels v δ (primeSum p s) 0)

def labelsFromPrimeBridge (T : Bridge δ (Congruence.equality (primeSum p s))) :
    FaithfulLabels v δ (primeSum p s) 0 where
  rel a b k := ∃ c d : ZMod p, T.rel a b c d ∧ c-d = k
  closed a b k h := by
    choose c d e label using h
    refine ⟨_,_,T.op _ _ _ _ e,?_⟩
    change (∑ i, c i) - (∑ i, d i) = ∑ i, k i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => label j)
  diagonal a := by obtain ⟨k,h⟩ := T.leftDiag a; exact ⟨k,k,h,sub_self _⟩
  saturate := fun ⟨c,d,h,lab⟩ eq₁ eq₂ => ⟨c,d,T.changeL h eq₁ eq₂,lab⟩
  detects := fun ⟨c,d,h,eq⟩ => eq ▸ (T.reflects h).trans sub_eq_zero.symm
  nonzero := by
    obtain ⟨a,b,c,d,h,off⟩ := T.proper
    exact ⟨a,b,c-d,⟨c,d,h,rfl⟩,fun e => off ((T.reflects h).mpr (sub_eq_zero.mp e))⟩

theorem centralOfAmbientPrime {U : Set A} (cl : Closed v U) (d : Divides v U δ) (tag : AmbientPrime v δ) :
    BlockCentral v U cl δ := by
  classical
  by_cases split : ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b
  · obtain ⟨a,_,b,_,off⟩ := split
    obtain ⟨p,_,_,⟨L⟩⟩ := tag
    obtain ⟨u,t,k,ok,nz⟩ := L.nonzero
    obtain ⟨T,all⟩ := L.bridgeOfCommonLabel L ⟨k,nz,⟨u,t,ok⟩,u,t,ok⟩
    exact centralOfBranchingBridge cl d d.irreducible T (all a a) (all b a) off
  · intro _ _
    exact Classical.byContradiction (fun off => split ⟨_,Subtype.property _,_,Subtype.property _,off⟩)

theorem jointSeparatedPins [Fintype I] [∀ i, Finite (D i)] (base : I)
    (hw : ∀ i, WNU (w i)) (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D))
    (cl : GloballyClosed w R) (onto : ∀ i b, ∃ t ∈ R, t i = b) (U : Restriction D)
    (strong : ∀ i, Strong (w i) (U i)) {J : Type} [Fintype J] (port : J → I)
    (γ : ∀ j, Congruence (w (port j))) (d : ∀ j, Divides (w (port j)) (U (port j)) (γ j))
    (a : ∀ j, D (port j)) (left : J → Prop)
    (apart : ∀ i, left i → ∀ j, ¬ left j → ¬ ∃ T : Bridge (γ i) (γ j), BridgeEndpoints T)
    (one : ∃ f ∈ R, Inside U f ∧ ∀ i, left i → (γ i).r (f (port i)) (a i))
    (two : ∃ g ∈ R, Inside U g ∧ ∀ i, ¬ left i → (γ i).r (g (port i)) (a i)) :
    ∃ f ∈ R, Inside U f ∧ ∀ i, (γ i).r (f (port i)) (a i) := by
  classical
  obtain ⟨f,hf,legal,first⟩ := one
  obtain ⟨g,hg,within,second⟩ := two
  let opR := DivisorRows.operation cl
  let proj := DivisorRows.port (R := R)
  have hom (i : I) : OpHom (proj i) opR (w i) := DivisorRows.portHom cl i
  have sur (i : I) : Function.Surjective (proj i) := DivisorRows.portOnto onto i
  obtain ⟨wn,special⟩ := DivisorRows.laws cl hw sp base
  let box (i : I) := proj i ⁻¹' U i
  let H := ⋂ i, box i
  have read (t : R) : t ∈ H ↔ Inside U t.val := Set.mem_iInter
  have pr (i : I) : Strong opR (box i) := (strong i).preimage (hom i) (sur i) wn (hw i)
  have live : H.Nonempty := ⟨⟨f,hf⟩,(read _).mpr legal⟩
  have prior := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn special box pr live
  have div (j : J) := dividesOnStrongSubset wn special (pr (port j)) prior (fun t h => (read t).mp h (port j)) live
    ((d j).preimage (hom (port j)) (sur (port j)) wn ((strong _).closed (hw _)))
  let root (j : J) : R := if left j then ⟨f,hf⟩ else ⟨g,hg⟩
  have value (j : J) : (γ j).r (proj (port j) (root j)) (a j) := by
    by_cases e : left j
    · simpa [root,proj,DivisorRows.port,e] using first j e
    · simpa [root,proj,DivisorRows.port,e] using second j e
  obtain ⟨t,ok,pins⟩ := jointDividingBlocks wn special prior (fun j => proj (port j)) (fun j => hom (port j))
    (fun j => sur (port j)) γ div root left apart
    ⟨⟨f,hf⟩,(read _).mpr legal,fun i h => (γ i).trans (first i h) ((γ i).symm (value i))⟩
    ⟨⟨g,hg⟩,(read _).mpr within,fun i h => (γ i).trans (second i h) ((γ i).symm (value i))⟩
  exact ⟨t.val,t.property,(read t).mp ok,fun i => (γ i).trans (pins i) (value i)⟩

end
end Question13.Geometry.LinearDescent.Fibres
