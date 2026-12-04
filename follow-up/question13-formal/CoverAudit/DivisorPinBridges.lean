import CoverAudit.ConflictingDivisorBridge
import CoverAudit.DivisorRowAlgebra

/-! A minimal conflict among dividing-class restrictions of a subdirect
relation supplies a bridge between any two different indispensable
coordinates. Its trace covers the unrestricted binary projection. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

theorem strongClassCut {A : Type} {op : (Fin s → A) → A} {H : Set A} (strong : Strong op H)
    {δ : Congruence op} (d : Divides op H δ) (a : A) (ne : (cutClass H δ a).Nonempty) :
    Strong op (cutClass H δ a) := by
  by_cases eq : cutClass H δ a = H
  · rw [eq]; exact strong
  · exact strong.tail (.dividing (Set.inter_subset_left.ssubset_of_ne eq) ne δ d a rfl)

theorem twoDividingPins [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) (U : Restriction D) (strong : ∀ i, Strong (w i) (U i))
    (i j : I) (δ : Congruence (w i)) (γ : Congruence (w j)) (d : Divides (w i) (U i) δ)
    (e : Divides (w j) (U j) γ) (a : D i) (b : D j)
    (left : ∃ f ∈ R, (∀ k, f k ∈ U k) ∧ δ.r (f i) a)
    (right : ∃ f ∈ R, (∀ k, f k ∈ U k) ∧ γ.r (f j) b)
    (clash : ∀ f ∈ R, (∀ k, f k ∈ U k) → δ.r (f i) a → ¬ γ.r (f j) b) :
    ∃ T : Bridge δ γ, ∀ u v, T.trace u v ↔ ∃ f ∈ R, δ.r (f i) u ∧ γ.r (f j) v := by
  let E := ↥R
  let op := DivisorRows.operation closed
  let f := DivisorRows.port (R := R)
  have hom (k : I) : OpHom (f k) op (w k) := DivisorRows.portHom closed k
  have sur (k : I) : Function.Surjective (f k) := DivisorRows.portOnto onto k
  obtain ⟨wn,spec⟩ := DivisorRows.laws closed hw sp i
  let boxes (k : I) := f k ⁻¹' U k
  let H := ⋂ k, boxes k
  have inside (t : E) : t ∈ H ↔ ∀ k, t.val k ∈ U k := Set.mem_iInter
  obtain ⟨t,ht,tu,ta⟩ := left
  obtain ⟨r,hr,ru,rb⟩ := right
  let x : E := ⟨t,ht⟩
  let y : E := ⟨r,hr⟩
  have hx := (inside x).mpr tu
  have hy := (inside y).mpr ru
  have origins (k : I) : Strong op (boxes k) := (strong k).preimage (hom k) (sur k) wn (hw k)
  have path := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn spec boxes origins ⟨x,hx⟩
  have divides (k : I) (θ : Congruence (w k)) (div : Divides (w k) (U k) θ) : Divides op H (pullCongr (hom k) θ) :=
    dividesOnStrongSubset wn spec (origins k) path (fun _ h => Set.mem_iInter.mp h k) ⟨x,hx⟩
      (div.preimage (hom k) (sur k) wn ((strong k).closed (hw k)))
  obtain ⟨T,_,trace⟩ := bridgeOfConflictingDivisors wn spec path (hom i) (hom j) (sur i) (sur j) δ γ
    (divides i δ d) (divides j γ e) hx hy (fun u hu l r' =>
      clash u.val u.property ((inside u).mp hu) (δ.trans l ta) (γ.trans r' rb))
  exact ⟨T,fun u v => (trace u v).trans ⟨fun ⟨z,l,r⟩ => ⟨z.val,z.property,l,r⟩,
    fun ⟨z,m,l,r⟩ => ⟨⟨z,m⟩,l,r⟩⟩⟩

/-- Dropping either selected pin admits a true tuple. All other pins
remain imposed in the common strong predecessor, including when the
number of pins grows with the instance. -/
theorem bridgesOfMinimalPins [Finite I] [DecidableEq I] [∀ i, Finite (D i)]
    (hw : ∀ i, WNU (w i)) (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D))
    (closed : GloballyClosed w R) (onto : ∀ i b, ∃ f ∈ R, f i = b)
    (U : Restriction D) (strong : ∀ i, Strong (w i) (U i)) (S : Finset I)
    (δ : (t : S) → Congruence (w t.val)) (a : (t : S) → D t.val)
    (div : ∀ t : S, Divides (w t.val) (U t.val) (δ t))
    (dead : ¬ ∃ f ∈ R, (∀ x, f x ∈ U x) ∧ ∀ t : S, (δ t).r (f t.val) (a t))
    (repair : ∀ t : S, ∃ f ∈ R, (∀ x, f x ∈ U x) ∧ ∀ u : S, u ≠ t → (δ u).r (f u.val) (a u))
    {i j : S} (neq : i ≠ j) :
    ∃ T : Bridge (δ i) (δ j), ∀ u v, T.trace u v ↔
      ∃ f ∈ R, (δ i).r (f i.val) u ∧ (δ j).r (f j.val) v := by
  classical
  let keep (x : I) := x ∈ S ∧ x ≠ i.val ∧ x ≠ j.val
  let V (x : I) := if h : keep x then cutClass (U x) (δ ⟨x,h.1⟩) (a ⟨x,h.1⟩) else U x
  have near (t : S) (sel : t = i ∨ t = j) :
      ∃ f ∈ R, (∀ x, f x ∈ V x) ∧ ∀ u : S, u ≠ t → (δ u).r (f u.val) (a u) := by
    obtain ⟨f,hf,inU,ok⟩ := repair t
    refine ⟨f,hf,fun x => ?_,ok⟩
    dsimp only [V]
    split
    next h =>
      have diff : (⟨x,h.1⟩ : S) ≠ t := by
        rcases sel with rfl | rfl
        · exact fun e => h.2.1 (congrArg Subtype.val e)
        · exact fun e => h.2.2 (congrArg Subtype.val e)
      exact ⟨inU x,Quotient.sound (ok _ diff)⟩
    next => exact inU x
  obtain ⟨f,hf,inV,apart⟩ := near i (Or.inl rfl)
  obtain ⟨g,hg,gV,together⟩ := near j (Or.inr rfl)
  have vs (x : I) : Strong (w x) (V x) := by
    dsimp only [V]; split
    next h =>
      exact strongClassCut (strong x) (div ⟨x,h.1⟩) _ ⟨f x,by simpa only [V,dite_eq_left h] using inV x⟩
    next => exact strong x
  have vi : V i = U i := dite_eq_right (fun h => h.2.1 rfl)
  have vj : V j = U j := dite_eq_right (fun h => h.2.2 rfl)
  apply twoDividingPins hw sp R closed onto V vs i j (δ i) (δ j) (vi ▸ div i) (vj ▸ div j) (a i) (a j)
    ⟨g,hg,gV,together i neq⟩ ⟨f,hf,inV,apart j neq.symm⟩
  intro u hu inside l r
  apply dead
  refine ⟨u,hu,fun x => ?_,fun t => ?_⟩
  · have here := inside x
    dsimp only [V] at here
    split at here
    · exact here.1
    · exact here
  · by_cases e : t = i
    · exact e ▸ l
    by_cases e' : t = j
    · exact e' ▸ r
    have h : keep t.val := ⟨t.property,fun eq => e (Subtype.ext eq),fun eq => e' (Subtype.ext eq)⟩
    exact Quotient.exact (show u t.val ∈ cutClass (U t.val) (δ t) (a t) from
      by simpa only [V,dite_eq_left h] using inside t.val).2

end
end Question13.Geometry.LinearDescent.Fibres
