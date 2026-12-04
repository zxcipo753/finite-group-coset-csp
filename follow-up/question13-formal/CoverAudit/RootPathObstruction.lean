import CoverAudit.NoncentralDivisorTrees
import CoverAudit.RootQuotientPermutation
import CoverAudit.EndpointQuotientIso

/-! On a nested predecessor, a failed noncentral root test misses
a pair of values on every parent path between two specific copies.
The saturated solution projection is a quotient isomorphism, and the
second dividing congruence cannot support a proper difference layer. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)} {c : P.C}

theorem pathFromDomain (oc : OneConsistent P U) {x y : X} (q : Paths.Pattern P x y)
    {a : D x} (ha : a ∈ U x) : ∃ b ∈ U y, Paths.Realizes q a b := by
  induction q with
  | nil => exact ⟨a,ha,rfl⟩
  | snoc _ k h₁ h₂ ih =>
    obtain ⟨u,hu,walk⟩ := ih
    obtain ⟨t,row,eq,within⟩ := oc k ⟨_,h₁⟩ u hu
    exact ⟨_,within ⟨_,h₂⟩,t,row,eq ▸ walk,rfl⟩

private theorem pinnedEndpoints (oc : OneConsistent P U) (cc : ClosedPaths P) {x y : X} (hx : x = z)
    (b : D z) (hb : b ∈ U z) (q : Paths.Pattern P x y) :
    ∃ a ∈ inClass z δ.toSetoid U b x, ∃ d ∈ inClass z δ.toSetoid U b y, Paths.Realizes q a d := by
  subst x
  have head : b ∈ inClass z δ.toSetoid U b z := ⟨hb,fun _ => δ.refl b⟩
  by_cases e : y = z
  · subst y; exact ⟨b,head,b,head,cc z b q⟩
  · obtain ⟨v,h,reach⟩ := pathFromDomain oc q hb
    exact ⟨b,head,v,⟨h,fun eq => (e eq).elim⟩,reach⟩

private theorem copyPin {x : X} (e : x = z) (b : D z) (hb : b ∈ U z) (d : Divides (w z) (U z) δ) :
    Divides (w x) (U x) (copyDivisor e δ) ∧ ∃ a ∈ U x,
      inClass z δ.toSetoid U b x = cutClass (U x) (copyDivisor e δ) a := by
  subst x
  refine ⟨d,b,hb,Set.ext (fun t => ?_)⟩
  exact ⟨fun h => ⟨h.1,Quotient.sound (δ.symm (h.2 rfl))⟩,
    fun h => ⟨h.1,fun _ => δ.symm (Quotient.exact h.2)⟩⟩

private theorem noncentralCopy {x : X} (e : x = z) (cl : ∀ t, Closed (w t) (U t))
    (nc : ¬ BlockCentral (w z) (U z) (cl z) δ) :
    ¬ BlockCentral (w x) (U x) (cl x) (copyDivisor e δ) := by cases e; exact nc

def RootPathGap (A : RootRowTrial P w U z δ c) : Prop :=
  let V := inClass z δ.toSetoid U A.value
  ∃ (i j : A.Y) (_ : i ≠ j) (e : A.parent i = z) (B : Set (D (A.parent j)))
    (γ : Congruence (w (A.parent j))), Strong (w (A.parent j)) B ∧ Divides (w (A.parent j)) B γ ∧
      (∀ L : DifferenceLayer (w (A.parent j)), (∀ a b, L.lower.r a b ↔ γ.r a b) →
        ¬ ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b) ∧
      ∃ π : Quotient γ.toSetoid ≃ Quotient (copyDivisor e δ).toSetoid,
        OpHom π (classOperation γ) (classOperation (copyDivisor e δ)) ∧
        (∀ a b, π (classMap γ b) = classMap (copyDivisor e δ) a ↔
          ∃ f ∈ A.J.Sol, (copyDivisor e δ).r (f i) a ∧ γ.r (f j) b) ∧
        (∀ f ∈ A.J.Sol, f i ∈ V (A.parent i) → f j ∉ V (A.parent j)) ∧
        ∀ path : Paths.Pattern P (A.parent i) (A.parent j),
          ∃ a ∈ V (A.parent i), ∃ b ∈ V (A.parent j), Paths.Realizes path a b ∧
            ¬ ∃ f ∈ A.J.Sol, f i = a ∧ f j = b

theorem rootPathGapOfNoncentral [DecidableEq X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U)
    (d : Divides (w z) (U z) δ) (nc : ¬ BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ)
    (A : RootRowTrial P w U z δ c) : RootPathGap A := by
  classical
  let finiteE (y : A.Y) : Finite ((D ∘ A.parent) y) := inferInstanceAs (Finite (D (A.parent y)))
  let box (i : A.Y) := U (A.parent i)
  let V (i : A.Y) := inClass z δ.toSetoid U A.value (A.parent i)
  let mark (i : A.Y) (θ : Congruence (w (A.parent i))) := ∃ e : A.parent i = z, θ = copyDivisor e δ
  have each (i : A.Y) : V i = box i ∨ ∃ θ, mark i θ ∧ PinAt (fun y => w (A.parent y)) box V i θ := by
    by_cases e : A.parent i = z
    · exact Or.inr ⟨_,⟨e,rfl⟩,copyPin e _ A.inside d⟩
    · exact Or.inl (Set.ext (fun _ => ⟨fun h => h.1,fun h => ⟨h,fun k => (e k).elim⟩⟩))
  obtain ⟨i,θ,⟨e,rfl⟩,pin,alt⟩ := noncentralBoxObstruction (fun i => hw (A.parent i)) (fun i => sp (A.parent i))
    A.J.Sol (fun f good j => A.compatible j (fun n => proj _ (f n)) (fun n => good n j))
    A.subdirect box V (fun i => T.strong (A.parent i)) mark each A.large A.blocked
  have non := noncentralCopy e (fun t => (T.strong t).closed (hw t)) nc
  obtain ⟨j,ne,miss,B,γ,strong,div,L,ends,trace⟩ := alt.resolve_left non
  obtain ⟨π,hom,read⟩ := quotientIsoOfEndpoints _ pin.1 non div.irreducible L ends
  have noLinear := noDifferenceEndpoint _ pin.1 non div.irreducible L ends
  refine ⟨i,j,ne,e,B,γ,strong,div,noLinear,π,hom,fun a b => (read a b).symm.trans (trace a b),miss,fun q => ?_⟩
  obtain ⟨a,ha,b,hb,walk⟩ := pinnedEndpoints (δ := δ) T.one T.cycles e A.value A.inside q
  exact ⟨a,ha,b,hb,walk,fun ⟨f,hf,atI,atJ⟩ => miss f hf (atI ▸ ha) (atJ ▸ hb)⟩

end
end Question13.Geometry.LinearDescent.Fibres
