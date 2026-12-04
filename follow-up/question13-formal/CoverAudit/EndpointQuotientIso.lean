import CoverAudit.DivisorTraceMaps

/-! A bridge obtained from two observations of the same row preserves
both ordered endpoints in its trace. At a noncentral dividing root the
associated surjection is then injective on the other full quotient. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}
  {δ : Congruence w} {γ : Congruence v}

theorem quotientIsoOfEndpoints {U : Set A} (cl : Closed w U) (d : Divides w U δ)
    (nc : ¬ BlockCentral w U cl δ) (ir : IrreducibleFork γ) (T : Bridge δ γ) (ends : BridgeEndpoints T) :
    ∃ e : Quotient γ.toSetoid ≃ Quotient δ.toSetoid, OpHom e (classOperation γ) (classOperation δ) ∧
      ∀ a b, T.trace a b ↔ e (classMap γ b) = classMap δ a := by
  obtain ⟨f,onto,hom,read⟩ := quotientMapOfBridge cl d nc ir T
  have one : Function.Injective f := by
    intro q r eq
    by_contra apart
    let g (b : B) := f (classMap γ b)
    have map : OpHom g v (classOperation δ) := fun u =>
      (congrArg f (classMap_op γ u)).trans (hom _)
    have onClass {b b' : B} (same : γ.r b b') : g b = g b' := congrArg f (Quotient.sound same)
    have value (u : Quotient γ.toSetoid) : g u.out = f u := congrArg f (Quotient.out_eq u)
    let K : AnchorRelation γ := {
      rel b b' := g b = g b'
      closed a b h := (map _).trans ((congrArg (classOperation δ) (funext h)).trans (map _).symm)
      saturated h l r := (onClass l).symm.trans (h.trans (onClass r))
      diagonal := fun _ => rfl
      off := ⟨q.out,r.out,(value q).trans (eq.trans (value r).symm),
        fun h => apart ((Quotient.out_eq q).symm.trans ((Quotient.sound h).trans (Quotient.out_eq r)))⟩ }
    obtain ⟨b,b',⟨a,a',edge⟩,same,off⟩ := ir T.flip.left K
    obtain ⟨left,right⟩ := ends edge
    exact off ((T.reflects edge).mp (Quotient.exact (((read a b).mp left).symm.trans (same.trans ((read a' b').mp right)))))
  exact ⟨Equiv.ofBijective f ⟨one,onto⟩,hom,read⟩

/-- A proper difference layer supplies a self-bridge containing its
upper congruence in the trace, including classes away from the
particular predecessor used at the opposite end. -/
theorem selfBridgeOfDifference (L : DifferenceLayer v)
    (kernel : ∀ a b, L.lower.r a b ↔ γ.r a b) (proper : ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b) :
    ∃ S : Bridge γ γ, ∀ a b, L.upper.r a b → S.trace a b := by
  let R (a b c d : B) := ∃ i j k l, L.diff i j k l ∧ γ.r i a ∧ γ.r j b ∧ γ.r k c ∧ γ.r l d
  have embed {a b c d} (h : L.diff a b c d) : R a b c d :=
    ⟨a,b,c,d,h,γ.refl _,γ.refl _,γ.refl _,γ.refl _⟩
  have shift {a b i j} (ia : γ.r i a) (jb : γ.r j b) : γ.r a b ↔ γ.r i j :=
    ⟨fun ab => γ.trans ia (γ.trans ab (γ.symm jb)),fun ij => γ.trans (γ.symm ia) (γ.trans ij jb)⟩
  obtain ⟨u,t,ut,off⟩ := proper
  let S : Bridge γ γ := {
    rel := R
    op a b c d good := by
      choose i j k l e h g m n using good
      exact ⟨v i,v j,v k,v l,L.stable i j k l e,γ.stable h,γ.stable g,γ.stable m,γ.stable n⟩
    changeL := fun ⟨i,j,k,l,h,ia,jb,kc,ld⟩ e f => ⟨i,j,k,l,h,γ.trans ia e,γ.trans jb f,kc,ld⟩
    changeR := fun ⟨i,j,k,l,h,ia,jb,kc,ld⟩ e f => ⟨i,j,k,l,h,ia,jb,γ.trans kc e,γ.trans ld f⟩
    reflects := fun ⟨i,j,k,l,h,ia,jb,kc,ld⟩ =>
      (shift ia jb).trans ((kernel i j).symm.trans ((L.detects h).trans ((kernel k l).trans (shift kc ld).symm)))
    leftDiag := fun a => ⟨a,embed (L.diagonals a a (L.upper.refl _))⟩
    rightDiag := fun a => ⟨a,embed (L.diagonals a a (L.upper.refl _))⟩
    proper := ⟨u,t,u,t,embed (L.identical u t ut),fun same => off ((kernel u t).mpr same)⟩ }
  exact ⟨S,fun a b h => embed (L.diagonals a b h)⟩

theorem noDifferenceEndpoint {U : Set A} (cl : Closed w U) (d : Divides w U δ)
    (nc : ¬ BlockCentral w U cl δ) (ir : IrreducibleFork γ) (T : Bridge δ γ) (ends : BridgeEndpoints T)
    (L : DifferenceLayer v) (ker : ∀ a b, L.lower.r a b ↔ γ.r a b) :
    ¬ ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b := by
  intro split
  obtain ⟨S,all⟩ := selfBridgeOfDifference L ker split
  obtain ⟨e,_,graph⟩ := quotientIsoOfEndpoints cl d nc ir T ends
  obtain ⟨b,b',up,off⟩ := split
  obtain ⟨a,l⟩ := T.rightDiag b
  obtain ⟨a',r⟩ := T.rightDiag b'
  have diff : ¬ δ.r a a' := fun same => off ((ker _ _).mpr (Quotient.exact (e.injective
    (((graph _ _).mp l).trans ((Quotient.sound same).trans ((graph _ _).mp r).symm)))))
  exact nc (centralOfBranchingBridge cl d ir (T.comp S ir) (T.joinTrace S ir l (all b b (L.upper.refl _)))
    (T.joinTrace S ir r (all b' b (L.upper.symm up))) diff)

end
end Question13.Geometry.LinearDescent.Fibres
