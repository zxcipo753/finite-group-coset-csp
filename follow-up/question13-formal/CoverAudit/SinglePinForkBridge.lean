import CoverAudit.CriticalForkBridge

/-! A single dividing root cut changes feasibility across a rectangular
critical row. Following the actual strong history of the genuine
assignment gives a bridge to its fork, without a global prime label. -/
namespace Question13.Geometry.LinearDescent.Fibres.SplitProfiles
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {X : Type} [DecidableEq X] [Finite X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
  (c : P.C) (i : P.scope c) (γ : Congruence (w i.val))

omit [Finite X] [∀ x, Finite (D x)] in
private theorem descBox {V W : Restriction D} (chain : Relation.ReflTransGen (CoordinateCut w) W V) : V ≤ W := by
  induction chain with
  | refl => exact le_rfl
  | tail _ last ih =>
    cases last with
    | one y C cut =>
      intro x; by_cases eq : x=y
      · subst x; simpa only [Function.update_self] using cut.le.trans (ih y)
      · simpa only [Function.update_of_ne eq] using ih x

omit [Finite X] [∀ x, Finite (D x)] in
private theorem chainStrong {W : Restriction D} (chain : Relation.ReflTransGen (CoordinateCut w) (fun _ => Set.univ) W) :
    ∀ x, Strong (w x) (W x) := by
  induction chain with
  | refl => exact fun _ => .refl
  | tail _ last ih =>
    cases last with
    | one y C cut =>
      intro x; by_cases eq : x=y
      · subst x; simpa only [Function.update_self] using (ih y).tail cut
      · simpa only [Function.update_of_ne eq] using ih x

/-- The first half of Zhuk's bridge construction at a strict predecessor
cut. Every ambient solution gives an ordered pair in the bridge trace. -/
private theorem crossWholeCut (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SolutionSubdirect P) {U W : Restriction D} (su : ∀ x, Strong (w x) (U x))
    (sw : ∀ x, Strong (w x) (W x)) {z y : X} (δ : Congruence (w z)) (d : Divides (w z) (U z) δ)
    (a : D z) {C : Set (D y)} (step : StrongCut (w y) (W y) C)
    (inside : U ≤ Function.update W y C) (large : TrialSol P U)
    (hit : realizes c i γ W (fibre U z δ a)) (stop : ¬ realizes c i γ (Function.update W y C) (fibre U z δ a)) :
    ∃ (ν : Congruence (w y)) (k : D y), Divides (w y) (W y) ν ∧ C = cutClass (W y) ν k ∧
      ∃ T : Bridge δ ν, BridgeEndpoints T ∧ ∀ g ∈ P.Sol, T.trace (g z) (g y) := by
  let R := rows c i γ
  let E := ↥R
  let p := DivisorRows.port (R := R)
  have hom := DivisorRows.portHom (stable c i γ poly)
  have sur := DivisorRows.portOnto (onto c i γ sd)
  obtain ⟨wn,spec⟩ := DivisorRows.laws (stable c i γ poly) (fun j => hw (owner i.val j))
    (fun j => sp (owner i.val j)) (.inr none)
  let B := bounds i.val W U
  let H := {e : E | Inside B e.val}
  obtain ⟨q,hq,qbounds⟩ := hit
  have left := (insideFibre (W := U) (y := z) (δ := δ) (b := a)
    (f := fun j => q (.inr (some j)))).mp (fun j => qbounds (.inr (some j)))
  have qH : (⟨q,hq⟩ : E) ∈ H := by
    rintro (j | j)
    · exact qbounds (.inl j)
    · cases j with
      | none => trivial
      | some j => exact left.1 j
  have hs := strongPairedBox c i γ hw sp poly sd B (by
    rintro (j | j)
    · exact sw j
    · cases j with
      | none => exact .refl
      | some j => exact su j) (t := (⟨q,hq⟩ : E)) qH
  let j : Slots X := .inr (some z)
  let k : Slots X := .inl y
  have dy := d.preimage (hom j) (sur j) wn ((su z).closed (hw z))
  have dh := dividesOnStrongSubset wn spec ((su z).preimage (hom j) (sur j) wn (hw z)) hs
    (show H ⊆ p j ⁻¹' U z from fun _ h => h j) ⟨_,qH⟩ dy
  obtain ⟨g,sol,gu⟩ := large
  have gc (x) := inside x (gu x)
  have gw (x) : g x ∈ W x := by
    by_cases eq : x=y
    · subst x; exact step.le (by simpa only [Function.update_self] using gc y)
    · simpa only [Function.update_of_ne eq] using gc x
  let t : E := ⟨pack g g (g i.val),diagonal c i γ sol⟩
  have tH : t ∈ H := by
    rintro (x | x)
    · exact gw x
    · cases x with
      | none => trivial
      | some x => exact gu x
  obtain ⟨ν,b,div,cut,T,ends,trace⟩ := divisorAgainstCut wn spec (hw y) hs (hom j) (hom k)
    (sur j) (sur k) δ dh (sw y) step (show H ⊆ p k ⁻¹' W y from fun _ h => h k) qH
    ⟨t,tH,show g y ∈ C from by simpa only [Function.update_self] using gc y⟩ (by
      intro t good inC same
      apply stop
      refine ⟨t.val,t.property,?_⟩
      rintro (x | x)
      · by_cases xy : x=y
        · subst x; change t.val (.inl y) ∈ Function.update W y C y; rw [Function.update_self]; exact inC
        · change t.val (.inl x) ∈ Function.update W y C x; rw [Function.update_of_ne xy]; exact good (.inl x)
      · cases x with
        | none => trivial
        | some x => exact (insideFibre.mpr ⟨fun j => good (.inr (some j)),δ.trans same left.2⟩) x)
  exact ⟨ν,b,div,cut,T,ends,fun g sol => (trace _ _).mpr ⟨⟨pack g g (g i.val),diagonal c i γ sol⟩,δ.refl _,ν.refl _⟩⟩

theorem singlePinForkBridge (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SolutionSubdirect P)
    (heal : ∀ {f b}, SplitAt c i f b → γ.r (f i.val) b → f ∈ P.Sol)
    {U : Restriction D} (su : ∀ x, Strong (w x) (U x)) {z : X}
    (δ : Congruence (w z)) (d : Divides (w z) (U z) δ) (a : D z) (large : TrialSol P U)
    (blocked : ¬ TrialSol P (fibre U z δ a)) (seed : realizes c i γ (fun _ => Set.univ) (fibre U z δ a)) :
    ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ g ∈ P.Sol, T.trace (g z) (g i.val) := by
  classical
  let V := fibre U z δ a
  obtain ⟨h,_,limits⟩ := (show realizes c i γ (fun _ => Set.univ) V from seed)
  have small (x : X) : Strong (w x) (V x) := by
    by_cases same : x=z
    · subst x
      have eq : V z = cutClass (U z) δ a := by
        ext r; exact ⟨fun k => ⟨k.1,Quotient.sound (k.2 rfl)⟩,fun k => ⟨k.1,fun e => by cases e; exact Quotient.exact k.2⟩⟩
      rw [eq]
      exact strongClassCut (su z) d a ⟨_,eq.le (limits (.inr (some z)))⟩
    · have eq : V x = U x := Set.Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun e => (same e).elim⟩)
      exact eq.symm ▸ su x
  by_cases matched : realizes c i γ U V
  · obtain ⟨g,f,b,sol,gu,inV,split,anchor,aligned,point,fibreB⟩ :=
      reachableCommonClass c i γ hw sp poly sd su small matched
    have pin := (insideFibre (W := U) (y := z) (δ := δ) (b := a) (f := f)).mp inV
    exact bridgeAtMatchedClass c i γ hw sp poly sd heal δ su d a b point fibreB ⟨g,sol,gu,aligned⟩
      ⟨pack g f b,⟨sol,split,anchor,aligned⟩,pin.1,pin.2,γ.refl b⟩
      (fun l sol within hit _ => blocked ⟨l,sol,insideFibre.mpr ⟨within,hit⟩⟩)
  obtain ⟨W,N,pre,step,suffixPath,yes,no⟩ := firstFailedStep (fun S => realizes c i γ S V)
    (serializeStrong su) seed matched
  cases step with
  | one y C cut =>
    have sw := chainStrong pre
    have below := descBox suffixPath
    obtain ⟨ν,k,dk,eq,T,ends,through⟩ := crossWholeCut c i γ hw sp poly sd su sw δ d a cut below large yes no
    obtain ⟨g,f,b,sol,inW,inV,split,anchor,aligned,point,fibreB⟩ :=
      reachableCommonClass c i γ hw sp poly sd sw small yes
    have finU := (insideFibre (W := U) (y := z) (δ := δ) (b := a) (f := f)).mp inV
    have fN (x) := below x (finU.1 x)
    have fC : f y ∈ cutClass (W y) ν k := eq.le (by simpa only [Function.update_self] using fN y)
    have fw (x) : f x ∈ W x := by
      by_cases same : x=y
      · subst x; exact fC.1
      · simpa only [Function.update_of_ne same] using fN x
    obtain ⟨S,more,also⟩ := bridgeAtMatchedClass c i γ hw sp poly sd heal ν sw dk k b point fibreB
      ⟨g,sol,inW,aligned⟩ ⟨pack g f b,⟨sol,split,anchor,aligned⟩,fw,Quotient.exact fC.2,γ.refl b⟩ (by
        intro l hl lw atY same
        apply no
        refine ⟨pack l f b,⟨hl,split,anchor,same⟩,?_⟩
        rintro (j | j)
        · by_cases e : j=y
          · subst j
            change l y ∈ Function.update W y C y
            rw [Function.update_self]
            exact eq.ge ⟨lw y,Quotient.sound atY⟩
          · change l j ∈ Function.update W y C j; rw [Function.update_of_ne e]; exact lw j
        · cases j with
          | none => trivial
          | some x => exact inV x)
    refine ⟨T.comp S dk.irreducible,?_,fun g sol => Bridge.joinTrace T S dk.irreducible (through g sol) (also g sol)⟩
    rintro a b c d ⟨l,k,lt,rt⟩
    obtain ⟨e₁,e₂⟩ := ends lt
    obtain ⟨h₁,h₂⟩ := more rt
    exact ⟨Bridge.joinTrace T S dk.irreducible e₁ h₁,Bridge.joinTrace T S dk.irreducible e₂ h₂⟩

end
end Question13.Geometry.LinearDescent.Fibres.SplitProfiles
