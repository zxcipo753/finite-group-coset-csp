import CoverAudit.CriticalForkSelection
import CoverAudit.ForkEndpointBridge

/-! A bridge on an actual critical CSP row. The matched class is chosen
on genuine paired assignments. The terminal bridge remembers the
values of every unrestricted true solution at both ends. -/
namespace Question13.Geometry.LinearDescent.Fibres.SplitProfiles
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
  (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] (γ : Congruence (w i.val))

theorem strongPairedBox [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SolutionSubdirect P)
    (B : Restriction (D ∘ owner i.val)) (strong : ∀ j, Strong (w (owner i.val j)) (B j))
    {t : ↥(rows c i γ)} (live : Inside B t.val) :
    Strong (DivisorRows.operation (stable c i γ poly)) {r : ↥(rows c i γ) | Inside B r.val} := by
  let f := DivisorRows.port (R := rows c i γ)
  have hom := DivisorRows.portHom (stable c i γ poly)
  have sur := DivisorRows.portOnto (onto c i γ sd)
  obtain ⟨wn,spec⟩ := DivisorRows.laws (stable c i γ poly)
    (fun x => hw (owner i.val x)) (fun x => sp (owner i.val x)) (.inr none)
  have eq : (⋂ j, f j ⁻¹' B j) = {r : ↥(rows c i γ) | Inside B r.val} :=
    Set.ext fun r => Set.mem_iInter
  exact eq ▸ Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn spec
    (fun j => f j ⁻¹' B j) (fun j => (strong j).preimage (hom j) (sur j) wn (hw _))
    (show (⋂ j, f j ⁻¹' B j).Nonempty from ⟨t,Set.mem_iInter.mpr live⟩)

theorem bridgeAtMatchedClass [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SolutionSubdirect P)
    (heal : ∀ {f b}, SplitAt c i f b → γ.r (f i.val) b → f ∈ P.Sol)
    {y : X} (ν : Congruence (w y)) {W : Restriction D} (strong : ∀ j, Strong (w j) (W j))
    (div : Divides (w y) (W y) ν) (a : D y) (b : D i.val)
    (point : Strong (classOperation γ) {classMap γ b}) (fibre : Strong (w i.val) {q | γ.r q b})
    (atClass : ∃ g ∈ P.Sol, Inside W g ∧ γ.r (g i.val) b)
    (after : ∃ p ∈ rows c i γ, (∀ j, p (.inr (some j)) ∈ W j) ∧
      ν.r (p (.inr (some y))) a ∧ γ.r (p (.inr none)) b)
    (dead : ∀ g ∈ P.Sol, Inside W g → ν.r (g y) a → ¬ γ.r (g i.val) b) :
    ∃ T : Bridge ν γ, BridgeEndpoints T ∧
      ∀ g ∈ P.Sol, T.trace (g y) (g i.val) := by
  let R := rows c i γ
  let E := ↥R
  let op := DivisorRows.operation (stable c i γ poly)
  let p := DivisorRows.port (R := R)
  have hom := DivisorRows.portHom (stable c i γ poly)
  have sur := DivisorRows.portOnto (onto c i γ sd)
  obtain ⟨wn,spec⟩ := DivisorRows.laws (stable c i γ poly) (fun j => hw (owner i.val j))
    (fun j => sp (owner i.val j)) (.inr none)
  let B : Restriction (D ∘ owner i.val)
    | .inl _ => Set.univ
    | .inr none => {q | γ.r q b}
    | .inr (some j) => W j
  let H := {e : E | Inside B e.val}
  obtain ⟨g,sol,large,hit⟩ := atClass
  let t : E := ⟨pack g g (g i.val),diagonal c i γ sol⟩
  have good : t ∈ H := by
    rintro (j | j)
    · trivial
    · cases j with
      | none => exact hit
      | some j => exact large j
  have hs : Strong op H := strongPairedBox c i γ hw sp poly sd B (by
    rintro (j | j)
    · exact .refl
    · cases j with
      | none => exact fibre
      | some j => exact strong j) (t := t) good
  let fy : Slots X := .inr (some y)
  let fi : Slots X := .inr (some i.val)
  have d := div.preimage (hom fy) (sur fy) wn ((strong y).closed (hw y))
  have below : H ⊆ p fy ⁻¹' W y := fun _ h => h fy
  have dh := dividesOnStrongSubset wn spec ((strong y).preimage (hom fy) (sur fy) wn (hw y)) hs below ⟨t,good⟩ d
  obtain ⟨u,hu,within,ya,rep⟩ := after
  have inH : (⟨u,hu⟩ : E) ∈ H := by
    rintro (j | j)
    · trivial
    · cases j with
      | none => exact rep
      | some j => exact within j
  obtain ⟨T,ends,trace⟩ := bridgeToReachableFork wn spec (hw i.val) (f := p fy) (g := p fi)
    (hom fy) (hom fi) (sur fy) (sur fi) hs ν dh γ a b point
    (fun e he K => K.saturated (e.property.2.2.1 K) (γ.refl _) (he (.inr none)))
    ⟨⟨u,hu⟩,inH,ya⟩ ⟨t,good,hit⟩ (fun e he root atI =>
      dead (fun j => e.val (.inr (some j))) (heal e.property.2.1 (γ.trans atI (γ.symm (he (.inr none)))))
        (fun j => he (.inr (some j))) root atI)
  exact ⟨T,ends,fun g sol => (trace _ _).mpr ⟨⟨pack g g (g i.val),diagonal c i γ sol⟩,ν.refl _,γ.refl _⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres.SplitProfiles
