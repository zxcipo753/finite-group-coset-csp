/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.EngineGroups
import CosetCSP.Proofs.LiftGroups

/-!
# Two small facts on the derived limit

* The last clause of Corollary 4.5: perfect-centralizer lifting, applied to the derived limit of a
  finite group, which is perfect.
* The derived limit of a finite group is the last term of its derived series, and it is the largest
  perfect subgroup.
-/

namespace CosetCSP

theorem cor_4_5_applies_proved (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal]
    (h : ⁅derivedLimit K, derivedLimit K ⊓ Z⁆ = ⊥) : ⁅derivedLimit K, Z⁆ = ⊥ :=
  (cor_4_5_proved (derivedLimit K) Z (LiftAux.derivedLimit_perfect K) h).2.2

theorem text_intro_derived_perfect_proved (G : Type) [Group G] [Finite G] :
    (∃ n : ℕ, ∀ m : ℕ, n ≤ m → derivedSeries G m = derivedLimit G) ∧
      ⁅derivedLimit G, derivedLimit G⁆ = derivedLimit G ∧
      ∀ R : Subgroup G, ⁅R, R⁆ = R → R ≤ derivedLimit G := by
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
  refine ⟨⟨n, fun m hm => le_antisymm ?_ (iInf_le _ m)⟩, LiftAux.derivedLimit_perfect G,
    fun R hR => LiftAux.perfect_le_derivedLimit hR⟩
  rw [hn]
  exact derivedSeries_antitone G hm

end CosetCSP
