/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LinearFC
import CosetCSP.Proofs.OrthogonalGroups

/-!
# Theorem 5.1(3) from the bounds on pairs of perfect groups

The input on pairs used in `CosetCSP.Proofs.OrthogonalGroups` is the core of the proofs of
Theorems 5.1(2) and 5.3(1). Inserting it gives the orthogonal statements.
-/

namespace CosetCSP

/-- The input on pairs holds in every prime characteristic. -/
theorem OrthoAux.coreAll : OrthoAux.CoreAll := fun p hp k _ _ _ H _ _ J K hpair V _ _ _ hd ρ g
    hg hc =>
  LinearFCAux.core_all (Module.finrank k V) p hp (Or.inl hd) k H J K hpair V rfl ρ g hg hc

theorem thm_5_1_3_odd_proved (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (n : ℕ) (hn : n ≤ 14) (Q : QuadraticForm F (Fin n → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (semisimilarityGroup Q)) : IsPhaseA H :=
  thm_5_1_3_odd_of_core OrthoAux.coreAll hOut F hF n hn Q hQ H

theorem thm_5_1_3_even_proved (F : Type) [Field F] [Finite F] [CharP F 2]
    (Q : QuadraticForm F (Fin 10 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : simpleFactorCount H ≤ 4 :=
  thm_5_1_3_even_of_core OrthoAux.coreAll F Q hQ H

theorem thm_5_1_3_even_phaseA_proved (hOut : SchreierConjecture) (F : Type) [Field F]
    [Finite F] [CharP F 2] (Q : QuadraticForm F (Fin 10 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : IsPhaseA H :=
  thm_5_1_3_even_phaseA_of_core OrthoAux.coreAll hOut F Q hQ H

end CosetCSP
