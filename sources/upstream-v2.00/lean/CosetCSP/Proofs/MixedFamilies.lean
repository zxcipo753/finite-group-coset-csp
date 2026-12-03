/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Families
import CosetCSP.Proofs.LargeDimensions
import CosetCSP.Proofs.PermutationExtensions
import CosetCSP.Proofs.SemilinearSlots
import CosetCSP.Proofs.SolvableOverLarge
import CosetCSP.Proofs.OrthogonalEighteen
import CosetCSP.Proofs.SixteenExtensions
import CosetCSP.Proofs.PermutationLarge

/-!
# Finite families with members of different kinds

Every covered kind of group has the properties which the induction over sections asks for, and the
induction treats a finite family of groups with these properties. So the members of a family may be
of different kinds and of different characteristics.

* `exists_layered`: a covered group is isomorphic to a group with these properties.
* `solves_covered_family`: finite families of covered groups are solved.
-/

open scoped commutatorElement

namespace CosetCSP

namespace MixedAux

open RadicalAux ClassInductionAux NilSectionAux SpreadAux LargeAux FactorAux OneSlotAux

theorem layered_solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : Layered G := by
  refine ⟨fun H K _ _ ψ hψ => ?_, fun s _ h => ?_, fun s A B _ _ htop => ?_⟩
  · have : Group.IsSolvable K := Group.isSolvable_of_surjective (f := ψ) hψ
    have hrad : solvRadical K = ⊤ :=
      le_antisymm le_top (le_solvRadical ⊤ inferInstance inferInstance)
    have : Subsingleton (K ⧸ solvRadical K) := by
      rw [hrad]
      exact QuotientGroup.subsingleton_quotient_top
    exact ⟨⊥, inferInstance, inferInstance, fun E _ E' _ hne =>
      absurd (Subsingleton.elim E E') hne⟩
  · obtain ⟨J, h1, h2, -, -⟩ := h
    have : Group.IsSolvable s.Grp :=
      Group.isSolvable_of_surjective (f := QuotientGroup.mk' s.N)
        (QuotientGroup.mk'_surjective s.N)
    exact h2 0 (LiftAux.eq_bot_of_perfect_solvable (h1 0))
  · have : Group.IsSolvable s.Grp :=
      Group.isSolvable_of_surjective (f := QuotientGroup.mk' s.N)
        (QuotientGroup.mk'_surjective s.N)
    have hA : A = ⊥ := LiftAux.eq_bot_of_perfect_solvable htop.perfect
    refine absurd (fun a ha b hb => ?_) htop.nonabelian
    rw [hA, Subgroup.map_bot, Subgroup.mem_bot] at ha
    rw [ha, one_mul, mul_one]

theorem layered_permutation (hOut : SchreierConjecture) {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N) (m : ℕ) (hm : m ≤ 39)
    (f : G ⧸ N →* Equiv.Perm (Fin m)) (hf : Function.Injective f) : Layered G :=
  ⟨fun H K _ _ ψ hψ => PermExtAux.commute_sections hm hN f hf H K ψ hψ,
    fun s _ h => PermExtAux.no_spread_sections hm hN f hf s (of_le h (by norm_num)),
    fun s A B _ _ htop => PermExtAux.residual_sections hm hN f hf hOut s A B htop⟩

theorem layered_pExtension (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (Γ : Subgroup (semilinearGroup F (Fin d → F))) (G : Type) [Group G] [Finite G]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hquot : Nonempty (G ⧸ P ≃* Γ)) :
    Layered G := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  obtain ⟨e⟩ := hquot
  let π : G →* Γ := e.toMonoidHom.comp (QuotientGroup.mk' P)
  have hker : IsPGroup p π.ker := by
    refine hP.to_le fun x hx => (QuotientGroup.eq_one_iff x).mp (e.injective ?_)
    rw [map_one]
    exact hx
  let φ : Γ →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp Γ.subtype_injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin d → F) := fun g => g.1.2
  exact ⟨fun H K _ _ ψ hψ => SemilinearExtAux.commute_sections p π hker d φ hφ hsl hd H K ψ hψ,
    fun s _ h => SemilinearExtAux.no_spread_sections p π hker d φ hφ hsl
      (hd.imp (fun h => by omega) id) s h,
    fun s A N _ _ h => SemilinearExtAux.residual_sections p π hker d φ hφ hsl hOut hd s A N h⟩

theorem layered_semilinear16 (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (Γ : Subgroup (semilinearGroup F (Fin 16 → F))) (G : Type) [Group G] [Finite G]
    (h : Nonempty (G ≃* Γ)) : Layered G := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Finite (semilinearGroup F (Fin 16 → F)) := Subtype.finite
  obtain ⟨e⟩ := h
  let φ : G →* Equiv.Perm (Fin 16 → F) :=
    ((semilinearGroup F (Fin 16 → F)).subtype.comp Γ.subtype).comp e.toMonoidHom
  have hφ : Function.Injective φ :=
    ((semilinearGroup F (Fin 16 → F)).subtype_injective.comp Γ.subtype_injective).comp
      e.injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin 16 → F) := fun g => (e g).1.2
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let t : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  exact layered_over hOut (ringChar F) 16 (by norm_num) G ⊤ inferInstance G φ hφ hsl
    (cores_semilinear16 (ringChar F) φ hφ hsl) (five_semilinear16 (ringChar F) φ hφ hsl)
    t.toMonoidHom t.surjective

/-- A group with a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
of semilinear permutations of dimension at most `16`, or at most `24` in characteristic `2`. -/
theorem layered_extension (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (A : Subgroup (semilinearGroup F (Fin d → F))) (Γ : Type) [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (f : A →* N)
    (hf : Function.Surjective f) : Layered Γ := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp A.subtype_injective
  have hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F) := fun a => a.1.2
  by_cases h16 : d = 16
  · subst h16
    exact layered_over hOut p 16 (by norm_num) Γ N hq A φ hφ hsl
      (cores_semilinear16 p φ hφ hsl) (five_semilinear16 p φ hφ hsl) f hf
  exact SolvableLargeAux.layered_over_large hOut p d (by omega) Γ N hq A φ hφ hsl f hf

/-- The same for quotients of groups of semisimilarities in `17` variables. -/
theorem layered_extension17 (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (Q : QuadraticForm F (Fin 17 → F))
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F (Fin 17 → F)).Nondegenerate)
    (A : Subgroup (semisimilarityGroup Q)) (Γ : Type) [Group Γ] [Finite Γ] (N : Subgroup Γ)
    [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (f : A →* N) (hf : Function.Surjective f) :
    Layered Γ := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin 17 → F) := (semisimilarityGroup Q).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp A.subtype_injective
  exact layered_over hOut (ringChar F) 17 (by norm_num) Γ N hq A φ hφ
    (fun a => semisimilarity_le_semilinear Q a.1.2)
    (cores_seventeen (ringChar F) Q hQ A.subtype A.subtype_injective)
    (five_seventeen (ringChar F) Q hQ A.subtype A.subtype_injective) f hf

/-- `S` and `Aut(S)` have the properties, if every extension of a quotient of `A` by a solvable
group has them. -/
theorem layered_simple_or_aut (hOut : SchreierConjecture) {A : Type} [Group A] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] (f : A →* S) (hf : Function.Surjective f)
    (hext : ∀ (Γ : Type) [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal],
      Group.IsSolvable (Γ ⧸ N) → ∀ g : A →* N, Function.Surjective g → Layered Γ)
    (G : Type) [Group G] [Finite G] (h : Nonempty (G ≃* S) ∨ Nonempty (G ≃* MulAut S)) :
    ∃ (R : Type) (_ : Group R) (_ : Finite R), Layered R ∧ Nonempty (G ≃* R) := by
  rcases h with h | h
  · have : Subsingleton (S ⧸ (⊤ : Subgroup S)) := QuotientGroup.subsingleton_quotient_top
    let t : S ≃* (⊤ : Subgroup S) := Subgroup.topEquiv.symm
    exact ⟨S, inferInstance, inferInstance,
      hext S ⊤ inferInstance (t.toMonoidHom.comp f) (t.surjective.comp hf), h⟩
  have hfin := finite_mulAut S
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  let g : A →* I := (MulAut.conj : S →* MulAut S).rangeRestrict.comp f
  have hg : Function.Surjective g :=
    (MulAut.conj : S →* MulAut S).rangeRestrict_surjective.comp hf
  exact ⟨MulAut S, inferInstance, hfin, hext (MulAut S) I (hOut S) g hg, h⟩

/-- A covered group is isomorphic to a group to which the induction applies. -/
theorem exists_layered (hOut : SchreierConjecture) (G : Type) [Group G] [Finite G]
    (h : CoveredMember G) :
    ∃ (R : Type) (_ : Group R) (_ : Finite R), Layered R ∧ Nonempty (G ≃* R) := by
  cases h with
  | solvable h =>
    have := h
    exact ⟨G, inferInstance, inferInstance, layered_solvable G, ⟨MulEquiv.refl G⟩⟩
  | permutation N hN m hm f hf =>
    exact ⟨G, inferInstance, inferInstance, layered_permutation hOut N hN m hm f hf,
      ⟨MulEquiv.refl G⟩⟩
  | twoByPermutation Z hZ m hm f hf =>
    exact ⟨G, inferInstance, inferInstance,
      PermLargeAux.layered_two_by_perm74 hOut G Z hZ m hm f hf, ⟨MulEquiv.refl G⟩⟩
  | pExtension p d hd F Γ P hP hquot =>
    exact ⟨G, inferInstance, inferInstance,
      layered_pExtension hOut p d hd F Γ G P hP hquot, ⟨MulEquiv.refl G⟩⟩
  | pExtensionSymplectic16 p F B hB halt Γ P hP hquot =>
    exact ⟨G, inferInstance, inferInstance,
      SixteenExtAux.layered_pExt_symplectic16 hOut p B hB halt Γ G P hP hquot,
      ⟨MulEquiv.refl G⟩⟩
  | pExtensionOrthogonal16 p F Q hQ hminus Γ P hP hquot =>
    exact ⟨G, inferInstance, inferInstance,
      SixteenExtAux.layered_pExt_orthogonal16 hOut p Q hQ hminus Γ G P hP hquot,
      ⟨MulEquiv.refl G⟩⟩
  | semilinear16 F Γ h =>
    exact ⟨G, inferInstance, inferInstance, layered_semilinear16 hOut F Γ G h,
      ⟨MulEquiv.refl G⟩⟩
  | simpleOrAut p d hd F S A f hf h =>
    refine layered_simple_or_aut hOut S f hf ?_ G h
    intro Γ _ _ N _ hq g hg
    exact layered_extension hOut p d hd F A Γ N hq g hg
  | simpleOrAut17 F Q hQ S A f hf h =>
    refine layered_simple_or_aut hOut S f hf ?_ G h
    intro Γ _ _ N _ hq g hg
    exact layered_extension17 hOut F Q hQ A Γ N hq g hg
  | solvableOverSemilinear p d hd F A N hq f hf =>
    exact ⟨G, inferInstance, inferInstance, layered_extension hOut p d hd F A G N hq f hf,
      ⟨MulEquiv.refl G⟩⟩
  | orthogonal18 F Q hQ hminus A h =>
    have : Finite (semisimilarityGroup Q) := Subtype.finite
    obtain ⟨e⟩ := h
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    let t : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
    exact ⟨G, inferInstance, inferInstance, EighteenAux.layered_extension_orthogonal18 hOut F Q
      hQ hminus G ⊤ inferInstance A (t.toMonoidHom.comp e.symm.toMonoidHom)
      (t.surjective.comp e.symm.surjective), ⟨MulEquiv.refl G⟩⟩
  | simpleOrAut18 F Q hQ hminus S A f hf h =>
    refine layered_simple_or_aut hOut S f hf ?_ G h
    intro Γ _ _ N _ hq g hg
    exact EighteenAux.layered_extension_orthogonal18 hOut F Q hQ hminus Γ N hq A g hg

/-- A finite family of covered groups is solved at every arity, given Schreier's conjecture. -/
theorem solves_covered_family (hOut : SchreierConjecture) {κ : Type} [Finite κ] (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (h : ∀ c, CoveredMember (G c)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  choose R hg hfin hlay hiso using fun c => exists_layered hOut (G c) (h c)
  obtain ⟨k, hk⟩ := solves_family_of_nilpotent_residual hOut R (fun c => (hlay c).factors)
    (fun c => (hlay c).spread) (fun c => (hlay c).residual) r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨c, ⟨e⟩⟩ := hK
  exact ⟨c, ⟨e.trans (hiso c).some⟩⟩

end MixedAux

end CosetCSP
