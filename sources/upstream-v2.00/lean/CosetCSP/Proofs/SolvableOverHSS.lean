/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure
import CosetCSP.Defs.Coh
import CosetCSP.Proofs.SubgroupReduction
import CosetCSP.Proofs.ClassInduction
import CosetCSP.Proofs.Radical
import CosetCSP.Proofs.SocleStructure
import CosetCSP.Proofs.PhaseAClosure

/-!
# Solvable extensions over groups with at most one simple factor

Corollary 4.8(1) from Theorem 4.7, whose statement is taken here as a hypothesis. In every section of
an extension of a hereditarily single-simple Phase-A group by a solvable group, the socle modulo
the radical has at most one simple factor, so factor-commutativity holds vacuously.
-/

namespace CosetCSP

/-- The statement of Theorem 4.7 (solvable-radical lifting under factor-commutativity). -/
def RadicalLifting : Prop :=
  ∀ {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)],
    (∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j)) → (∀ i, IsPhaseA (G i)) →
    (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀) →
    ∀ (Γ : Type) [Group Γ] [Finite Γ] (R : Subgroup Γ) [R.Normal], Group.IsSolvable R →
    (∃ i, Nonempty (Γ ⧸ R ≃* G i)) →
    (∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ¬ Group.IsSolvable (H ⧸ N) →
      (R.subgroupOf H).map (QuotientGroup.mk' N) ≠ ⊥ →
      IsPhaseA (H ⧸ N) ∧
        ∃ (p : ℕ) (Z : Subgroup (H ⧸ N)), p.Prime ∧ IsMinimalNormal Z ∧
          Z ≤ (R.subgroupOf H).map (QuotientGroup.mk' N) ∧
          (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) ∧
          (⁅derivedLimit (H ⧸ N), Z⁆ = ⊥ ∨
            FactorCommutativity (H ⧸ N) (Subgroup.centralizer (Z : Set (H ⧸ N))))) →
    ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k

namespace SolvableOverHSS

/-- A non-abelian simple group is not solvable. -/
theorem not_solvable_of_nonabelian {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ¬ ∀ a b : S, a * b = b * a) : ¬ Group.IsSolvable S := fun h =>
  hS (IsSimpleGroup.comm_iff_isSolvable.mpr h)

/-- A normal simple subgroup is one of the simple factors of the socle. -/
theorem mem_socleFactors_of_normal {Q : Type*} [Group Q] (F : Subgroup Q) [F.Normal]
    (hF : IsSimpleGroup F) : F ∈ socleFactors Q := by
  have hmin : IsMinimalNormal F := by
    refine ⟨inferInstance, ?_, fun M hM hle => ?_⟩
    · exact (Subgroup.nontrivial_iff_ne_bot F).mp inferInstance
    · have := hM
      rcases hF.eq_bot_or_eq_top_of_normal (M.subgroupOf F) with h | h
      · refine Or.inl ((Subgroup.eq_bot_iff_forall M).mpr fun m hm => ?_)
        have : (⟨m, hle hm⟩ : F) ∈ M.subgroupOf F := hm
        rw [h, Subgroup.mem_bot] at this
        exact congrArg Subtype.val this
      · exact Or.inr (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h))
  refine ⟨le_iSup (fun N : {N : Subgroup Q // IsMinimalNormal N} => N.1) ⟨F, hmin⟩, ?_, hF⟩
  intro g _ e he
  exact Subgroup.Normal.conj_mem inferInstance e he g

/-- A group which is the join of two normal non-abelian simple subgroups with trivial intersection
has a trivial solvable radical. -/
theorem solvRadical_eq_bot_of_two {S : Type} [Group S] [Finite S] (F F' : Subgroup S) [F.Normal]
    [F'.Normal] [IsSimpleGroup F] [IsSimpleGroup F'] (hF : ¬ ∀ a b : F, a * b = b * a)
    (hF' : ¬ ∀ a b : F', a * b = b * a) (hsup : F ⊔ F' = ⊤) (hinf : F ⊓ F' = ⊥) :
    solvRadical S = ⊥ := by
  have hsol := (text_solvRadical_proved S).1
  have kill : ∀ (E : Subgroup S) [E.Normal] [IsSimpleGroup E], (¬ ∀ a b : E, a * b = b * a) →
      ∀ z ∈ solvRadical S, ∀ e ∈ E, e * z = z * e := by
    intro E _ _ hE z hz e he
    have htriv : (solvRadical S).subgroupOf E = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((solvRadical S).subgroupOf E) with h | h
      · exact h
      · exfalso
        have hle : E ≤ solvRadical S := Subgroup.subgroupOf_eq_top.mp h
        have : Group.IsSolvable E :=
          Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
        exact not_solvable_of_nonabelian hE this
    have hcomm : ⁅E, solvRadical S⁆ = ⊥ := by
      refine le_bot_iff.mp (le_trans (Subgroup.commutator_le_inf E (solvRadical S)) ?_)
      intro x hx
      have : (⟨x, hx.1⟩ : E) ∈ (solvRadical S).subgroupOf E := hx.2
      rw [htriv, Subgroup.mem_bot] at this
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
    have := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm he
    exact (Subgroup.mem_centralizer_iff.mp this z hz).symm
  have central : ∀ (E : Subgroup S) [E.Normal] [IsSimpleGroup E], (¬ ∀ a b : E, a * b = b * a) →
      ∀ a : E, (∀ x : E, x * a = a * x) → a = 1 := by
    intro E _ _ hE a ha
    have hmem : a ∈ Subgroup.center E := Subgroup.mem_center_iff.mpr ha
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center E) with h | h
    · rw [h] at hmem
      exact Subgroup.mem_bot.mp hmem
    · refine absurd (fun x y => ?_) hE
      have : y ∈ Subgroup.center E := by rw [h]; trivial
      exact Subgroup.mem_center_iff.mp this x
  have cross : ∀ a ∈ F, ∀ b ∈ F', a * b = b * a := fun a ha b hb =>
    Subgroup.commute_of_normal_of_disjoint F F' inferInstance inferInstance
      (disjoint_iff.mpr hinf) a b ha hb
  refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => ?_
  have htop : z ∈ F ⊔ F' := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp htop
  have ha1 : (⟨a, ha⟩ : F) = 1 := by
    refine central F hF _ fun x => Subtype.ext ?_
    have h1 := kill F hF _ hz x.1 x.2
    have h2 : x.1 * b = b * x.1 := cross _ x.2 _ hb
    have : (x.1 * a) * b = (a * x.1) * b := by
      calc (x.1 * a) * b = x.1 * (a * b) := mul_assoc _ _ _
        _ = (a * b) * x.1 := h1
        _ = a * (b * x.1) := mul_assoc _ _ _
        _ = a * (x.1 * b) := by rw [h2]
        _ = (a * x.1) * b := (mul_assoc _ _ _).symm
    exact mul_right_cancel this
  have hb1 : (⟨b, hb⟩ : F') = 1 := by
    refine central F' hF' _ fun x => Subtype.ext ?_
    have h1 := kill F' hF' _ hz x.1 x.2
    have haa : a = 1 := congrArg Subtype.val ha1
    simpa [haa] using h1
  have haa : a = 1 := congrArg Subtype.val ha1
  have hbb : b = 1 := congrArg Subtype.val hb1
  simp [haa, hbb]

/-- A finite group which maps, with solvable kernel, onto a join of two distinct normal non-abelian
simple subgroups is not solvable and has at least two simple factors. -/
theorem two_factors {Y S : Type} [Group Y] [Finite Y] [Group S] [Finite S] (φ : Y →* S)
    (hφ : Function.Surjective φ) [Group.IsSolvable φ.ker] (F F' : Subgroup S) [F.Normal]
    [F'.Normal] [IsSimpleGroup F] [IsSimpleGroup F'] (hF : ¬ ∀ a b : F, a * b = b * a)
    (hF' : ¬ ∀ a b : F', a * b = b * a) (hsup : F ⊔ F' = ⊤) (hinf : F ⊓ F' = ⊥) :
    ¬ Group.IsSolvable Y ∧ 1 < simpleFactorCount Y := by
  have hS := solvRadical_eq_bot_of_two F F' hF hF' hsup hinf
  constructor
  · intro hY
    have : Group.IsSolvable S := Group.isSolvable_of_surjective hφ
    have : Group.IsSolvable F := inferInstance
    exact not_solvable_of_nonabelian hF this
  have hrad : solvRadical Y = φ.ker := by
    refine le_antisymm ?_ (le_solvRadical _ inferInstance inferInstance)
    have hsol := (text_solvRadical_proved Y).1
    have himage : (solvRadical Y).map φ ≤ solvRadical S := by
      refine le_solvRadical _ (Subgroup.Normal.map inferInstance φ hφ) ?_
      exact Group.isSolvable_of_surjective (φ.subgroupMap_surjective (solvRadical Y))
    intro y hy
    have : φ y ∈ solvRadical S := himage (Subgroup.mem_map_of_mem φ hy)
    rw [hS, Subgroup.mem_bot] at this
    exact this
  let ψ : Y ⧸ solvRadical Y ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hrad).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
  have factor : ∀ (E : Subgroup S) [E.Normal] [IsSimpleGroup E],
      E.map ψ.symm.toMonoidHom ∈ socleFactors (Y ⧸ solvRadical Y) := by
    intro E _ _
    have : (E.map ψ.symm.toMonoidHom).Normal :=
      Subgroup.Normal.map inferInstance _ ψ.symm.surjective
    refine mem_socleFactors_of_normal _ ?_
    let iso := E.equivMapOfInjective ψ.symm.toMonoidHom ψ.symm.injective
    have : Nontrivial (E.map ψ.symm.toMonoidHom) := iso.toEquiv.symm.nontrivial
    exact iso.symm.isSimpleGroup
  have hne : F.map ψ.symm.toMonoidHom ≠ F'.map ψ.symm.toMonoidHom := by
    intro h
    have heq : F = F' := Subgroup.map_injective (f := ψ.symm.toMonoidHom) ψ.symm.injective h
    have hbot : F = ⊥ := by rw [← inf_idem F]; nth_rewrite 2 [heq]; exact hinf
    exact (Subgroup.nontrivial_iff_ne_bot F).mp inferInstance hbot
  change 1 < Nat.card (socleFactors (Y ⧸ solvRadical Y))
  rw [Nat.card_coe_set_eq]
  exact (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨_, factor F, _, factor F', hne⟩

/-- If every non-solvable subgroup of a finite group `Γ` has exactly one simple factor, then every
radical-free group onto which a subgroup of `Γ` maps has at most one simple factor. -/
theorem factors_subsingleton {Γ X : Type} [Group Γ] [Finite Γ] [Group X] [Finite X]
    (hone : ∀ H : Subgroup Γ, ¬ Group.IsSolvable H → simpleFactorCount H = 1)
    (B : Subgroup Γ) (f : B →* X) (hf : Function.Surjective f) (hX : solvRadical X = ⊥) :
    (socleFactors X).Subsingleton := by
  intro E hE E' hE'
  by_contra hne
  have hnonab := (text_socle_decomposition_proved X hX).1
  obtain ⟨hEle, hEnorm, hEsimple⟩ := hE
  obtain ⟨hE'le, hE'norm, hE'simple⟩ := hE'
  set S : Subgroup X := E ⊔ E' with hSdef
  have hES : E ≤ S := le_sup_left
  have hE'S : E' ≤ S := le_sup_right
  have hSsoc : S ≤ socle X := sup_le hEle hE'le
  have nE : (E.subgroupOf S).Normal :=
    ⟨fun e he g => hEnorm g.1 (hSsoc g.2) e.1 he⟩
  have nE' : (E'.subgroupOf S).Normal :=
    ⟨fun e he g => hE'norm g.1 (hSsoc g.2) e.1 he⟩
  have sE : IsSimpleGroup (E.subgroupOf S) := by
    let iso := Subgroup.subgroupOfEquivOfLe hES
    have : Nontrivial (E.subgroupOf S) := iso.toEquiv.nontrivial
    exact iso.isSimpleGroup
  have sE' : IsSimpleGroup (E'.subgroupOf S) := by
    let iso := Subgroup.subgroupOfEquivOfLe hE'S
    have : Nontrivial (E'.subgroupOf S) := iso.toEquiv.nontrivial
    exact iso.isSimpleGroup
  have aE : ¬ ∀ a b : E.subgroupOf S, a * b = b * a := by
    intro h
    refine hnonab E ⟨hEle, hEnorm, hEsimple⟩ fun a ha b hb => ?_
    have := h ⟨⟨a, hES ha⟩, ha⟩ ⟨⟨b, hES hb⟩, hb⟩
    exact congrArg (fun x : E.subgroupOf S => x.1.1) this
  have aE' : ¬ ∀ a b : E'.subgroupOf S, a * b = b * a := by
    intro h
    refine hnonab E' ⟨hE'le, hE'norm, hE'simple⟩ fun a ha b hb => ?_
    have := h ⟨⟨a, hE'S ha⟩, ha⟩ ⟨⟨b, hE'S hb⟩, hb⟩
    exact congrArg (fun x : E'.subgroupOf S => x.1.1) this
  have hsup : E.subgroupOf S ⊔ E'.subgroupOf S = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hES hE'S, ← hSdef, Subgroup.subgroupOf_self]
  have hinfX : E ⊓ E' = ⊥ := by
    have hnorm : (E'.subgroupOf E).Normal :=
      ⟨fun e he g => hE'norm g.1 (hEle g.2) e.1 he⟩
    rcases hEsimple.eq_bot_or_eq_top_of_normal (E'.subgroupOf E) with h | h
    · refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
      have : (⟨x, hx.1⟩ : E) ∈ E'.subgroupOf E := hx.2
      rw [h, Subgroup.mem_bot] at this
      exact congrArg Subtype.val this
    · exfalso
      have hle : E ≤ E' := Subgroup.subgroupOf_eq_top.mp h
      have hnorm' : (E.subgroupOf E').Normal :=
        ⟨fun e he g => hEnorm g.1 (hE'le g.2) e.1 he⟩
      rcases hE'simple.eq_bot_or_eq_top_of_normal (E.subgroupOf E') with h' | h'
      · have hEbot : E = ⊥ := by
          refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
          have : (⟨x, hle hx⟩ : E') ∈ E.subgroupOf E' := hx
          rw [h', Subgroup.mem_bot] at this
          exact congrArg Subtype.val this
        have := hEsimple.toNontrivial
        exact (Subgroup.nontrivial_iff_ne_bot E).mp this hEbot
      · exact hne (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h'))
  have hinf : E.subgroupOf S ⊓ E'.subgroupOf S = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    have : x.1 ∈ E ⊓ E' := hx
    rw [hinfX, Subgroup.mem_bot] at this
    exact Subtype.ext this
  -- a smallest subgroup of `B` mapping onto `S`
  have hstart : (S.comap f).map f = S := Subgroup.map_comap_eq_self_of_surjective hf S
  obtain ⟨W, hW, hWmin⟩ := (wellFounded_lt (α := Subgroup B)).has_min
    {W : Subgroup B | W.map f = S} ⟨S.comap f, hstart⟩
  have hmem : ∀ w : W, f w.1 ∈ S := fun w => by
    have : f w.1 ∈ W.map f := Subgroup.mem_map_of_mem f w.2
    rwa [show W.map f = S from hW] at this
  let φ : W →* S := (f.comp W.subtype).codRestrict S hmem
  have hφ : Function.Surjective φ := by
    rintro ⟨s, hs⟩
    rw [← show W.map f = S from hW] at hs
    obtain ⟨w, hw, rfl⟩ := hs
    exact ⟨⟨w, hw⟩, rfl⟩
  have hfrat : φ.ker ≤ frattini W := by
    refine le_iInf₂ fun M hM => ?_
    by_contra hnot
    have htop : M ⊔ φ.ker = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hnot (h ▸ le_sup_right))
    have himg : (M.map W.subtype).map f = S := by
      apply le_antisymm
      · rintro _ ⟨_, ⟨m, _, rfl⟩, rfl⟩
        exact hmem m
      · intro s hs
        obtain ⟨w, hw⟩ := hφ ⟨s, hs⟩
        have hwmem : w ∈ M ⊔ φ.ker := by rw [htop]; trivial
        obtain ⟨m, hm, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hwmem
        have hz1 : φ z = 1 := hz
        rw [map_mul, hz1, mul_one] at hw
        exact ⟨m.1, ⟨m, hm, rfl⟩, congrArg Subtype.val hw⟩
    refine hWmin (M.map W.subtype) himg (lt_of_le_of_ne (Subgroup.map_subtype_le M) fun h => ?_)
    apply hM.1
    refine eq_top_iff.mpr fun w _ => ?_
    have : w.1 ∈ M.map W.subtype := by rw [h]; exact w.2
    obtain ⟨m, hm, hmw⟩ := this
    rwa [Subtype.ext hmw] at hm
  have hkersol : Group.IsSolvable φ.ker := by
    have : Group.IsNilpotent (frattini W) := frattini_nilpotent
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hfrat)
  let eW : W ≃* W.map B.subtype := W.equivMapOfInjective B.subtype B.subtype_injective
  let φ' : W.map B.subtype →* S := φ.comp eW.symm.toMonoidHom
  have hφ' : Function.Surjective φ' := hφ.comp eW.symm.surjective
  have hker' : Group.IsSolvable φ'.ker := by
    let g : φ'.ker →* φ.ker :=
      (eW.symm.toMonoidHom.comp φ'.ker.subtype).codRestrict φ.ker fun x => x.2
    have hg : Function.Injective g := fun a b h =>
      Subtype.ext (eW.symm.injective (congrArg Subtype.val h))
    exact Group.isSolvable_of_isSolvable_injective hg
  obtain ⟨hns, hlt⟩ := two_factors φ' hφ' (E.subgroupOf S) (E'.subgroupOf S) aE aE' hsup hinf
  exact absurd (hone _ hns) (by omega)

/-- In a finite group, a non-trivial solvable normal subgroup contains a minimal normal subgroup
which is abelian of prime exponent. -/
theorem exists_minimal_le {K : Type} [Group K] [Finite K] (R : Subgroup K) [R.Normal]
    (hR : Group.IsSolvable R) (hne : R ≠ ⊥) :
    ∃ (p : ℕ) (Z : Subgroup K), p.Prime ∧ IsMinimalNormal Z ∧ Z ≤ R ∧
      (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) := by
  obtain ⟨D, hD, hDR⟩ := PhaseAAux.exists_minimalNormal_le R inferInstance hne
  have := hD.1
  have hDsol : Group.IsSolvable D :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hDR)
  have hDnt : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hD.2.1
  have hcomm : ⁅D, D⁆ = ⊥ := by
    rcases hD.2.2 ⁅D, D⁆ inferInstance (Subgroup.commutator_le_self D) with h | h
    · exact h
    · exfalso
      have hlt : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ < ⊤ :=
        Group.IsSolvable.commutator_lt_of_ne_bot top_ne_bot
      have htop : commutator D = ⊤ := by
        apply Subgroup.map_injective (f := D.subtype) D.subtype_injective
        rw [Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hlt.ne htop
  have hab : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := fun a ha b hb =>
    (Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm hb) a ha)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd
    (show Nat.card D ≠ 1 from (Finite.one_lt_card (α := D)).ne')
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let P : Subgroup K :=
    { carrier := {a | a ∈ D ∧ a ^ p = 1}
      one_mem' := ⟨one_mem D, one_pow p⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨mul_mem ha.1 hb.1, ?_⟩
        rw [(show Commute a b from hab a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hPnorm : P.Normal := ⟨fun a ha g =>
    ⟨hD.1.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
  have hPD : P ≤ D := fun a ha => ha.1
  have hPne : P ≠ ⊥ := by
    intro h
    have hxP : (x : K) ∈ P := by
      refine ⟨x.2, ?_⟩
      have : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
      simpa using congrArg Subtype.val this
    rw [h, Subgroup.mem_bot] at hxP
    have : x = 1 := Subtype.ext hxP
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hP : P = D := (hD.2.2 P hPnorm hPD).resolve_left hPne
  refine ⟨p, D, hp, hD, hDR, hab, fun a ha => ?_⟩
  rw [← hP] at ha
  exact ha.2

end SolvableOverHSS

open SolvableOverHSS in
/-- Corollary 4.8(1), given Theorem 4.7. -/
theorem cor_4_8_1_of(h47 : RadicalLifting) (Γbar : Type) [Group Γbar] [Finite Γbar]
    (hA : IsPhaseA Γbar)
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γbar)) r' k₀)
    (hone : ∀ H : Subgroup Γbar, ¬ Group.IsSolvable H → simpleFactorCount H = 1)
    (Γ : Type) [Group Γ] [Finite Γ] (R : Subgroup Γ) [R.Normal] (hR : Group.IsSolvable R)
    (hquot : Nonempty (Γ ⧸ R ≃* Γbar)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k := by
  obtain ⟨iso⟩ := hquot
  have hsub : ∀ (i : Subgroup Γbar) (H : Subgroup i), ∃ j : Subgroup Γbar, Nonempty (H ≃* j) :=
    fun i H => ⟨H.map i.subtype, ⟨H.equivMapOfInjective i.subtype i.subtype_injective⟩⟩
  have hfam : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (familyClass (fun i : Subgroup Γbar => i)) r' k₀ := by
    intro r' hr'
    obtain ⟨k₀, hk₀⟩ := hsolve r' hr'
    exact ⟨k₀, cohSolves_subgroups Γbar hr' hk₀⟩
  have main := h47 (fun i : Subgroup Γbar => i) hsub
    (fun i => text_phaseA_subgroup_proved Γbar hA i) hfam Γ R hR
    ⟨⊤, ⟨iso.trans Subgroup.topEquiv.symm⟩⟩
  have hsection : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal],
      ¬ Group.IsSolvable (H ⧸ N) → (R.subgroupOf H).map (QuotientGroup.mk' N) ≠ ⊥ →
      IsPhaseA (H ⧸ N) ∧
        ∃ (p : ℕ) (Z : Subgroup (H ⧸ N)), p.Prime ∧ IsMinimalNormal Z ∧
          Z ≤ (R.subgroupOf H).map (QuotientGroup.mk' N) ∧
          (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) ∧
          (⁅derivedLimit (H ⧸ N), Z⁆ = ⊥ ∨
            FactorCommutativity (H ⧸ N) (Subgroup.centralizer (Z : Set (H ⧸ N)))) := by
    intro H N _ _ hne
    set RK : Subgroup (H ⧸ N) := (R.subgroupOf H).map (QuotientGroup.mk' N) with hRK
    have : RK.Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
    have hRsub : Group.IsSolvable (R.subgroupOf H) := by
      let g : R.subgroupOf H →* R :=
        (H.subtype.comp (R.subgroupOf H).subtype).codRestrict R fun x => x.2
      have hg : Function.Injective g := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun y : R => (y : Γ)) h))
      exact Group.isSolvable_of_isSolvable_injective hg
    have hRKsol : Group.IsSolvable RK :=
      Group.isSolvable_of_surjective ((QuotientGroup.mk' N).subgroupMap_surjective _)
    let ψ : H →* Γbar := iso.toMonoidHom.comp ((QuotientGroup.mk' R).comp H.subtype)
    have hψ : ψ.ker = R.subgroupOf H := by
      ext h
      simp [ψ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    have onto : ∀ (X : Type) [Group X] (π : H →* X), Function.Surjective π →
        R.subgroupOf H ≤ π.ker → ∃ g : ψ.range →* X, Function.Surjective g := by
      intro X _ π hπ hle
      have hker : ψ.rangeRestrict.ker ≤ π.ker := by
        rw [MonoidHom.ker_rangeRestrict, hψ]
        exact hle
      let g := ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨π, hker⟩
      refine ⟨g, fun x => ?_⟩
      obtain ⟨h, rfl⟩ := hπ x
      exact ⟨ψ.rangeRestrict h,
        MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨π, hker⟩ h⟩
    have inRK : ∀ h ∈ R.subgroupOf H, QuotientGroup.mk' N h ∈ RK := fun h hh =>
      Subgroup.mem_map_of_mem _ hh
    have hphase : IsPhaseA (H ⧸ N) := by
      refine lem_4_9_extension_proved (H ⧸ N) RK hRKsol ?_
      obtain ⟨g, hg⟩ := onto ((H ⧸ N) ⧸ RK)
        ((QuotientGroup.mk' RK).comp (QuotientGroup.mk' N))
        ((QuotientGroup.mk'_surjective RK).comp (QuotientGroup.mk'_surjective N))
        (fun h hh => (QuotientGroup.eq_one_iff _).mpr (inRK h hh))
      exact phaseA_of_surjective g hg (text_phaseA_subgroup_proved Γbar hA ψ.range)
    refine ⟨hphase, ?_⟩
    obtain ⟨p, Z, hp, hmin, hZ, hab, hpow⟩ := exists_minimal_le RK hRKsol hne
    refine ⟨p, Z, hp, hmin, hZ, hab, hpow, Or.inr ?_⟩
    have hle : RK ≤ solvRadical (H ⧸ N) := le_solvRadical RK inferInstance hRKsol
    obtain ⟨g, hg⟩ := onto ((H ⧸ N) ⧸ solvRadical (H ⧸ N))
      ((QuotientGroup.mk' (solvRadical (H ⧸ N))).comp (QuotientGroup.mk' N))
      ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N))
      (fun h hh => (QuotientGroup.eq_one_iff _).mpr (hle (inRK h hh)))
    have key := factors_subsingleton hone ψ.range g hg
      (PhaseAAux.solvRadical_quotient_eq_bot (H ⧸ N))
    intro E hE E' hE' hEE
    exact absurd (key hE hE') hEE
  obtain ⟨k, hk⟩ := main hsection r hr
  exact ⟨k, ClassInductionAux.cohSolves_mono (fun K _ hK => Or.inr hK) hk⟩

end CosetCSP
