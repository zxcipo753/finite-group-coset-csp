import Mathlib

namespace CosetCSP.AllGroups
open scoped commutatorElement
variable {H V : Type} [Group H] {p : ℕ} [Fact p.Prime]
  [AddCommGroup V] [Module (ZMod p) V]
  (ρ : Representation (ZMod p) H V) (d : H → V)
  (hd : ∀ g h, d (g * h) = d g + ρ g (d h))

include hd

/-- One intersection in the crossed-homomorphism argument of the manuscript. -/
theorem image_inter_kernel
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (P T : Subgroup H) [P.Normal] [T.Normal]
    (hp : ∀ h ∈ P, ρ h = 1) (ht : ∃ g ∈ T, ρ g ≠ 1) :
    d '' (↑(P ⊓ T) : Set H) = d '' (P : Set H) := by
  classical
  have d1 : d 1 = 0 := by
    have h := hd 1 1
    simpa using h
  have conj (g h : H) (hh : h ∈ P) : d (g*h*g⁻¹) = ρ g (d h) := by
    have e : d g + ρ g (d g⁻¹) = 0 := by
      rw [← hd, mul_inv_cancel, d1]
    rw [hd, hd, map_mul, hp h hh, mul_one]
    rw [add_right_comm, e, zero_add]
  let D : Subgroup H := P ⊓ T
  have trivial (h : H) (hh : h ∈ D) : ρ h = 1 := hp h hh.1
  let B : AddSubgroup V := {
    carrier := d '' (D : Set H)
    zero_mem' := ⟨1, D.one_mem, d1⟩
    add_mem' := by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b, D.mul_mem ha hb, by rw [hd, trivial a ha, Module.End.one_apply]⟩
    neg_mem' := by
      rintro _ ⟨a,ha,rfl⟩
      refine ⟨a⁻¹, D.inv_mem ha, ?_⟩
      have e := hd a a⁻¹
      rw [mul_inv_cancel, d1, trivial a ha, Module.End.one_apply] at e
      exact eq_neg_of_add_eq_zero_right e.symm }
  let W := AddSubgroup.toZModSubmodule p B
  have stab : ∀ g, ∀ v ∈ W, ρ g v ∈ W := by
    rintro g v ⟨h, hh, rfl⟩
    exact ⟨g*h*g⁻¹, (inferInstance : (P ⊓ T).Normal).conj_mem h hh g, conj g h hh.1⟩
  apply Set.Subset.antisymm (Set.image_mono (show (D : Set H) ⊆ P from fun _ hi => hi.1))
  rintro _ ⟨h,hh,rfl⟩
  change d h ∈ W
  rcases hirr W stab with w0 | wtop
  · have fix (a : H) (ha : a ∈ T) : ρ a (d h) = d h := by
      have hc : ⁅a,h⁆ ∈ D :=
        ⟨Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hh),
         Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top h))⟩
      have hmem : d ⁅a,h⁆ ∈ W := ⟨⁅a,h⁆, hc, rfl⟩
      have hz := (Submodule.mem_bot (R := ZMod p)).mp (w0 ▸ hmem)
      have e := hd ⁅a,h⁆ h
      rw [hz, trivial _ hc, Module.End.one_apply, zero_add] at e
      rw [show ⁅a,h⁆ * h = a*h*a⁻¹ by rw [commutatorElement_def]; group,
        conj a h hh] at e
      exact e
    let F := Representation.invariants (ρ.comp T.subtype)
    have fstab : ∀ g, ∀ v ∈ F, ρ g v ∈ F := by
      intro g v hv a
      have ha' : g⁻¹ * (a : H) * g ∈ T := by
        have hmem := (inferInstance : T.Normal).conj_mem a.1 a.2 g⁻¹
        rw [inv_inv] at hmem
        exact hmem
      have hv' : ρ (g⁻¹*a.1*g) v = v := hv (⟨g⁻¹ * (a : H) * g, ha'⟩ : T)
      change ((ρ a.1)*(ρ g)) v = ρ g v
      rw [← map_mul, show a.1*g = g*(g⁻¹*a.1*g) by group, map_mul]
      exact congrArg (ρ g) hv'
    obtain ⟨a,ha,hne⟩ := ht
    have f0 := (hirr F fstab).resolve_right (fun ft => hne (LinearMap.ext fun v => by
      have hv : v ∈ F := ft ▸ Submodule.mem_top
      exact hv ⟨a,ha⟩))
    have hfix : d h ∈ F := fun a => fix a.1 a.2
    rw [f0, Submodule.mem_bot] at hfix
    rw [hfix]
    exact W.zero_mem
  · rw [wtop]
    exact Submodule.mem_top

/-- Intersecting any finite list of equal-index coordinate kernels preserves the
root image. The common index is expressed as a common kernel cardinality. -/
theorem image_all_kernels [Finite H] {ι : Type} [DecidableEq ι]
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (N : ι → Subgroup H) [∀ i, (N i).Normal] (u : ι)
    (sameCard : ∀ i, Nat.card (N i) = Nat.card (N u))
    (root : ∀ g, g ∈ N u ↔ ρ g = 1) (s : Finset ι) :
    d '' (↑(N u ⊓ s.inf N) : Set H) = d '' (N u : Set H) := by
  classical
  have normalInf (t : Finset ι) : (t.inf N).Normal := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.inf_empty]; infer_instance
    | insert a t ha ht =>
      rw [Finset.inf_insert]
      have : (t.inf N).Normal := ht
      infer_instance
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have : (t.inf N).Normal := normalInf t
    rw [Finset.inf_insert]
    by_cases eq : N a = N u
    · simpa [eq, inf_assoc, inf_left_comm, inf_comm] using ih
    have moves : ∃ g ∈ N a, ρ g ≠ 1 := by
      by_contra! hall
      exact eq (Subgroup.eq_of_le_of_card_ge (fun g hg => (root g).2 (hall g hg)) (sameCard a).ge)
    have step := image_inter_kernel ρ d hd hirr (N u ⊓ t.inf N) (N a)
      (fun g hg => (root g).1 hg.1) moves
    simpa [inf_assoc, inf_left_comm, inf_comm] using step.trans ih

end CosetCSP.AllGroups
