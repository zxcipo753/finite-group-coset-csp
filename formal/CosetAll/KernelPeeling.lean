/-
Parts adapted from Dave Goel's CosetCSP/Proofs/NonCentral.lean (Apache-2.0).
The induction on the remaining coordinate action kernels is introduced here.
-/
import CosetCSP.Proofs.NonCentral

open scoped commutatorElement Pointwise
namespace CosetCSP.AllGroups
open NonCentralAux RadicalAux SupportAux CoherentLiftAux
set_option maxHeartbeats 1600000

variable {K : Type} [Group K] [Finite K] {Z : Subgroup K} [Z.Normal]
  {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]

theorem noncentralInstance (𝒦 : GroupClass)
    (hiso : ∀ (A B : Type) [Group A] [Group B], 𝒦 A → Nonempty (A ≃* B) → 𝒦 B)
    (ρ : Representation (ZMod p) (K ⧸ Z) V)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hmoved : ∃ q, ρ q ≠ 1)
    (R k₀ k : ℕ) (hR : 2 ≤ R) (hk : k₀ + R + 1 ≤ k) (hsolve : CohSolves 𝒦 R k₀)
    (D : ShiftedForm p) (har : D.J.Arity R) (S : D.J.Family) (hS : D.J.IsCohFamily k S)
    (hmal : ∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U)
    (hrel : ∀ c, D.J.rel c = S (D.J.scope c))
    (hscopes : ∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U)
    [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)]
    (hbar : (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    (new : D.J.X → Prop) (θ : ∀ x : {x // new x}, D.Q x.1 ≃* K ⧸ Z)
    (ψ : ∀ x : {x // new x}, D.A x.1 ≃ₗ[ZMod p] V)
    (hψ : ∀ (x : {x // new x}) (q : D.Q x.1) (a : D.A x.1), ψ x (q • a) = ρ (θ x q) (ψ x a))
    (hold : ∀ x, ¬ new x → Subsingleton (D.A x)) (hQK : ∀ x, 𝒦 (D.Q x))
    (holdK : ∀ x, ¬ new x → 𝒦 (D.J.K x))
    (hnewK : ∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → 𝒦 M)
    (hstart : ∀ x, new x → ∃ z ∈ S {x}, D.π x (z ⟨x, Finset.mem_singleton_self x⟩) = 1) :
    D.J.Sol.Nonempty := by
  classical
  -- the representations of the new variables
  let f : {x // new x} → D.Hbar →* K ⧸ Z := fun x =>
    (θ x).toMonoidHom.comp ((Pi.evalMonoidHom D.Q x.1).comp D.Hbar.subtype)
  have fs : ∀ x, Function.Surjective (f x) := by
    intro x c
    obtain ⟨h, hh⟩ := D.Hbar_surjective x.1 ((θ x).symm c)
    refine ⟨h, ?_⟩
    change θ x (h.1 x.1) = c
    have e : h.1 x.1 = (θ x).symm c := hh
    rw [e, MulEquiv.apply_symm_apply]
  have hf : ∀ (x : {x // new x}) (g : D.Hbar) (a : D.A x.1),
      ψ x ((g : ∀ x, D.Q x) x.1 • a) = ρ (f x g) (ψ x a) := fun x g a => hψ x _ a
  let ρx : {x // new x} → Representation (ZMod p) D.Hbar V := fun x => ρ.comp (f x)
  have irr : ∀ x, ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρx x g v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro x W hW
    refine hirr W fun c v hv => ?_
    obtain ⟨g, rfl⟩ := fs x c
    exact hW g v hv
  have : Finite {x // new x} := inferInstance
  obtain ⟨st, hsame, hsep⟩ := exists_classes ρx irr
  -- the part of `z*` on one class is a discrepancy
  have part : ∀ (u0 : {x // new x}) (e : MonoidAlgebra (ZMod p) D.Hbar),
      (∀ x, (st.r x u0 → (ρx x).asAlgebraHom e = 1) ∧
        (¬ st.r x u0 → (ρx x).asAlgebraHom e = 0)) →
      Representation.asAlgebraHom (actRep D) e D.zstar ∈ witnessSpace D := by
    intro u0 e he

    let N (x : {x // new x}) : Subgroup D.Hbar := ρ.asGroupHom.ker.comap (f x)
    have nmem (x : {x // new x}) (g : D.Hbar) : g ∈ N x ↔ ρx x g = 1 := by
      change ρ.asGroupHom (f x g) = 1 ↔ ρ (f x g) = 1
      exact ⟨fun h => (ρ.asGroupHom_apply _).symm.trans (congrArg Units.val h),
        fun h => Units.ext ((ρ.asGroupHom_apply _).trans h)⟩
    have cardN (x : {x // new x}) : Nat.card (N x) = Nat.card (N u0) := by
      have eqIndex : (N x).index = (N u0).index :=
        (ρ.asGroupHom.ker.index_comap_of_surjective (fs x)).trans
          (ρ.asGroupHom.ker.index_comap_of_surjective (fs u0)).symm
      have h := (N x).card_mul_index.trans (N u0).card_mul_index.symm
      rw [eqIndex] at h
      exact Nat.eq_of_mul_eq_mul_right ((show 0 < (N u0).index from Nat.card_pos)) h
    have same (x : {x // new x}) (hr : st.r x u0) : N x = N u0 := by
      apply le_antisymm
      · exact (Subgroup.eq_of_le_of_card_ge (H := N u0) (K := N x) (by
          intro g hg
          have h := hsame x u0 hr (MonoidAlgebra.of (ZMod p) D.Hbar g)
          simp only [Representation.asAlgebraHom_of] at h
          exact (nmem x g).mpr (h ((nmem u0 g).mp hg))) (cardN x).le).ge
      · intro g hg
        have h := hsame x u0 hr (MonoidAlgebra.of (ZMod p) D.Hbar g)
        simp only [Representation.asAlgebraHom_of] at h
        exact (nmem x g).mpr (h ((nmem u0 g).mp hg))
    let Kept : D.J.X → Prop := fun x => ∃ hx : new x, N ⟨x,hx⟩ = N u0
    let W (x : D.J.X) : Subgroup (D.Q x) :=
      if hx : new x then ρ.asGroupHom.ker.comap (θ ⟨x,hx⟩).toMonoidHom else ⊤
    have hW : ∀ x, Kept x → ∀ g ∈ D.Hbar, g u0.1 = 1 → g x ∈ W x := by
      rintro x ⟨hx, eq⟩ g hg h1
      simp only [W, dite_eq_left hx]
      change (⟨g,hg⟩ : D.Hbar) ∈ N ⟨x,hx⟩
      rw [eq]
      change ρ.asGroupHom (θ u0 (g u0.1)) = 1
      rw [h1, map_one, map_one]
    have hWne : ∀ x, Kept x → W x ≠ ⊤ := by
      rintro x ⟨hx,_⟩ ht
      obtain ⟨q,hq⟩ := hmoved
      obtain ⟨b,rfl⟩ := (θ ⟨x,hx⟩).surjective q
      have hb : b ∈ W x := ht ▸ Subgroup.mem_top b
      simp only [W, dite_eq_left hx] at hb
      exact hq ((ρ.asGroupHom_apply _).symm.trans (congrArg Units.val hb))
    obtain ⟨vpin, δpin, spin, hpq, hpw, hroot, hz⟩ := exists_kept_witness D new R k₀ k hR hk
      𝒦 hiso hsolve har S hS hmal hrel hscopes hbar hQK holdK
      hnewK u0 Kept (fun _ h => h.choose) W hW hWne (hstart u0.1 u0.2)
    let Match (δ d : ∀ c, D.Vloc c) : Prop := ∀ c (x : D.J.scope c) (hx : new x.1),
      st.r ⟨x.1,hx⟩ u0 → d c x = δ c x
    -- Remove one pending action kernel at a time. This recursion costs no additional CSP pins.
    have peel (pending : Finset {x // new x}) :
        ∀ (s0 : D.J.Assignment) (δ0 : ∀ c, D.Vloc c) (s : D.Hbar),
        (∀ x, D.π x (s0 x) = s.1 x) → Witness D s0 δ0 → s ∈ N u0 →
        (∀ x, x ∉ pending → s ∈ N x) →
        ∃ d ∈ witnessSpace D, Match δ0 d := by
      induction pending using Finset.induction_on with
      | empty =>
        intro v δ s hv hw _ hkilled
        refine ⟨δ, (mem_witnessSpace D).mpr ⟨v, ?_, hw⟩, fun _ _ _ _ => rfl⟩
        intro x a
        rw [hv]
        by_cases hx : new x
        · apply (ψ ⟨x,hx⟩).injective
          rw [hψ]
          exact LinearMap.congr_fun ((nmem ⟨x,hx⟩ s).mp (hkilled _ (Finset.notMem_empty _))) _
        · have := hold x hx
          exact Subsingleton.elim _ _
      | insert y rest hy ih =>
        intro s0 δ0 s hs0 hw0 hsroot hkilled
        by_cases eq : N y = N u0
        · exact ih s0 δ0 s hs0 hw0 hsroot fun j hj => by
            by_cases hjy : j = y
            · simpa [hjy, eq] using hsroot
            · exact hkilled j (by simp [hjy, hj])
        let Lb := N y
        have Lbn : Lb.Normal := inferInstanceAs ((ρ.asGroupHom.ker.comap (f y)).Normal)
        have moves : ∃ a ∈ Lb, ρx u0 a ≠ 1 := by
          by_contra! hm
          exact eq (Subgroup.eq_of_le_of_card_ge (fun a ha => (nmem u0 a).mpr (hm a ha)) (cardN y).ge)
        obtain ⟨ω, hω, hω1⟩ : ∃ ω ∈ aug p Lb, (ρx u0).asAlgebraHom ω = 1 := by
          have top : Reducible p (ρx u0) ⊤ := by
            intro W' hW'
            rcases irr u0 W' (fun g v hv => hW' g (Subgroup.mem_top g) v hv) with h | h
            · refine ⟨⊤, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩
              · rw [h]
                exact disjoint_bot_left
              · rw [h, bot_sup_eq]
            · refine ⟨⊥, fun g _ v hv => ?_, disjoint_bot_right, ?_⟩
              · rw [(Submodule.mem_bot _).mp hv, map_zero]
                exact zero_mem _
              · rw [h, sup_bot_eq]
          have red : Reducible p (ρx u0) Lb := reducible_normal p (ρx u0) le_top
            (fun g _ m hm => by simpa using Lbn.conj_mem m hm g⁻¹) top
          have full : moved p (ρx u0) Lb = ⊤ := by
            refine (irr u0 _ fun g w hw => ?_).resolve_left fun hbot => ?_
            · have h : moved p (ρx u0) Lb ≤ (moved p (ρx u0) Lb).comap (ρx u0 g) := by
                refine Submodule.span_le.mpr ?_
                rintro _ ⟨a, ha, v, rfl⟩
                have e1 : ρx u0 g (ρx u0 a v - v) =
                    ρx u0 (g * a * g⁻¹) (ρx u0 g v) - ρx u0 g v := by
                  rw [map_sub]
                  congr 1
                  have : ρx u0 (g * a * g⁻¹) * ρx u0 g = ρx u0 g * ρx u0 a := by
                    rw [← map_mul, ← map_mul]
                    congr 1
                    group
                  exact (congrArg (fun f : Module.End (ZMod p) V => f v) this).symm
                change ρx u0 g (ρx u0 a v - v) ∈ moved p (ρx u0) Lb
                rw [e1]
                exact Submodule.subset_span ⟨_, Lbn.conj_mem a ha g, _, rfl⟩
              exact h hw
            · obtain ⟨a, ha, hne⟩ := moves
              refine hne (LinearMap.ext fun v => ?_)
              have : ρx u0 a v - v ∈ moved p (ρx u0) Lb := Submodule.subset_span ⟨a, ha, v, rfl⟩
              rw [hbot, Submodule.mem_bot, sub_eq_zero] at this
              exact this
          obtain ⟨ω, hω, h⟩ := exists_projector p (ρx u0) red
          exact ⟨ω, hω, LinearMap.ext fun v => h v (full ▸ Submodule.mem_top)⟩
        -- every element of the augmentation ideal gives a discrepancy
        have key : ∀ a ∈ aug p Lb, ∃ d ∈ witnessSpace D, ∀ c (x : D.J.scope c) (hx : new x.1),
            st.r ⟨x.1, hx⟩ u0 → ψ ⟨x.1, hx⟩ (d c x) =
              (ρx ⟨x.1, hx⟩).asAlgebraHom a (ψ ⟨x.1, hx⟩ (δ0 c x)) := by
          intro a ha
          induction ha using Submodule.span_induction with
          | mem a ha =>
            obtain ⟨g, hg, rfl⟩ := ha
            choose ah hah using fun x => D.π_surjective x (g.1 x)
            choose h hh eh using hw0
            choose ac hac eac using fun c => D.exists_lift_Hc g c
            have hα : ∀ (c : D.J.C) (x : D.J.scope c), ∃ α : D.A x.1,
                D.ι x.1 (Multiplicative.ofAdd α) * ac c x = ah x.1 := by
              intro c x
              have h1 : ah x.1 * (ac c x)⁻¹ ∈ (D.π x.1).ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hah, eac c x, mul_inv_cancel]
              rw [← D.range_ι] at h1
              obtain ⟨b, hb⟩ := h1
              refine ⟨b.toAdd, ?_⟩
              rw [ofAdd_toAdd, hb, inv_mul_cancel_right]
            choose α hα using hα
            have hπh : ∀ (c : D.J.C) (x : D.J.scope c), D.π x.1 (h c x) = s.1 x.1 := fun c x =>
              (π_of_witness D (eh c) x).trans (hs0 x.1)
            let d : ∀ c, D.Vloc c := fun c x => D.π x.1 (ac c x) • δ0 c x -
              ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • δ0 c x + α c x -
              ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x)

            have in_comm (j : {x // new x}) (h : g ∈ N j ∨ s ∈ N j) : ⁅g,s⁆ ∈ N j := by
              have hn : (N j).Normal := inferInstanceAs ((ρ.asGroupHom.ker.comap (f j)).Normal)
              rcases h with h | h
              · exact Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator h (Subgroup.mem_top s))
              · exact Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) h)
            have hnext : ∀ j, j ∉ rest → ⁅g,s⁆ ∈ N j := by
              intro j hj
              by_cases h : j = y
              · exact in_comm j (Or.inl (h ▸ hg))
              · exact in_comm j (Or.inr (hkilled j (by simp [h, hj])))
            have wit : Witness D (fun x => ⁅ah x, s0 x⁆) d := by
              intro c
              refine ⟨⁅ac c, h c⁆, ?_, funext fun x => ?_⟩
              · rw [commutatorElement_def]
                exact mul_mem (mul_mem (mul_mem (hac c) (hh c)) (inv_mem (hac c))) (inv_mem (hh c))
              · have h1 : s0 x.1 = D.ι x.1 (Multiplicative.ofAdd (δ0 c x)) * h c x :=
                  congrFun (eh c) x
                change ⁅ah x.1, s0 x.1⁆ = D.ι x.1 _ * ⁅ac c x, h c x⁆
                rw [h1, ← hα c x]
                exact commutator_ι D x.1 (ac c x) (h c x) (α c x) (δ0 c x)

            obtain ⟨d', hd', agree⟩ := ih (fun x => ⁅ah x, s0 x⁆) d ⁅g,s⁆ (fun x => by
              rw [map_commutatorElement, hah, hs0]; rfl) wit (in_comm u0 (Or.inr hsroot)) hnext
            refine ⟨d', hd', fun c x hx hr => ?_⟩
            rw [agree c x hx hr]
            have e1 : D.π x.1 (ac c x) = g.1 x.1 := eac c x
            have hj : s ∈ N ⟨x.1,hx⟩ := (same ⟨x.1,hx⟩ hr).symm ▸ hsroot
            have trivs := (nmem ⟨x.1,hx⟩ s).mp hj
            have comm := (nmem ⟨x.1,hx⟩ ⁅g,s⁆).mp (in_comm ⟨x.1,hx⟩ (Or.inr hj))
            have hsα : s.1 x.1 • α c x = α c x := by
              refine (ψ ⟨x.1, hx⟩).injective ?_
              rw [hψ ⟨x.1, hx⟩]
              change ρx ⟨x.1, hx⟩ s (ψ ⟨x.1, hx⟩ (α c x)) = _
              rw [trivs, Module.End.one_apply]
            have hcm : ∀ b : D.A x.1, ⁅g.1 x.1, s.1 x.1⁆ • b = b := by
              intro b
              refine (ψ ⟨x.1, hx⟩).injective ?_
              rw [hψ ⟨x.1, hx⟩]
              change (ρx ⟨x.1,hx⟩ ⁅g,s⁆) _ = _
              rw [comm, Module.End.one_apply]
            have ed : d c x = g.1 x.1 • δ0 c x - δ0 c x := by
              change D.π x.1 (ac c x) • δ0 c x -
                ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • δ0 c x + α c x -
                ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x) = _
              rw [e1, hπh c x, hcm, hcm, hsα, add_sub_cancel_right]
            rw [ed, map_sub, map_sub, map_one, Representation.asAlgebraHom_of, LinearMap.sub_apply,
              Module.End.one_apply, hψ ⟨x.1, hx⟩]
            rfl
          | zero =>
            exact ⟨0, zero_mem _, fun c x hx _ => by
              rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero]⟩
          | add a b _ _ ha hb =>
            obtain ⟨d1, hd1, q1⟩ := ha
            obtain ⟨d2, hd2, q2⟩ := hb
            refine ⟨d1 + d2, add_mem hd1 hd2, fun c x hx hr => ?_⟩
            rw [map_add, LinearMap.add_apply, ← q1 c x hx hr, ← q2 c x hx hr, ← map_add]
            rfl
          | smul t a _ ha =>
            obtain ⟨d1, hd1, q1⟩ := ha
            refine ⟨t • d1, Submodule.smul_mem _ t hd1, fun c x hx hr => ?_⟩
            rw [map_smul, LinearMap.smul_apply, ← q1 c x hx hr, ← map_smul]
            rfl
        obtain ⟨d, hd, hdω⟩ := key ω hω

        refine ⟨d, hd, fun c x hx hr => (ψ ⟨x.1,hx⟩).injective ?_⟩
        have one := hsame ⟨x.1,hx⟩ u0 hr ω hω1
        rw [hdω c x hx hr, one, Module.End.one_apply]
    have hpin : spin ∈ N u0 := by
      change ρ.asGroupHom (θ u0 (spin.1 u0.1)) = 1
      rw [hroot, map_one, map_one]
    obtain ⟨d, hd, agree⟩ := peel Finset.univ vpin δpin spin hpq hpw hpin
      (fun j hj => (hj (Finset.mem_univ j)).elim)
    have same : Representation.asAlgebraHom (actRep D) e D.zstar =
        Representation.asAlgebraHom (actRep D) e d := by
      refine coord_ext D new ψ hold fun c x hx => ?_
      rw [coord_alg D new ψ f hf, coord_alg D new ψ f hf]
      by_cases hr : st.r ⟨x.1, hx⟩ u0

      · rw [agree c x hx hr, hz c x ⟨hx, same ⟨x.1,hx⟩ hr⟩]
      · change (ρx ⟨x.1, hx⟩).asAlgebraHom e _ = (ρx ⟨x.1, hx⟩).asAlgebraHom e _
        rw [(he ⟨x.1, hx⟩).2 hr, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [same]
    exact asAlgebraHom_mem D e hd
  -- the classes add up to `z*`
  have : Fintype (Quotient st) := Fintype.ofFinite _
  choose e he using fun cls : Quotient st => hsep cls.out
  have hsum : ∑ cls, Representation.asAlgebraHom (actRep D) (e cls) D.zstar = D.zstar := by
    refine coord_ext D new ψ hold fun c x hx => ?_
    have h1 : ψ ⟨x.1, hx⟩
          ((∑ cls, Representation.asAlgebraHom (actRep D) (e cls) D.zstar) c x) =
        ∑ cls, (ρx ⟨x.1, hx⟩).asAlgebraHom (e cls) (ψ ⟨x.1, hx⟩ (D.zstar c x)) := by
      simp only [Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun cls _ => coord_alg D new ψ f hf (e cls) D.zstar c x hx
    rw [h1, Finset.sum_eq_single (Quotient.mk st ⟨x.1, hx⟩)]
    · have hr : st.r ⟨x.1, hx⟩ (Quotient.mk st ⟨x.1, hx⟩).out :=
        st.symm' (Quotient.mk_out (s := st) ⟨x.1, hx⟩)
      rw [(he _ ⟨x.1, hx⟩).1 hr, Module.End.one_apply]
    · intro cls _ hne
      have hr : ¬ st.r ⟨x.1, hx⟩ cls.out := fun h =>
        hne ((Quotient.out_eq cls).symm.trans (Quotient.sound h).symm)
      rw [(he cls ⟨x.1, hx⟩).2 hr, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine sol_of_mem D ?_
  have h1 : D.zstar ∈ witnessSpace D := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun cls _ => part cls.out (e cls) (he cls)
  exact neg_mem h1


end CosetCSP.AllGroups
