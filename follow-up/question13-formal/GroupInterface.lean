import CentralLifting
import SignedTables
import CosetCSP.Defs.Coh

/-! Equivalence of the two representations of signed local tables on
identical finite instances. The public group theorem uses functions and
finite sums. The central lifting proof uses finitely supported functions. -/
set_option backward.isDefEq.respectTransparency false

namespace Question13.GroupInterface
noncomputable section
open Coh Coh.Table

def pack {X : Type} [Finite X] (G : X → Type) [∀ x, Group (G x)] [∀ x, Finite (G x)]
    (P : Instance X G) : CosetCSP.Instance where
  X := X
  fintypeX := Fintype.ofFinite _
  decEqX := Classical.decEq _
  K := G
  fintypeK _ := Fintype.ofFinite _
  decEqK _ := Classical.decEq _
  C := P.C
  fintypeC := Fintype.ofFinite _
  scope := P.scope
  rel := P.rel

variable {X : Type} [Finite X] (G : X → Type) [∀ x, Group (G x)] [∀ x, Finite (G x)]
variable (P : Instance X G)

private def extend {k : ℕ} (F : Family P k) : (pack G P).Family :=
  fun U => if h : U.card ≤ k then F.kept ⟨U,h⟩ else ∅

private def tables {k : ℕ} (v : Weights G k) : (pack G P).Weights :=
  fun U => if h : U.card ≤ k then (v ⟨U,h⟩ : Local G U → ℤ) else 0

theorem toGoel {k : ℕ} (F : Family P k) : (pack G P).IsCohFamily k (extend G P F) := by
  classical
  letI (x : X) : Fintype (G x) := Fintype.ofFinite _
  letI (U : Finset X) : Fintype (Local G U) := (inferInstance : Fintype ((i : U) → G i.1))
  let J := pack G P
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro U hU t ht
    exact F.legal ⟨U,hU⟩ t (by simpa [extend,hU] using! ht)
  · intro U W h hU t ht
    have hW := (Finset.card_le_card h).trans hU
    simpa [extend,hW] using! F.down ⟨W,hW⟩ ⟨U,hU⟩ h t (by simpa [extend,hU] using! ht)
  · intro U W h hU s hs
    have hW := (Finset.card_le_card h).trans hU
    obtain ⟨t,ht,e⟩ := F.up ⟨W,hW⟩ ⟨U,hU⟩ h s (by simpa [extend,hW] using! hs)
    exact ⟨t,by simpa [extend,hU] using! ht,e⟩
  · intro U hU s hs
    obtain ⟨v,hv,e⟩ := F.pinned ⟨U,hU⟩ s (by simpa [extend,hU] using! hs)
    refine ⟨tables G P v,⟨?_,?_,?_⟩,?_⟩
    · intro W hW t ht
      simp only [tables,dif_pos hW]
      by_contra h
      exact ht (by simpa [extend,hW] using! hv.support ⟨W,hW⟩ t (Finsupp.mem_support_iff.mpr h))
    · intro W hW
      have h := DFunLike.congr_fun (hv.mass_one ⟨W,hW⟩) ()
      simpa [tables,hW,mass,fibreSum] using! h
    · intro V W h hV s _
      have hW := (Finset.card_le_card h).trans hV
      have e' := DFunLike.congr_fun (hv.marginal ⟨W,hW⟩ ⟨V,hV⟩ h) s
      have a := fibreSum (res (D := G) h) (v ⟨V,hV⟩) s
      rw [a] at e'
      simpa only [tables,dif_pos hV,dif_pos hW,CosetCSP.Instance.restrict] using! e'
    · intro t
      simp [tables,hU,e,Finsupp.single_apply,eq_comm]

/-- The marginal equation in the group definition only mentions supported outputs.
Downward closure and zero weights give the remaining output equations. -/
theorem accepts_iff_pack (k : ℕ) : accepts P k ↔ (pack G P).Accepts k := by
  classical
  letI (x : X) : Fintype (G x) := Fintype.ofFinite _
  letI (U : Finset X) : Fintype (Local G U) := (inferInstance : Fintype ((i : U) → G i.1))
  let J := pack G P
  constructor
  · intro h
    obtain ⟨F⟩ := (accepts_iff _ _).mp h
    obtain ⟨s,hs⟩ := F.inhabited ⟨∅,by simp⟩
    exact ⟨s,by simp,extend G P F,toGoel G P F,by simpa [extend] using! hs⟩
  · rintro ⟨s,_,S,H,hs⟩
    apply (accepts_iff _ _).mpr
    refine ⟨{kept := fun U => S U.1, inhabited := ?_, legal := ?_, down := ?_, up := ?_, pinned := ?_}⟩
    · intro U
      obtain ⟨t,ht,_⟩ := H.exists_extension U.1 ∅ (Finset.empty_subset U.1) U.2 s hs
      exact ⟨t,ht⟩
    · exact fun U _ ht => H.subset_localSol _ U.2 ht
    · exact fun U V h => H.restrict_mem _ _ h V.2
    · exact fun U V h => H.exists_extension _ _ h V.2
    · intro U t ht
      obtain ⟨w,hw,hpin⟩ := H.exists_pinned _ U.2 t ht
      let v : Weights G k := fun V => Finsupp.equivFunOnFinite.symm (w V.1)
      have val (V : Ctx X k) (a : Local G V.1) : v V a = w V.1 a := rfl
      refine ⟨v,⟨?_,?_,?_⟩,?_⟩
      · intro V a ha
        apply Classical.byContradiction
        intro hn
        exact Finsupp.mem_support_iff.mp ha (hw.support _ V.2 _ hn)
      · intro V
        apply Finsupp.ext
        intro u
        cases u
        simpa [mass,fibreSum,val] using! hw.sum_one V.1 V.2
      · intro V W h
        ext a
        rw [fibreSum,val]
        simp only [val]
        by_cases ha : a ∈ S V.1
        · exact hw.marginal _ _ h W.2 _ ha
        · rw [hw.support _ V.2 _ ha]
          apply Finset.sum_eq_zero
          intro b _
          split_ifs with eq
          · apply hw.support _ W.2
            intro hb
            exact ha (eq ▸ H.restrict_mem _ _ h W.2 _ hb)
          · rfl
      · ext a
        simpa [val,Finsupp.single_apply,eq_comm] using! hpin a

/-- Exact quantified statement exported as CosetCSP.AllGroups.decides in [7]. -/
def DecisionStatement : Prop := ∀ (n r : ℕ), 1 ≤ r → ∃ k : ℕ, r ≤ k ∧
  ∀ J : CosetCSP.Instance, J.IsCoset → (∀ x, Nat.card (J.K x) ≤ n) →
    J.Arity r → (J.Accepts k ↔ J.Sol.Nonempty)

theorem groupWidth_of_decides (decides : DecisionStatement) (n r : ℕ) (hr : 1 ≤ r) :
    ∃ k, r ≤ k ∧ GroupWidth n r k := by
  obtain ⟨k,hrk,H⟩ := decides n r hr
  refine ⟨k,hrk,?_⟩
  intro X _ G _ _ P hn har cosets accepted
  exact (H (pack G P) (fun c => by
    obtain ⟨T,g,he⟩ := cosets c
    exact ⟨T,g,he⟩) hn har).mp ((accepts_iff_pack G P k).mp accepted)

end
end Question13.GroupInterface
