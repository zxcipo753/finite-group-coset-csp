import CoverAudit.CommonCentralTerm

/-! A minimal obstruction with a central last step has a conflicting pair.
The private point for each coordinate is taken in its immediate predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {I A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem centralConflictPair [Finite A] [Finite I] (hw : WNU w) (sp : Special.IsSpecial w)
    (B C : I → Set A) (strong : ∀ i, Strong w (B i)) (cuts : ∀ i, StrongCut w (B i) (C i))
    (k : I) (center : CentralCut w (B k) (C k))
    (witness : ∀ i, ∃ a ∈ B i, ∀ j, j ≠ i → a ∈ C j)
    (pairs : ∀ i j, (C i ∩ C j).Nonempty) : ∃ a, ∀ i, a ∈ C i := by
  classical
  by_contra missing
  choose a ha rest using witness
  have upper (i j : I) : a i ∈ B j := by
    by_cases same : j = i
    · exact same ▸ ha i
    · exact (cuts j).le (rest i j same)
  have central (i : I) : CentralCut w (B i) (C i) := by
    by_cases ik : i = k
    · exact ik ▸ center
    let G (j : I) := if j = k ∨ j = i then B j else C j
    let H := ⋂ j, G j
    have big (x : I) (hx : x = k ∨ x = i) : G x = B x := ite_eq_left hx
    have small (x : I) (hx : ¬ (x = k ∨ x = i)) : G x = C x := ite_eq_right hx
    have priv (x : I) (hx : x = k ∨ x = i) : a x ∈ H := by
      apply Set.mem_iInter.mpr
      intro j
      by_cases h : j = k ∨ j = i
      · exact (big j h).symm ▸ upper x j
      · exact (small j h).symm ▸ rest x j (fun e => h (e.symm ▸ hx))
    have hK : H ⊆ B k := (big k (Or.inl rfl)) ▸ Set.iInter_subset G k
    have hI : H ⊆ B i := (big i (Or.inr rfl)) ▸ Set.iInter_subset G i
    have hs : Strong w H := by
      apply Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) hw sp G _ ⟨_,priv k (Or.inl rfl)⟩
      intro j
      by_cases h : j = k ∨ j = i
      · exact (big j h).symm ▸ strong j
      · exact (small j h).symm ▸ (strong j).tail (cuts j)
    apply conflictingCutCentral hw sp (strong i) hs hI (cuts i) (center.restrict hK (hs.closed hw))
      ⟨_,rest i k (Ne.symm ik),priv i (Or.inr rfl)⟩ ⟨_,rest k i ik,priv k (Or.inl rfl)⟩
    intro b hc hi
    apply missing
    refine ⟨b,fun j => ?_⟩
    by_cases jk : j = k
    · exact jk ▸ hc.1
    by_cases ji : j = i
    · exact ji ▸ hi
    have atJ := Set.mem_iInter.mp hc.2 j
    simpa [G,jk,ji] using atJ
  obtain ⟨q,hq⟩ := commonCentralTerm hw B C (fun i => (strong i).closed hw)
    (fun i => (pairs i i).mono Set.inter_subset_left) central
  by_cases other : ∃ i, i ≠ k
  · obtain ⟨i,ik⟩ := other
    by_cases third : ∃ j, j ≠ i ∧ j ≠ k
    · obtain ⟨j,ji,jk⟩ := third
      let pick : Fin 3 → I := ![k,i,j]
      have inj : Function.Injective pick := by
        intro m n eq
        fin_cases m <;> fin_cases n <;> simp_all [pick]
      refine missing ⟨q.eval w (fun m => a (pick m)),fun n => ?_⟩
      by_cases seen : ∃ l, pick l = n
      · obtain ⟨l,eq⟩ := seen
        exact hq n _ (fun m => upper _ _) l (fun m ne => rest _ n (fun f => ne (inj (f.symm.trans eq.symm))))
      · exact hq n _ (fun m => upper _ _) 0 (fun m _ => rest _ n (fun f => seen ⟨m,f.symm⟩))
    · obtain ⟨b,bi,bk⟩ := pairs i k
      refine missing ⟨b,fun j => ?_⟩
      by_cases e : j = i
      · exact e ▸ bi
      · have eq : j = k := Classical.byContradiction (fun f => third ⟨j,e,f⟩)
        exact eq ▸ bk
  · obtain ⟨b,h,_⟩ := pairs k k
    exact missing ⟨b,fun j => (Classical.byContradiction (fun ne => other ⟨j,ne⟩) : j = k) ▸ h⟩

end
end Question13.Geometry.LinearDescent.Fibres

