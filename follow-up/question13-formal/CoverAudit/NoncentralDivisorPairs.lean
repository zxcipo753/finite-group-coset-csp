import CoverAudit.MaximalStrongBox
import CoverAudit.DivisorBlockCentral

/-! Pair tests on unrestricted solutions suffice for noncentral
dividing pins on arbitrary nested strong predecessors. For a failed
test, the trace of a proper bridge identifies its two coordinates. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

def PinAt (w : Operation D (Fin s)) (U V : Restriction D) (i : I) (δ : Congruence (w i)) : Prop :=
  Divides (w i) (U i) δ ∧ ∃ a ∈ U i, V i = cutClass (U i) δ a

theorem noncentralBoxObstruction [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) (U V : Restriction D) (strong : ∀ i, Strong (w i) (U i))
    (mark : (i : I) → Congruence (w i) → Prop)
    (pins : ∀ i, V i = U i ∨ ∃ δ, mark i δ ∧ PinAt w U V i δ)
    (large : ∃ t ∈ R, ∀ i, t i ∈ U i) (dead : ¬ ∃ t ∈ R, ∀ i, t i ∈ V i) :
    ∃ (i : I) (δ : Congruence (w i)), mark i δ ∧ PinAt w U V i δ ∧
      (BlockCentral (w i) (U i) ((strong i).closed (hw i)) δ ∨
       ∃ j : I, i ≠ j ∧ (∀ t ∈ R, t i ∈ V i → t j ∉ V j) ∧
         ∃ (B : Set (D j)) (γ : Congruence (w j)), Strong (w j) B ∧ Divides (w j) B γ ∧
           ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ a b, T.trace a b ↔ ∃ t ∈ R, δ.r (t i) a ∧ γ.r (t j) b) := by
  classical
  have order (i : I) : V i ⊆ U i ∧ (V i).Nonempty := by
    rcases pins i with eq | ⟨δ,_,_,b,hb,eq⟩
    · obtain ⟨f,_,inside⟩ := large
      exact ⟨eq.le,⟨f i,eq.ge (inside i)⟩⟩
    · exact ⟨eq.le.trans Set.inter_subset_left,⟨b,eq.ge ⟨hb,rfl⟩⟩⟩
  have steps (i : I) : V i = U i ∨ StrongCut (w i) (U i) (V i) := by
    by_cases eq : V i = U i
    · exact Or.inl eq
    · obtain ⟨δ,_,d,b,_,cut⟩ := (pins i).resolve_left eq
      exact Or.inr (.dividing ((order i).1.ssubset_of_ne eq) (order i).2 δ d b cut)
  obtain ⟨K⟩ := maximalStrongBox R U V strong steps dead
  have someMark : ∃ i, ¬ U i ⊆ K.small i := by
    by_contra! all
    obtain ⟨f,h,fu⟩ := large
    exact K.dead ⟨f,h,fun i => all i (fu i)⟩
  obtain ⟨i,off⟩ := someMark
  obtain ⟨vi,bi⟩ := K.marked i off
  have ie : V i ≠ U i := fun eq => off (vi.trans eq).ge
  obtain ⟨δ,hm,d,a,ha,cut⟩ := (pins i).resolve_left ie
  refine ⟨i,δ,hm,⟨d,a,ha,cut⟩,?_⟩
  have ai : K.small i ≠ Set.univ := fun eq => off ((Set.subset_univ _).trans eq.ge)
  have second : ∃ j, i ≠ j ∧ K.small j ≠ Set.univ := by
    by_contra! no
    obtain ⟨t,ht,hit⟩ := onto i a
    apply K.dead
    refine ⟨t,ht,fun m => ?_⟩
    by_cases eq : m = i
    · subst m; exact hit ▸ (vi.trans cut).ge ⟨ha,rfl⟩
    · exact (no m (fun e => eq e.symm)).ge trivial
  obtain ⟨j,ij,aj⟩ := second
  have sK (m : I) : K.small m = K.prior m ∨ StrongCut (w m) (K.prior m) (K.small m) := by
    by_cases e : K.small m = Set.univ
    · exact Or.inl (K.idle m e).symm
    · exact Or.inr (K.step m e)
  obtain ⟨γ,b,dj,cj,T,ends,trace⟩ := mixedConflictAt hw sp R closed onto K.prior K.small K.strong sK K.dead i j ij
    (K.step j aj) (fun k e => K.repair k (e.elim (fun h => h ▸ ai) (fun h => h ▸ aj))) δ
    (bi ▸ d) a (vi.trans (cut.trans (congrArg (fun S => cutClass S δ a) bi.symm)))
  by_cases third : ∃ k, k ≠ i ∧ k ≠ j ∧ K.small k ≠ Set.univ
  · obtain ⟨k,ki,kj,ak⟩ := third
    obtain ⟨t,ht,tu,exceptI⟩ := K.repair i ai
    obtain ⟨g,hg,_,exceptK⟩ := K.repair k ak
    have neq : ¬ δ.r (t i) a := fun same => K.dead ⟨t,ht,fun m => by
      by_cases eq : m = i
      · subst m; exact (vi.trans cut).ge ⟨bi.le tu,Quotient.sound same⟩
      · exact exceptI m eq⟩
    have ti := Quotient.exact (show g i ∈ cutClass (U i) δ a from (vi.trans cut).le (exceptK i ki.symm)).2
    have tj := Quotient.exact (show t j ∈ cutClass (K.prior j) γ b from cj.le (exceptI j ij.symm)).2
    have gj := Quotient.exact (show g j ∈ cutClass (K.prior j) γ b from cj.le (exceptK j kj.symm)).2
    left
    intro x y u v sq eq
    exact centralOfBranchingBridge ((strong i).closed (hw i)) d dj.irreducible T
      ((trace _ _).mpr ⟨t,ht,δ.refl _,tj⟩) ((trace _ _).mpr ⟨g,hg,ti,gj⟩) neq sq eq
  · refine Or.inr ⟨j,ij,?_,K.prior j,γ,K.strong j,dj,T,ends,trace⟩
    intro f hf atI atJ
    apply K.dead
    refine ⟨f,hf,fun k => ?_⟩
    by_cases ki : k = i
    · exact ki ▸ K.contains i atI
    by_cases kj : k = j
    · exact kj ▸ K.contains j atJ
    · exact (Classical.byContradiction (fun n => third ⟨k,ki,kj,n⟩) : K.small k = Set.univ).ge trivial

theorem noncentralDivisorPairs [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) (U V : Restriction D) (strong : ∀ i, Strong (w i) (U i))
    (pins : ∀ i, V i = U i ∨ ∃ δ, (¬ BlockCentral (w i) (U i) ((strong i).closed (hw i)) δ) ∧ PinAt w U V i δ)
    (large : ∃ t ∈ R, ∀ i, t i ∈ U i)
    (pairs : ∀ i j, i ≠ j → ∃ t ∈ R, t i ∈ V i ∧ t j ∈ V j) : ∃ t ∈ R, ∀ i, t i ∈ V i := by
  by_contra dead
  obtain ⟨i,_,nc,_,out⟩ := noncentralBoxObstruction hw sp R closed onto U V strong _ pins large dead
  obtain ⟨j,ij,failed,_⟩ := out.resolve_left nc
  obtain ⟨f,h,atI,atJ⟩ := pairs i j ij
  exact failed f h atI atJ

end
end Question13.Geometry.LinearDescent.Fibres
