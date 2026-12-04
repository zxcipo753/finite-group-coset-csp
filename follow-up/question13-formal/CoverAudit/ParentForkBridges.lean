import CoverAudit.BlockwiseNoncentralRoot

/-! The retained occurrence of each parent rectangle receives a bridge
from the same root divisor. The trace covers the projection of all
true parent solutions, even if the corresponding pin was at an
interior vertex of an attached tree. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {s : ℕ}

theorem rectangularForkUnderBijection {I K : Type} [DecidableEq I] [DecidableEq K] {E : I → Type}
    (key : K → I) (bij : Function.Bijective key) (R : Set ((i : I) → E i))
    (S : Set ((j : K) → E (key j))) (rows : ∀ t, (fun j => t (key j)) ∈ S ↔ t ∈ R)
    (i : K) (rect : Rectangular R (key i)) :
    Rectangular S i ∧ ∀ a b, Fork S i a b ↔ Fork R (key i) a b := by
  let pull (f : (i : I) → E i) := fun j => f (key j)
  have sur : Function.Surjective pull := (Equiv.piCongrLeft E (Equiv.ofBijective key bij)).symm.surjective
  have side (g h : (k : I) → E k) (same : ∀ j, j ≠ i → pull g j = pull h j) :
      ∀ k, k ≠ key i → g k = h k := by
    intro k ne
    obtain ⟨j,rfl⟩ := bij.2 k
    exact same j (fun e => ne (congrArg key e))
  constructor
  · rintro a ha u hu v hv hit other
    obtain ⟨f,rfl⟩ := sur a
    obtain ⟨g,rfl⟩ := sur u
    obtain ⟨h,rfl⟩ := sur v
    have good := (rows _).mpr (rect f ((rows f).mp ha) g ((rows g).mp hu) h ((rows h).mp hv) hit (side g h other))
    have eq : pull (Function.update f (key i) (h (key i))) = Function.update (pull f) i (h (key i)) := by
      funext j
      by_cases same : j = i
      · subst j; simp [pull]
      · simp only [pull,Function.update_of_ne same,Function.update_of_ne (fun e => same (bij.1 e))]
    exact (congrArg (· ∈ S) eq).mp good
  · intro a b
    constructor
    · rintro ⟨f,hf,g,hg,u,v,other⟩
      obtain ⟨l,rfl⟩ := sur f
      obtain ⟨r,rfl⟩ := sur g
      exact ⟨l,(rows l).mp hf,r,(rows r).mp hg,u,v,side l r other⟩
    · rintro ⟨f,hf,g,hg,u,v,other⟩
      exact ⟨pull f,(rows f).mpr hf,pull g,(rows g).mpr hg,u,v,
        fun j ne => other _ (fun eq => ne (bij.1 eq))⟩

private theorem healRect {X : Type} {D : X → Type} {P : Instance X D} (c : P.C) (i : P.scope c)
    [DecidableEq (P.scope c)] (rect : Rectangular (P.rel c) i) {f : Assign D} {b : D i.val}
    (sp : SplitAt c i f b) (fork : Fork (P.rel c) i b (f i.val)) : f ∈ P.Sol := by
  intro d
  by_cases eq : d=c
  · subst d
    obtain ⟨u,hu,v,hv,ui,vi,away⟩ := fork
    have result := rect _ sp.2 u hu v hv ((Function.update_self ..).trans ui.symm) away
    have fix : Function.update (Function.update (proj (P.scope c) f) i b) i (v i) = proj _ f := by
      funext j; by_cases e : j=i
      · subst j; exact (Function.update_self ..).trans vi
      · exact (Function.update_of_ne e ..).trans (Function.update_of_ne e ..)
    exact fix ▸ result
  · exact sp.1 d eq

variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem restoreRoot {B : Type} {v : (Fin s → B) → B} {γ : Congruence v}
    {x : X} (e : x=z) (T : Bridge (copyDivisor e δ) γ) (ends : BridgeEndpoints T) :
    ∃ L : Bridge δ γ, BridgeEndpoints L ∧ ∀ (a : Assign D) b, T.trace (a x) b → L.trace (a z) b := by
  cases e; exact ⟨T,ends,fun _ _ h => h⟩

theorem parentForkBridge (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (c : P.C) (i : P.scope c) (rect : Rectangular (P.rel c) i) :
    ∃ B : Bridge δ (forkCongruence P w T.poly T.subdirect c i rect),
      BridgeEndpoints B ∧ ∀ g ∈ P.Sol, B.trace (g z) (g i.val) := by
  classical
  obtain ⟨A⟩ := rootRowTrial T bad z δ family c
  let fD (y : A.Y) : Finite ((D ∘ A.parent) y) := inferInstanceAs (Finite (D (A.parent y)))
  let key (j : A.J.scope A.row) : P.scope c := ⟨A.parent j.val,A.into j⟩
  obtain ⟨j,rfl⟩ := (show Function.Surjective key from A.ports.2) i
  let γ := forkCongruence P w T.poly T.subdirect c (key j) rect
  obtain ⟨rc,read⟩ := rectangularForkUnderBijection key A.ports (P.rel c) (A.J.rel A.row) A.exactRow j rect
  obtain ⟨K⟩ := minimalRootPins A.value A.large A.blocked
  obtain ⟨x,m⟩ := K.nonempty
  let k : K.sites := ⟨x,m⟩
  have seed := SplitProfiles.initial (w := fun y => w (A.parent y)) A.row j γ A.compatible A.subdirect
    (fun a b => read a b) (A.critical A.row)
  obtain ⟨M,ends,trace⟩ := K.toMarkedFork k hw sp T.strong div A.compatible A.subdirect A.row j γ
    (fun split rel => healRect A.row j rc split ((read _ _).mpr (γ.symm rel))) seed
  obtain ⟨L,ok,keep⟩ := restoreRoot (K.owned k) M ends
  refine ⟨L,ok,fun g sol => keep g _ (trace (fun y => g (A.parent y)) ?_)⟩
  intro d
  rcases A.expanded d with ⟨_,diag⟩ | ⟨h,_,take⟩
  · exact diag g
  · exact take _ (sol h)

theorem parentLinearAtPort (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (M : DifferenceLayer (w z)) (same : M.lower = δ) (off : ∃ a b, M.upper.r a b ∧ ¬ δ.r a b)
    (c : P.C) (i : P.scope c) (rect : Rectangular (P.rel c) i) :
    ∃ N : DifferenceLayer (w i.val), N.lower = forkCongruence P w T.poly T.subdirect c i rect ∧
      ∃ a b, N.upper.r a b ∧ ¬ N.lower.r a b := by
  obtain ⟨L,ends,trace⟩ := parentForkBridge hw sp T div bad family c i rect
  have flip : BridgeEndpoints L.flip := fun edge => ends edge
  have ir := irreducibleOfOutside T.poly T.subdirect c i rect (outsideOfCriticalIn (T.rows c))
  obtain ⟨N,nk,a,b,up,apart⟩ := differenceAcrossEndpoints (hw _) (sp _) ir div.irreducible L.flip flip M
    (fun a b => same ▸ Iff.rfl) (same ▸ off)
  exact ⟨N,nk,a,b,up,nk.symm ▸ apart⟩

end
end Question13.Geometry.LinearDescent.Fibres
