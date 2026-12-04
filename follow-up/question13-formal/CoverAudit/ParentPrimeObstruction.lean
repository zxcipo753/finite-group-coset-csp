import CoverAudit.NoncentralPrimeOccurrence
import CoverAudit.RootFixedClasses

/-! A critical incidence with a faithful prime-valued difference gives
a concrete missing cover at a full predecessor. At a nested predecessor
it excludes every noncentral dividing root with an obstructing family. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents ClassGluing
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)}

private theorem renameIncidence {I K : Type} [DecidableEq I] [DecidableEq K] {E : I → Type}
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

def PrimeLabelledPort (P : Instance X D) (w : Operation D (Fin s)) : Prop :=
  ∃ (c : P.C) (i : P.scope c) (θ : Congruence (w i.val)), Rectangular (P.rel c) i ∧
    (∀ a b, Fork (P.rel c) i a b ↔ θ.r a b) ∧
    ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ Nonempty (FaithfulLabels (w i.val) θ (primeSum p s) 0)

theorem noPrimeLabelledParent (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w))
    (family : SubdirectRootFamily P w U z δ) (d : Divides (w z) (U z) δ)
    (nc : ¬ BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ) : ¬ PrimeLabelledPort P w := by
  rintro ⟨c,i,θ,rect,fork,p,pp,arity,⟨L⟩⟩
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨A⟩ := rootRowTrial T residual z δ family c
  let key (j : A.J.scope A.row) : P.scope c := ⟨A.parent j.val,A.into j⟩
  obtain ⟨j,rfl⟩ := (show Function.Surjective key from A.ports.2) i
  obtain ⟨r,f⟩ := renameIncidence key A.ports (P.rel c) (A.J.rel A.row) A.exactRow j rect
  exact noPrimeLabelledChild hw sp T.strong d nc A A.row j θ r (fun a b => (f a b).trans (fork a b)) arity L

theorem missingCoverAtFullPrimePort (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w (fun _ => Set.univ)) (free : ∀ x, Free (w x) Set.univ) (rect : RectangularAtoms P)
    (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w))
    (families : ObstructedRootDivisors P w (fun _ => Set.univ)) (port : PrimeLabelledPort P w) :
    Nonempty (MissingCover P w) := by
  obtain ⟨z,nontrivial⟩ := nonsingletonTrial T.atoms T.live T.one T.blocked
  obtain ⟨δ,d,a,ha,b,hb,off⟩ := divisorOnFreeDomain (hw z) (sp z) (T.strong z) (free z) nontrivial
  by_cases cen : BlockCentral (w z) Set.univ ((T.strong z).closed (hw z)) δ
  · exact missingCoverOfFullPrimeFamily (fun x => (T.live x).nonempty) hw T rect families
      (fullPrimeOfBlockCentral (hw z) (sp z) d ⟨a,b,off⟩ cen)
  · exact (noPrimeLabelledParent hw sp T residual (families z δ d ⟨a,ha,b,hb,off⟩) d cen port).elim

end
end Question13.Geometry.LinearDescent.Fibres
