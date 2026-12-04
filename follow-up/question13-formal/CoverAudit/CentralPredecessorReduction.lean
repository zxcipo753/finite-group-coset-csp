import CoverAudit.CentralRootAlternatives

/-! A joint induction retaining faithful prime labels at every
successful weak trial. A residual root is central on its predecessor,
and that predecessor is proper. At the full domain the centre gives a
prime affine quotient and the already constructed covering applies. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
  {P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D}

theorem primeSuccessAtAdmissible (T : CoverTrial P w U) (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (ad : Admissible P w U V)
    (below : ∀ J : Instance X D, Paths.Weaker P id J → CoverTrial J w V → PrimeSuccess J w) :
    PrimeSuccess P w := by
  classical
  obtain ⟨_,live,one,cuts⟩ := ad
  have strong (x) : Strong (w x) (V x) := by
    by_cases eq : V x = U x
    · rw [eq]; exact T.strong x
    · exact (T.strong x).tail (.unary ((cuts x).le.ssubset_of_ne eq) (live x) (cuts x))
  have dead : ¬ TrialSol P V := fun ⟨a,sol,bounds⟩ => T.blocked ⟨a,sol,fun x => (cuts x).le (bounds x)⟩
  have marked (c : P.C) : CriticalIn P w c V := by
    apply (criticalInIffMarked (T.rows c) dead).mpr
    obtain ⟨a,rest,pairs⟩ := strongMarkedPairs divisorIntersection inh hw sp T.poly T.subdirect T.cycles T.irreducible
      T.strong cuts one (T.rows c) (fun J weak hp _ _ valid no each => by
        obtain ⟨_,sd,prime⟩ := below J weak (T.weaken inh weak hp strong live valid no each)
        exact Or.inl ⟨sd,linearOfPrimePort hw sp prime⟩)
    exact ⟨a,rest,fun x => (pairs x x).1⟩
  exact below P (fun c => ⟨c,fun j => j.2,fun _ h => h⟩)
    { T with strong,live,one,blocked := dead,rows := marked }

def RemainingCentralPredecessors : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → ∀ hw : ∀ x, WNU (w x), (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, U ≠ (fun _ => Set.univ) → (∀ x, Free (w x) (U x)) →
    (∃ x, ¬ (U x).Subsingleton) → ∀ rect : RectangularAtoms P,
    (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
    ¬ (SolutionSubdirect P ∧ PrimeLabelledPort P w) →
    (∀ z (δ : Congruence (w z)), Divides (w z) (U z) δ → (∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) →
      BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ ∧ PrimeRootFamily P w U z δ ∧
      (DividingPrimeChart (w z) (U z) ((T.strong z).closed (hw z)) δ ∨ RootClassTreeFailures P U z δ.toSetoid)) →
    Nonempty (MissingCover P w)

theorem primeSuccessOfCentralPredecessors (h : RemainingCentralPredecessors) (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U)
    (no : ¬ Nonempty (MissingCover P w)) : PrimeSuccess P w := by
  classical
  have go (n : ℕ) : ∀ (I : Instance X D) (W : Restriction D), domainSize W = n → CoverTrial I w W →
      ¬ Nonempty (MissingCover I w) → PrimeSuccess I w := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro I W size trial absent
      have small (J : Instance X D) (V : Restriction D) (lt : domainSize V < domainSize W)
          (weak : Paths.Weaker I id J) (t : CoverTrial J w V) : PrimeSuccess J w := by
        apply prev _ (size ▸ lt) J V rfl t
        rintro ⟨M⟩
        exact absent ⟨M.overExpansion (p := id) (fun c => Or.inr (weak c))⟩
      by_cases cut : ∃ V, Admissible I w W V
      · obtain ⟨V,ad⟩ := cut
        exact primeSuccessAtAdmissible trial inh hw sp ad (fun J => small J V ad.1)
      have free := freeTerminalDomains hw sp trial.poly trial.subdirect trial.cycles trial.strong trial.live trial.one
        (fun V ad => cut ⟨V,ad⟩)
      have nontrivial := nonsingletonTrial trial.atoms trial.live trial.one trial.blocked
      have rect : RectangularAtoms I := by
        intro c i
        by_contra bad
        obtain ⟨a,J,lt,weak,t,d,j,_,failed⟩ := smallerNonrectangularTrial inh hw sp trial free nontrivial i bad
        exact failed ((small J _ lt weak t).1 d j)
      by_cases done : SolutionSubdirect I ∧ PrimeLabelledPort I w
      · exact ⟨rect,done⟩
      have pieces (c : I.C) : SolutionSubdirect (subsystem I (piece (relativeFork I w trial.poly trial.subdirect rect) c)) := by
        by_contra bad
        let S := piece (relativeFork I w trial.poly trial.subdirect rect) c
        obtain ⟨z,a,miss⟩ : ∃ z a, ∀ f ∈ (subsystem I S).Sol, f z ≠ a := by
          simpa only [SolutionSubdirect,not_forall,not_exists,not_and] using bad
        obtain ⟨M⟩ := missingComponentTrial inh trial.poly trial.atoms trial.cycles trial.irreducible trial.rows trial.blocked S
          (geometry trial.poly trial.subdirect rect (fun t => ⟨W,trial.rows t⟩) c) z a miss
        exact absent (M.missingCoverAtParent inh trial.subdirect trial.cycles trial.irreducible)
      have roots (z : X) (δ : Congruence (w z)) (d : Divides (w z) (W z) δ)
          (apart : ∃ a ∈ W z, ∃ b ∈ W z, ¬ δ.r a b) :
          BlockCentral (w z) (W z) ((trial.strong z).closed (hw z)) δ ∧ PrimeRootFamily I w W z δ := by
        have fam := primeFamilyOfSmaller inh hw sp trial free done small d apart
        exact ⟨centralOfPrimeFamily hw sp trial d fam,fam⟩
      by_cases top : W = (fun _ => Set.univ)
      · subst W
        obtain ⟨z,larger⟩ := nontrivial
        obtain ⟨δ,d,a,ha,b,hb,off⟩ := divisorOnFreeDomain (hw z) (sp z) (trial.strong z) (free z) larger
        have cen : BlockCentral (w z) Set.univ ((trial.strong z).closed (hw z)) δ := (roots z δ d ⟨a,ha,b,hb,off⟩).1
        have prime := fullPrimeOfBlockCentral (hw z) (sp z) d ⟨a,b,off⟩ cen
        exact (absent (missingCoverOfFullPrimeFamily inh hw trial rect
          (fun x θ div spl => ((roots x θ div spl).2).subdirect hw sp) prime)).elim
      · exact (absent (h w I W inh hw sp trial top free nontrivial rect pieces done (fun z δ d apart =>
          ⟨(roots z δ d apart).1,(roots z δ d apart).2,chartOrRootTrees hw sp trial d apart (roots z δ d apart).2⟩))).elim
  exact go _ P U rfl T no

theorem coverOfCentralPredecessors (h : RemainingCentralPredecessors) : CrucialCoverExistence := by
  intro X _ _ D _ s P w inh hw sp poly cr rows sd cc irr
  classical
  let _ := Fintype.ofFinite X
  let U : Restriction D := fun _ => Set.univ
  have one : OneConsistent P U := by
    intro c i b _
    obtain ⟨r,hr,eq⟩ := sd c i b
    exact ⟨r,hr,eq,fun _ => trivial⟩
  let T : CoverTrial P w U := ⟨poly,rows,sd,cc,irr,fun _ => .refl,fun x => ⟨Classical.choice (inh x),trivial⟩,
    one,fun ⟨a,ha,_⟩ => cr.2.1 ⟨a,ha⟩,fun c => fullCriticalRow cr c⟩
  by_contra absent
  obtain ⟨_,full,_⟩ := primeSuccessOfCentralPredecessors h inh hw sp T absent
  obtain ⟨x⟩ := nonemptySortOfUnsat rows cr.2.1
  obtain ⟨f,sol,_⟩ := full x (Classical.choice (inh x))
  exact cr.2.1 ⟨f,sol⟩

theorem question13OfCentralPredecessors (h : RemainingCentralPredecessors) : Question13General :=
  question13_iff_withoutIdempotence.mp (question13_of_crucialCover (coverOfCentralPredecessors h))

end
end Question13.Geometry.LinearDescent.Fibres
