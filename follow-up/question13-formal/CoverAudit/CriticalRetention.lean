import CoverAudit.TrialWeakening

/-! A row critical in a trial survives any compatible weakening that is
still inconsistent in the same trial. The conclusion is equality of
cylinders, and hence equality of scopes after removing dummy coordinates. -/
namespace Question13.Geometry
open Coh Descent.AbsorbingTrace
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P J : Instance X D}

/-- Some row of an inconsistent expansion tests exactly the original
critical relation on all parent tuples. Its variables cover the entire
original scope, even when several children have the same parent. -/
theorem criticalPullback [DecidableEq X] {w : Operation D (Fin s)} {c : P.C}
    {Y : Type} {p : Y → X} {K : Instance Y (D ∘ p)} {U : Restriction D}
    (critical : CriticalIn P w c U) (exp : ExpandedAtoms P p K)
    (poly : Preserves K (fun y => w (p y))) (blocked : ¬ TrialSol K (fun y => U (p y))) :
    ∃ (d : K.C) (inc : ∀ i : K.scope d, p i.1 ∈ P.scope c),
      Function.Surjective (fun i : K.scope d => (⟨p i.1,inc i⟩ : P.scope c)) ∧
      ∀ t : Local D (P.scope c), (fun i : K.scope d => t ⟨p i.1,inc i⟩) ∈ K.rel d ↔ t ∈ P.rel c := by
  classical
  obtain ⟨a,inside,other,_,allStrict⟩ := critical.witness
  obtain ⟨d,miss⟩ : ∃ d : K.C, proj (K.scope d) (fun y => a (p y)) ∉ K.rel d := by
    by_contra! all
    exact blocked ⟨fun y => a (p y),all,fun y => inside (p y)⟩
  rcases exp d with ⟨_,diag⟩ | ⟨src,inc,takes⟩
  · exact (miss (diag a)).elim
  · by_cases e : src = c
    · subst src
      let restrict (t : Local D (P.scope c)) : Local (D ∘ p) (K.scope d) :=
        fun i => t ⟨p i.1,inc i⟩
      let L : Set (Local D (P.scope c)) := {t | restrict t ∈ K.rel d}
      have sub : P.rel c ⊆ L := fun t ht => takes t ht
      have closed (u : Fin s → Local D (P.scope c)) (hu : ∀ j, u j ∈ L) :
          onScope w u ∈ L := poly d (fun j => restrict (u j)) hu
      have eq : L = P.rel c := by
        apply le_antisymm _ sub
        by_contra h
        exact miss (allStrict L (lt_of_le_not_ge sub h) closed)
      refine ⟨d,inc,?_,fun t => Iff.of_eq (congrArg (t ∈ ·) eq)⟩
      intro i
      by_contra! noPort
      obtain ⟨t,ht,b,off⟩ := critical.essential i
      have same : restrict (Function.update t i b) = restrict t := funext fun j =>
        Function.update_of_ne (noPort j) _ _
      have legal : Function.update t i b ∈ L := (congrArg (· ∈ K.rel d) same).mpr (sub ht)
      exact off (eq ▸ legal)
    · exact (miss (takes (proj _ a) (other src e))).elim

theorem retainedCriticalRow [DecidableEq X] {w : Operation D (Fin s)} {c : P.C}
    {U : Restriction D} (critical : CriticalIn P w c U) (exp : ExpandedAtoms P id J)
    (poly : Preserves J w) (blocked : ¬ TrialSol J U) :
    ∃ d : J.C, cylinder J d = cylinder P c := by
  obtain ⟨d,_,_,eq⟩ := criticalPullback critical exp poly blocked
  exact ⟨d,Set.ext fun a => eq (proj _ a)⟩

/-- At full essential scope the retained row can be used at the same
incidences. An explicit variable witness reconstructs any local tuple. -/
theorem retainedCriticalScope [Finite X] [DecidableEq X] {w : Operation D (Fin s)} {c : P.C}
    {U : Restriction D} (critical : CriticalIn P w c U) (exp : ExpandedAtoms P id J)
    (poly : Preserves J w) (blocked : ¬ TrialSol J U)
    (essentialJ : ∀ d, essential (cylinder J d) = J.scope d) :
    ∃ (d : J.C) (e : J.scope d = P.scope c),
      ∀ t : Local D (P.scope c), (fun i : J.scope d => t ⟨i.1,e ▸ i.2⟩) ∈ J.rel d ↔ t ∈ P.rel c := by
  classical
  obtain ⟨d,e⟩ := retainedCriticalRow critical exp poly blocked
  obtain ⟨a,_,_,_,_⟩ := critical.witness
  let extend (t : Local D (P.scope c)) (x : X) := if h : x ∈ P.scope c then t ⟨x,h⟩ else a x
  have hit (t : Local D (P.scope c)) (j : P.scope c) : extend t j.1 = t j := by simp [extend,j.2]
  have eq : essential (cylinder P c) = P.scope c := by
    ext x
    constructor
    · intro h
      obtain ⟨b,sat,v,off⟩ := mem_essential.mp h
      by_contra outside
      have fix : proj (P.scope c) (Function.update b x v) = proj (P.scope c) b :=
        funext fun j => Function.update_of_ne (show j.1 ≠ x from fun eqq => outside (eqq ▸ j.2)) _ _
      exact off ((congrArg (· ∈ P.rel c) fix).mpr sat)
    · intro h
      let i : P.scope c := ⟨x,h⟩
      obtain ⟨u,sat,v,off⟩ := critical.essential i
      refine mem_essential.mpr ⟨extend u,(congrArg (· ∈ P.rel c) (funext (hit u))).mpr sat,v,?_⟩
      have update : proj (P.scope c) (Function.update (extend u) x v) = Function.update u i v := by
        funext j
        by_cases same : j = i
        · subst j
          exact (show Function.update (extend u) x v x = v from Function.update_self ..).trans
            (show Function.update u i v i = v from Function.update_self ..).symm
        · exact (Function.update_of_ne (fun h => same (Subtype.ext h)) _ _).trans
            ((hit u j).trans (Function.update_of_ne same _ _).symm)
      exact fun accepted => off ((congrArg (· ∈ P.rel c) update).mp accepted)
  have scopes := (essentialJ d).symm.trans ((congrArg essential e).trans eq)
  refine ⟨d,scopes,fun t => ?_⟩
  have contains := Set.ext_iff.mp e (extend t)
  have l : proj (J.scope d) (extend t) = (fun i : J.scope d => t ⟨i.1,scopes ▸ i.2⟩) :=
    funext fun i => hit t ⟨i.1,scopes ▸ i.2⟩
  change proj (J.scope d) (extend t) ∈ J.rel d ↔ proj (P.scope c) (extend t) ∈ P.rel c at contains
  rwa [l,show proj (P.scope c) (extend t) = t from funext (hit t)] at contains

end
end Question13.Geometry
