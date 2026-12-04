import CoverAudit.ForkSynchronizationBoundary

/-! A bridge at one marked position of a connected weakening extends to
every position, with a path of the original instance in its trace.
For a class restriction that already fails on the unduplicated root,
a genuine solution with any prescribed root value gives the initial
diagonal. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {P F : Instance X D}
    {w : Operation D (Fin s)} {U V : Restriction D} {z : X} {δ : Congruence (w z)}

def CarriesPath (P : Instance X D) {x z : X} (δ : Congruence (w z)) (γ : Congruence (w x)) : Prop :=
  ∃ T : Bridge δ γ, ∃ q : Pattern P z x, ∀ a b, Paths.Realizes q a b → T.trace a b

omit [DecidableEq X] in
theorem CarriesPath.trans {y x : X} {γ : Congruence (w y)} {η : Congruence (w x)}
    (first : CarriesPath P δ γ) (ir : IrreducibleFork γ) (next : CarriesPath P γ η) : CarriesPath P δ η := by
  obtain ⟨B,p,first⟩ := first
  obtain ⟨C,q,last⟩ := next
  refine ⟨B.comp C ir,appendPattern p q,fun a b walk => ?_⟩
  obtain ⟨m,l,r⟩ := dividePattern p q walk
  exact B.joinTrace C ir (first a m l) (last m b r)

private theorem throughRow (inh : ∀ x, Nonempty (D x)) (weak : Weaker P id F)
    (H : ConnectedForks F w) (poly : Preserves F w) (sd : SubdirectAtoms F)
    (needed : ∀ c, EssentialTuple (F.rel c)) (c : F.C) (i j : F.scope c)
    (fromI : CarriesPath P δ (H.δ (node F c i))) : CarriesPath P δ (H.δ (node F c j)) := by
  by_cases same : i=j
  · exact same ▸ fromI
  obtain ⟨B,rows⟩ := bridgeAcross (F.rel c) (fun k : F.scope c => w k.val) (fun k => H.δ (node F c k))
    (H.rect c) (H.fork c) (poly c) (sd c) (needed c) i j same
  let edge : Pattern F i.val j.val := .snoc .nil c i.property j.property
  have exp : ExpandedAtoms P id F := fun k => Or.inr (weak k)
  obtain ⟨q,lift⟩ := exp.pullPattern inh edge
  apply fromI.trans (H.irreducible _) ⟨B,q,?_⟩
  intro a b walk
  obtain ⟨t,ht,atI,atJ⟩ := lift a b walk
  exact (show a = t i from atI) ▸ atJ ▸ rows t ht

/-- A single path at any incidence suffices. Intermediate row crossings
use the original weak-row relation and preserve all pairs on the path. -/
theorem pathsAcrossConnectedWeakening (inh : ∀ x, Nonempty (D x)) (weak : Weaker P id F)
    (H : ConnectedForks F w) (poly : Preserves F w) (sd : SubdirectAtoms F)
    (needed : ∀ c, EssentialTuple (F.rel c)) {c : F.C} {i : F.scope c}
    (seed : CarriesPath P δ (H.δ (node F c i))) (d : F.C) (j : F.scope d) :
    CarriesPath P δ (H.δ (node F d j)) := by
  have along {k : F.C} (walk : Relation.ReflTransGen (Adjacent H.δ) c k) :
      ∀ u : F.scope k, CarriesPath P δ (H.δ (node F k u)) := by
    induction walk with
    | refl => exact fun u => throughRow inh weak H poly sd needed c i u seed
    | @tail k l _ edge ih =>
      obtain ⟨x,hk,hl,B,diag⟩ := edge
      have step : CarriesPath P (H.δ (node F k ⟨x,hk⟩)) (H.δ (node F l ⟨x,hl⟩)) :=
        ⟨B,.nil,fun a b h => (show a=b from h) ▸ diag a⟩
      exact fun u => throughRow inh weak H poly sd needed l ⟨x,hl⟩ u
        ((ih ⟨x,hk⟩).trans (H.irreducible _) step)
  exact along (H.connected c d) j

variable [Finite X] [∀ x, Finite (D x)]

omit [Finite X] [∀ x, Finite (D x)] in
theorem repairRect (c : F.C) (i : F.scope c) (γ : Congruence (w i.val))
    (rect : Rectangular (F.rel c) i) (read : ∀ a b, γ.r a b ↔ Fork (F.rel c) i a b)
    {f : Assign D} {v : D i.val} (cut : SplitAt c i f v) (same : γ.r (f i.val) v) :
    f ∈ F.Sol := by
  intro d
  by_cases eq : d=c
  · subst d
    obtain ⟨u,hu,t,ht,ui,ti,away⟩ := (read _ _).mp (γ.symm same)
    have repaired := rect _ cut.2 u hu t ht ((Function.update_self ..).trans ui.symm) away
    have reset : Function.update (Function.update (proj (F.scope c) f) i v) i (t i) = proj _ f := by
      funext j
      by_cases e : j=i
      · subst j; exact (Function.update_self ..).trans ti
      · exact (Function.update_of_ne e ..).trans (Function.update_of_ne e ..)
    exact reset ▸ repaired
  · exact cut.1 d eq

/-- The marked child may be critical in a smaller box `V`. If the
single root cut already destroys its solutions in `U`, all incidences
carry a parent path. No connectivity assumption is imposed on the parent. -/
theorem pathsOfSingleRootFailure (inh : ∀ x, Nonempty (D x)) (weak : Weaker P id F)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (H : ConnectedForks F w)
    (poly : Preserves F w) (full : SolutionSubdirect F) (strong : ∀ x, Strong (w x) (U x))
    (div : Divides (w z) (U z) δ) {b : D z} (hb : b ∈ U z)
    (large : TrialSol F U) (dead : ¬ TrialSol F (fibre U z δ b)) (inside : V ≤ fibre U z δ b)
    (critical : ∀ c, CriticalIn F w c V) (d : F.C) (j : F.scope d) :
    CarriesPath P δ (H.δ (node F d j)) := by
  classical
  obtain ⟨c,atZ⟩ : ∃ c : F.C, z ∈ F.scope c := by
    by_contra! unused
    obtain ⟨f,sol,allowed⟩ := large
    let a := Function.update f z b
    have keep {x : X} (e : x ≠ z) : a x = f x := Function.update_of_ne e ..
    refine dead ⟨a,fun c => ?_,insideFibre.mpr ⟨fun x => ?_,?_⟩⟩
    · have eq : proj (F.scope c) a = proj _ f := funext (fun k => keep (fun e => unused c (e ▸ k.property)))
      exact eq ▸ sol c
    · by_cases e : x=z
      · subst x; simpa only [a,Function.update_self] using hb
      · exact (keep e).symm ▸ allowed x
    · simpa only [a,Function.update_self] using δ.refl b
  let i : F.scope c := ⟨z,atZ⟩
  let γ := H.δ (node F c i)
  have small := SplitProfiles.initial c i γ poly full (fun a b => (H.fork c i a b).symm) (critical c)
  obtain ⟨r,legal,limits⟩ := small
  have seed : SplitProfiles.realizes c i γ (fun _ => Set.univ) (fibre U z δ b) := by
    refine ⟨r,legal,?_⟩
    rintro (x | x)
    · trivial
    · cases x with
      | none => trivial
      | some y => exact inside y (limits (.inr (some y)))
  obtain ⟨B,_,trace⟩ := SplitProfiles.singlePinForkBridge c i γ hw sp poly full
    (fun hit congr => repairRect c i γ (H.rect c i) (H.fork c i) hit congr) strong δ div b large dead seed
  have path : CarriesPath P δ γ := by
    refine ⟨B,.nil,fun a b h => ?_⟩
    obtain ⟨g,hg,atZ⟩ := full z a
    exact (show a=b from h) ▸ atZ ▸ trace g hg
  have sd (c : F.C) (i : F.scope c) (v : D i.val) : ∃ t ∈ F.rel c, t i = v := by
    obtain ⟨g,sol,hit⟩ := full i.val v
    exact ⟨proj _ g,sol c,hit⟩
  exact pathsAcrossConnectedWeakening inh weak H poly sd
    (fun c => essentialOfOutside (outsideOfCriticalIn (critical c)) poly (critical c).essential) path d j

end
end Question13.Geometry.LinearDescent.Fibres
