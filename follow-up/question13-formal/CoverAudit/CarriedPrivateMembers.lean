import CoverAudit.CarriedTreeHulls

/-! A feasible connected weakening which is critical after finitely
many path-carried class cuts inherits a root path at every occurrence.
The last indispensable cut can occur at any variable. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {P F : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D} {z : X} {δ : Congruence (w z)}

theorem pathsFromMaskedChild (inh : ∀ x, Nonempty (D x)) (weak : Weaker P id F)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (H : ConnectedForks F w)
    (poly : Preserves F w) (full : SolutionSubdirect F) (strong : ∀ x, Strong (w x) (U x))
    (large : TrialSol F U) (dead : ¬ TrialSol F V) (critical : ∀ c, CriticalIn F w c V)
    (G : (x : X) → Set (Congruence (w x))) (a : Assign D) (au : Inside U a)
    (mask : V = classBox U G a) (carried : ∀ x η, η ∈ G x → η ∈ carriedDivisors P w U δ x)
    (c : F.C) (i : F.scope c) : CarriesPath P δ (H.δ (node F c i)) := by
  obtain ⟨y,η,B,m,_,bs,e,within,live,no⟩ := lastMarkedPin hw sp strong G (fun x κ v => (carried x κ v).1)
    a au F.Sol large (mask ▸ dead)
  have point := within y (show a y ∈ classBox U G a y from ⟨au y,fun κ _ => κ.refl _⟩)
  exact (carried y η m).2.trans e.irreducible (pathsOfSingleRootFailure inh weak hw sp H poly full bs e point.1
    live no (mask ▸ within) critical c i)

theorem pathsFromPrivateHull (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x)) (div : Divides (w z) (U z) δ) (off : ∃ a b, ¬ δ.r a b)
    (weak : Weaker P id F) (H : ConnectedForks F w) (poly : Preserves F w) (full : SolutionSubdirect F)
    (large : TrialSol F U) (b : D z) (dead : ¬ TrialSol F (Hull P (inClass z δ.toSetoid U b)))
    (critical : ∀ c, CriticalIn F w c (Hull P (inClass z δ.toSetoid U b))) (c : F.C) (i : F.scope c) :
    CarriesPath P δ (H.δ (node F c i)) := by
  classical
  obtain ⟨a,small,_⟩ := (critical c).witness
  choose G carried chart using fun x => carriedRootHull hw sp T.poly T.subdirect T.strong free T.one div off b x (small x)
  exact pathsFromMaskedChild inh weak hw sp H poly full T.strong large dead critical G a
    (fun x => (hull_le P _ x (small x)).1) (funext chart) carried c i

end
end Question13.Geometry.LinearDescent.Fibres
