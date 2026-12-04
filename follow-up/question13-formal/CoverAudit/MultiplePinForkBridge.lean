import CoverAudit.SinglePinForkBridge
import CoverAudit.RootPinSelection

/-! An unsatisfiable class restriction may involve any number of copies
of the root in a finite expansion. Each indispensable copy bridges to
the marked fork while the trace retains every unrestricted solution. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {X Y : Type} [Finite Y] [DecidableEq Y] {D : X → Type} [∀ x, Finite (D x)]
  {p : Y → X} {J : Instance Y (D ∘ p)} {s : ℕ} {w : Operation D (Fin s)}
  {U : Restriction D} {z : X} {δ : Congruence (w z)} {b : D z}

omit [∀ x, Finite (D x)] in
private theorem copyPin {x : X} (e : x = z) (v : D x) (h : δ.r b (e ▸ v)) :
    (copyDivisor e δ).r v (e.symm ▸ b) := by
  cases e
  exact δ.symm h

theorem RootPinConflict.toMarkedFork (K : RootPinConflict J U z δ b) (k : K.sites)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (strong : ∀ x, Strong (w x) (U x)) (div : Divides (w z) (U z) δ)
    (poly : Preserves J (fun y => w (p y))) (full : SolutionSubdirect J)
    (c : J.C) (i : J.scope c) (γ : Congruence (w (p i.val)))
    (heal : ∀ {f v}, SplitAt c i f v → γ.r (f i.val) v → f ∈ J.Sol)
    (seed : SplitProfiles.realizes (w := fun y => w (p y)) c i γ (fun _ => Set.univ) (fun y => inClass z δ.toSetoid U b (p y))) :
    ∃ T : Bridge (copyDivisor (K.owned k) δ) γ, BridgeEndpoints T ∧
      ∀ g ∈ J.Sol, T.trace (g k.val) (g i.val) := by
  classical
  let finiteD (y : Y) : Finite ((D ∘ p) y) := inferInstanceAs (Finite (D (p y)))
  let θ (j : K.sites) := copyDivisor (K.owned j) δ
  let a (j : K.sites) : D (p j.val) := (K.owned j).symm ▸ b
  let keep (y : Y) := y ∈ K.sites ∧ y ≠ k.val
  let V (y : Y) := if h : keep y then cutClass (U (p y)) (θ ⟨y,h.1⟩) (a ⟨y,h.1⟩) else U (p y)
  obtain ⟨g,sol,inside,rest⟩ := K.repairs k
  have live (y) : g y ∈ V y := by
    dsimp only [V]; split
    next h => exact ⟨inside y,Quotient.sound (rest ⟨y,h.1⟩ (fun eq => h.2 (congrArg Subtype.val eq)))⟩
    next => exact inside y
  have strongV (y) : Strong (w (p y)) (V y) := by
    dsimp only [V]; split
    next h =>
      exact strongClassCut (strong (p y)) (copyDivides (K.owned ⟨y,h.1⟩) div) _
        ⟨g y,by simpa only [V,dite_eq_left h] using live y⟩
    next => exact strong (p y)
  have same : V k.val = U (p k.val) := dite_eq_right (fun h => h.2 rfl)
  have blocked : ¬ TrialSol J (fibre (w := fun y => w (p y)) V k.val (θ k) (a k)) := by
    rintro ⟨f,hf,small⟩
    obtain ⟨within,root⟩ := insideFibre.mp small
    apply K.dead
    refine ⟨f,hf,fun y => ?_,fun t => ?_⟩
    · have mem := within y
      dsimp only [V] at mem
      split at mem
      · exact mem.1
      · exact mem
    · by_cases eq : t = k
      · exact eq ▸ root
      have h : keep t.val := ⟨t.property,fun e => eq (Subtype.ext e)⟩
      have m : f t.val ∈ cutClass (U (p t.val)) (θ t) (a t) := by
        simpa only [V,dite_eq_left h] using within t.val
      exact Quotient.exact m.2
  obtain ⟨r,hr,ranges⟩ := seed
  have mark (j : K.sites) := copyPin (δ := δ) (K.owned j) (r (.inr (some j.val)))
    ((ranges (.inr (some j.val))).2 (K.owned j))
  have loose (y : Y) : r (.inr (some y)) ∈ V y := by
    dsimp only [V]; split
    next h => exact ⟨(ranges (.inr (some y))).1,Quotient.sound (mark ⟨y,h.1⟩)⟩
    next => exact (ranges (.inr (some y))).1
  apply SplitProfiles.singlePinForkBridge (w := fun y => w (p y)) c i γ (fun y => hw (p y)) (fun y => sp (p y))
    poly full (fun h => heal h) strongV (θ k) (same ▸ copyDivides (K.owned k) div) (a k)
    ⟨g,sol,live⟩ blocked
  refine ⟨r,hr,?_⟩
  rintro (y | y)
  · trivial
  · cases y with
    | none => trivial
    | some y => exact ((insideFibre (w := fun t => w (p t)) (W := V) (y := k.val) (δ := θ k) (b := a k)
        (f := fun j => r (.inr (some j)))).mpr ⟨loose,mark k⟩) y

end
end Question13.Geometry.LinearDescent.Fibres
