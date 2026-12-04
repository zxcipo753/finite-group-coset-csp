import CoverAudit.CentralTreeBoxes
import CoverAudit.TerminalTrialDomains

/-! A central root at any one-consistent strong predecessor gives a
strict admissible reduction. Cycle consistency is required only for the
original instance. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction TreeReduction.PairTrials
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {s : ℕ} {w : Operation D (Fin s)}
  {U V : Domains D} {z : X}

theorem CentralCut.refl {A : Type} {v : (Fin s → A) → A} {B : Set A} (cl : Closed v B) : CentralCut v B B :=
  ⟨Set.Subset.rfl,cl,⟨1,.var 0,fun _ h _ _ => h 0⟩,fun _ inside off => (off inside).elim⟩

/-- Evaluating a single uniform tree at its root transports the unary
cut at every leaf to the root projection. -/
theorem relativeCentralHull [Finite X] [∀ y, Finite (D y)] (hw : ∀ y, WNU (w y))
    (poly : Preserves P w) (cl : ClosedBox w U) (one : OneConsistent P U)
    (cuts : ∀ y, CentralCut (w y) (U y) (V y)) (x : X) : UnaryStep (w x) (U x) (Hull P V x) := by
  classical
  obtain ⟨T,test⟩ := uniformTree (P := P) (fun _ : Unit => V) x
  let E := D x × LeafTable T
  let op (p : Fin s → E) : E := (w x (fun j => (p j).1),fun y i => w y (fun j => (p j).2 y i))
  let R : Set E := {p | AllProfile T p.1 p.2 ∧ InBox U p.2}
  let K : Set E := {p | p ∈ R ∧ InBox V p.2}
  have cr : Closed op R := fun a h => ⟨allProfileMix w poly T _ _ (fun j => (h j).1),
    fun y i => cl y _ (fun j => (h j).2 y i)⟩
  have ck : Closed op K := fun a h => ⟨cr a (fun j => (h j).1),
    fun y i => (cuts y).closed _ (fun j => (h j).2 y i)⟩
  have idem (p : E) : op (fun _ => p) = p :=
    Prod.ext ((hw x).2.1 _) (funext fun y => funext fun _ => (hw y).2.1 _)
  have sep : Separated op K R := by
    intro a ra off
    obtain ⟨y,i,missing⟩ : ∃ y i, a.2 y i ∉ V y := by
      by_contra! all
      exact off ⟨ra,all⟩
    obtain ⟨L,mix,axes,no⟩ := (cuts y).separated _ (ra.2 y i) missing
    exact ⟨fun p q => L (p.2 y i) (q.2 y i),fun a b h => mix _ _ h,fun q h => axes _ (h.2 y i),no⟩
  obtain ⟨m,t,term⟩ := (AbsorbingStep.ofSorts (fun y => (cuts y).le) cl (fun y => (cuts y).closed)
    (fun y => (cuts y).term)).term
  have word : UnaryAbsorbs op t K R := by
    intro a big j rest
    refine ⟨evalClosed t cr big,fun y i => ?_⟩
    let read (p : E) := p.2 y i
    have eq : read (t.eval op a) = t.eval (w y) (fun n => read (a n)) := evalMap read (fun _ => rfl) t a
    show read (t.eval op a) ∈ V y
    exact eq.symm ▸ term y _ (fun n => (big n).2 y i) j (fun n ne => (rest n ne).2 y i)
  have step : UnaryStep op R K := ⟨fun _ h => h.1,ck,Or.inr ⟨⟨m,t,word⟩,sep⟩⟩
  have first : Prod.fst '' R = U x := by
    ext a
    constructor
    · rintro ⟨⟨b,f⟩,⟨fit,bound⟩,rfl⟩
      exact root_mem ((allProfile_iff U T b).mpr ⟨f,fit,bound⟩)
    · intro ha
      obtain ⟨f,fit,bound⟩ := (allProfile_iff U T a).mp (le_hull_of_consistent (le_refl U) one x ha T)
      exact ⟨(a,f),⟨fit,bound⟩,rfl⟩
  have second : Prod.fst '' K = Hull P V x := by
    ext a
    constructor
    · rintro ⟨⟨b,f⟩,⟨⟨fit,_⟩,bound⟩,rfl⟩
      exact (test () b).mp ((allProfile_iff V T b).mpr ⟨f,fit,bound⟩)
    · intro h
      obtain ⟨f,fit,bound⟩ := (allProfile_iff V T a).mp ((test () a).mpr h)
      exact ⟨(a,f),⟨⟨fit,fun y i => (cuts y).le (bound y i)⟩,bound⟩,rfl⟩
  simpa only [first,second] using step.image idem Prod.fst (fun _ => rfl) cr

theorem nestedCentralTrialCut [Fintype X] [DecidableEq X] [∀ y, Finite (D y)] (hw : ∀ y, WNU (w y))
    (sp : ∀ y, Special.IsSpecial (w y)) (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (prior : ∀ y, Strong (w y) (U y)) (live : ∀ y, (U y).Nonempty) (one : OneConsistent P U)
    {B : Set (D z)} (proper : B ⊂ U z) (ne : B.Nonempty) (center : CentralCut (w z) (U z) B) :
    ∃ V, Admissible P w U V ∧ V z ⊆ B := by
  classical
  let S := Function.update U z B
  let H := Hull P S
  have each (y : X) : CentralCut (w y) (U y) (S y) := by
    by_cases eq : y = z
    · subst y; simpa [S] using center
    · simpa [S,eq] using CentralCut.refl ((prior y).closed (hw y))
  have projected (y : X) : UnaryStep (w y) (U y) (H y) :=
    relativeCentralHull hw poly (fun y => (prior y).closed (hw y)) one each y
  have atZ : H z ⊆ B := by simpa [S,H] using hull_le P S z
  have nonempty (y : X) : (H y).Nonempty := by
    obtain ⟨T,test⟩ := uniformTree (P := P) (fun _ : Unit => S) y
    obtain ⟨a,fit⟩ := nestedCentralTree hw sp poly sd cc one prior (live y) ne center T
    exact ⟨a,(test () a).mp fit⟩
  exact ⟨H,⟨strictSize (fun y => (projected y).le) z (lt_of_le_of_lt atZ proper),
    nonempty,hull_consistent P S,projected⟩,atZ⟩

end
end Question13.Geometry.LinearDescent.Fibres

