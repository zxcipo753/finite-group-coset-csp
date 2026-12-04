import CoverAudit.ProjectedStrongCuts

/-! The two other strong predecessor cuts. The divisor test is on the
large coupled image only. The intermediate-subuniverse test asks if
that same large image meets the common binary-absorbing central core.
Neither test refers to a solution of the final trial. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {X K : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

instance [Finite X] [∀ x, Finite (D x)] {z : X} : Finite (WitnessPair D z) :=
  Finite.of_injective (fun p : WitnessPair D z => (p.whole,p.loose,p.replacement))
    (by rintro ⟨g,f,b⟩ ⟨g',f',b'⟩ eq; simpa using eq)

def restrictAt (W : Restriction D) (y : X) (B : Set (D y)) : Restriction D :=
  fun x => {a | a ∈ W x ∧ ∀ e : x = y, e ▸ a ∈ B}

theorem insideAt {W : Restriction D} {y : X} {B : Set (D y)} {f : Assign D} :
    Inside (restrictAt W y B) f ↔ Inside W f ∧ f y ∈ B := by
  constructor
  · intro h; exact ⟨fun x => (h x).1,(h y).2 rfl⟩
  · rintro ⟨h,eq⟩ x; exact ⟨h x,fun e => by subst x; exact eq⟩

variable (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] (L : DifferenceLayer (w i.val))

def spectrum (W U : Restriction D) (y : X) (tag : D y → K) : Set K :=
  (fun p : WitnessPair D i.val => tag (p.whole y)) ''
    {p | (Joined c i L p ∧ Inside W p.whole) ∧ Inside U p.loose}

private theorem wholeInSpectrum {W V : Restriction D} (pair : Coupled c i L W V)
    (y : X) (tag : D y → K) : (spectrum c i L W V y tag).Nonempty := by
  obtain ⟨p,yes,big,small⟩ := pair
  exact ⟨_,p,⟨⟨yes,big⟩,small⟩,rfl⟩

private theorem diagonal {U W : Restriction D} (inc : U ≤ W) {g : Assign D}
    (sol : g ∈ P.Sol) (within : Inside U g) (y : X) (tag : D y → K) : tag (g y) ∈ spectrum c i L W U y tag := by
  let p : WitnessPair D i.val := ⟨g,g,g i.val⟩
  refine ⟨p,⟨⟨⟨sol,⟨fun d _ => sol d,?_⟩,L.upper.refl _,L.lower.refl _⟩,fun x => inc x (within x)⟩,within⟩,rfl⟩
  simpa [p,proj] using sol c

theorem spectraOfFinalCuts [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    {U V W : Restriction D} (before : ClosedBox w W) (big : ClosedBox w U)
    (each : ∀ x, UnaryStep (w x) (U x) (V x))
    (y : X) {v : (Fin s → K) → K} (tag : D y → K)
    (hom : ∀ a, tag (w y a) = v (fun j => tag (a j))) :
    Relation.ReflTransGen (UnaryStep v) (spectrum c i L W U y tag) (spectrum c i L W V y tag) := by
  let op := WitnessPair.mix (z := i.val) w
  have idem (p : WitnessPair D i.val) : op (fun _ => p) = p := by
    cases p with
    | mk g f b =>
      have mix (a : Assign D) : blend w (fun _ => a) = a := funext fun x => (hw x).2.1 _
      change WitnessPair.mk (blend w (fun _ => g)) (blend w (fun _ => f)) (w _ (fun _ => b)) = _
      rw [mix,mix,(hw _).2.1]
  let R : Set (WitnessPair D i.val) := {p | Joined c i L p ∧ Inside W p.whole}
  have stable : Closed op R := fun a h => ⟨joinedMix c i L poly a (fun j => (h j).1),
    fun x => before x _ (fun j => (h j).2 x)⟩
  exact projectedChain idem (fun p => tag (p.whole y)) (fun a => hom (fun j => (a j).whole y))
    WitnessPair.loose (fun _ _ => rfl) R stable big each

/-- Dividing by a class in a BA- and center-free quotient. Once the
large reachable classes are a singleton or the entire current quotient,
no final BA/central cuts can delete a reachable class. -/
theorem moveFreeFibre [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    {W U V : Restriction D} (before : ClosedBox w W) (big : ClosedBox w U)
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) (large : TrialSol P U) (pair : Coupled c i L W V)
    (y : X) {v : (Fin s → K) → K} (tag : D y → K) (hom : ∀ a, tag (w y a) = v (fun j => tag (a j)))
    (free : Free v (tag '' W y)) (b : K)
    (below : U ≤ restrictAt W y {a | tag a = b})
    (shape : (spectrum c i L W U y tag).Subsingleton ∨ spectrum c i L W U y tag = tag '' W y) :
    Coupled c i L (restrictAt W y {a | tag a = b}) V := by
  obtain ⟨f,sol,hU⟩ := large
  have hit := diagonal c i L (fun x _ h => (below x h).1) sol hU y tag
  have eq : tag (f y) = b := (below y (hU y)).2 rfl
  have unchanged := freeChain free shape (spectraOfFinalCuts c i L hw poly before big each y tag hom)
    (wholeInSpectrum c i L pair y tag)
  obtain ⟨p,h,ep⟩ := (show tag (f y) ∈ spectrum c i L W V y tag from unchanged.symm ▸ hit)
  exact ⟨p,h.1.1,insideAt.mpr ⟨h.1.2,ep.trans eq⟩,h.2⟩

/-- An intermediate strong subuniverse contains a subuniverse that is
both binary absorbing and central. Accessibility of its core in the
large image suffices for every mixture of final binary and central cuts. -/
theorem moveIntermediate [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    {W U V : Restriction D} (before : ClosedBox w W) (big : ClosedBox w U)
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) (pair : Coupled c i L W V)
    (y : X) (C B : Set (D y)) (core : CommonCore (w y) C (W y)) (cb : C ⊆ B)
    (accessible : (C ∩ spectrum c i L W U y id).Nonempty) :
    Coupled c i L (restrictAt W y B) V := by
  let R : Set (WitnessPair D i.val) := {p | (Joined c i L p ∧ Inside W p.whole) ∧ Inside U p.loose}
  let port (p : WitnessPair D i.val) := p.whole y
  have closed : Closed (w y) (spectrum c i L W U y id) := by
    apply imageClosed (w := WitnessPair.mix w) (R := R) port (fun _ => rfl)
    intro a h
    exact ⟨⟨joinedMix c i L poly a (fun j => (h j).1.1),
      fun x => before x _ (fun j => (h j).1.2 x)⟩,fun x => big x _ (fun j => (h j).2 x)⟩
  have inc : spectrum c i L W U y id ⊆ W y := by
    rintro _ ⟨p,h,rfl⟩; exact h.1.2 y
  obtain ⟨b,hb,⟨p,h,ep⟩⟩ := commonCoreThroughChain (hw y).2.1 core inc closed accessible
    (spectraOfFinalCuts c i L hw poly before big each y id (fun _ => rfl)) (wholeInSpectrum c i L pair y id)
  change p.whole y = b at ep
  exact ⟨p,h.1.1,insideAt.mpr ⟨h.1.2,cb (ep.symm ▸ hb)⟩,h.2⟩

end
end Question13.Geometry.LinearDescent

