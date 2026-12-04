import CoverAudit.DivisorPinBridges

/-! Three indispensable pins force centrality modulo each dividing
congruence on its current domain. No arithmetic coordinates are
assumed on that domain or on the ambient sort. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

def BlockCentral (w : (Fin s → A) → A) (U : Set A) (cl : Closed w U) (δ : Congruence w) : Prop :=
  CentralMod (blockOp U cl) ⊤ (Setoid.comap Subtype.val δ.toSetoid)

/-- A nonsingleton trace fibre gives a reflexive self-bridge whose
trace contains the entire square of the dividing domain. All left
pairs in that square have a witness on the same domain on the right. -/
theorem centralOfBranchingBridge {U : Set A} (closed : Closed w U)
    {δ : Congruence w} (d : Divides w U δ) {γ : Congruence v} (ir : IrreducibleFork γ)
    (T : Bridge δ γ) {a a' : A} {b : B} (left : T.trace a b) (right : T.trace a' b) (apart : ¬ δ.r a a') :
    BlockCentral w U closed δ := by
  let L := T.comp T.flip ir
  let R : AnchorRelation δ := {
    rel := L.trace
    closed := fun x y hits => L.op x x y y hits
    saturated := fun h l r => L.changeR (L.changeL h l l) r r
    diagonal := fun x => by
      obtain ⟨y,hit⟩ := T.leftDiag x
      exact Bridge.joinTrace T T.flip ir hit hit
    off := ⟨a,a',Bridge.joinTrace T T.flip ir left right,apart⟩ }
  let θ : Congruence (blockOp U closed) := {
    toSetoid := Setoid.comap Subtype.val δ.toSetoid
    stable := fun h => δ.stable h }
  let top : Congruence (blockOp U closed) := {toSetoid := ⊤,stable := fun _ => trivial}
  let S : FullTrace (blockOp U closed) θ := {
    rel := fun x y z t => L.rel x.val y.val z.val t.val
    closed := fun _ _ _ _ h => L.op _ _ _ _ h
    trace := fun x y => d.block x.val x.property y.val y.property R
    reflects := fun h => L.reflects h }
  apply S.centralMod top
  intro x y _
  obtain ⟨h,k,edge⟩ := d.block x.val x.property y.val y.property T.left
  exact ⟨x,y,h,k,edge,edge⟩

variable {I : Type} {D : I → Type} {ops : Operation D (Fin s)}

theorem threePinsCentral [Finite I] [DecidableEq I] [∀ i, Finite (D i)]
    (hw : ∀ i, WNU (ops i)) (sp : ∀ i, Special.IsSpecial (ops i)) (R : Set (Assign D))
    (closed : GloballyClosed ops R) (onto : ∀ i b, ∃ f ∈ R, f i = b)
    (U : Restriction D) (strong : ∀ i, Strong (ops i) (U i)) (S : Finset I)
    (δ : (t : S) → Congruence (ops t.val)) (a : (t : S) → D t.val)
    (div : ∀ t : S, Divides (ops t.val) (U t.val) (δ t))
    (dead : ¬ ∃ f ∈ R, (∀ x, f x ∈ U x) ∧ ∀ t : S, (δ t).r (f t.val) (a t))
    (repair : ∀ t : S, ∃ f ∈ R, (∀ x, f x ∈ U x) ∧ ∀ u : S, u ≠ t → (δ u).r (f u.val) (a u))
    (i j k : S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    BlockCentral (ops i.val) (U i.val) ((strong i.val).closed (hw i.val)) (δ i) := by
  obtain ⟨T,trace⟩ := bridgesOfMinimalPins hw sp R closed onto U strong S δ a div dead repair ij
  obtain ⟨f,hf,fu,exceptI⟩ := repair i
  obtain ⟨g,hg,_,exceptK⟩ := repair k
  have off : ¬ (δ i).r (f i.val) (a i) := by
    intro same
    exact dead ⟨f,hf,fu,fun t => by
      by_cases e : t = i
      · exact e ▸ same
      · exact exceptI t e⟩
  intro a₀ a₁ b₀ b₁ square eq
  exact centralOfBranchingBridge ((strong i.val).closed (hw i.val)) (div i) (div j).irreducible T
    ((trace _ _).mpr ⟨f,hf,(δ i).refl _,exceptI j ij.symm⟩)
    ((trace _ _).mpr ⟨g,hg,exceptK i ik,exceptK j jk⟩) off square eq

end
end Question13.Geometry.LinearDescent.Fibres
