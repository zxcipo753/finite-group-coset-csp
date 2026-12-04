import CoverAudit.DivisorBlockCentral

/-! A bridge with a noncentral dividing domain on its left induces an
actual surjective homomorphism from the right quotient to the left.
When both domains are noncentral the quotient map is an isomorphism. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

theorem quotientMapOfBridge {U : Set A} (cl : Closed w U) {δ : Congruence w} (d : Divides w U δ)
    (nc : ¬ BlockCentral w U cl δ) {γ : Congruence v} (ir : IrreducibleFork γ) (T : Bridge δ γ) :
    ∃ f : Quotient γ.toSetoid → Quotient δ.toSetoid, Function.Surjective f ∧
      OpHom f (classOperation γ) (classOperation δ) ∧ ∀ a b, T.trace a b ↔ f (classMap γ b) = classMap δ a := by
  classical
  let left (b : B) := (T.rightDiag b).choose
  have trace (b : B) : T.trace (left b) b := (T.rightDiag b).choose_spec
  have unique {a a' : A} {b : B} (l : T.trace a b) (r : T.trace a' b) : δ.r a a' := by
    by_contra off
    exact nc (fun sq eq => centralOfBranchingBridge cl d ir T l r off sq eq)
  let f (q : Quotient γ.toSetoid) := classMap δ (left q.out)
  have read (a : A) (b : B) : T.trace a b ↔ f (classMap γ b) = classMap δ a := by
    let y := (classMap γ b).out
    have yb : γ.r y b := Quotient.exact (Quotient.out_eq (classMap γ b))
    have edge : T.trace (left y) b := T.changeR (trace y) yb yb
    exact ⟨fun e => Quotient.sound (unique edge e),fun e =>
      T.changeL edge (Quotient.exact (show classMap δ (left y) = classMap δ a from e))
        (Quotient.exact (show classMap δ (left y) = classMap δ a from e))⟩
  refine ⟨f,?_,?_,read⟩
  · intro q
    obtain ⟨b,h⟩ := T.leftDiag q.out
    exact ⟨classMap γ b,((read _ _).mp h).trans (Quotient.out_eq q)⟩
  · intro u
    let b (j : Fin s) := (u j).out
    let a (j : Fin s) := left (b j)
    have h : T.trace (w a) (v b) := T.op a a b b (fun j => trace (b j))
    exact ((read _ _).mp h).trans (classMap_op δ a)

theorem quotientIsoOfBridge {U : Set A} {V : Set B} (cl : Closed w U) (cv : Closed v V)
    {δ : Congruence w} {γ : Congruence v} (d : Divides w U δ) (g : Divides v V γ)
    (nc : ¬ BlockCentral w U cl δ) (ng : ¬ BlockCentral v V cv γ) (T : Bridge δ γ) :
    ∃ e : Quotient δ.toSetoid ≃ Quotient γ.toSetoid, OpHom e (classOperation δ) (classOperation γ) ∧
      ∀ a b, T.trace a b ↔ e (classMap δ a) = classMap γ b := by
  obtain ⟨f,_,_,back⟩ := quotientMapOfBridge cl d nc g.irreducible T
  obtain ⟨g,onto,hom,forward⟩ := quotientMapOfBridge cv g ng d.irreducible T.flip
  have inv (q : Quotient δ.toSetoid) : f (g q) = q := by
    obtain ⟨b,h⟩ := T.leftDiag q.out
    have atQ : g q = classMap γ b := by simpa only [classMap,Quotient.out_eq] using (forward _ _).mp h
    exact (congrArg f atQ).trans (((back _ _).mp h).trans (Quotient.out_eq q))
  exact ⟨Equiv.ofBijective g ⟨Function.LeftInverse.injective inv,onto⟩,hom,fun a b => forward b a⟩

end
end Question13.Geometry.LinearDescent.Fibres
