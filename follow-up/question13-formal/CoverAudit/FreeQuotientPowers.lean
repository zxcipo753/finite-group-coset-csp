import CoverAudit.DivisorFullRows

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A I : Type} {s : ℕ} {v : (Fin s → A) → A}

def powerOp (v : (Fin s → A) → A) (a : Fin s → (I → A)) (i : I) := v (fun j => a j i)

def box (I : Type) (K : Set A) : Set (I → A) := {f | ∀ i, f i ∈ K}

theorem boxClosed {K : Set A} (closed : Closed v K) : Closed (powerOp (I := I) v) (box I K) :=
  fun _ h i => closed _ (fun j => h j i)

theorem powerWNU (hw : WNU v) : WNU (powerOp (I := I) v) := by
  classical
  refine ⟨hw.1,fun a => funext (fun i => hw.2.1 (a i)),?_⟩
  intro a b j k
  funext i
  have eq (l : Fin s) :
      (fun t => Function.update (fun _ : Fin s => a) l b t i) =
        Function.update (fun _ => a i) l (b i) := by
    funext t; by_cases h : t = l <;> simp [h]
  exact (congrArg v (eq j)).trans ((hw.2.2 _ _ j k).trans (congrArg v (eq k)).symm)

/-- Restrict a nonempty unary cut to each coordinate line through one
of its points. Every such line is full, so the whole finite power is full. -/
theorem freePower [Finite I] {K : Set A} (hw : WNU v) (closed : Closed v K) (free : Free v K) :
    Free (powerOp (I := I) v) (box I K) := by
  classical
  let _ := Fintype.ofFinite I
  intro V ne cut
  apply Set.Subset.antisymm cut.le
  intro b hb
  obtain ⟨a,ha⟩ := ne
  have move (f : I → A) (hf : f ∈ V) (j : I) (x : A) (hx : x ∈ K) :
      Function.update f j x ∈ V := by
    let line := Function.update f j
    have hom (a : Fin s → A) : line (v a) = powerOp v (fun t => line (a t)) := by
      funext i
      by_cases eq : i = j
      · simp [line,powerOp,eq]
      · simp [line,powerOp,eq,hw.2.1]
    have on (z : A) (hz : z ∈ K) : line z ∈ box I K := by
      intro i
      by_cases eq : i = j
      · simpa [line,eq] using hz
      · simpa [line,Function.update_apply,eq] using cut.le hf i
    have sectionCut := UnaryStep.filter closed line hom on cut
    have live : (f j) ∈ {z | z ∈ K ∧ line z ∈ V} :=
      ⟨cut.le hf j,by simpa [line] using hf⟩
    have all := free _ ⟨f j,live⟩ sectionCut
    exact (show x ∈ {z | z ∈ K ∧ line z ∈ V} from all.symm ▸ hx).2
  have replace (T : Finset I) : (fun i => if i ∈ T then b i else a i) ∈ V := by
    induction T using Finset.induction_on with
    | empty => simpa using ha
    | @insert j T absent ih =>
      have e : (fun i => if i ∈ insert j T then b i else a i) =
          Function.update (fun i => if i ∈ T then b i else a i) j (b j) := by
        funext i
        by_cases eq : i = j <;> simp [eq]
      rw [e]; exact move _ ih j (b j) (hb j)
  simpa using replace Finset.univ

end
end Question13.Geometry.LinearDescent.Fibres

