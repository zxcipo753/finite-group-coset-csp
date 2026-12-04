import OuterInduction
import Mathlib.Data.Finite.Sigma

/-! Reduce the uniform catalogue term to the usual single-algebra
finite Mal'tsev-to-WNU term theorem. Empty sorts are handled separately so a
zero factor cannot erase the other coordinates of the product. -/
namespace Question13.Induction
open Central Relational
noncomputable section

def FiniteMalcevTermTheorem : Prop :=
  ∀ (A : Type) [Finite A] (m : A → A → A → A),
    (∀ a b, m a a b = b) → (∀ a b, m a b b = a) →
    ∃ s, ∃ t : Term (Fin s), WNU (t.eval m)

theorem termMap {A B V : Type} (m : A → A → A → A) (d : B → B → B → B) (f : A → B)
    (hm : ∀ a b c, f (m a b c) = d (f a) (f b) (f c)) (a : V → A) (t : Term V) :
    f (t.eval m a) = t.eval d (f ∘ a) := by
  induction t with
  | var => rfl
  | node a b c ha hb hc => simp only [Term.eval,hm,ha,hb,hc]

theorem imageWNU {A B : Type} {s : ℕ} (u : (Fin s → A) → A) (v : (Fin s → B) → B)
    (f : A → B) (onto : Function.Surjective f) (hf : ∀ a, f (u a) = v (f ∘ a))
    (hw : WNU u) : WNU v := by
  refine ⟨hw.1,?_,?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := onto a
    exact (hf (fun _ => b)).symm.trans (congrArg f (hw.2.1 b))
  · intro a b i j
    obtain ⟨a,rfl⟩ := onto a
    obtain ⟨b,rfl⟩ := onto b
    have eq (i : Fin s) : f ∘ Function.update (fun _ : Fin s => a) i b =
        Function.update (fun _ => f a) i (f b) := by
      funext j
      by_cases e : j = i <;> simp [Function.comp_apply,Function.update_apply,e]
    rw [← eq,← eq,← hf,← hf,hw.2.2 a b i j]

def Types (n : ℕ) := (k : Fin n) × {m : Fin (k.1+1) → Fin (k.1+1) → Fin (k.1+1) → Fin (k.1+1) //
  (∀ a b, m a a b = b) ∧ ∀ a b, m a b b = a}
abbrev sort {n : ℕ} (i : Types n) := Fin (i.1.1+1)
abbrev Catalogue (n : ℕ) := (i : Types n) → sort i

theorem commonTerms_of_finiteMalcev (standard : FiniteMalcevTermTheorem) : CommonTerms := by
  classical
  intro n
  letI : Fintype (Types n) := by unfold Types; infer_instance
  let op (u v z : Catalogue n) : Catalogue n := fun i => i.2.1 (u i) (v i) (z i)
  obtain ⟨s,t,law⟩ := standard (Catalogue n) op
    (fun u v => funext fun i => i.2.2.1 (u i) (v i))
    (fun u v => funext fun i => i.2.2.2 (u i) (v i))
  refine ⟨s,t,?_⟩
  intro A _ m bound left right
  rcases isEmpty_or_nonempty A with empty | ne
  · exact ⟨law.1,fun a => empty.false a |>.elim,fun a => empty.false a |>.elim⟩
  · letI := ne
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := A)).ne'
    let e : A ≃ Fin (k+1) := (Finite.equivFin A).trans (finCongr hk)
    let d (a b c : Fin (k+1)) := e (m (e.symm a) (e.symm b) (e.symm c))
    let i : Types n := ⟨⟨k,by omega⟩,d,fun a b => by simp [d,left],fun a b => by simp [d,right]⟩
    let f (v : Catalogue n) := e.symm (v i)
    have onto : Function.Surjective f := by
      intro a
      exact ⟨Function.update (fun j : Types n => (0 : sort j)) i (e a),by simp [f]⟩
    have hom (a b c : Catalogue n) : f (op a b c) = m (f a) (f b) (f c) := by
      change e.symm (e _) = _
      exact e.symm_apply_apply _
    exact imageWNU _ _ f onto (fun a => termMap _ _ f hom a t) law

theorem question13_of_finite_algebra_inputs (groups : GroupInterface.DecisionStatement)
    (standard : FiniteMalcevTermTheorem) (reduce : StructuralAlternatives) : Question13Statement :=
  question13_of_structural_inputs groups (commonTerms_of_finiteMalcev standard) reduce

end
end Question13.Induction
