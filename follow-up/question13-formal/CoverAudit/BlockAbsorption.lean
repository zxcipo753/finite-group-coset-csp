import CoverAudit.AbsorbingTrace

/-! The ordinary linear fork in the smaller-domain alternative provides
a difference bridge on each individual block. The zero-defect argument
works in one such block whenever both split witnesses land in it. -/
namespace Question13.Descent.AbsorbingTrace
open Relational Special
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def blockOp (B : Set A) (cl : ∀ u, (∀ i, u i ∈ B) → w u ∈ B) (a : Fin s → B) : B :=
  ⟨w (fun i => a i),cl _ (fun i => (a i).2)⟩

private theorem updateVal {B : Set A} (a b : B) (i : Fin s) :
    (fun j => (Function.update (fun _ => a) i b j).1) = Function.update (fun _ => (a : A)) i (b : A) := by
  funext j; by_cases eq : j = i <;> simp [Function.update,eq]

private theorem exceptVal {B : Set A} (a b : B) (i : Fin s) :
    (fun j => (exceptAt a b i j).1) = exceptAt (a : A) (b : A) i := by
  funext j; by_cases eq : j = i <;> simp [exceptAt,eq]

private theorem blockWNU {B : Set A} (cl : ∀ u, (∀ i, u i ∈ B) → w u ∈ B)
    (hw : WNU w) : WNU (blockOp B cl) := by
  refine ⟨hw.1,fun a => Subtype.ext (hw.2.1 a.1),fun a b i j => Subtype.ext ?_⟩
  exact (congrArg w (updateVal a b i)).trans ((hw.2.2 a.1 b.1 i j).trans (congrArg w (updateVal a b j)).symm)

private theorem blockSpecial {B : Set A} (cl : ∀ u, (∀ i, u i ∈ B) → w u ∈ B)
    (sp : IsSpecial w) : IsSpecial (blockOp B cl) := by
  intro a b i
  apply Subtype.ext
  let e := blockOp B cl (exceptAt a b i)
  have h : (e : A) = w (exceptAt a.1 b.1 i) := congrArg w (exceptVal a b i)
  exact (congrArg w (exceptVal a e i)).trans
    ((congrArg (fun v => w (exceptAt a.1 v i)) h).trans ((sp a.1 b.1 i).trans h.symm))

private theorem blockEval {B : Set A} (cl : ∀ u, (∀ i, u i ∈ B) → w u ∈ B)
    {I : Type} (t : WTerm s I) (a : I → B) :
    (t.eval (blockOp B cl) a).1 = t.eval w (fun i => (a i).1) := by
  induction t with
  | var => rfl
  | node arg ih => exact congrArg w (funext ih)

/-- A bridge with all diagonal comparisons on a single compatible block
suffices there. The absorption term is still the term on the original
algebra, and the conclusion concerns its original binary relation. -/
theorem meetsForkInBlock {δ : Congruence w} (hw : WNU w) (sp : IsSpecial w)
    (B : Set A) (cl : ∀ u, (∀ i, u i ∈ B) → w u ∈ B) (F : A → A → A → A → Prop)
    (stable : ∀ a b c d : Fin s → A, (∀ i, F (a i) (b i) (c i) (d i)) → F (w a) (w b) (w c) (w d))
    (trace : ∀ a ∈ B, ∀ b ∈ B, F a a b b)
    (reflects : ∀ {a b c d}, F a b c d → (δ.r a b ↔ δ.r c d))
    {R S : Set (A × A)} (sub : S ⊆ R) (closed : PairClosed w S)
    (diag : ∃ z ∈ B, (z,z) ∈ R)
    (edge : ∃ b ∈ B, ∃ e ∈ B, (b,e) ∈ S)
    {m : ℕ} (t : WTerm s (Fin m)) (absorb : AbsorbingTerm t w R S)
    (anchor : ∀ a ∈ B, ∀ b ∈ B, ∃ u ∈ B, ∃ v ∈ B, F a b u v) :
    ∃ u v, u ∈ B ∧ v ∈ B ∧ (u,v) ∈ S ∧ δ.r u v := by
  let v := blockOp B cl
  let d : Congruence v := {
    toSetoid := Setoid.comap Subtype.val δ.toSetoid
    stable := fun h => δ.stable h }
  let n : Congruence v := {toSetoid := ⊤,stable := fun _ => trivial}
  let T : FullTrace v d := {
    rel := fun a b c e => F a.1 b.1 c.1 e.1
    closed := fun a b c e hit => stable _ _ _ _ hit
    trace := fun a b => trace a.1 a.2 b.1 b.2
    reflects := fun h => reflects h }
  have cent : CentralMod v n.toSetoid d.toSetoid := T.centralMod n (fun {a b} _ => by
    obtain ⟨u,hu,e,he,h⟩ := anchor a.1 a.2 b.1 b.2
    exact ⟨⟨u,hu⟩,⟨e,he⟩,h⟩)
  let restrict (L : Set (A × A)) : Set (B × B) := {p | (p.1.1,p.2.1) ∈ L}
  obtain ⟨z,hz,zz⟩ := diag
  obtain ⟨b,hb,e,he,be⟩ := edge
  have absorbs : AbsorbingTerm t v (restrict R) (restrict S) := by
    intro a large j small
    have h := absorb (fun i => ((a i).1.1,(a i).2.1)) large j small
    exact (congrArg₂ (fun u v => (u,v) ∈ S) (blockEval cl t (fun i => (a i).1))
      (blockEval cl t (fun i => (a i).2))).mpr h
  obtain ⟨u,e,h,rel⟩ := meetsFork (δ := d) (ν := n) (blockWNU cl hw) (blockSpecial cl sp)
    cent (R := restrict R) (S := restrict S) (fun _ h => sub h) (fun a b h => closed _ _ h)
    ⟨⟨z,hz⟩,zz⟩ ⟨⟨b,hb⟩,⟨e,he⟩,be,trivial⟩ t absorbs
  exact ⟨u.1,e.1,u.2,e.2,h,rel⟩
end
end Question13.Descent.AbsorbingTrace
