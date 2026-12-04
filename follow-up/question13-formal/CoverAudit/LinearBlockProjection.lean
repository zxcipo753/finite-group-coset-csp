import CoverAudit.BlockAbsorption
import CoverAudit.CriticalAbsorption

/-! A nonempty absorbing restriction meets every previously accessible fork
class in the same linear block. The difference relation is only used
within individual blocks and can have different dimensions on them. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A E : Type} {s m : ℕ} {w : (Fin s → A) → A}

structure DifferenceLayer (w : (Fin s → A) → A) where
  lower : Congruence w
  upper : Congruence w
  le : lower.toSetoid ≤ upper.toSetoid
  diff : A → A → A → A → Prop
  stable : ∀ a b c d : Fin s → A, (∀ j, diff (a j) (b j) (c j) (d j)) →
    diff (w a) (w b) (w c) (w d)
  diagonals : ∀ a b, upper.r a b → diff a a b b
  identical : ∀ a b, upper.r a b → diff a b a b
  detects : ∀ {a b c d}, diff a b c d → (lower.r a b ↔ lower.r c d)

/-- Build the structural input from the compatible four-place relation in
Zhuk's linear-congruence definition. Each upper class uses its own group. -/
def DifferenceLayer.ofCharts (δ ν : Congruence w) (le : δ.toSetoid ≤ ν.toSetoid)
    (F : A → A → A → A → Prop)
    (stable : ∀ a b c d : Fin s → A, (∀ j, F (a j) (b j) (c j) (d j)) → F (w a) (w b) (w c) (w d))
    (G : A → Type) [∀ r, AddCommGroup (G r)] (label : ∀ r, A → G r)
    (eqClass : ∀ r a b, ν.r r a → ν.r r b → (δ.r a b ↔ label r a = label r b))
    (chart : ∀ r a b c d, ν.r r a → ν.r r b → ν.r r c → ν.r r d →
      (F a b c d ↔ label r a - label r b = label r c - label r d)) : DifferenceLayer w where
  lower := δ
  upper := ν
  le := le
  diff a b c d := ν.r a b ∧ ν.r a c ∧ ν.r a d ∧ F a b c d
  stable a b c d h := ⟨ν.stable (fun j => (h j).1),ν.stable (fun j => (h j).2.1),
    ν.stable (fun j => (h j).2.2.1),stable a b c d (fun j => (h j).2.2.2)⟩
  diagonals a b ab := ⟨ν.refl _,ab,ab,(chart a a a b b (ν.refl _) (ν.refl _) ab ab).mpr (by simp)⟩
  identical a b ab := ⟨ab,ν.refl _,ab,(chart a a b a b (ν.refl _) ab (ν.refl _) ab).mpr rfl⟩
  detects := by
    rintro a b c d ⟨ab,ac,ad,row⟩
    have eq := (chart a a b c d (ν.refl _) ab ac ad).mp row
    rw [eqClass a a b (ν.refl _) ab,eqClass a c d ac ad,← sub_eq_zero,eq,sub_eq_zero]

theorem evalMap {v : (Fin s → E) → E} (f : E → A)
    (hom : ∀ a, f (v a) = w (fun i => f (a i))) {I : Type} (t : WTerm s I) (a : I → E) :
    f (t.eval v a) = t.eval w (fun j => f (a j)) := by
  induction t with
  | var => rfl
  | node args ih => exact (hom _).trans (congrArg w (funext ih))

theorem evalClosed {I : Type} (t : WTerm s I) {B : Set A}
    (closed : ∀ u, (∀ j, u j ∈ B) → w u ∈ B) {a : I → A} (h : ∀ j, a j ∈ B) :
    t.eval w a ∈ B := by
  induction t with
  | var j => exact h j
  | node args ih => exact closed _ ih

private theorem sameConstant {I : Type} (t : WTerm s I) (hw : WNU w) (b : A) :
    t.eval w (fun _ => b) = b := by
  induction t with
  | var => rfl
  | node args ih => exact (congrArg w (funext ih)).trans (hw.2.1 b)

theorem DifferenceLayer.meetsClass (L : DifferenceLayer w) (hw : WNU w) (sp : Special.IsSpecial w)
    {S T : Set A} (sub : T ⊆ S) (closed : ∀ a, (∀ j, a j ∈ T) → w a ∈ T)
    (word : WTerm s (Fin m)) (absorb : UnaryAbsorbs w word T S)
    {r : A} (hr : r ∈ S) (hit : ∃ a ∈ T, L.upper.r r a) :
    ∃ a ∈ T, L.lower.r a r := by
  let B := {a | L.upper.r r a}
  have base : r ∈ B := L.upper.refl r
  have bc (a : Fin s → A) (h : ∀ j, a j ∈ B) : w a ∈ B := by
    show L.upper.r r (w a)
    conv_lhs => rw [← hw.2.1 r]
    exact L.upper.stable h
  let side (V : Set A) : Set (A × A) := {p | p.1 ∈ V ∧ p.2 = r}
  have small : PairClosed w (side T) := by
    intro a b h
    exact ⟨closed a (fun j => (h j).1),(congrArg w (funext fun j => (h j).2)).trans (hw.2.1 r)⟩
  have one : AbsorbingTerm word w (side S) (side T) := by
    intro p hp j rest
    exact ⟨absorb _ (fun n => (hp n).1) j (fun n ne => (rest n ne).1),
      (congrArg (word.eval w) (funext fun n => (hp n).2)).trans (sameConstant word hw r)⟩
  obtain ⟨a,ha,hra⟩ := hit
  obtain ⟨u,v,_,_,h,eq⟩ := meetsForkInBlock (δ := L.lower) hw sp B bc L.diff L.stable
    (fun a ha b hb => L.diagonals a b (L.upper.trans (L.upper.symm ha) hb))
    L.detects (R := side S) (S := side T) (fun _ h => ⟨sub h.1,h.2⟩) small
    ⟨r,base,hr,rfl⟩ ⟨a,hra,r,base,ha,rfl⟩ word one
    (fun a ha b hb => ⟨a,ha,b,hb,L.identical a b (L.upper.trans (L.upper.symm ha) hb)⟩)
  exact ⟨u,h.1,h.2 ▸ eq⟩

/-- The returned point is a member of the small relation itself. Its
other coordinates and all correlations in that relation are retained. -/
theorem DifferenceLayer.project (L : DifferenceLayer w) (hw : WNU w) (sp : Special.IsSpecial w)
    {v : (Fin s → E) → E} (f : E → A) (hom : ∀ a, f (v a) = w (fun i => f (a i)))
    {R T : Set E} (sub : T ⊆ R) (closed : ∀ a, (∀ j, a j ∈ T) → v a ∈ T)
    (word : WTerm s (Fin m)) (absorb : UnaryAbsorbs v word T R)
    {big : E} (large : big ∈ R) (small : ∃ e ∈ T, L.upper.r (f big) (f e)) :
    ∃ e ∈ T, L.lower.r (f e) (f big) := by
  classical
  have step : UnaryAbsorbs w word (f '' T) (f '' R) := by
    intro a h j rest
    have images (i : Fin m) : a i ∈ f '' (if i = j then R else T) := by
      by_cases same : i = j
      · simpa [same] using h i
      · simpa [same] using rest i same
    choose e he eq using images
    have bigE (i : Fin m) : e i ∈ R := by
      by_cases same : i = j
      · simpa [same] using he i
      · exact sub (by simpa [same] using he i)
    have ok := absorb e bigE j (fun i ne => by simpa [ne] using he i)
    exact ⟨_,ok,(evalMap f hom word e).trans (congrArg (word.eval w) (funext eq))⟩
  obtain ⟨v,hv,rel⟩ := L.meetsClass hw sp (Set.image_mono sub) (fun a h => by
    choose e he eq using h
    exact ⟨_,closed e he,(hom e).trans (congrArg w (funext eq))⟩) word step
    (Set.mem_image_of_mem f large) (by
      obtain ⟨e,h,eq⟩ := small
      exact ⟨_,Set.mem_image_of_mem f h,eq⟩)
  obtain ⟨e,h,rfl⟩ := hv
  exact ⟨e,h,rel⟩

end
end Question13.Geometry.LinearDescent

