import CoverAudit.LinkedMarkedIntersection
import CoverAudit.DivisorRowAlgebra
import CoverAudit.MarkedDividingTrial

/-! A completed corner in a marked dividing box can be replaced by a
genuine row in the same box. The three corner witnesses themselves may
be outside every predecessor restriction. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction CriticalRectangles
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

theorem markedCornerRows [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (w i))
    (sp : ∀ i, Special.IsSpecial (w i)) (R : Set (Assign D)) (closed : GloballyClosed w R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) {U : Restriction D} (strong : ∀ i, Strong (w i) (U i))
    (base : ∃ t ∈ R, Inside U t) (L : Set I) {a t : Assign D} (corner : t ∈ corners R L)
    (inside : Inside (divisorBox w U a) t) : ∃ r ∈ R, Inside (divisorBox w U a) r := by
  classical
  by_cases empty : IsEmpty I
  · obtain ⟨r,hr,_⟩ := base
    exact ⟨r,hr,fun j => (empty.false j).elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  let E := ↥R
  let op := DivisorRows.operation closed
  let f := DivisorRows.port (R := R)
  have hom (i : I) : OpHom (f i) op (w i) := DivisorRows.portHom closed i
  have sur (i : I) : Function.Surjective (f i) := DivisorRows.portOnto onto i
  obtain ⟨wn,spec⟩ := DivisorRows.laws closed hw sp i₀
  let K (S : Set I) : Congruence op := {
    r x y := ∀ i ∈ S, f i x = f i y
    iseqv := ⟨fun _ _ _ => rfl,fun h i m => (h i m).symm,fun h k i m => (h i m).trans (k i m)⟩
    stable := fun h i m => congrArg (w i) (funext fun j => h j i m) }
  let B (S : Set I) : Set E := {e | ∀ i ∈ S, f i e ∈ U i}
  let F (S : Set I) : Set (Congruence op) := {θ | ∃ i ∈ S, ∃ δ : Congruence (w i),
    Divides (w i) (U i) δ ∧ θ = pullCongr (hom i) δ}
  obtain ⟨r,rr,ru⟩ := base
  let z : E := ⟨r,rr⟩
  have bz (S : Set I) : z ∈ B S := fun i _ => ru i
  have history (S : Set I) : KernelHistory (K S) (B S) := by
    let T (j : ↥S) := f j.val ⁻¹' U j.val
    have eq : (⋂ j, T j) = B S := by
      ext e
      exact ⟨fun h i hi => Set.mem_iInter.mp h ⟨i,hi⟩,fun h => Set.mem_iInter.mpr (fun j => h j.val j.property)⟩
    apply eq ▸ KernelHistory.finiteIntersection wn spec T _ (show (⋂ j, T j).Nonempty from ⟨z,eq.symm ▸ bz S⟩)
    intro j
    obtain ⟨M,p,ref⟩ := kernelHistory (hom j.val) (sur j.val) wn (hw j.val) (strong j.val)
    exact ⟨M,p,fun {x y} h e he => ref e he _ _ (h j.val j.property)⟩
  have div (S : Set I) (θ : Congruence op) (hθ : θ ∈ F S) :
      Divides op (B S) θ ∧ (K S).toSetoid ≤ θ.toSetoid := by
    obtain ⟨i,hi,δ,d,rfl⟩ := hθ
    refine ⟨dividesOnStrongSubset wn spec ((strong i).preimage (hom i) (sur i) wn (hw i))
      (history S).strong (fun _ h => h i hi) ⟨z,bz S⟩
      (d.preimage (hom i) (sur i) wn ((strong i).closed (hw i))),?_⟩
    intro x y h
    change δ.r (f i x) (f i y)
    rw [show f i x = f i y from h i hi]
  obtain ⟨left,hl,middle,hm,right,hr,onL,offL⟩ := corner
  let x : E := ⟨right,hr⟩
  let y : E := ⟨left,hl⟩
  let m : E := ⟨middle,hm⟩
  have px (i) (hi : i ∈ L) : f i x = t i := (onL i hi).2.symm
  have py (i) (hi : i ∈ Lᶜ) : f i y = t i := (offL i hi).2.symm
  have linked : JoinedByKernels (K L) (K Lᶜ) x y := by
    intro θ k n
    exact θ.trans (n (show (K Lᶜ).r x m from fun i hi => (offL i hi).1.symm))
      (k (show (K L).r m y from fun i hi => (onL i hi).1.symm))
  obtain ⟨u,ul,ur⟩ := linkedMarkedIntersection wn spec (history L) (history Lᶜ)
    (show x ∈ B L from fun i hi => (px i hi).symm ▸ (inside i).1)
    (show y ∈ B Lᶜ from fun i hi => (py i hi).symm ▸ (inside i).1)
    linked ⟨z,bz L,bz Lᶜ⟩ (F L) (F Lᶜ) (div L) (div Lᶜ)
  have read (S : Set I) (p : E) (ports : ∀ i ∈ S, f i p = t i)
      (marked : u ∈ markedClass (B S) (F S) p) (i) (hi : i ∈ S) : f i u ∈ divisorBox w U a i := by
    refine ⟨marked.1 i hi,fun δ d => ?_⟩
    have eq : δ.r (f i u) (f i p) := marked.2 (pullCongr (hom i) δ) ⟨i,hi,δ,d,rfl⟩
    exact δ.trans eq ((ports i hi).symm ▸ (inside i).2 δ d)
  exact ⟨u.val,u.property,fun i => by
    by_cases hi : i ∈ L
    · exact read L x px ul i hi
    · exact read Lᶜ y py ur i hi⟩

end
end Question13.Geometry.LinearDescent.Fibres
