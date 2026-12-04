import CoverAudit.CentralRootAlternatives
import CoverAudit.RootCharacterMarginals

/-! A mass-one integral combination of a heap-closed solution profile is
itself a realized profile. One common class marginal therefore determines
a single feasible pinned root class, independently of the expansion. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
open scoped BigOperators
noncomputable section

theorem integralOfPushforward {E K G : Type} [AddCommGroup G] (μ : E →₀ ℤ) (q : E → K) (h : K → G) :
    (μ.mapDomain q).sum (fun k n => n • h k) = μ.sum (fun e n => n • h (q e)) :=
  Finsupp.sum_mapDomain_index (h := fun k (n : ℤ) => n • h k)
    (fun _ => zero_zsmul _) (fun k i j => add_zsmul (h k) i j)

theorem signedBarycentre {E G : Type} [AddCommGroup G] (μ : E →₀ ℤ) (unit : mass μ = Finsupp.single () 1)
    (f : E → G) (heap : ∀ x ∈ Set.range f, ∀ y ∈ Set.range f, ∀ z ∈ Set.range f, x-y+z ∈ Set.range f) :
    μ.sum (fun e n => n • f e) ∈ Set.range f := by
  classical
  have existsE : Nonempty E := by
    by_contra none
    have empty : μ = 0 := Finsupp.ext (fun e => (none ⟨e⟩).elim)
    have bad := DFunLike.congr_fun unit ()
    simp [empty,mass] at bad
  let o := f (Classical.choice existsE)
  have inside : o ∈ Set.range f := Set.mem_range_self _
  let H : AddSubgroup G := {
    carrier := {x | x+o ∈ Set.range f}
    zero_mem' := by simpa using inside
    add_mem' := fun {x y} hx hy => by
      have h := heap (x+o) hx o inside (y+o) hy
      rwa [show (x+o)-o+(y+o) = x+y+o by abel] at h
    neg_mem' := fun {x} hx => by
      have h := heap o inside (x+o) hx o inside
      rwa [show o-(x+o)+o = -x+o by abel] at h }
  have shifts (e : E) : f e-o ∈ H := show f e-o+o ∈ Set.range f by simp
  have total : μ.sum (fun e n => n • (f e-o)) ∈ H :=
    H.sum_mem (fun e _ => H.zsmul_mem (shifts e) _)
  have constant : μ.sum (fun _ n => n • o) = o := by
    rw [← integralOfPushforward μ (fun _ => ()) (fun _ => o)]
    change (mass μ).sum (fun _ n => n • o) = o
    rw [unit]
    simp
  have decomp : μ.sum (fun e n => n • (f e-o)) = μ.sum (fun e n => n • f e) - o := by
    calc
      _ = μ.sum (fun e n => n • f e) - μ.sum (fun _ n => n • o) := by
        simp only [Finsupp.sum,smul_sub,Finset.sum_sub_distrib]
      _ = _ := congrArg (μ.sum (fun e n => n • f e) - ·) constant
  rw [decomp] at total
  simpa using (show μ.sum (fun e n => n • f e) - o + o ∈ Set.range f from total)

variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

abbrev RootClasses (δ : Congruence (w z)) (U : Restriction D) :=
  Quotient (Setoid.comap (Subtype.val : U z → D z) δ.toSetoid)

abbrev RestrictedSolutions {Y : Type} (p : Y → X) (J : Instance Y (D ∘ p)) (U : Restriction D) :=
  {f : Assign (D ∘ p) // f ∈ J.Sol ∧ ∀ y, f y ∈ U (p y)}

def CommonRootMarginal {Y : Type} (p : Y → X) (J : Instance Y (D ∘ p)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) (ν : RootClasses δ U →₀ ℤ) : Prop :=
  ∃ μ : RestrictedSolutions p J U →₀ ℤ, mass μ = Finsupp.single () 1 ∧ ∀ (y : Y) (e : p y = z),
    μ.mapDomain (fun f => rootBlockClass δ U (rootEntry e (f.property.2 y))) = ν

theorem rootClassOfMarginal (hw : WNU (w z)) (sp : Special.IsSpecial (w z))
    (cl : ∀ x, Closed (w x) (U x)) (cen : BlockCentral (w z) (U z) (cl z) δ)
    (live : (U z).Nonempty) (ν : RootClasses δ U →₀ ℤ) :
    ∃ b ∈ U z, ∀ {Y : Type} (p : Y → X) (J : Instance Y (D ∘ p)),
      Preserves J (fun y => w (p y)) → CommonRootMarginal p J U z δ ν →
      TrialSol J (fun y => inClass z δ.toSetoid U b (p y)) := by
  classical
  let o : U z := ⟨live.choose,live.choose_spec⟩
  obtain ⟨G,group,π,sur,_,ker,add⟩ := blockAdditiveCoordinates (cl z) hw sp δ cen o
  let see : RootClasses δ U → G := Quotient.lift π (fun a b h => (ker a b).mp h)
  let v := ν.sum (fun q n => n • see q)
  obtain ⟨b,atB⟩ := sur v
  refine ⟨b.val,b.property,?_⟩
  intro Y p J poly common
  obtain ⟨μ,norm,same⟩ := common
  let I := {y : Y // p y = z}
  let E := RestrictedSolutions p J U
  let read (f : E) (i : I) := π (rootEntry i.property (f.property.2 i.val))
  have stable (a : Fin s → I → G) (h : ∀ n, a n ∈ Set.range read) : ∑ n, a n ∈ Set.range read := by
    choose f tag using h
    let g (y : Y) := w (p y) (fun n => (f n).val y)
    have good : g ∈ J.Sol := fun c => poly c (fun n => proj _ (f n).val) (fun n => (f n).property.1 c)
    have within (y : Y) : g y ∈ U (p y) := cl _ _ (fun n => (f n).property.2 y)
    refine ⟨⟨g,good,within⟩,funext (fun i => ?_)⟩
    have mix {x : X} (e : x = z) (u : Fin s → D x) (h : ∀ n, u n ∈ U x) :
        rootEntry e (cl x u h) = blockOp (U z) (cl z) (fun n => rootEntry e (h n)) := by cases e; rfl
    change π (rootEntry i.property (within i.val)) = (∑ n, a n) i
    rw [mix i.property (fun n => (f n).val i.val) (fun n => (f n).property.2 i.val),add,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun n _ => congrFun (tag n) i)
  have exp (a : G) : s • a = a := by
    obtain ⟨u,rfl⟩ := sur a
    have idem : blockOp (U z) (cl z) (fun _ => u) = u := Subtype.ext (hw.2.1 u.val)
    simpa only [idem,Finset.sum_const,Finset.card_univ,Fintype.card_fin] using (add (fun _ => u)).symm
  obtain ⟨g,eq⟩ := signedBarycentre μ norm read (fun x hx y hy t ht =>
    heapOfIdempotentSum (by have := hw.1; omega) (fun a : I → G => funext (fun i => exp (a i))) _ stable hx hy ht)
  refine ⟨g.val,g.property.1,fun y => ⟨g.property.2 y,fun e => ?_⟩⟩
  let i : I := ⟨y,e⟩
  let obs (f : E) := rootBlockClass δ U (rootEntry e (f.property.2 y))
  have val : read g i = v := calc
    _ = (μ.sum (fun f n => n • read f)) i := congrFun eq i
    _ = μ.sum (fun f n => n • see (obs f)) := by simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply]; rfl
    _ = (μ.mapDomain obs).sum (fun k n => n • see k) := (integralOfPushforward μ obs see).symm
    _ = v := congrArg (fun m : RootClasses δ U →₀ ℤ => m.sum (fun k n => n • see k)) (same y e)
  have rel := (ker b (rootEntry e (g.property.2 y))).mpr (atB.trans val.symm)
  cases e
  exact rel

end
end Question13.Geometry.LinearDescent.Fibres
