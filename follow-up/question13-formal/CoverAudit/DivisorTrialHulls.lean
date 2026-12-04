import CoverAudit.MarkedDivisorRowSupport
import CoverAudit.ClassFamily

/-! On a free, one-consistent strong predecessor, every nonempty root
projection of a marked dividing trial is itself an intersection of ambient
dividing classes. The same statement holds for the greatest one-consistent
reduction computed by all trees. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D}
  {U V : Restriction D}

private theorem markedIntersection {A : Type} {v : (Fin s → A) → A} {S B C : Set A} {a : A}
    (left : MarkedByDivisors v S B a) (right : MarkedByDivisors v S C a) : MarkedByDivisors v S (B ∩ C) a := by
  obtain ⟨F,df,rfl⟩ := left
  obtain ⟨G,dg,rfl⟩ := right
  refine ⟨F ∪ G,fun δ m => m.elim (df δ) (dg δ),?_⟩
  ext x
  exact ⟨fun h => ⟨h.1.1,fun δ m => m.elim (h.1.2 δ) (h.2.2 δ)⟩,
    fun h => ⟨⟨h.1,fun δ m => h.2 δ (Or.inl m)⟩,h.1,fun δ m => h.2 δ (Or.inr m)⟩⟩

theorem dividingTreeProjection [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (prior : ∀ x, Strong (w x) (U x)) (free : ∀ x, Free (w x) (U x))
    (one : OneConsistent P U) (below : V ≤ U) (desc : ∀ x, ∀ b ∈ V x, MarkedByDivisors (w x) (U x) (V x) b)
    {x : X} (T : Tree P x) {b : D x} (live : Realizes V T b) :
    MarkedByDivisors (w x) (U x) {u | Realizes V T u} b := by
  classical
  induction T with
  | leaf x => exact desc x b live
  | glue L R l r => exact markedIntersection (l live.1) (r live.2)
  | atom c i F ih =>
    obtain ⟨t,ht,rfl,branches⟩ := live
    let W (j : P.scope c) := {u | Realizes V (F j) u}
    have proj := rowDivisorProjection (w := fun j : P.scope c => w j.val) (fun j => hw j.val) (fun j => sp j.val)
      (P.rel c) (poly c) (sd c) (U := fun j => U j.val) (V := W) (fun j => prior j.val) i (free i.val)
      (one c i) ht (fun j => below j.val (root_mem (branches j))) (fun j => ih j (branches j))
    have eq : {u | Realizes V (.atom c i F) u} = (fun r => r i) '' {r | r ∈ P.rel c ∧ Inside W r} := by
      ext y
      exact ⟨fun ⟨r,hr,eq,sub⟩ => ⟨r,⟨hr,sub⟩,eq⟩,fun ⟨r,⟨hr,sub⟩,eq⟩ => ⟨r,hr,eq,sub⟩⟩
    rw [eq]
    exact proj

theorem dividingHullProjection [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (prior : ∀ x, Strong (w x) (U x)) (free : ∀ x, Free (w x) (U x))
    (one : OneConsistent P U) (below : V ≤ U) (desc : ∀ x, ∀ b ∈ V x, MarkedByDivisors (w x) (U x) (V x) b)
    (x : X) {b : D x} (live : b ∈ Hull P V x) : MarkedByDivisors (w x) (U x) (Hull P V x) b := by
  obtain ⟨T,test⟩ := uniformTree (P := P) (fun _ : Unit => V) x
  have eq : {u | Realizes V T u} = Hull P V x := Set.ext (fun u => test () u)
  exact eq ▸ dividingTreeProjection hw sp poly sd prior free one below desc T (live T)

theorem rootClassDescription (z : X) (δ : Congruence (w z)) (d : Divides (w z) (U z) δ) (b : D z)
    (x : X) (v : D x) (hv : v ∈ inClass z δ.toSetoid U b x) :
    MarkedByDivisors (w x) (U x) (inClass z δ.toSetoid U b x) v := by
  classical
  by_cases same : x = z
  · subst x
    refine ⟨{δ},fun γ h => (Set.mem_singleton_iff.mp h) ▸ d,?_⟩
    ext u
    constructor
    · intro hu
      refine ⟨hu.1,fun γ m => ?_⟩
      have sameDiv : γ = δ := Set.mem_singleton_iff.mp m
      subst γ
      exact δ.trans (δ.symm (hu.2 rfl)) (hv.2 rfl)
    · intro h
      exact ⟨h.1,fun e => δ.trans (hv.2 rfl) (δ.symm (h.2 δ rfl))⟩
  · refine ⟨∅,by simp,?_⟩
    ext u
    exact ⟨fun h => ⟨h.1,by simp⟩,fun h => ⟨h.1,fun e => (same e).elim⟩⟩

/-- Every live class supplies actual strong domains for the induction.
Strictness is measured against this predecessor, even when it is nested. -/
theorem rootDivisorHullTrial [Fintype X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    (prior : ∀ x, Strong (w x) (U x)) (free : ∀ x, Free (w x) (U x)) (one : OneConsistent P U)
    (z : X) (δ : Congruence (w z)) (d : Divides (w z) (U z) δ)
    (splits : ∃ u ∈ U z, ∃ v ∈ U z, ¬ δ.r u v) (b : D z)
    (live : ∀ x, (Hull P (inClass z δ.toSetoid U b) x).Nonempty) :
    let H := Hull P (inClass z δ.toSetoid U b)
    (∀ x, Strong (w x) (H x)) ∧ OneConsistent P H ∧ domainSize H < domainSize U := by
  classical
  let W := inClass z δ.toSetoid U b
  let H := Hull P W
  have wu : W ≤ U := fun _ _ h => h.1
  have hu : H ≤ U := (hull_le P W).trans wu
  refine ⟨fun x => ?_,hull_consistent P W,strictSize hu z (Set.ssubset_of_subset_of_ssubset (hull_le P W z) ?_)⟩
  · obtain ⟨a,ha⟩ := live x
    obtain ⟨F,each,eq⟩ := dividingHullProjection hw sp poly sd prior free one wu (rootClassDescription z δ d b) x ha
    rw [eq]
    exact strongAfterMarked (prior x) (markedClassChain (hw x) (sp x) (prior x) F each (hu x ha))
  · refine ⟨wu z,fun rev => ?_⟩
    obtain ⟨u,hu,v,hv,diff⟩ := splits
    exact diff (δ.trans (δ.symm ((rev hu).2 rfl)) ((rev hv).2 rfl))

end
end Question13.Geometry.LinearDescent.Fibres
