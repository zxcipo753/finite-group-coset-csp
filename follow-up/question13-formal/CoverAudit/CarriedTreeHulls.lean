import CoverAudit.CarriedRowMasks

/-! Root-class restrictions propagate through arbitrary branching trees.
Whenever a projected tree has a marked solution, its entire unary
projection is an intersection of dividing classes whose bridges
contain paths from the original root. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction Paths
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
    {U V : Restriction D} {z : X} {δ : Congruence (w z)}

theorem carriedTreeProjection [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (strong : ∀ x, Strong (w x) (U x))
    (free : ∀ x, Free (w x) (U x)) (one : OneConsistent P U) (below : V ≤ U)
    (desc : ∀ x, ∀ a ∈ V x, CarriedMask P δ (U x) (V x) a)
    {x : X} (T : Tree P x) {a : D x} (live : TreeReduction.Realizes V T a) :
    CarriedMask P δ (U x) {b | TreeReduction.Realizes V T b} a := by
  induction T with
  | leaf x => exact desc x a live
  | glue l r ihl ihr =>
    obtain ⟨L,ld,leq⟩ := ihl live.1
    obtain ⟨R,rd,req⟩ := ihr live.2
    refine ⟨L ∪ R,fun γ h => h.elim (ld γ) (rd γ),?_⟩
    change {b | TreeReduction.Realizes V l b} ∩ {b | TreeReduction.Realizes V r b} = _
    rw [leq,req]
    ext b
    exact ⟨fun h => ⟨h.1.1,fun γ m => m.elim (h.1.2 γ) (h.2.2 γ)⟩,
      fun h => ⟨⟨h.1,fun γ m => h.2 γ (Or.inl m)⟩,h.1,fun γ m => h.2 γ (Or.inr m)⟩⟩
  | atom c i F ih =>
    obtain ⟨t,ht,rfl,fits⟩ := live
    let W (j : P.scope c) := {b | TreeReduction.Realizes V (F j) b}
    have eq : {b | TreeReduction.Realizes V (.atom c i F) b} =
        (fun t => t i) '' {t | t ∈ P.rel c ∧ ∀ j, t j ∈ W j} := by
      ext b
      exact ⟨fun ⟨t,h,r,v⟩ => ⟨t,⟨h,v⟩,r⟩,fun ⟨t,⟨h,v⟩,r⟩ => ⟨t,h,r,v⟩⟩
    rw [eq]
    exact carriedRowProjection hw sp poly sd strong free one c i ht
      (fun j => below j.val (root_mem (fits j))) (fun j => ih j (fits j))

def carriedDivisors (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    {z : X} (δ : Congruence (w z)) (x : X) : Set (Congruence (w x)) :=
  {η | Divides (w x) (U x) η ∧ CarriesPath P δ η}

theorem rootCarriesSelf (off : ∃ a b, ¬ δ.r a b) : CarriesPath P δ δ :=
  ⟨Bridge.ident δ off,.nil,fun _ _ eq => (show _ = _ from eq) ▸ ⟨δ.refl _,δ.refl _⟩⟩

theorem carriedRootHull [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (strong : ∀ x, Strong (w x) (U x))
    (free : ∀ x, Free (w x) (U x)) (one : OneConsistent P U) (div : Divides (w z) (U z) δ)
    (off : ∃ a b, ¬ δ.r a b) (b : D z) (x : X) {a : D x} (live : a ∈ Hull P (inClass z δ.toSetoid U b) x) :
    CarriedMask P δ (U x) (Hull P (inClass z δ.toSetoid U b) x) a := by
  let V := inClass z δ.toSetoid U b
  have simple (y : X) (v : D y) (hv : v ∈ V y) : CarriedMask P δ (U y) (V y) v := by
    by_cases eq : y=z
    · subst y
      refine ⟨{δ},?_,?_⟩
      · intro γ m; obtain rfl := Set.mem_singleton_iff.mp m; exact ⟨div,rootCarriesSelf off⟩
      · ext p
        exact ⟨fun h => ⟨h.1,fun γ m => (Set.mem_singleton_iff.mp m) ▸ δ.trans (δ.symm (h.2 rfl)) (hv.2 rfl)⟩,
          fun h => ⟨h.1,fun e => δ.trans (hv.2 rfl) (δ.symm (h.2 δ rfl))⟩⟩
    · exact ⟨∅,by simp,Set.ext (fun p => ⟨fun h => ⟨h.1,by simp⟩,
        fun h => ⟨h.1,fun e => (eq e).elim⟩⟩)⟩
  obtain ⟨T,tree⟩ := uniformTree (P := P) (fun _ : Unit => V) x
  have eq : {b | TreeReduction.Realizes V T b} = Hull P V x := Set.ext (fun u => tree () u)
  exact eq ▸ carriedTreeProjection hw sp poly sd strong free one (fun _ _ h => h.1) simple T (live T)

theorem consistentCarriedBox [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (strong : ∀ x, Strong (w x) (U x))
    (free : ∀ x, Free (w x) (U x)) (one : OneConsistent P U) (a : Assign D)
    (live : ∀ c, ∃ t ∈ P.rel c, ∀ i, t i ∈ classBox U (carriedDivisors P w U δ) a i.val) :
    OneConsistent P (classBox U (carriedDivisors P w U δ) a) := by
  let K := carriedDivisors P w U δ
  let W := classBox U K a
  intro c i b hb
  obtain ⟨t,ht,small⟩ := live c
  have input (j : P.scope c) : CarriedMask P δ (U j.val) (W j.val) (t j) :=
    ⟨K j.val,fun _ m => m,(markedClass_recenter (small j)).symm⟩
  obtain ⟨G,good,eq⟩ := carriedRowProjection hw sp poly sd strong free one c i ht
    (fun j => (small j).1) input
  have belongs : b ∈ markedClass (U i.val) G (t i) := ⟨hb.1,fun γ m =>
    γ.trans (hb.2 γ (good γ m)) (γ.symm ((small i).2 γ (good γ m)))⟩
  obtain ⟨r,⟨hr,inside⟩,hit⟩ := eq.symm ▸ belongs
  exact ⟨r,hr,hit,inside⟩

end
end Question13.Geometry.LinearDescent.Fibres
