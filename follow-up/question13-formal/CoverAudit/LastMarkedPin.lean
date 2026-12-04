import CoverAudit.PrivatePathBoundary

/-! Isolate one decisive class in an arbitrary finite family of
coordinate restrictions. Several classes may concern the same sort. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {X : Type} [Finite X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ} {w : Operation D (Fin s)}

def classBox (U : Restriction D) (G : (x : X) → Set (Congruence (w x))) (a : Assign D) : Restriction D :=
  fun x => markedClass (U x) (G x) (a x)

theorem lastMarkedPin (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    {U : Restriction D} (strong : ∀ x, Strong (w x) (U x)) (G : (x : X) → Set (Congruence (w x)))
    (div : ∀ x η, η ∈ G x → Divides (w x) (U x) η) (a : Assign D) (au : Inside U a)
    (R : Set (Assign D)) (live : ∃ f ∈ R, Inside U f) (dead : ¬ ∃ f ∈ R, Inside (classBox U G a) f) :
    ∃ (y : X) (η : Congruence (w y)) (B : Restriction D), η ∈ G y ∧ B ≤ U ∧
      (∀ x, Strong (w x) (B x)) ∧ Divides (w y) (B y) η ∧ classBox U G a ≤ fibre B y η (a y) ∧
      (∃ f ∈ R, Inside B f) ∧ ¬ ∃ f ∈ R, Inside (fibre B y η (a y)) f := by
  classical
  let Key := (x : X) × Congruence (w x)
  let _ := Fintype.ofFinite Key
  let L : Finset Key := Finset.univ.filter (fun t => t.2 ∈ G t.1)
  let cols (S : Finset Key) (x : X) := {γ : Congruence (w x) | (⟨x,γ⟩ : Key) ∈ S}
  let hit (S : Finset Key) := ∃ f ∈ R, Inside (classBox U (cols S) a) f
  have big : ¬ hit L := by
    have eq (x : X) : cols L x = G x := by ext γ; simp [cols,L]
    simpa only [hit,funext eq] using dead
  have feasible : hit ∅ := by
    obtain ⟨f,hf,inU⟩ := live
    exact ⟨f,hf,fun x => ⟨inU x,fun _ m => (Finset.notMem_empty _ m).elim⟩⟩
  let fails (S : Finset Key) := S ⊆ L ∧ ¬ hit S
  obtain ⟨K,minimal⟩ := exists_minimalFor_of_wellFoundedLT fails id
    (show ∃ S, fails S from ⟨L,le_rfl,big⟩)
  obtain ⟨sub,blocked⟩ := minimal.prop
  obtain ⟨⟨y,η⟩,key⟩ : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => blocked (h ▸ feasible))
  let k : Key := ⟨y,η⟩
  let S := K.erase k
  let B := classBox U (cols S) a
  have member (x : X) (γ : Congruence (w x)) (m : γ ∈ cols K x) : γ ∈ G x :=
    (Finset.mem_filter.mp (sub m)).2
  have liveS : hit S := by
    by_contra denied
    exact Finset.notMem_erase k K (minimal.le_of_le
      ⟨(Finset.erase_subset ..).trans sub,denied⟩ (Finset.erase_subset ..) key)
  have subset : B ≤ U := fun x _ h => h.1
  have atMark (x : X) : a x ∈ B x := ⟨au x,fun γ _ => γ.refl _⟩
  have small (x : X) : Strong (w x) (B x) := strongAfterMarked (strong x)
    (markedClassChain (hw x) (sp x) (strong x) (cols S x)
      (fun γ m => div x γ (member x γ (Finset.mem_of_mem_erase m))) (au x))
  have m : η ∈ G y := member y η key
  refine ⟨y,η,B,m,subset,small,dividesOnStrongSubset (hw y) (sp y) (strong y) (small y) (subset y)
    ⟨_,atMark y⟩ (div y η m),?_,liveS,?_⟩
  · intro x b h
    refine ⟨⟨h.1,fun γ q => h.2 γ (member x γ (Finset.mem_of_mem_erase q))⟩,?_⟩
    intro e; subst x; exact h.2 η m
  · rintro ⟨f,sol,within⟩
    obtain ⟨inB,atY⟩ := insideFibre.mp within
    apply blocked
    refine ⟨f,sol,fun x => ⟨(inB x).1,fun γ q => ?_⟩⟩
    by_cases same : (⟨x,γ⟩ : Key) = k
    · have hit (t : Key) (e : t = k) : t.2.r (f t.1) (a t.1) := e ▸ atY
      exact hit _ same
    · exact (inB x).2 γ (Finset.mem_erase.mpr ⟨same,q⟩)

end
end Question13.Geometry.LinearDescent.Fibres
