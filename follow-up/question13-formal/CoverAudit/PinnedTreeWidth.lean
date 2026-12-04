import CoverAudit.CentralRootAlternatives

/-! At width one above the maximum visible atom size, pinning a
retained root value of the restricted instance leaves a nonempty
one-consistent class hull at every variable. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s k r : ℕ}
  {P : Instance X D} {U : Restriction D} {z : X} {w : Operation D (Fin s)}

theorem liveRootClassOfAcceptedTrial (ρ : Setoid (D z)) (one : 1 ≤ r) (budget : 1+r ≤ k)
    (arity : P.Arity r) (passes : accepts (trialInstance P U) k) :
    ∃ b ∈ U z, ∀ x, (Hull P (inClass z ρ U b) x).Nonempty := by
  classical
  obtain ⟨F⟩ := (accepts_iff _ _).mp passes
  let J := trialInstance P U
  let atZ : Ctx X k := ⟨{z},by simp; omega⟩
  obtain ⟨u,survives⟩ := F.inhabited atZ
  let q := u ⟨z,Finset.mem_singleton_self z⟩
  let Q := J.pin {z} u
  let G : Family Q r := F.slice {z} (show ({z} : Finset X).card + r ≤ k by simpa using budget) u survives
  let V (x : X) : Set (D x) := {a | ∃ b : U x, Paths.Alive G one x b ∧ b.val=a}
  have pinned (b : U z) (alive : Paths.Alive G one z b) : b=q := by
    obtain ⟨m,hm,read⟩ := alive
    have hit := G.legal ⟨{z},by simpa using one⟩ m hm (.inr ⟨z,Finset.mem_singleton_self _⟩) (by rfl)
    exact read.symm.trans hit
  have inside : V ≤ inClass z ρ U q.val := by
    rintro x a ⟨b,h,rfl⟩
    refine ⟨b.property,?_⟩
    rintro rfl
    rw [pinned b h]
    exact ρ.refl _
  have stable : OneConsistent P V := by
    rintro c i a ⟨b,⟨t,ht,atI⟩,rfl⟩
    let W : Ctx X r := ⟨P.scope c,arity c⟩
    have inc (j : P.scope c) : {j.val} ⊆ P.scope c := Finset.singleton_subset_iff.mpr j.property
    obtain ⟨f,hf,agrees⟩ := G.up ⟨{i.val},by simpa using one⟩ W (inc i) t ht
    refine ⟨fun j => (f j).val,G.legal W f hf (.inl c) (by rfl),?_,?_⟩
    · exact congrArg Subtype.val ((congrFun agrees ⟨i.val,Finset.mem_singleton_self _⟩).trans atI)
    · intro j
      exact ⟨f j,⟨res (inc j) f,G.down ⟨{j.val},by simpa using one⟩ W (inc j) f hf,rfl⟩,rfl⟩
  refine ⟨q.val,q.property,fun x => ?_⟩
  obtain ⟨m,hm⟩ := G.inhabited ⟨{x},by simpa using one⟩
  let a := m ⟨x,Finset.mem_singleton_self _⟩
  exact ⟨a.val,le_hull_of_consistent inside stable x ⟨a,⟨m,hm,rfl⟩,rfl⟩⟩

theorem treeFailuresRejectRestricted (ρ : Setoid (D z)) (rpos : 1 ≤ r) (budget : 1+r ≤ k)
    (arity : P.Arity r) (failure : RootClassTreeFailures P U z ρ) : ¬ accepts (trialInstance P U) k := by
  intro passes
  obtain ⟨b,_,alive⟩ := liveRootClassOfAcceptedTrial ρ rpos budget arity passes
  obtain ⟨tree,reject⟩ := failure
  obtain ⟨x,no⟩ := reject b
  obtain ⟨a,yes⟩ := alive x
  exact no a (yes (tree x))

theorem chartOfAcceptedRestrictedTrial [Fintype X] [∀ x, Finite (D x)] {δ : Congruence (w z)}
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U)
    (d : Divides (w z) (U z) δ) (split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b)
    (family : PrimeRootFamily P w U z δ) (rpos : 1 ≤ r) (budget : 1+r ≤ k)
    (arity : P.Arity r) (passes : accepts (trialInstance P U) k) :
    DividingPrimeChart (w z) (U z) ((T.strong z).closed (hw z)) δ := by
  obtain ⟨b,_,hull⟩ := liveRootClassOfAcceptedTrial δ.toSetoid rpos budget arity passes
  exact chartOfAmbientPrime (hw z) (sp z) _ d split (primeOnLiveRoot hw sp T d family b hull)

end
end Question13.Geometry.LinearDescent.Fibres
