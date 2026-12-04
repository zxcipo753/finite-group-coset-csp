import CoverAudit.StrongLinearTrials

/-! A binary absorbing subdomain at an arbitrary one-consistent strong
predecessor gives a strictly smaller, nonempty, one-consistent trial. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles
open scoped BigOperators
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {P : Instance X D}
  {w : Operation D (Fin s)}

def trialInstance (P : Instance X D) (U : Restriction D) : Instance X (fun x => ↥(U x)) where
  C := P.C
  scope := P.scope
  rel c := {a | (fun i => (a i).val) ∈ P.rel c}

def domainSize [Fintype X] (U : Restriction D) := ∑ x, (U x).ncard

omit [DecidableEq X] in
theorem strictSize [Fintype X] [∀ x, Finite (D x)] {U V : Restriction D} (le : V ≤ U)
    (z : X) (proper : V z ⊂ U z) : domainSize V < domainSize U :=
  Finset.sum_lt_sum (fun x _ => Set.ncard_le_ncard (le x)) ⟨z,Finset.mem_univ _,Set.ncard_lt_ncard proper⟩

structure BinaryRoot (w : Operation D (Fin s)) (U : Restriction D) where
  z : X
  B : Set (D z)
  proper : B ⊂ U z
  live : B.Nonempty
  closed : Closed (w z) B
  word : WTerm s (Fin 2)
  absorbs : UnaryAbsorbs (w z) word B (U z)

theorem binaryTrialCut [Fintype X] [∀ x, Finite (D x)] (poly : Preserves P w) {U : Restriction D}
    (cu : ClosedBox w U) (ne : ∀ x, (U x).Nonempty) (one : OneConsistent P U) (root : BinaryRoot w U) :
    ∃ V : Restriction D, domainSize V < domainSize U ∧ (∀ x, (V x).Nonempty) ∧
      OneConsistent P V ∧ (∀ x, UnaryStep (w x) (U x) (V x)) ∧ V root.z ⊆ root.B := by
  classical
  let A (x : X) := ↥(U x)
  let J := trialInstance P U
  let v : Operation A (Fin s) := fun x a => ⟨w x (fun j => (a j).val),cu x _ (fun j => (a j).property)⟩
  have hp : Preserves J v := by
    intro c a ha
    exact poly c (fun j i => (a j i).val) ha
  have sd : SubdirectAtoms J := by
    intro c i a
    obtain ⟨t,ht,eq,inside⟩ := one c i a.val a.property
    exact ⟨fun j => ⟨t j,inside j⟩,ht,Subtype.ext eq⟩
  let S : Restriction A := restrictAt (fun _ => Set.univ) root.z {a | a.val ∈ root.B}
  have sNe (x : X) : (S x).Nonempty := by
    by_cases h : x = root.z
    · subst x
      obtain ⟨b,hb⟩ := root.live
      exact ⟨⟨b,root.proper.le hb⟩,trivial,fun _ => hb⟩
    · obtain ⟨a,ha⟩ := ne x
      exact ⟨⟨a,ha⟩,trivial,fun eq => (h eq).elim⟩
  let f : Binary A := fun x a b => root.word.eval (v x) ![a,b]
  have compat : Compatible₂ J f := by
    intro c a b ha hb
    have h := root.word.preserves hp c ![a,b] (by intro i; fin_cases i <;> assumption)
    convert h using 1
    funext j
    apply congrArg (root.word.eval (v j.val))
    funext i; fin_cases i <;> rfl
  have absorbs : Absorbs₂ f S := by
    intro x a b side
    refine ⟨trivial,fun eq => ?_⟩
    subst x
    change (root.word.eval (v root.z) ![a,b]).val ∈ root.B
    rw [evalMap Subtype.val (fun _ => rfl)]
    have vals (j : Fin 2) : (![a,b] j).val ∈ U root.z := (![a,b] j).property
    rcases side with ha | hb
    · exact root.absorbs _ vals 1 (by intro j ne; fin_cases j <;> simp_all [S,restrictAt])
    · exact root.absorbs _ vals 0 (by intro j ne; fin_cases j <;> simp_all [S,restrictAt])
  obtain ⟨leS,oc,alive,absH⟩ := binaryAbsorbingHull sd compat absorbs sNe
  let H := Hull J S
  have clS : ClosedBox v S := by
    intro x a h
    refine ⟨trivial,fun eq => ?_⟩
    subst x
    exact root.closed _ (fun j => (h j).2 rfl)
  have clH : ClosedBox v H := ClassGluing.hullMix hp (U := fun _ => S) (fun x a h => clS x a (fun i => h i))
  let V (x : X) := Subtype.val '' H x
  have le (x : X) : V x ⊆ U x := fun _ ⟨a,_,eq⟩ => eq ▸ a.property
  have atZ : V root.z ⊆ root.B := fun _ ⟨a,ha,eq⟩ => eq ▸ (leS root.z ha).2 rfl
  refine ⟨V,strictSize le root.z (lt_of_le_of_lt atZ root.proper),fun x => (alive x).image Subtype.val,?_,?_,atZ⟩
  · rintro c i _ ⟨a,ha,rfl⟩
    obtain ⟨t,ht,eq,inside⟩ := oc c i a ha
    exact ⟨fun j => (t j).val,ht,congrArg Subtype.val eq,fun j => ⟨t j,inside j,rfl⟩⟩
  · intro x
    refine ⟨le x,imageClosed Subtype.val (fun _ => rfl) (clH x),Or.inl ⟨root.word,?_⟩⟩
    intro a ha i rest
    let aa (j : Fin 2) : A x := ⟨a j,ha j⟩
    have hit (j : Fin 2) (h : j ≠ i) : aa j ∈ H x := by
      obtain ⟨b,hb,eq⟩ := rest j h
      exact (show b = aa j from Subtype.ext eq) ▸ hb
    have someHit : aa 0 ∈ H x ∨ aa 1 ∈ H x := by
      by_cases h : i = 0
      · exact Or.inr (hit 1 (by simp [h]))
      · exact Or.inl (hit 0 (Ne.symm h))
    have combine := absH x (aa 0) (aa 1) someHit
    have e : ![aa 0,aa 1] = aa := by funext j; fin_cases j <;> rfl
    refine ⟨f x (aa 0) (aa 1),combine,?_⟩
    change (root.word.eval (v x) ![aa 0,aa 1]).val = _
    rw [e,evalMap Subtype.val (fun _ => rfl)]

end
end Question13.Geometry.LinearDescent.Fibres

