import CoverAudit.FreeQuotientPowers

/-! Essential relations over one finite center. A separating square
duplicates the coordinates other than a chosen port. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A I J : Type} {s : ℕ} {w : (Fin s → A) → A} {C U : Set A}

/-- Every individual coordinate can be the sole exception, but no row
belongs to the full product of the designated subdomain. -/
structure EssentialPower (w : (Fin s → A) → A) (C U : Set A) (I : Type) where
  rows : Set (I → A)
  closed : Closed (powerOp w) rows
  bounded : ∀ a ∈ rows, ∀ i, a i ∈ U
  avoids : ∀ a ∈ rows, ¬ ∀ i, a i ∈ C
  privateRow : ∀ i, ∃ a ∈ rows, ∀ j, j ≠ i → a j ∈ C

theorem EssentialPower.restrict (R : EssentialPower w C U I) (cl : Closed w C) (f : J ↪ I) :
    Nonempty (EssentialPower w C U J) := by
  classical
  let S : Set (J → A) := {b | ∃ a ∈ R.rows, (∀ i ∉ Set.range f, a i ∈ C) ∧ ∀ j, a (f j) = b j}
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · intro b h
    choose a ha away atF using h
    exact ⟨powerOp w a,R.closed _ ha,fun i hi => cl _ (fun j => away j i hi),
      fun k => congrArg w (funext fun j => atF j k)⟩
  · rintro b ⟨a,ha,_,eq⟩ j
    exact eq j ▸ R.bounded _ ha _
  · rintro b ⟨a,ha,other,eq⟩ all
    apply R.avoids _ ha
    intro i
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      exact (eq j).symm ▸ all j
    · exact other i h
  · intro j
    obtain ⟨a,ha,away⟩ := R.privateRow (f j)
    exact ⟨a ∘ f,⟨a,ha,fun i hi => away i (fun eq => hi ⟨j,eq.symm⟩),fun _ => rfl⟩,
      fun k ne => away _ (fun eq => ne (f.injective eq))⟩

private def splitRow (p : A) (a : I → A) : Option I → A
  | none => p
  | some i => a i

/-- Keeping two independent copies of the unmarked coordinates creates
a larger essential relation. Both use the same compatible separator. -/
theorem EssentialPower.duplicate [Finite A] (hw : WNU w) (clU : Closed w U) (clC : Closed w C)
    (sub : C ⊆ U) (sep : Separated w C U) (R : EssentialPower w C U (Option I)) :
    Nonempty (EssentialPower w C U (I ⊕ I)) := by
  classical
  let E : Set A := {z | ∃ a : I → A, splitRow z a ∈ R.rows ∧ ∀ i, a i ∈ C}
  have inc : E ⊆ U := fun _ ⟨a,ha,_⟩ => R.bounded _ ha none
  have ec : Closed w E := by
    intro z h
    choose a ha good using h
    have eq : splitRow (w z) (powerOp w a) = powerOp w (fun j => splitRow (z j) (a j)) := by
      funext i; cases i <;> rfl
    exact ⟨_,eq.symm ▸ R.closed _ ha,fun i => clC _ (fun j => good j i)⟩
  have no : ∀ z ∈ E, z ∉ C := by
    rintro z ⟨a,ha,small⟩ hz
    exact R.avoids _ ha (fun i => by cases i with | none => exact hz | some j => exact small j)
  obtain ⟨a,ha,off⟩ := R.privateRow none
  have split (v : Option I → A) : splitRow (v none) (v ∘ some) = v := by funext i; cases i <;> rfl
  have live : E.Nonempty := ⟨a none,a ∘ some,(split a).symm ▸ ha,fun i => off (some i) (by simp)⟩
  obtain ⟨e,⟨g,hg,cg⟩,L,stable,axes,_,disjoint⟩ := separateSquare hw.2.1 sub clU sep inc live ec no
  let S : Set (I ⊕ I → A) := {f | ∃ z z', L z z' ∧ splitRow z (f ∘ Sum.inl) ∈ R.rows ∧
      splitRow z' (f ∘ Sum.inr) ∈ R.rows}
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · intro f h
    choose z t link left right using h
    have comm (z : Fin s → A) (p : I → I ⊕ I) :
        splitRow (w z) (powerOp w f ∘ p) = powerOp w (fun j => splitRow (z j) (f j ∘ p)) := by
      funext i; cases i <;> rfl
    exact ⟨w z,w t,stable _ _ link,(comm z Sum.inl).symm ▸ R.closed _ left,
      (comm t Sum.inr).symm ▸ R.closed _ right⟩
  · rintro f ⟨z,t,_,left,right⟩ (i | j)
    · exact R.bounded _ left (some i)
    · exact R.bounded _ right (some j)
  · rintro f ⟨z,t,edge,left,right⟩ all
    exact disjoint z ⟨_,left,fun i => all (.inl i)⟩ t ⟨_,right,fun j => all (.inr j)⟩ edge
  · intro i
    cases i with
    | inl k =>
      obtain ⟨p,hp,away⟩ := R.privateRow (some k)
      have cross := (axes _ (away none (by simp))).2
      refine ⟨Sum.elim (p ∘ some) g,⟨p none,e,cross,(split p).symm ▸ hp,hg⟩,?_⟩
      rintro (j | j) ne
      · exact away _ (fun eq => ne (congrArg Sum.inl (Option.some.inj eq)))
      · exact cg j
    | inr k =>
      obtain ⟨p,hp,away⟩ := R.privateRow (some k)
      have cross := (axes _ (away none (by simp))).1
      refine ⟨Sum.elim g (p ∘ some),⟨e,p none,cross,hg,(split p).symm ▸ hp⟩,?_⟩
      rintro (j | j) ne
      · exact cg j
      · exact away _ (fun eq => ne (congrArg Sum.inr (Option.some.inj eq)))

private theorem leafExists {m : ℕ} (j : Fin s) (t : WTerm s (Fin m)) : Nonempty (Fin m) := by
  induction t with
  | var i => exact ⟨i⟩
  | node _ ih => exact ih j

/-- A center with an absorbing term admits no essential power with at
least three coordinates. From arity n one can reach 2(n-1) and then
restrict to n+1, until the given absorber rules out the result. -/
theorem noLargeCenterPower [Finite A] (hw : WNU w) (cu : Closed w U) (cc : Closed w C)
    (inc : C ⊆ U) (sep : Separated w C U) {m : ℕ} (word : WTerm s (Fin m))
    (absorb : UnaryAbsorbs w word C U) {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty (EssentialPower w C U (Fin n)) := by
  classical
  rintro ⟨start⟩
  have grow (k : ℕ) (hk : 3 ≤ k) (given : Nonempty (EssentialPower w C U (Fin k))) :
      Nonempty (EssentialPower w C U (Fin (k+1))) := by
    cases k with
    | zero => omega
    | succ k =>
      let opt := finSuccEquiv k
      obtain ⟨R⟩ := given.some.restrict cc opt.symm.toEmbedding
      obtain ⟨big⟩ := R.duplicate hw cu cc inc sep
      have size : Fintype.card (Fin (k+2)) ≤ Fintype.card (Fin k ⊕ Fin k) := by
        simp only [Fintype.card_fin,Fintype.card_sum]; omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
      exact big.restrict cc f
  have reachable (d : ℕ) : Nonempty (EssentialPower w C U (Fin (n+d))) := by
    induction d with
    | zero => exact ⟨start⟩
    | succ d ih => exact grow (n+d) (hn.trans (Nat.le_add_right n d)) ih
  let R := (reachable m).some
  let f : Fin m ↪ Fin (n+m) := Fin.castLEEmb (by omega)
  choose a ha good using fun j : Fin m => R.privateRow (f j)
  have mixed : (fun i => word.eval w (fun j => a j i)) ∈ R.rows := by
    have h := evalClosed word R.closed ha
    have atI (i : Fin (n+m)) := evalMap (w := w) (v := powerOp w)
      (fun r : Fin (n+m) → A => r i) (fun _ => rfl) word a
    exact (funext atI) ▸ h
  apply R.avoids _ mixed
  intro i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    exact absorb _ (fun k => R.bounded _ (ha k) _) j (fun k ne => good k _ (fun e => ne (f.injective e.symm)))
  · obtain ⟨j⟩ := leafExists (show Fin s from ⟨0,by have := hw.1; omega⟩) word
    exact absorb _ (fun k => R.bounded _ (ha k) i) j (fun k _ => good k i (fun e => h ⟨k,e.symm⟩))

end
end Question13.Geometry.LinearDescent.Fibres

