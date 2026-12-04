import IdentityExpansion

/-! The finite-template reduction when idempotence is omitted from the list of
weak near-unanimity identities. The image of an idempotent iterate of the
diagonal endomorphism carries an idempotent operation of the original arity.
For a binary input its balanced four-variable composition is WNU. Stable
families and homomorphisms pass between the two templates at the same width. -/
namespace Question13.Relational
open Coh
noncomputable section

def OneException {s : ℕ} {A : Type} (w : (Fin s → A) → A) : Prop :=
  2 ≤ s ∧ ∀ (a b : A) (i j : Fin s), w (Function.update (fun _ => a) i b) =
    w (Function.update (fun _ => a) j b)

def Question13General : Prop :=
  ∀ (σ : Signature) (A : Type) [Finite A] (B : Structure σ A),
    (∃ (s : ℕ) (w : (Fin s → A) → A), OneException w ∧ PreservesTemplate B w) →
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      accepts (toInstance I B) k ↔ ∃ f : X → A, Hom I B f

abbrev Question13WithoutIdempotence := Question13General

private theorem iterateHom {σ : Signature} {A : Type} {B : Structure σ A} {f : A → A}
    (hf : Hom B B f) (n : ℕ) : Hom B B (f^[n]) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun r t ht => ih r _ (hf r t ht)

/-- Map the entire pinned integer witness together with its retained section. -/
theorem accepts_of_templateHom {σ : Signature} {A C X : Type} [Finite X] [DecidableEq X]
    {B : Structure σ A} {T : Structure σ C} {f : A → C} (hf : Hom B T f)
    (I : Structure σ X) {k : ℕ} (pass : accepts (toInstance I B) k) : accepts (toInstance I T) k := by
  obtain ⟨F⟩ := (accepts_iff _ _).mp pass
  refine (accepts_iff _ _).mpr ⟨F.push _ (fun _ => point (fun _ => f)) (fun _ _ _ _ => rfl) ?_⟩
  intro U t ht c inc
  exact hf c.1 _ (F.legal U t ht c inc)

theorem decides_of_templateHomEquivalence {σ : Signature} {A C : Type}
    {B : Structure σ A} {T : Structure σ C} {p : A → C} {j : C → A}
    (hp : Hom B T p) (hj : Hom T B j) {k : ℕ}
    (solve : ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      accepts (toInstance I T) k ↔ ∃ h : X → C, Hom I T h) :
    ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      accepts (toInstance I B) k ↔ ∃ h : X → A, Hom I B h := by
  intro X _ _ I
  constructor
  · intro pass
    obtain ⟨h,ok⟩ := (solve X I).mp (accepts_of_templateHom hp I pass)
    exact ⟨j ∘ h,fun r a ha => hj r _ (ok r a ha)⟩
  · rintro ⟨h,ok⟩
    exact (accepts_iff _ _).mpr ⟨dirac h ((sol_iff_hom I B h).mpr ok) k⟩

/-- On the diagonal retract the operation retains its arity, becomes
idempotent, and still satisfies the one-exception identities. -/
theorem idempotentDiagonalRetract {σ : Signature} {A : Type} [Finite A] {s : ℕ}
    (B : Structure σ A) (w : (Fin s → A) → A) (law : OneException w) (poly : PreservesTemplate B w) :
    ∃ (C : Type) (_ : Finite C) (T : Structure σ C) (p : A → C) (j : C → A)
      (u : (Fin s → C) → C), Hom B T p ∧ Hom T B j ∧ (∀ x, p (j x) = x) ∧
        (∀ a, u (fun _ => a) = a) ∧ OneException u ∧ PreservesTemplate T u := by
  classical
  let f (a : A) := w (fun _ => a)
  have hf : Hom B B f := fun r t ht => poly r (fun _ => t) (fun _ => ht)
  obtain ⟨e,pos,fix⟩ := Special.uniformPower (Nat.card A)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  let d := f^[n+1]
  let C := Set.range d
  let p (a : A) : C := ⟨d a,a,rfl⟩
  let T : Structure σ C := fun r => {t | (Subtype.val ∘ t) ∈ B r}
  let u (t : Fin s → C) := p (f^[n] (w (Subtype.val ∘ t)))
  have fixed (a : C) : d a.1 = a.1 := by
    obtain ⟨a,b,rfl⟩ := a
    exact fix A le_rfl f b
  refine ⟨C,inferInstance,T,p,Subtype.val,u,iterateHom hf (n+1),fun _ _ ht => ht,
    fun a => Subtype.ext (fixed a),?_,⟨law.1,?_⟩,?_⟩
  · intro a
    apply Subtype.ext
    change d (d a.1) = a.1
    rw [fixed a,fixed a]
  · intro a b i j
    have entry (i : Fin s) : Subtype.val ∘ Function.update (fun _ : Fin s => a) i b =
        Function.update (fun _ => a.1) i b.1 := by
      funext l
      by_cases eq : l = i <;> simp [Function.comp_apply,eq]
    unfold u
    rw [entry,entry,law.2 a.1 b.1 i j]
  · intro r t ht
    have hw := poly r (fun j => Subtype.val ∘ t j) ht
    exact iterateHom hf (n+1) r _ (iterateHom hf n r _ hw)

private def binaryPair {A : Type} (a b : A) (i : Fin 2) := if i = 0 then a else b

/-- The balanced binary composition is four-ary WNU. No associativity of
the binary polymorphism is required. -/
theorem binaryToQuaternaryWNU {σ : Signature} {A : Type} (B : Structure σ A) (u : (Fin 2 → A) → A) (weak : OneException u)
    (idem : ∀ a, u (fun _ => a) = a) (poly : PreservesTemplate B u) :
    ∃ v : (Fin 4 → A) → A, WNU v ∧ PreservesTemplate B v := by
  let m (a b : A) := u (binaryPair a b)
  have idm (a : A) : m a a = a := by
    have h : binaryPair a a = fun _ => a := by funext i; simp [binaryPair]
    exact (congrArg u h).trans (idem a)
  have comm (a b : A) : m a b = m b a := by
    have h₀ : Function.update (fun _ : Fin 2 => b) 0 a = binaryPair a b := by
      funext i; fin_cases i <;> simp [binaryPair]
    have h₁ : Function.update (fun _ : Fin 2 => b) 1 a = binaryPair b a := by
      funext i; fin_cases i <;> simp [binaryPair]
    simpa only [m,← h₀,← h₁] using weak.2 b a 0 1
  let v (t : Fin 4 → A) := m (m (t 0) (t 1)) (m (t 2) (t 3))
  have except (a b : A) (i : Fin 4) : v (Function.update (fun _ => a) i b) = m (m b a) a := by
    fin_cases i <;> simp [v,idm,comm]
  have row (r : σ.Symbol) (a b : Fin (σ.arity r) → A) (ha : a ∈ B r) (hb : b ∈ B r) :
      (fun j => m (a j) (b j)) ∈ B r := by
    have h := poly r (binaryPair a b) (fun i => by dsimp [binaryPair]; split <;> assumption)
    have e (j : Fin (σ.arity r)) : (fun i => binaryPair a b i j) = binaryPair (a j) (b j) := by
      funext i; by_cases hi : i = 0 <;> simp [binaryPair,hi]
    simpa only [m,e] using h
  exact ⟨v,⟨by decide,fun a => by simp [v,idm],fun a b i j => (except a b i).trans (except a b j).symm⟩,
    fun r t ht => row r _ _ (row r _ _ (ht 0) (ht 1)) (row r _ _ (ht 2) (ht 3))⟩

/-- Normalize the arity on the diagonal retract. An input of arity two
gives an operation of arity four. Larger arities are preserved. -/
theorem diagonalTemplateRetract {σ : Signature} {A : Type} [Finite A] {s : ℕ}
    (B : Structure σ A) (w : (Fin s → A) → A) (law : OneException w) (poly : PreservesTemplate B w) :
    ∃ (C : Type) (_ : Finite C) (T : Structure σ C) (p : A → C) (j : C → A)
      (v : (Fin (if s = 2 then 4 else s) → C) → C),
      Hom B T p ∧ Hom T B j ∧ (∀ x, p (j x) = x) ∧ WNU v ∧ PreservesTemplate T v := by
  obtain ⟨C,fin,T,p,j,u,hp,hj,retract,idem,weak,pu⟩ := idempotentDiagonalRetract B w law poly
  by_cases two : s = 2
  · subst s
    obtain ⟨v,hv,pv⟩ := binaryToQuaternaryWNU T u weak idem pu
    exact ⟨C,fin,T,p,j,v,hp,hj,retract,hv,pv⟩
  · rw [show (if s = 2 then 4 else s) = s by split <;> first | contradiction | rfl]
    exact ⟨C,fin,T,p,j,u,hp,hj,retract,⟨by have := law.1; omega,idem,weak.2⟩,pu⟩

theorem question13_iff_withoutIdempotence : Question13Statement ↔ Question13WithoutIdempotence := by
  constructor
  · intro solve σ A _ B given
    obtain ⟨s,w,hw,hp⟩ := given
    obtain ⟨C,fin,T,p,j,u,hp,hj,_,hu,pu⟩ := diagonalTemplateRetract B w hw hp
    let _ : Finite C := fin
    obtain ⟨k,sk⟩ := solve σ C T ⟨_,u,hu,pu⟩
    exact ⟨k,decides_of_templateHomEquivalence hp hj sk⟩
  · rintro solve σ A _ B ⟨s,w,law,hp⟩
    exact solve σ A B ⟨s,w,⟨by have := law.1; omega,law.2.2⟩,hp⟩

theorem question13General_of_remainingCover41 (cover : Geometry.RemainingCover41) : Question13General :=
  question13_iff_withoutIdempotence.mp (Geometry.question13_of_remainingCover41 cover)

theorem question13_withoutIdempotence_of_remainingCover41 (cover : Geometry.RemainingCover41) :
    Question13WithoutIdempotence :=
  question13General_of_remainingCover41 cover

end
end Question13.Relational
