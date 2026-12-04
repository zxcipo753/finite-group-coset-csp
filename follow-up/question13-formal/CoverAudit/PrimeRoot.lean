import CoverAudit.ClassFamily
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! In the affine-root alternative, the solution classes of each
weak instance in the one-consistency hull form an affine subset of the
prime field. An empty common intersection therefore has a witness on
at most two of the actual weak instances. -/
namespace Question13.Geometry.ClassGluing
open Coh Descent TreeReduction
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P J : Instance X D} {w : Operation D (Fin s)}

/-- Tree witnesses for different restrictions can be combined by the same
polymorphism at every vertex. No surjectivity or algebraic type is assumed. -/
theorem hullMix (poly : Preserves P w) {U : Fin s → Domains D} {V : Domains D}
    (legal : ∀ x a, (∀ j, a j ∈ U j x) → w x a ∈ V x) (x : X) (a : Fin s → D x)
    (survive : ∀ j, a j ∈ Hull P (U j) x) : w x a ∈ Hull P V x := by
  have combine {y : X} (T : Tree P y) (b : Fin s → D y)
      (hit : ∀ j, TreeReduction.Realizes (U j) T (b j)) : TreeReduction.Realizes V T (w y b) := by
    induction T with
    | leaf z => exact legal z b hit
    | glue l r hl hr => exact ⟨hl b (fun j => (hit j).1),hr b (fun j => (hit j).2)⟩
    | atom c i branch ih =>
      choose t ht eq valid using hit
      exact ⟨onScope w t,poly c t ht,congrArg (w i.1) (funext eq),
        fun k => ih k _ (fun j => valid j k)⟩
  exact fun T => combine T a (fun j => survive j T)

def survivesClass (P J : Instance X D) (z : X) (ρ : Setoid (D z)) (U : Domains D) : Set (D z) :=
  {b | TrialSol J (Hull P (inClass z ρ U b))}

theorem classClosed (z : X) (ρ : Congruence (w z)) (U : Domains D)
    (hp : Preserves P w) (hj : Preserves J w)
    (closed : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (a : Fin s → D z) (ha : ∀ i, a i ∈ survivesClass P J z ρ.toSetoid U) :
    w z a ∈ survivesClass P J z ρ.toSetoid U := by
  choose f sol inside using ha
  refine ⟨fun x => w x (fun j => f j x),fun c => hj c (fun j => proj _ (f j)) (fun j => sol j c),?_⟩
  intro y
  apply hullMix hp (U := fun j => inClass z ρ.toSetoid U (a j)) (V := inClass z ρ.toSetoid U (w z a))
    _ y _ (fun j => inside j y)
  intro x b side
  refine ⟨closed x b (fun j => (side j).1),?_⟩
  rintro rfl
  exact ρ.stable (fun j => (side j).2 rfl)

theorem sameClass (z : X) (ρ : Setoid (D z)) (U : Domains D) {a b : D z} (e : ρ.r a b) :
    a ∈ survivesClass P J z ρ U ↔ b ∈ survivesClass P J z ρ U := by
  have rows : inClass z ρ U a = inClass z ρ U b := by
    funext x; ext v
    exact ⟨fun h => ⟨h.1,fun eq => ρ.trans (ρ.symm e) (h.2 eq)⟩,
      fun h => ⟨h.1,fun eq => ρ.trans e (h.2 eq)⟩⟩
  unfold survivesClass
  simp only [Set.mem_ofPred_eq,rows]

variable {p : ℕ} [Fact p.Prime]

theorem primeAffineSubset {L : Set (ZMod p)}
    (translate : ∀ x ∈ L, ∀ a ∈ L, ∀ b ∈ L, x + (b-a) ∈ L) :
    L.Subsingleton ∨ L = Set.univ := by
  classical
  by_cases singleton : L.Subsingleton
  · exact Or.inl singleton
  right
  obtain ⟨a,ha,b,hb,ne⟩ : ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
    by_contra! eq
    exact singleton (fun x hx y hy => eq x hx y hy)
  have diff : b-a ≠ 0 := sub_ne_zero.mpr ne.symm
  have walk (n : ℕ) : a + (n : ZMod p) * (b-a) ∈ L := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      simpa [Nat.cast_succ,add_mul,add_assoc] using translate _ ih a ha b hb
  apply Set.eq_univ_of_forall
  intro c
  let k := (c-a)/(b-a)
  have land : a + (k.val : ZMod p) * (b-a) = c := by
    rw [ZMod.natCast_zmod_val,show k = (c-a)/(b-a) from rfl,div_mul_cancel₀ _ diff]
    abel
  exact land ▸ walk k.val

/-- For an additive quotient of prime order, every allowed root label
set is empty, a singleton, or the entire quotient. The ternary minor is
computed on the unrestricted root algebra before projection. -/
theorem affineClassShape (z : X) (ρ : Congruence (w z)) (U : Domains D)
    (hp : Preserves P w) (hj : Preserves J w)
    (closed : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (π : D z → ZMod p) (i j : Fin s) (_ne : i ≠ j)
    (minor : ∀ x a b, π (w z (fun k => if k = i then x else if k = j then b else a)) =
      π x + (π b - π a)) :
    (π '' survivesClass P J z ρ.toSetoid U).Subsingleton ∨
      π '' survivesClass P J z ρ.toSetoid U = Set.univ := by
  apply primeAffineSubset
  rintro _ ⟨x,hx,rfl⟩ _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  refine ⟨_,classClosed z ρ U hp hj closed _ ?_,minor x a b⟩
  intro k
  split_ifs <;> assumption

/-- All permitted label sets below are projections of actual trial
solutions. If there is no common label, either one system rejects every
label or two systems force distinct labels. -/
theorem affineClassConflict {I : Type} (family : I → Instance X D)
    (z : X) (ρ : Congruence (w z)) (U : Domains D) (hp : Preserves P w)
    (hj : ∀ k, Preserves (family k) w) (closed : ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x)
    (π : D z → ZMod p) (onto : Function.Surjective π) (kernel : ∀ a b, π a = π b → ρ.r a b)
    (i j : Fin s) (ne : i ≠ j)
    (minor : ∀ x a b, π (w z (fun k => if k = i then x else if k = j then b else a)) =
      π x + (π b - π a))
    (empty : ∀ b, ∃ k, b ∉ survivesClass P (family k) z ρ.toSetoid U) :
    let L := fun k => π '' survivesClass P (family k) z ρ.toSetoid U
    (∃ k, L k = ∅) ∨ ∃ k l a b, a ≠ b ∧ L k = {a} ∧ L l = {b} := by
  classical
  let L := fun k => π '' survivesClass P (family k) z ρ.toSetoid U
  have misses (v : ZMod p) : ∃ k, v ∉ L k := by
    obtain ⟨a,rfl⟩ := onto v
    obtain ⟨k,dead⟩ := empty a
    refine ⟨k,?_⟩
    rintro ⟨b,hb,eq⟩
    exact dead ((sameClass z ρ.toSetoid U (kernel b a eq)).mp hb)
  by_cases h : ∃ k, L k = ∅
  · exact Or.inl h
  have unique {k : I} {x y : ZMod p} (hx : x ∈ L k) (hy : y ∉ L k) : L k = {x} := by
    rcases affineClassShape z ρ U hp (hj k) closed π i j ne minor with one | all
    · exact Set.ext fun b => ⟨fun hb => one hb hx,fun eq => (show b = x from eq) ▸ hx⟩
    · exact (hy ((Set.ext_iff.mp (show L k = Set.univ from all) y).mpr trivial)).elim
  obtain ⟨k,notZero⟩ := misses 0
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr (fun e => h ⟨k,e⟩)
  obtain ⟨l,notA⟩ := misses a
  obtain ⟨b,hb⟩ := Set.nonempty_iff_ne_empty.mpr (fun e => h ⟨l,e⟩)
  exact Or.inr ⟨k,l,a,b,fun e => notA (e ▸ hb),unique ha notZero,unique hb notA⟩
end
end Question13.Geometry.ClassGluing
