import CoverAudit.TreePairTrials
import CoverAudit.UniformRepairBound

/-! A proper ternary-absorbing restriction at a single sort gives a
nonempty one-consistent domain reduction. Any two marked copies of that
sort on a tree can use the same value. Ternary absorption combines these
pairwise solutions into one solution meeting all copies of the restriction. -/
namespace Question13.Geometry.TreeReduction.PairTrials
open Coh Descent AbsorbingTrace CriticalRectangles
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {s : ℕ} {w : Operation D (Fin s)} {x z : X}

def rootBox (z : X) (B : Set (D z)) (y : X) := {b : D y | ∀ e : y = z, e ▸ b ∈ B}

theorem profileRealizes {B : Set (D z)} (T : Tree P x) {a : D x} {f : Marks z T → D z}
    (valid : Profile z T a f) (inside : ∀ i, f i ∈ B) : Realizes (rootBox z B) T a := by
  induction T with
  | leaf y => exact fun e => (valid ⟨e⟩) ▸ inside ⟨e⟩
  | glue L R l r =>
    exact ⟨l valid.1 (fun i => inside (.inl i)),r valid.2 (fun j => inside (.inr j))⟩
  | atom c i F ih =>
    obtain ⟨t,ht,eq,branches⟩ := valid
    exact ⟨t,ht,eq,fun j => ih j (branches j) (fun k => inside ⟨j,k⟩)⟩

theorem profileMix {N : Type} (op : Operation D N) (poly : Preserves P op) (T : Tree P x)
    (a : N → D x) (f : N → Marks z T → D z) (fits : ∀ j, Profile z T (a j) (f j)) :
    Profile z T (op x a) (fun i => op z (fun j => f j i)) := by
  induction T with
  | leaf y =>
    rintro ⟨rfl⟩
    exact congrArg (op _) (funext fun j => fits j ⟨rfl⟩)
  | glue L R l r =>
    exact ⟨l a (fun j => f j ∘ Sum.inl) (fun j => (fits j).1),
      r a (fun j => f j ∘ Sum.inr) (fun j => (fits j).2)⟩
  | atom c i F ih =>
    choose t ht eq branches using fits
    exact ⟨onScope op t,poly c t ht,congrArg (op i.val) (funext eq),
      fun j => ih j (fun n => t n j) (fun n k => f n ⟨j,k⟩) (fun n => branches n j)⟩

theorem ternaryTree (sd : SubdirectAtoms P) (cc : ClosedPaths P) (poly : Preserves P w)
    (inh : Nonempty (D x)) (B : Set (D z)) (ne : B.Nonempty) (t : WTerm s (Fin 3))
    (absorb : UnaryAbsorbs (w z) t B Set.univ) (T : Tree P x) :
    ∃ a, Realizes (rootBox z B) T a := by
  classical
  let R : Set (Marks z T → D z) := {f | ∃ a, Profile z T a f}
  let op (v : Fin 3 → Marks z T → D z) := fun i => t.eval (w z) (fun j => v j i)
  have closed (v : Fin 3 → Marks z T → D z) (hv : ∀ j, v j ∈ R) : op v ∈ R := by
    choose a fits using hv
    exact ⟨_,profileMix (fun x => t.eval (w x)) (t.preserves poly) T a v fits⟩
  have test := absorbingIntersection (m := 3) (by decide) R op closed (fun i f => f i ∈ B)
    (fun i v _ j rest => absorb (fun k => v k i) (fun _ => trivial) j rest)
  obtain ⟨b,inside⟩ := ne
  have pair (i j : Marks z T) : ∃ f ∈ R, f i ∈ B ∧ f j ∈ B := by
    obtain ⟨a,f,hf,first,second⟩ := pairOfMarks sd cc T i j b
    exact ⟨f,⟨a,hf⟩,first ▸ inside,second ▸ inside⟩
  obtain ⟨f,⟨a,valid⟩,hit⟩ := test.mpr (by
    intro S size
    by_cases two : S.card = 2
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨f,hf,hi,hj⟩ := pair i j
      refine ⟨f,hf,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with e | h
      · exact e ▸ hi
      · exact (Finset.mem_singleton.mp h) ▸ hj
    · by_cases one : S.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
        obtain ⟨f,hf,hi,_⟩ := pair i i
        exact ⟨f,hf,fun j hj => (Finset.mem_singleton.mp hj) ▸ hi⟩
      · have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨f,hf⟩ := free (z := z) sd T (Classical.choice inh)
        exact ⟨f,⟨_,hf⟩,by simp [empty]⟩)
  exact ⟨a,profileRealizes T valid hit⟩

/-- The same term absorbs from the entire original domain at every
sort of the resulting hull, independently of the size of the tree. -/
theorem ternaryHull [∀ y, Finite (D y)] (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (poly : Preserves P w) (inh : ∀ y, Nonempty (D y)) (B : Set (D z)) (ne : B.Nonempty)
    (t : WTerm s (Fin 3)) (absorb : UnaryAbsorbs (w z) t B Set.univ) :
    let H := Hull P (rootBox z B)
    H ≤ rootBox z B ∧ OneConsistent P H ∧ (∀ y, (H y).Nonempty) ∧
      ∀ y, UnaryAbsorbs (w y) t (H y) Set.univ := by
  classical
  intro H
  refine ⟨hull_le P _,hull_consistent P _,?_,?_⟩
  · intro y
    obtain ⟨T,e⟩ := uniformTree (P := P) (fun _ : Unit => rootBox z B) y
    obtain ⟨a,ha⟩ := ternaryTree sd cc poly (inh y) B ne t absorb T
    exact ⟨a,(e () a).mp ha⟩
  · intro y a _ j rest
    let U (i : Fin 3) : Domains D := if i = j then (fun _ => Set.univ) else rootBox z B
    refine ClassGluing.hullMix (w := fun x => t.eval (w x)) (t.preserves poly)
      (U := U) (V := rootBox z B) ?_ y a ?_
    · intro x v hv e
      subst x
      apply absorb v (fun _ => trivial) j
      intro i nij
      have inBox : v i ∈ rootBox z B z := by simpa [U,nij] using hv i
      exact inBox rfl
    · intro i
      by_cases eq : i = j
      · subst i
        simp only [U,ite_eq_left rfl]
        intro T
        have full {k : X} (S : Tree P k) (b : D k) : Realizes (fun _ => Set.univ) S b := by
          induction S with
          | leaf => trivial
          | glue _ _ l r => exact ⟨l b,r b⟩
          | atom c i F ih =>
            obtain ⟨row,yes,rfl⟩ := sd c i b
            exact ⟨row,yes,rfl,fun k => ih k (row k)⟩
        exact full T _
      · simpa [U,eq] using rest i eq

end
end Question13.Geometry.TreeReduction.PairTrials
