import Mathlib.Data.Finsupp.Basic

/-! Integer witnesses on a system of contexts. On a CSP instance the index
preorder is inclusion of the contexts of cardinality at most the chosen width,
and the sections are the retained legal assignments. -/
namespace PinnedTransport

abbrev Restriction {I : Type*} [Preorder I] (S : I → Type*) :=
  ∀ {i j : I}, i ≤ j → S j → S i

def Witness {I : Type*} [Preorder I] {S : I → Type*} (restrict : Restriction S)
    (i : I) (s : S i) (w : (j : I) → S j →₀ ℤ) : Prop :=
  (∀ j, Finsupp.mapDomain (fun _ : S j => ()) (w j) = Finsupp.single () 1) ∧
  (∀ (j l : I) (h : j ≤ l), Finsupp.mapDomain (restrict h) (w l) = w j) ∧
  w i = Finsupp.single s 1

structure Stable {I : Type*} [Preorder I] (S : I → Type*) (restrict : Restriction S) : Prop where
  inhabited : ∀ i, Nonempty (S i)
  extendsSections : ∀ i j (h : i ≤ j), Function.Surjective (restrict h)
  pinned : ∀ i (s : S i), ∃ w, Witness restrict i s w

/-- A natural map onto a retained image family sends one compatible integer
witness for each preimage pin to one such witness for the image pin. -/
theorem push_stable {I : Type*} [Preorder I] {S T : I → Type*}
    (rs : Restriction S) (rt : Restriction T) (φ : ∀ i, S i → T i)
    (onto : ∀ i, Function.Surjective (φ i))
    (commutes : ∀ i j (h : i ≤ j) (u : S j), φ i (rs h u) = rt h (φ j u))
    (source : Stable S rs) : Stable T rt := by
  classical
  constructor
  · exact fun i => (source.inhabited i).map (φ i)
  · intro i j h t
    obtain ⟨s, rfl⟩ := onto i t
    obtain ⟨u, rfl⟩ := source.extendsSections i j h s
    exact ⟨φ j u, (commutes i j h u).symm⟩
  · intro i t
    obtain ⟨s, rfl⟩ := onto i t
    obtain ⟨w, hmass, hcompat, hpin⟩ := source.pinned i s
    refine ⟨fun j => Finsupp.mapDomain (φ j) (w j), ?_, ?_, ?_⟩
    · intro j
      rw [← Finsupp.mapDomain_comp]
      exact hmass j
    · intro j l h
      change Finsupp.mapDomain (rt h) (Finsupp.mapDomain (φ l) (w l)) = Finsupp.mapDomain (φ j) (w j)
      rw [← hcompat j l h, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      apply Finsupp.mapDomain_congr
      exact fun u _ => (commutes j l h u).symm
    · change Finsupp.mapDomain (φ i) (w i) = Finsupp.single (φ i s) 1
      rw [hpin, Finsupp.mapDomain_single]

#print axioms push_stable
end PinnedTransport
