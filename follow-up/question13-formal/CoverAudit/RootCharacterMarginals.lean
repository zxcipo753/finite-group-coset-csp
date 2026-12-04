import CoverAudit.CentralRootCharacters

/-! A separating root row excludes a single integer table of mass one
on predecessor solutions with all prescribed unary class marginals.
No sign condition is imposed on the integer coefficients. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
open scoped BigOperators
noncomputable section

theorem signedMarginalRow {E G I : Type} {V : I → Type} [Fintype I] [AddCommGroup G]
    (μ : E →₀ ℤ) (unit : mass μ = Finsupp.single () 1)
    (read : ∀ i, E → V i) (weight : ∀ i, V i → G) (b : ∀ i, V i)
    (dirac : ∀ i, μ.mapDomain (read i) = Finsupp.single (b i) 1)
    (rhs : G) (row : ∀ f, ∑ i, weight i (read i f) = rhs) :
    ∑ i, weight i (b i) = rhs := by
  classical
  have atPoint {K : Type} (proj : E → K) (g : K → G) (c : K)
      (eq : μ.mapDomain proj = Finsupp.single c 1) :
      μ.sum (fun f n => n • g (proj f)) = g c := by
    rw [← Finsupp.sum_mapDomain_index (h := fun k (n : ℤ) => n • g k)
      (fun _ => zero_zsmul _) (fun k a b => add_zsmul (g k) a b),eq]
    simp
  calc
    ∑ i, weight i (b i) = ∑ i, μ.sum (fun f n => n • weight i (read i f)) :=
      Finset.sum_congr rfl (fun i _ => (atPoint (read i) (weight i) (b i) (dirac i)).symm)
    _ = μ.sum (fun f n => n • ∑ i, weight i (read i f)) := by
      simp only [Finsupp.sum,Finset.smul_sum]
      exact Finset.sum_comm
    _ = μ.sum (fun _ n => n • rhs) := by simp only [row]
    _ = rhs := atPoint (fun _ => ()) (fun _ => rhs) () unit

variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)} {c : P.C}

abbrev RootPredecessorSolutions (A : RootRowTrial P w U z δ c) :=
  {f : Assign (D ∘ A.parent) // f ∈ A.J.Sol ∧ ∀ y, f y ∈ U (A.parent y)}

def rootBlockClass (δ : Congruence (w z)) (U : Restriction D) (a : U z) :
    Quotient (Setoid.comap (Subtype.val : U z → D z) δ.toSetoid) := Quotient.mk _ a

theorem RootCharacterRow.noCommonSignedMarginal {A : RootRowTrial P w U z δ c} {cl : Closed (w z) (U z)}
    (L : RootCharacterRow A cl) : ¬ ∃ μ : RootPredecessorSolutions A →₀ ℤ,
      mass μ = Finsupp.single () 1 ∧ ∀ i : L.sites,
        μ.mapDomain (fun f => rootBlockClass δ U (rootEntry (L.own i) (f.property.2 i.val))) =
          Finsupp.single (rootBlockClass δ U ⟨A.value,A.inside⟩) 1 := by
  rintro ⟨μ,massOne,prescribed⟩
  let read (i : L.sites) (f : RootPredecessorSolutions A) :=
    rootBlockClass δ U (rootEntry (L.own i) (f.property.2 i.val))
  let weight (i : L.sites) : Quotient (Setoid.comap (Subtype.val : U z → D z) δ.toSetoid) → AddCircle (1 : ℚ) :=
    Quotient.lift (L.weight i) (fun a b r => L.respects i a b r)
  have h := signedMarginalRow μ massOne read weight (fun _ => rootBlockClass δ U ⟨A.value,A.inside⟩)
    prescribed L.rhs (fun f => L.equation f.val f.property.1 f.property.2)
  apply L.nonzero
  rw [← h]
  exact Finset.sum_eq_zero (fun i _ => L.atRoot i)

end
end Question13.Geometry.LinearDescent.Fibres
