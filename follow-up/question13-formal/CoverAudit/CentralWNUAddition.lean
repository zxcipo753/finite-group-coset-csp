import CoverAudit.RootFamilyGluing
import CentralCoordinates

/-! On a totally central special WNU algebra the given operation is
the sum of all its inputs in suitable abelian group coordinates.
The proof computes one coordinate increment at a time. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational Special Induction
open scoped BigOperators
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

/-- Term matrices in a surjective image lift with all four entries.
The two chosen representatives of equal top entries may differ. -/
theorem abelianImage {f : A → B} (hom : OpHom f w v) (onto : Function.Surjective f)
    (hc : CentralMod w ⊤ (Setoid.ker f)) : CentralMod v ⊤ ⊥ := by
  intro a b c d sq same
  have lift {a b c d : B} (sq : Square v ⊤ a b c d) :
      ∃ x y z t, Square w ⊤ x y z t ∧ f x = a ∧ f y = b ∧ f z = c ∧ f t = d := by
    induction sq with
    | row a c =>
      obtain ⟨x,rfl⟩ := onto a
      obtain ⟨z,rfl⟩ := onto c
      exact ⟨x,x,z,z,.row ..,rfl,rfl,rfl,rfl⟩
    | @col a b _ =>
      obtain ⟨x,rfl⟩ := onto a
      obtain ⟨y,rfl⟩ := onto b
      exact ⟨x,y,x,y,.col trivial,rfl,rfl,rfl,rfl⟩
    | op _ ih =>
      choose x y z t edges fx fy fz ft using ih
      exact ⟨w x,w y,w z,w t,.op edges,(hom _).trans (congrArg v (funext fx)),
        (hom _).trans (congrArg v (funext fy)),(hom _).trans (congrArg v (funext fz)),
        (hom _).trans (congrArg v (funext ft))⟩
  obtain ⟨x,y,z,t,h,rfl,rfl,rfl,rfl⟩ := lift sq
  exact hc h same

theorem abelianWnuSum (hw : WNU w) (sp : IsSpecial w) (hc : CentralMod w ⊤ ⊥) (o : A) :
    ∃ (G : Type) (_ : AddCommGroup G) (π : A ≃ G), π o = 0 ∧ ∀ a, π (w a) = ∑ i, π (a i) := by
  classical
  let top : Congruence w := {toSetoid := ⊤,stable := fun _ => trivial}
  let i : Fin s := ⟨0,by have := hw.1; omega⟩
  let j : Fin s := ⟨1,by have := hw.1; omega⟩
  have ne : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨L,ht,term⟩ := minorLayer w top hw sp hc i j ne
  have all (x y : A) : L.η.r x y := ht ▸ (show top.r x y from trivial)
  let S : Central.Algebra A := {
    m := L.d
    diagLeft := fun x y => L.left (all x y)
    diagRight := fun x y => L.right (all x y)
    η := L.η
    compat := L.compatible
    central := L.central }
  let π : A ≃ S.Fiber o := {
    toFun := fun x => ⟨x,all o x⟩
    invFun := fun x => x.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have rectangle {a b c d : A} (q : Square w ⊤ a b c d) : L.d c a b = d := by
    have aux : Square w ⊤ (L.d a a b) (L.d b b b) (L.d c a b) (L.d d b b) := by
      rw [term]
      apply Square.op
      intro k
      unfold triple
      split_ifs
      · exact q
      · exact .row b b
      · exact .col trivial
    rw [L.left (all a b),L.left (all b b),L.right (all d b)] at aux
    exact hc aux rfl
  have insertValue (a : Fin s → A) (n : Fin s) (x : A) :
      π (w (Function.update a n x)) = π (w (Function.update a n o)) + π x := by
    have sq : Square w ⊤ (w (fun _ => o)) (w (exceptAt o x n))
        (w (Function.update a n o)) (w (Function.update a n x)) := by
      apply Square.op
      intro k
      by_cases eq : k = n
      · subst k
        simpa only [except_eq,Function.update_self] using (Square.col (w := w) (θ := ⊤) (a := o) (b := x) trivial)
      · simpa only [except_eq,Function.update_of_ne eq] using (Square.row (w := w) (θ := ⊤) o (a k))
    rw [hw.2.1,exceptionOnClass w top hw sp hc (a := o) (b := x) trivial n] at sq
    exact Central.Algebra.Fiber.ext (rectangle sq).symm
  refine ⟨S.Fiber o,inferInstance,π,rfl,fun a => ?_⟩
  let part (F : Finset (Fin s)) (k : Fin s) := if k ∈ F then a k else o
  have sum (F : Finset (Fin s)) : π (w (part F)) = ∑ k ∈ F, π (a k) := by
    induction F using Finset.induction_on with
    | empty => simpa [part,hw.2.1] using (show π o = 0 from rfl)
    | @insert n F nn ih =>
      have withNew : Function.update (part F) n (a n) = part (insert n F) := by
        funext k; by_cases eq : k = n <;> simp [part,eq]
      have withOld : Function.update (part F) n o = part F := by
        funext k; by_cases eq : k = n <;> simp [part,eq,nn]
      have h := insertValue (part F) n (a n)
      rw [withNew,withOld,ih] at h
      rw [Finset.sum_insert nn]
      exact h.trans (add_comm ..)
  simpa [part] using sum Finset.univ

end
end Question13.Geometry.LinearDescent.Fibres
