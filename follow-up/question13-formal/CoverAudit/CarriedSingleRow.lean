import CoverAudit.CarriedPrivateMembers

/-! If the classes around a critical witness already forbid its marked
row, the one-row instance supplies parent paths directly. All values
outside that row can be assigned independently. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D} {z : X} {δ : Congruence (w z)}

private def single (P : Instance X D) (c : P.C) : Instance X D where
  C := Unit
  scope _ := P.scope c
  rel _ := P.rel c

private def fill (c : P.C) (t : Local D (P.scope c)) (a : Assign D) (x : X) : D x :=
  if h : x ∈ P.scope c then t ⟨x,h⟩ else a x

omit [Finite X] [∀ x, Finite (D x)] in
private theorem fillSol (c : P.C) {t : Local D (P.scope c)} (ht : t ∈ P.rel c) (a : Assign D) :
    fill c t a ∈ (single P c).Sol := by
  intro u
  change proj (P.scope c) (fill c t a) ∈ P.rel c
  have eq : proj (P.scope c) (fill c t a) = t := funext (fun i => by simp [proj, fill, i.property])
  rwa [eq]

omit [Finite X] [∀ x, Finite (D x)] in
private theorem fullSingle (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (c : P.C)
    (ne : (P.rel c).Nonempty) : SolutionSubdirect (single P c) := by
  classical
  intro x a
  let default := Function.update (fun y => (inh y).some) x a
  by_cases hx : x ∈ P.scope c
  · obtain ⟨t,yes,hit⟩ := sd c ⟨x,hx⟩ a
    exact ⟨fill c t default,fillSol c yes default,by simpa [fill, hx] using hit⟩
  · obtain ⟨t,yes⟩ := ne
    exact ⟨fill c t default,fillSol c yes default,by simp [fill, hx, default]⟩

theorem pathOfBlockedRow (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (rect : RectangularAtoms P) (c : P.C) (i : P.scope c) (a : Assign D) (au : Inside U a)
    (critical : CriticalIn P w c (classBox U (carriedDivisors P w U δ) a))
    (no : ¬ ∃ t ∈ P.rel c, ∀ j, t j ∈ classBox U (carriedDivisors P w U δ) a j.val) :
    CarriesPath P δ (relativeFork P w T.poly T.subdirect rect (node P c i)) := by
  classical
  let F := single P c
  let _ : Subsingleton F.C := inferInstanceAs (Subsingleton Unit)
  let W := classBox U (carriedDivisors P w U δ) a
  have weak : Weaker P id F := fun _ => ⟨c,fun j => j.property,fun _ h => h⟩
  have poly : Preserves F w := fun _ => T.poly c
  have sub : SubdirectAtoms F := fun _ => T.subdirect c
  have rectangular : RectangularAtoms F := fun _ => rect c
  have each (u : F.C) : CriticalIn F w u W := by
    obtain ⟨g,inside,_,miss,all⟩ := critical.witness
    exact ⟨critical.essential,g,inside,fun _ diff => (diff (Subsingleton.elim ..)).elim,miss,all⟩
  let H : ConnectedForks F w := {
    δ := relativeFork F w poly sub rectangular
    fork := fun _ _ _ _ => Iff.rfl
    rect := rectangular
    irreducible := fun j => irreducibleOfOutside poly sub j.2.1 ⟨j.1,j.2.2⟩ (rectangular _ _) (outsideOfCriticalIn (each _))
    connected := by
      intro c d
      obtain rfl := Subsingleton.elim c d
      exact .refl }
  obtain ⟨t,ht,_,small⟩ := T.one c i (a i.val) (au _)
  have large : TrialSol F U := by
    refine ⟨fill c t a,fillSol c ht a,fun x => ?_⟩
    by_cases h : x ∈ P.scope c
    · simpa [fill, h] using small ⟨x,h⟩
    · simpa [fill, h] using au x
  have dead : ¬ TrialSol F W := fun ⟨g,sol,inside⟩ => no ⟨proj _ g,sol (),fun j => inside j.val⟩
  exact pathsFromMaskedChild inh weak hw sp H poly (fullSingle inh T.subdirect c (T.atoms c)) T.strong large
    dead each (carriedDivisors P w U δ) a au rfl (fun _ _ m => m) () i

end
end Question13.Geometry.LinearDescent.Fibres
