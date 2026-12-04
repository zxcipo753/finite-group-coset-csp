import CoverAudit.ComponentBoundary

/-! The number of independently connected pieces at one original variable
is bounded by its finite sort. Simultaneous repairs are measured by actual
primitive forks, including when the requested value has to work at several
incidences of the same component. -/
namespace Question13.Geometry.ForkComponents
open Coh Descent ComponentAssembly
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

private theorem replaceValue [DecidableEq X] (S : Set P.C) {g : Assign D} (sol : g ∈ (subsystem P S).Sol)
    (rect : RectangularAtoms P) (x : X) (v : D x)
    (legal : ∀ c ∈ S, ∀ hx : x ∈ P.scope c, Fork (P.rel c) ⟨x,hx⟩ (g x) v) :
    Function.update g x v ∈ (subsystem P S).Sol := by
  intro c
  let R := P.rel c.1
  let t := proj (P.scope c.1) g
  by_cases hit : x ∈ P.scope c.1
  · let i : P.scope c.1 := ⟨x,hit⟩
    obtain ⟨u,hu,r,hr,ui,ri,off⟩ := legal c.1 c.2 hit
    have legalRow := rect c.1 i t (sol c) u hu r hr ui.symm off
    have eq : Function.update t i (r i) = proj (P.scope c.1) (Function.update g x v) := by
      funext j
      by_cases same : j = i
      · subst j; simpa [i,proj] using ri
      · have ne : j.1 ≠ x := fun h => same (Subtype.ext h)
        exact (Function.update_of_ne same ..).trans (Function.update_of_ne ne ..).symm
    exact (congrArg (· ∈ R) eq).mp legalRow
  · have eq : proj (P.scope c.1) (Function.update g x v) = t :=
      funext fun j => Function.update_of_ne (show j.1 ≠ x from fun e => hit (e ▸ j.2)) ..
    exact (congrArg (· ∈ R) eq).mpr (sol c)

abbrev IncidentPieces (P : Instance X D) (δ : (i : Node P) → Congruence (w i.1)) (x : X) :=
  {S : Pieces δ // Active P S.1 x}

theorem incidentPieceBound [Finite X] [DecidableEq X] [∀ x, Finite (D x)] (poly : Preserves P w)
    (sd : SubdirectAtoms P) (cr : Crucial P w) (rect : RectangularAtoms P) (x : X) :
    Nat.card (IncidentPieces P (relativeFork P w poly sd rect) x) ≤
      2 ^ (Nat.card (D x) * Nat.card (D x)) := by
  classical
  let δ := relativeFork P w poly sd rect
  let I := IncidentPieces P δ x
  choose row belongs active using fun i : I => i.2
  let key (i : I) : Set (D x × D x) := {ab | Fork (P.rel (row i)) ⟨x,active i⟩ ab.1 ab.2}
  have identifies (i : I) : piece δ (row i) = i.1.1 := by
    obtain ⟨k,eq⟩ := i.1.2
    exact (samePiece (δ := δ) (c := k) (d := row i) (eq.symm ▸ belongs i)).symm.trans eq
  have inject : Function.Injective key := by
    intro i j eq
    have same (a b : D x) : Fork (P.rel (row i)) ⟨x,active i⟩ a b ↔
        Fork (P.rel (row j)) ⟨x,active j⟩ a b := Set.ext_iff.mp eq (a,b)
    have edge := adjacentOfEqualFork poly sd rect x (active i) (active j) (crucialTuple P w poly cr _) same
    exact Subtype.ext (Subtype.ext ((identifies i).symm.trans ((samePiece (Relation.ReflTransGen.single edge)).trans (identifies j))))
  have bound := Nat.card_le_card_of_injective key inject
  let _ := Fintype.ofFinite (D x)
  simpa [I,δ,Nat.card_eq_fintype_card] using bound

/-- At a boundary variable take the genuine component solutions witnessing
feasibility after that variable is dropped. There is no original value which
can be substituted into all their incident row forks simultaneously. -/
theorem failedSimultaneousRepair {I : Type} [DecidableEq X] [DecidableEq I] {parts : I → Set P.C}
    (rect : RectangularAtoms P) (M : MinimalConflict P parts) (x : X) (marked : x ∈ M.boundary) :
    ∃ (f : Assign D) (g : M.selected → Assign D),
      (∀ i, g i ∈ (subsystem P (parts i.1)).Sol) ∧
      (∀ i y, y ∈ M.boundary.erase x → Active P (parts i.1) y → g i y = f y) ∧
      ¬ ∃ v : D x, ∀ (i : M.selected) c, c ∈ parts i.1 → ∀ hx : x ∈ P.scope c,
        Fork (P.rel c) ⟨x,hx⟩ (g i x) v := by
  classical
  obtain ⟨f,solutions⟩ := M.dropVariable x marked
  choose g sol agrees using fun i : M.selected => solutions i.1 i.2
  refine ⟨f,g,sol,agrees,?_⟩
  rintro ⟨v,common⟩
  apply M.dead
  refine ⟨Function.update f x v,fun i hi => ?_⟩
  let j : M.selected := ⟨i,hi⟩
  refine ⟨Function.update (g j) x v,replaceValue _ (sol j) rect x v (common j),?_⟩
  intro y hy hit
  by_cases e : y = x
  · subst y; simp
  · simpa [Function.update_of_ne e] using agrees j y (Finset.mem_erase.mpr ⟨e,hy⟩) hit

/-- A compatible relation on the incident component values. Its arity is
bounded by incidentPieceBound. Each argument is one value at the original
sort, even if that component contains many constraints using the variable. -/
def commonValue [DecidableEq X] (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (x : X) (a : IncidentPieces P (relativeFork P w poly sd rect) x → D x) : Prop :=
  ∃ v : D x, ∀ i c, c ∈ i.1.1 → ∀ h : x ∈ P.scope c, Fork (P.rel c) ⟨x,h⟩ (a i) v

theorem commonValueClosed [DecidableEq X] (poly : Preserves P w) (sd : SubdirectAtoms P)
    (rect : RectangularAtoms P) (x : X) (a : Fin s → IncidentPieces P (relativeFork P w poly sd rect) x → D x)
    (good : ∀ j, commonValue poly sd rect x (a j)) : commonValue poly sd rect x (fun i => w x (fun j => a j i)) := by
  choose v hit using good
  exact ⟨w x v,fun i c hc h => (forkCongruence P w poly sd c ⟨x,h⟩ (rect c _)).stable (fun j => hit j i c hc h)⟩

open scoped Classical in
/-- A failed synchronization in the primitive component system forces a
proper relation at a single finite sort. All arguments of the forbidden
tuple come from actual component solutions (including unselected pieces). -/
theorem interfaceFailure [Finite X] [DecidableEq X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P) (x : X)
    (full : ∀ S : Pieces (relativeFork P w poly sd rect), SolutionSubdirect (subsystem P S.1))
    (M : MinimalConflict P (fun S : Pieces (relativeFork P w poly sd rect) => S.1)) (marked : x ∈ M.boundary) :
    ∃ g : (S : Pieces (relativeFork P w poly sd rect)) → Assign D,
      (∀ S, g S ∈ (subsystem P S.1).Sol) ∧ ¬ commonValue poly sd rect x (fun i => g i.1 x) := by
  classical
  obtain ⟨_,chosen,legal,_,blocked⟩ := failedSimultaneousRepair rect M x marked
  let fallback (S : Pieces (relativeFork P w poly sd rect)) := (full S x (Classical.choice (inh x))).choose
  let g (S : Pieces (relativeFork P w poly sd rect)) := if h : S ∈ M.selected then chosen ⟨S,h⟩ else fallback S
  refine ⟨g,fun S => ?_,?_⟩
  · by_cases h : S ∈ M.selected
    · simpa [g,h] using legal ⟨S,h⟩
    · simpa [g,h,fallback] using (full S x (Classical.choice (inh x))).choose_spec.1
  · rintro ⟨v,good⟩
    refine blocked ⟨v,fun i c hc hx => ?_⟩
    let j : IncidentPieces P (relativeFork P w poly sd rect) x := ⟨i.1,c,hc,hx⟩
    simpa [g,j,i.2] using good j c hc hx
end
end Question13.Geometry.ForkComponents
