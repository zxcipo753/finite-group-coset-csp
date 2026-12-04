import CoverAudit.CarriedSingleRow

/-! For each marked parent constraint, take every dividing class carried
by a path from the common root. If its row is infeasible in this box,
use that row alone. Otherwise the marked assignment survives the root
hull, and its exact row is retained in a connected private weakening. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

private def rowPaths (r : (S : Finset X) × Set (Local D S)) : Prop :=
  ∀ i : r.1, ∃ γ : Congruence (w i.val), (∀ a b, γ.r a b ↔ Fork r.2 i a b) ∧ CarriesPath P δ γ

private theorem sameFork {A : Type} {op : (Fin s → A) → A} {α β : Congruence op}
    (read : ∀ a b, α.r a b ↔ β.r a b) : α = β := by
  have eq := Setoid.ext read
  cases α; cases β; cases eq; rfl

theorem synchronizedParentPath (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (div : Divides (w z) (U z) δ) (off : ∃ a b, ¬ δ.r a b) (rect : RectangularAtoms P)
    (fam : ConnectedRootFamily P w U z δ) (c : P.C) (i : P.scope c) :
    CarriesPath P δ (relativeFork P w T.poly T.subdirect rect (node P c i)) := by
  classical
  obtain ⟨a,au,others,miss,closed⟩ := (T.rows c).witness
  let K := carriedDivisors P w U δ
  let W := classBox U K a
  let V := inClass z δ.toSetoid U (a z)
  have atMark (x) : a x ∈ W x := ⟨au x,fun η _ => η.refl _⟩
  have pin : CriticalIn P w c W := ⟨(T.rows c).essential,a,atMark,others,miss,closed⟩
  by_cases feasible : ∃ t ∈ P.rel c, ∀ j, t j ∈ W j.val
  · have occ (d : P.C) : ∃ t ∈ P.rel d, ∀ j, t j ∈ W j.val := by
      by_cases eq : d=c
      · exact eq ▸ feasible
      · exact ⟨proj _ a,others d eq,fun j => atMark j.val⟩
    have stable := consistentCarriedBox hw sp T.poly T.subdirect T.strong free T.one a occ
    have sub : W ≤ V := by
      intro x v h
      refine ⟨h.1,fun e => ?_⟩
      subst x; exact δ.symm (h.2 δ ⟨div,rootCarriesSelf off⟩)
    have inH := le_hull_of_consistent sub stable
    have crit : CriticalIn P w c (Hull P V) :=
      ⟨(T.rows c).essential,a,fun x => inH x (atMark x),others,miss,closed⟩
    obtain ⟨I,_,F,props,kill,priv⟩ := fam
    obtain ⟨j,dead⟩ := kill (a z)
    obtain ⟨weak,poly,full,_,⟨H⟩,large⟩ := props j
    obtain ⟨d,retained⟩ := retainedTypedRow weak poly dead crit
    obtain ⟨b,no,each,_⟩ := priv j
    have paths : rowPaths (P := P) (δ := δ) (typedRow (F j) d) := fun l =>
      ⟨H.δ (node (F j) d l),H.fork d l,pathsFromPrivateHull inh hw sp T free div off weak H poly full large b no each d l⟩
    obtain ⟨γ,read,yes⟩ := (show rowPaths (P := P) (δ := δ) (typedRow P c) from retained ▸ paths) i
    have ident : γ = relativeFork P w T.poly T.subdirect rect (node P c i) := sameFork read
    exact ident ▸ yes
  · exact pathOfBlockedRow inh hw sp T rect c i a au pin feasible

/-- The outstanding synchronization condition is discharged by the root
paths. Cycle consistency supplies one common root value at a prescribed
endpoint of any two of those paths. -/
theorem privateClassPropagation : RemainingPrivateClassPropagation := by
  intro X _ _ D _ s w P U inh hw sp T _ free nontriv rect _ _ _ _ roots
  obtain ⟨z,ns⟩ := nontriv
  obtain ⟨δ,d,a,ha,b,hb,apart⟩ := divisorOnFreeDomain (hw z) (sp z) (T.strong z) (free z) ns
  obtain ⟨data,fam,_⟩ := roots z δ d ⟨a,ha,b,hb,apart⟩
  obtain ⟨c,e,x,hc,he,conflict⟩ := data.2.2.2.2.2
  obtain ⟨L,p,left⟩ := synchronizedParentPath inh hw sp T free d ⟨a,b,apart⟩ rect fam c ⟨x,hc⟩
  obtain ⟨R,q,right⟩ := synchronizedParentPath inh hw sp T free d ⟨a,b,apart⟩ rect fam e ⟨x,he⟩
  obtain ⟨v,miss⟩ := conflict L R
  obtain ⟨b,l,r⟩ := RootBridge.commonValue T.cycles p q v
  exact (miss b ⟨left b v l,right b v r⟩).elim

/-- The cover used by the WNU reduction exists for every critical input. -/
theorem crucialCoverExistence : CrucialCoverExistence :=
  crucialCoverOfPrivateClassPropagation privateClassPropagation

/-- Each finite WNU template has a width that decides every finite input. -/
theorem question13General : Question13General :=
  question13OfPrivateClassPropagation privateClassPropagation

theorem question13Statement : Question13Statement :=
  question13_iff_withoutIdempotence.mpr question13General

end
end Question13.Geometry.LinearDescent.Fibres
