import CoverAudit.PrivateRootFamilies

/-! A surviving root conflict requires a designated class to lose
support at another variable in a single original constraint. The
unrestricted predecessor supports each value separately. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents Paths
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {P : Instance X D}
    {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

def BlockedClassPort (P : Instance X D) (U : Restriction D) (z : X) (δ : Congruence (w z)) : Prop :=
  ∃ (a : D z), a ∈ U z ∧ ∃ (c : P.C) (hz : z ∈ P.scope c) (j : P.scope c) (b : D j.val),
    j.val ≠ z ∧ b ∈ U j.val ∧
    ∀ t ∈ P.rel c, (∀ k, t k ∈ U k.val) → t j = b → ¬ δ.r a (t ⟨z,hz⟩)

theorem blockedPortIffClassLoss (one : OneConsistent P U) :
    BlockedClassPort P U z δ ↔ ¬ ∀ a ∈ U z, OneConsistent P (inClass z δ.toSetoid U a) := by
  classical
  constructor
  · rintro ⟨a,ha,c,hz,j,b,ne,hb,obstruct⟩ stable
    obtain ⟨t,row,atJ,within⟩ := stable a ha c j b ⟨hb,fun e => (ne e).elim⟩
    exact obstruct t row (fun k => (within k).1) atJ ((within ⟨z,hz⟩).2 rfl)
  intro fail
  by_contra none
  apply fail
  intro a ha c j b hb
  by_cases hz : z ∈ P.scope c
  · let k : P.scope c := ⟨z,hz⟩
    have fit : ∃ t ∈ P.rel c, (∀ i, t i ∈ U i.val) ∧ t j = b ∧ δ.r a (t k) := by
      by_cases eq : j.val=z
      · have jk : j=k := Subtype.ext eq
        subst j
        obtain ⟨t,row,hit,inside⟩ := one c k b hb.1
        exact ⟨t,row,inside,hit,hit ▸ hb.2 rfl⟩
      · by_contra absent
        exact none ⟨a,ha,c,hz,j,b,eq,hb.1,fun t row inside hit ok => absent ⟨t,row,inside,hit,ok⟩⟩
    obtain ⟨t,row,inside,hit,ok⟩ := fit
    refine ⟨t,row,hit,fun i => ⟨inside i,?_⟩⟩
    intro eq
    have same : i=k := Subtype.ext eq
    subst i; exact ok
  · obtain ⟨t,row,hit,inside⟩ := one c j b hb.1
    exact ⟨t,row,hit,fun i => ⟨inside i,fun e => (hz (e ▸ i.property)).elim⟩⟩

variable [Fintype X] [∀ x, Finite (D x)]
theorem blockedPortOfIncompatible (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (rect : RectangularAtoms P) (fam : ConnectedRootFamily P w U z δ)
    (torn : IncompatibleForks P w (relativeFork P w T.poly T.subdirect rect) z δ) : BlockedClassPort P U z δ := by
  apply (blockedPortIffClassLoss T.one).mpr
  intro all
  obtain ⟨c,d,x,hc,hd,apart⟩ := torn
  obtain ⟨L,p,left⟩ := pathsOfConsistentClasses inh hw sp T div rect fam all c ⟨x,hc⟩
  obtain ⟨R,q,right⟩ := pathsOfConsistentClasses inh hw sp T div rect fam all d ⟨x,hd⟩
  obtain ⟨a,miss⟩ := apart L R
  obtain ⟨b,l,r⟩ := RootBridge.commonValue T.cycles p q a
  exact miss b ⟨left b a l,right b a r⟩

end
end Question13.Geometry.LinearDescent.Fibres
