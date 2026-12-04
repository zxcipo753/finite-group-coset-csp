import CoverAudit.CriticalAbsorption

/-! The finite family of weakenings in Case 2 of Zhuk's Theorem 41.
The selected instances have the original variable sorts. Each member is
crucial in one trial in which every other member admits a global solution. -/
namespace Question13.Geometry
open Coh Descent.AbsorbingTrace
noncomputable section

/-- Choose minimal members of a finite upward closed family. The trial
attached to one member survives every other member and every strict
weakening of that member. -/
theorem privateTrials {L B : Type} [Finite L] [PartialOrder L] (allowed : Set L)
    (survives : L → B → Prop) (mono : ∀ i j b, i ≤ j → survives i b → survives j b)
    (kill : ∀ b, ∃ i ∈ allowed, ¬ survives i b) :
    ∃ F : Set L, F ⊆ allowed ∧ (∀ b, ∃ i ∈ F, ¬ survives i b) ∧
      ∀ i ∈ F, ∃ b, ¬ survives i b ∧ (∀ j ∈ F, j ≠ i → survives j b) ∧
        ∀ j ∈ allowed, i < j → survives j b := by
  classical
  let good : Set (Set L) := {U | U ⊆ allowed ∧ (∀ b, ∃ i ∈ U, ¬ survives i b) ∧
    ∀ i ∈ U, ∀ j ∈ allowed, i ≤ j → j ∈ U}
  have initial : allowed ∈ good := ⟨le_rfl,kill,fun _ _ _ hj _ => hj⟩
  obtain ⟨U,hU,minU⟩ := Set.Finite.exists_minimalFor id good (Set.toFinite _) ⟨allowed,initial⟩
  obtain ⟨within,covers,up⟩ := hU
  let F : Set L := {i | i ∈ U ∧ ∀ j ∈ U, j ≤ i → i ≤ j}
  refine ⟨F,fun _ hi => within hi.1,?_,?_⟩
  · intro b
    obtain ⟨u,hu,dead⟩ := covers b
    let below : Set L := {i | i ∈ U ∧ i ≤ u}
    obtain ⟨i,hi,minI⟩ := Set.Finite.exists_minimalFor id below (Set.toFinite _) ⟨u,hu,le_rfl⟩
    exact ⟨i,⟨hi.1,fun j hj le => minI ⟨hj,le.trans hi.2⟩ le⟩,fun live => dead (mono _ _ b hi.2 live)⟩
  · intro i hi
    let tail := U \ {i}
    have smaller : ¬ tail ∈ good := fun h => (minU h (show tail ⊆ U from fun _ h => h.1) hi.1).2 rfl
    have survivor : ∃ b, ∀ j ∈ tail, survives j b := by
      by_contra! no
      apply smaller
      refine ⟨fun _ h => within h.1,no,fun a ha j hj le => ⟨up _ ha.1 _ hj le,?_⟩⟩
      intro e
      change j = i at e
      subst j
      exact ha.2 (le_antisymm le (hi.2 a ha.1 le))
    obtain ⟨b,hb⟩ := survivor
    have dead : ¬ survives i b := by
      obtain ⟨j,hj,no⟩ := covers b
      by_cases e : j = i
      · exact e ▸ no
      · exact (no (hb j ⟨hj,e⟩)).elim
    exact ⟨b,dead,fun j hj ne => hb j ⟨hj.1,ne⟩,
      fun j hj lt => hb j ⟨up _ hi.1 _ hj lt.le,lt.ne.symm⟩⟩

variable {X : Type} {D : X → Type} {s : ℕ} [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

def TrialSol (P : Instance X D) (U : Restriction D) : Prop :=
  ∃ a ∈ P.Sol, ∀ x, a x ∈ U x

omit [∀ x, Finite (D x)] in
private theorem supportOfLocal {T : Finset X} (L : Set (Local D T)) :
    essential {a : Assign D | proj T a ∈ L} ⊆ T := by
  intro x hx
  obtain ⟨u,hu,b,miss⟩ := mem_essential.mp hx
  by_contra out
  have eq : proj T (Function.update u x b) = proj T u := by
    funext i
    exact Function.update_of_ne (show i.1 ≠ x from fun e => out (e ▸ i.2)) _ _
  exact miss ((congrArg (· ∈ L) eq).mpr hu)

omit [∀ x, Finite (D x)] in
private theorem recover (R : Set (Assign D)) {a b : Assign D} (ha : a ∈ R)
    (eq : proj (essential R) a = proj (essential R) b) : b ∈ R := by
  classical
  let _ := Fintype.ofFinite X
  let mix (F : Finset X) (x : X) := if x ∈ F then b x else a x
  have reach (F : Finset X) : mix F ∈ R := by
    induction F using Finset.induction_on with
    | empty => simpa [mix] using ha
    | @insert x F out ih =>
      have step : Function.update (mix F) x (b x) = mix (insert x F) := by
        funext y
        by_cases h : y = x
        · subst y; simp [mix]
        · simp [mix,h]
      rw [← step]
      by_cases seen : x ∈ essential R
      · have same : b x = mix F x := by simpa [mix,out,proj] using (congrFun eq ⟨x,seen⟩).symm
        rw [same,Function.update_eq_self]
        exact ih
      · exact Classical.byContradiction fun no => seen (mem_essential.mpr ⟨_,ih,_,no⟩)
  simpa [mix] using reach Finset.univ

private abbrev Rows (K : Set (Set (Assign D))) := {R : Set (Assign D) // R ∈ K ∧ ∀ T ∈ K, T ⊆ R → R ⊆ T}

private def system (K : Set (Set (Assign D))) : Instance X D where
  C := Rows K
  scope c := essential c.1
  rel c := proj (essential c.1) '' c.1

private theorem exactRow {K : Set (Set (Assign D))} (c : (system K).C) :
    cylinder (system K) c = c.1 := by
  ext a
  exact ⟨fun ⟨b,hb,e⟩ => recover _ hb e,fun h => ⟨a,h,rfl⟩⟩

private theorem belowRow {K : Set (Set (Assign D))} {S : Set (Assign D)} (h : S ∈ K) :
    ∃ c : (system K).C, c.1 ⊆ S := by
  let sub : Set (Set (Assign D)) := {R | R ∈ K ∧ R ⊆ S}
  obtain ⟨R,hR,minR⟩ := Set.Finite.exists_minimalFor id sub (Set.toFinite _) ⟨S,h,le_rfl⟩
  exact ⟨⟨R,hR.1,fun T hT le => minR ⟨hT,le.trans hR.2⟩ le⟩,hR.2⟩

private theorem solvesRows {K : Set (Set (Assign D))} (a : Assign D) :
    a ∈ (system K).Sol ↔ ∀ R ∈ K, a ∈ R := by
  constructor
  · intro h R hR
    obtain ⟨c,sub⟩ := belowRow hR
    exact sub ((exactRow c) ▸ (show a ∈ cylinder (system K) c from h c))
  · exact fun h c => ⟨a,h _ c.2.1,rfl⟩

private def allowed (P : Instance X D) (w : Operation D (Fin s)) : Set (Set (Assign D)) :=
  {R | GloballyClosed w R ∧ ∃ c : P.C, cylinder P c ⊆ R ∧ essential R ⊆ P.scope c}

private theorem realization (P : Instance X D) (w : Operation D (Fin s)) (inh : ∀ x, Nonempty (D x))
    {K : Set (Set (Assign D))} (inside : K ⊆ allowed P w) :
    Paths.Weaker P id (system K) ∧ Preserves (system K) w := by
  classical
  constructor
  · intro c
    obtain ⟨d,le,scope⟩ := (inside c.2.1).2
    refine ⟨d,fun i => scope i.2,fun t ht => ?_⟩
    let a (x : X) := if h : x ∈ P.scope d then t ⟨x,h⟩ else Classical.choice (inh x)
    have val (i : P.scope d) : a i.1 = t i := by simp [a,i.2]
    have sat : a ∈ cylinder P d := (congrArg (· ∈ P.rel d) (funext val)).mpr ht
    exact ⟨a,le sat,funext fun i => val ⟨_,scope i.2⟩⟩
  · intro c u hu
    choose a ha eq using hu
    exact ⟨_,(inside c.2.1).1 a ha,funext fun i =>
      congrArg (w i.1) (funext fun j => congrFun (eq j) i)⟩

private theorem crucialAt {K : Set (Set (Assign D))} {P : Instance X D} {w : Operation D (Fin s)}
    (inside : K ⊆ allowed P w) (up : ∀ R ∈ K, ∀ S ∈ allowed P w, R ⊆ S → S ∈ K)
    (c : (system K).C) {U : Restriction D} (a : Assign D) (inU : ∀ x, a x ∈ U x)
    (missing : a ∉ c.1) (others : ∀ R ∈ K, R ≠ c.1 → a ∈ R) : CriticalIn (system K) w c U := by
  classical
  refine ⟨?_,a,inU,?_,?_,?_⟩
  · intro i
    obtain ⟨t,ht,b,no⟩ := mem_essential.mp i.2
    refine ⟨proj _ t,⟨t,ht,rfl⟩,b,fun existsRow => ?_⟩
    have back : proj (essential c.1) (Function.update t i.1 b) =
        Function.update (proj (essential c.1) t) i b := by
      funext j
      by_cases h : j = i
      · subst j
        exact (show Function.update t i.1 b i.1 = b from Function.update_self ..).trans
          (show Function.update (proj (essential c.1) t) i b i = b from Function.update_self ..).symm
      · simp [proj,Function.update_of_ne h,Function.update_of_ne (fun e => h (Subtype.ext e))]
    exact no ((exactRow c) ▸ (show Function.update t i.1 b ∈ cylinder (system K) c from
      (congrArg (· ∈ (system K).rel c) back).mpr existsRow))
  · intro d ne
    exact ⟨a,others d.1 d.2.1 (fun e => ne (Subtype.ext e)),rfl⟩
  · exact fun h => missing ((exactRow c) ▸ (show a ∈ cylinder (system K) c from h))
  · intro L larger closed
    let S : Set (Assign D) := {u | proj (essential c.1) u ∈ L}
    have inc : c.1 ⊆ S := fun u hu => larger.le ⟨u,hu,rfl⟩
    have strict : S ≠ c.1 := by
      intro eq
      apply larger.not_ge
      intro t ht
      let b (x : X) := if h : x ∈ essential c.1 then t ⟨x,h⟩ else a x
      have val : proj (essential c.1) b = t := funext fun i => by simp [b,proj,i.2]; rfl
      have hb : b ∈ S := (congrArg (· ∈ L) val).mpr ht
      exact ⟨b,eq ▸ hb,val⟩
    obtain ⟨d,base,sub⟩ := (inside c.2.1).2
    have ok : S ∈ allowed P w := ⟨fun u hu => closed (fun i => proj _ (u i)) hu,
      d,base.trans inc,(supportOfLocal L).trans sub⟩
    exact others S (up _ c.2.1 _ ok inc) strict

/-- Simultaneous relative crucial weakening, with one genuine common
assignment for all strict weakenings of each row. The other selected
instances all have solutions in that same trial. -/
theorem simultaneousCrucialWeakening {B : Type} (P : Instance X D) (w : Operation D (Fin s))
    (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w) (U : B → Restriction D)
    (no : ∀ b, ¬ TrialSol P (U b)) :
    ∃ (F : Type) (_ : Finite F) (J : F → Instance X D),
      (∀ i, Paths.Weaker P id (J i) ∧ Preserves (J i) w) ∧
      (∀ b, ∃ i, ¬ TrialSol (J i) (U b)) ∧
      ∀ i, ∃ b, ¬ TrialSol (J i) (U b) ∧ (∀ c, CriticalIn (J i) w c (U b)) ∧
        ∀ j, j ≠ i → TrialSol (J j) (U b) := by
  classical
  let C := allowed P w
  let L := OrderDual (Set (Set (Assign D)))
  let rowsOf (K : L) : Set (Set (Assign D)) := OrderDual.ofDual K
  let legal : Set L := {K | rowsOf K ⊆ C ∧ ∀ R ∈ rowsOf K, ∀ S ∈ C, R ⊆ S → S ∈ rowsOf K}
  let live (K : L) (b : B) := ∃ a : Assign D, (∀ x, a x ∈ U b x) ∧ ∀ R ∈ rowsOf K, a ∈ R
  have interpret (K : L) (b : B) : live K b ↔ TrialSol (system (rowsOf K)) (U b) := by
    exact ⟨fun ⟨a,ha,rows⟩ => ⟨a,(solvesRows a).mpr rows,ha⟩,
      fun ⟨a,rows,ha⟩ => ⟨a,ha,(solvesRows a).mp rows⟩⟩
  have base (c : P.C) : cylinder P c ∈ C :=
    ⟨fun u hu => poly c (fun j => proj _ (u j)) hu,c,le_rfl,supportOfLocal (P.rel c)⟩
  have obstruct (b : B) : ∃ K ∈ legal, ¬ live K b := by
    refine ⟨OrderDual.toDual C,⟨le_rfl,fun _ _ _ h _ => h⟩,?_⟩
    rintro ⟨a,ha,rows⟩
    exact no b ⟨a,fun c => rows _ (base c),ha⟩
  obtain ⟨F,inL,covered,privateB⟩ := privateTrials legal live
    (fun i j b le ⟨a,ha,rows⟩ => ⟨a,ha,fun S hS => rows S ((show rowsOf j ⊆ rowsOf i from le) hS)⟩) obstruct
  refine ⟨F,inferInstance,fun K => system (rowsOf K.1),fun K => realization P w inh (inL K.2).1,?_,?_⟩
  · intro b
    obtain ⟨K,hK,dead⟩ := covered b
    exact ⟨⟨K,hK⟩,fun ok => dead ((interpret _ _).mpr ok)⟩
  · intro K
    obtain ⟨b,dead,rest,weaker⟩ := privateB K.1 K.2
    refine ⟨b,fun ok => dead ((interpret _ _).mpr ok),?_,fun T ne =>
      (interpret _ _).mp (rest T.1 T.2 (fun e => ne (Subtype.ext e)))⟩
    intro c
    let T : L := OrderDual.toDual (rowsOf K.1 \ {c.1})
    have inside := (inL K.2).1
    have up := (inL K.2).2
    have legalT : T ∈ legal := by
      refine ⟨fun _ h => inside h.1,fun R hR S hS le => ⟨up R hR.1 S hS le,?_⟩⟩
      intro e
      change S = c.1 at e
      subst S
      exact hR.2 (le_antisymm le (c.2.2 R hR.1 le))
    have lt : K.1 < T := lt_of_le_not_ge (fun _ h => h.1) (fun le => (le c.2.1).2 rfl)
    obtain ⟨a,inU,other⟩ := weaker T legalT lt
    have miss : a ∉ c.1 := by
      intro ha
      apply dead
      refine ⟨a,inU,fun S hS => ?_⟩
      by_cases e : S = c.1
      · exact e ▸ ha
      · exact other S ⟨hS,e⟩
    exact crucialAt inside up c a inU miss (fun S hS ne => other S ⟨hS,ne⟩)
end
end Question13.Geometry
