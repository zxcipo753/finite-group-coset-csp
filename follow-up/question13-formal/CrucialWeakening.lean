import GeometricCover
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Sets

/-! Finite crucial weakening with compatible relations. We work with the
cylinder of each constraint in the finite set of all assignments. Removing
dummy coordinates before choosing representatives makes logical equivalence
literal equality of cylinders. -/
namespace Question13.Geometry
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ}
abbrev Assign (D : X → Type) := (x : X) → D x
def cylinder (P : Instance X D) (c : P.C) : Set (Assign D) :=
  {a | proj (P.scope c) a ∈ P.rel c}

def essential [Finite X] [DecidableEq X] (S : Set (Assign D)) : Finset X := by
  classical
  let _ := Fintype.ofFinite X
  exact Finset.univ.filter (fun x => ∃ a ∈ S, ∃ b : D x, Function.update a x b ∉ S)

theorem mem_essential [Finite X] [DecidableEq X] {S : Set (Assign D)} {x : X} :
    x ∈ essential S ↔ ∃ a ∈ S, ∃ b : D x, Function.update a x b ∉ S := by
  classical
  simp [essential]

private theorem support_cylinder [Finite X] [DecidableEq X] (P : Instance X D) (c : P.C) :
    essential (cylinder P c) ⊆ P.scope c := by
  intro x hx
  obtain ⟨u,hu,b,no⟩ := mem_essential.mp hx
  by_contra outside
  apply no
  have same : proj (P.scope c) (Function.update u x b) = proj (P.scope c) u := by
    funext i
    have ne : i.1 ≠ x := fun e => outside (e ▸ i.2)
    exact Function.update_of_ne ne _ _
  change proj (P.scope c) (Function.update u x b) ∈ P.rel c
  rw [same]
  exact hu

private theorem determined [Finite X] [DecidableEq X] (S : Set (Assign D))
    {u v : Assign D} (hu : u ∈ S) (eq : proj (essential S) u = proj (essential S) v) : v ∈ S := by
  classical
  let _ := Fintype.ofFinite X
  let mixed (T : Finset X) (x : X) := if x ∈ T then v x else u x
  have good (T : Finset X) : mixed T ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa [mixed] using hu
    | @insert x T hx ih =>
      have next : Function.update (mixed T) x (v x) = mixed (insert x T) := by
        funext y
        by_cases e : y = x
        · subst y; simp [mixed]
        · simp [mixed,e]
      rw [← next]
      by_cases essentialX : x ∈ essential S
      · have h := congrFun eq ⟨x,essentialX⟩
        have vx : v x = mixed T x := by simpa [mixed,hx,proj] using h.symm
        rw [vx,Function.update_eq_self]
        exact ih
      · exact Classical.byContradiction (fun no => essentialX (mem_essential.mpr ⟨mixed T,ih,v x,no⟩))
  simpa [mixed] using good Finset.univ

def GloballyClosed (w : Operation D (Fin s)) (S : Set (Assign D)) : Prop :=
  ∀ u : Fin s → Assign D, (∀ i, u i ∈ S) → (fun x => w x (fun i => u i x)) ∈ S

/-- Full-domain cruciality. Every coordinate is essential. After weakening
one atom there is a single assignment satisfying the other atoms and every
compatible strict weakening of that atom at once. -/
def Crucial [Finite X] [DecidableEq X] (P : Instance X D) (w : Operation D (Fin s)) : Prop :=
  Nonempty P.C ∧ ¬ P.Sol.Nonempty ∧ (∀ c, essential (cylinder P c) = P.scope c) ∧
  ∀ c, ∃ a : Assign D, a ∉ cylinder P c ∧ (∀ d, d ≠ c → a ∈ cylinder P d) ∧
    ∀ S : Set (Assign D), essential S ⊆ P.scope c → GloballyClosed w S →
      cylinder P c ⊂ S → a ∈ S

private theorem minimalFamily {H : Type} [Finite H] (allowed : Set (Set H))
    (inconsistent : ∀ h, ∃ S ∈ allowed, h ∉ S) :
    ∃ F : Set (Set H), F ⊆ allowed ∧ (∀ h, ∃ S ∈ F, h ∉ S) ∧
      (∀ S ∈ F, ∀ T ∈ allowed, S ⊆ T → T ∈ F) ∧
      ∀ S ∈ F, (∀ T ∈ F, T ⊆ S → S ⊆ T) →
        ∃ h : H, h ∉ S ∧ ∀ T ∈ F, T ≠ S → h ∈ T := by
  classical
  let eligible : Set (Set (Set H)) := {F | F ⊆ allowed ∧ (∀ h, ∃ S ∈ F, h ∉ S) ∧
    ∀ S ∈ F, ∀ T ∈ allowed, S ⊆ T → T ∈ F}
  have init : allowed ∈ eligible := ⟨le_rfl,inconsistent,fun _ _ _ h _ => h⟩
  obtain ⟨F,hF,minimal⟩ := Set.Finite.exists_minimalFor id eligible (Set.toFinite _) ⟨allowed,init⟩
  obtain ⟨within,bad,up⟩ := hF
  refine ⟨F,within,bad,up,?_⟩
  intro S hS smallest
  by_contra! no
  let F' := F \ {S}
  have mem : F' ∈ eligible := by
    refine ⟨fun _ h => within h.1,?_,?_⟩
    · intro a
      obtain ⟨T,hT,miss⟩ := bad a
      by_cases e : T = S
      · subst T
        obtain ⟨R,hR,ne,absent⟩ := no a miss
        exact ⟨R,⟨hR,ne⟩,absent⟩
      · exact ⟨T,⟨hT,e⟩,miss⟩
    · intro R hR T hT inc
      refine ⟨up R hR.1 T hT inc,?_⟩
      intro e
      change T = S at e
      subst T
      exact hR.2 (le_antisymm inc (smallest R hR.1 inc))
  exact (minimal mem (show F' ⊆ F from fun _ h => h.1) hS).2 rfl

variable [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

theorem crucialWeakening (P : Instance X D) (w : Operation D (Fin s))
    (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w) (no : ¬ P.Sol.Nonempty) :
    ∃ J : Instance X D, Paths.Weaker P id J ∧ Preserves J w ∧ Crucial J w := by
  classical
  let allowed : Set (Set (Assign D)) := {S | GloballyClosed w S ∧
    ∃ c : P.C, cylinder P c ⊆ S ∧ essential S ⊆ P.scope c}
  have original (c : P.C) : cylinder P c ∈ allowed :=
    ⟨fun u hu => poly c (fun i => proj _ (u i)) hu,c,le_rfl,support_cylinder P c⟩
  have bad (a : Assign D) : ∃ S ∈ allowed, a ∉ S := by
    by_contra! h
    exact no ⟨a,fun c => h _ (original c)⟩
  obtain ⟨F,within,unsat,up,necessary⟩ := minimalFamily allowed bad
  let atoms : Set (Set (Assign D)) := {S | S ∈ F ∧ ∀ T ∈ F, T ⊆ S → S ⊆ T}
  have below (S : Set (Assign D)) (hS : S ∈ F) : ∃ R ∈ atoms, R ⊆ S := by
    let part : Set (Set (Assign D)) := {T | T ∈ F ∧ T ⊆ S}
    obtain ⟨T,hT,minT⟩ := Set.Finite.exists_minimalFor id part (Set.toFinite _) ⟨S,hS,le_rfl⟩
    exact ⟨T,⟨hT.1,fun R hR le => minT ⟨hR,le.trans hT.2⟩ le⟩,hT.2⟩
  let J : Instance X D := {
    C := atoms
    scope := fun R => essential R.1
    rel := fun R => proj (essential R.1) '' R.1 }
  have cyl (R : J.C) : cylinder J R = R.1 := by
    ext a
    constructor
    · rintro ⟨b,hb,e⟩
      exact determined R.1 hb e
    · exact fun h => ⟨a,h,rfl⟩
  have weak : Paths.Weaker P id J := by
    intro R
    obtain ⟨c,imp,sub⟩ := (within R.2.1).2
    refine ⟨c,fun i => sub i.2,?_⟩
    intro t ht
    let a (x : X) := if h : x ∈ P.scope c then t ⟨x,h⟩ else Classical.choice (inh x)
    have eq (i : P.scope c) : a i.1 = t i := by simp [a,i.2]
    have sat : a ∈ cylinder P c := by
      change proj (P.scope c) a ∈ P.rel c
      rw [show proj (P.scope c) a = t from funext eq]
      exact ht
    exact ⟨a,imp sat,funext fun i => eq ⟨i.1,sub i.2⟩⟩
  have jp : Preserves J w := by
    intro R t ht
    choose a ha e using ht
    refine ⟨_,(within R.2.1).1 a ha,?_⟩
    exact funext fun i => congrArg (w i.1) (funext fun j => congrFun (e j) i)
  have misses (a : Assign D) : ∃ R : J.C, a ∉ cylinder J R := by
    obtain ⟨S,hS,no⟩ := unsat a
    obtain ⟨T,minT,le⟩ := below S hS
    refine ⟨⟨T,minT⟩,?_⟩
    rw [cyl]
    exact fun h => no (le h)
  obtain ⟨R,_⟩ := misses (fun x => Classical.choice (inh x))
  refine ⟨J,weak,jp,⟨⟨R⟩,fun ⟨a,h⟩ => (misses a).elim (fun R miss => miss (h R)),
    fun R => by rw [cyl],?_⟩⟩
  intro R
  obtain ⟨a,absent,keep⟩ := necessary R.1 R.2.1 R.2.2
  refine ⟨a,by rw [cyl]; exact absent,fun T ne => ?_,?_⟩
  · rw [cyl]
    exact keep T.1 T.2.1 (fun e => ne (Subtype.ext e))
  intro S sub closed weakens
  rw [cyl] at weakens
  obtain ⟨orig,implies,scope⟩ := (within R.2.1).2
  have admissible : S ∈ allowed := ⟨closed,orig,implies.trans weakens.le,sub.trans scope⟩
  exact keep S (up _ R.2.1 S admissible weakens.le) weakens.ne.symm
end
end Question13.Geometry
