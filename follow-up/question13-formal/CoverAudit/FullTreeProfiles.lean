import CoverAudit.TernaryRootReduction

/-! A single table of leaf values for all sorts in a finite constraint
tree. Each occurrence of an atom uses one tuple across all branches. -/
namespace Question13.Geometry.TreeReduction.PairTrials
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {x z : X}

abbrev LeafTable (T : Tree P x) := (y : X) → Marks y T → D y
abbrev InBox (U : Domains D) {T : Tree P x} (f : LeafTable T) := ∀ y i, f y i ∈ U y

def AllProfile : {x : X} → (T : Tree P x) → D x → LeafTable T → Prop
  | _, .leaf _, a, f => ∀ y (e : PLift (_ = y)), f y e = e.down ▸ a
  | _, .glue L R, a, f => AllProfile L a (fun y i => f y (.inl i)) ∧
      AllProfile R a (fun y i => f y (.inr i))
  | _, .atom c i F, a, f => ∃ t ∈ P.rel c, t i = a ∧
      ∀ j, AllProfile (F j) (t j) (fun y m => f y ⟨j,m⟩)

theorem allProfile_iff (U : Domains D) (T : Tree P x) (a : D x) :
    Realizes U T a ↔ ∃ f : LeafTable T, AllProfile T a f ∧ InBox U f := by
  induction T with
  | leaf x =>
    constructor
    · intro h
      exact ⟨fun _ e => e.down ▸ a,fun _ _ => rfl,fun y e => by obtain ⟨rfl⟩ := e; exact h⟩
    · rintro ⟨f,ok,h⟩
      show a ∈ U x
      exact (show f x ⟨rfl⟩ = a from ok x ⟨rfl⟩) ▸ h x ⟨rfl⟩
  | glue L R l r =>
    constructor
    · rintro ⟨left,right⟩
      obtain ⟨f,hf,bf⟩ := (l a).mp left
      obtain ⟨g,hg,bg⟩ := (r a).mp right
      exact ⟨fun y => Sum.elim (f y) (g y),⟨hf,hg⟩,fun y i => by cases i with
        | inl i => exact bf y i
        | inr j => exact bg y j⟩
    · rintro ⟨f,h,b⟩
      exact ⟨(l a).mpr ⟨_,h.1,fun y i => b y (.inl i)⟩,(r a).mpr ⟨_,h.2,fun y i => b y (.inr i)⟩⟩
  | atom c i F ih =>
    constructor
    · rintro ⟨t,legal,eq,h⟩
      choose f fits bounds using fun j => (ih j (t j)).mp (h j)
      exact ⟨fun y i => f i.1 y i.2,⟨t,legal,eq,fits⟩,fun y i => bounds i.1 y i.2⟩
    · rintro ⟨f,⟨t,legal,eq,h⟩,bounds⟩
      exact ⟨t,legal,eq,fun j => (ih j (t j)).mpr ⟨_,h j,fun y i => bounds y ⟨j,i⟩⟩⟩

theorem allProfileMix {N : Type} (op : Operation D N) (poly : Preserves P op) (T : Tree P x)
    (a : N → D x) (f : N → LeafTable T) (fits : ∀ i, AllProfile T (a i) (f i)) :
    AllProfile T (op x a) (fun y i => op y (fun n => f n y i)) := by
  induction T with
  | leaf x =>
    rintro _ ⟨rfl⟩
    exact congrArg (op x) (funext fun i => fits i x ⟨rfl⟩)
  | glue L R l r =>
    exact ⟨l a (fun n y i => f n y (.inl i)) (fun n => (fits n).1),
      r a (fun n y i => f n y (.inr i)) (fun n => (fits n).2)⟩
  | atom c i F ih =>
    choose t legal eq good using fits
    exact ⟨onScope op t,poly c t legal,congrArg (op i.val) (funext eq),
      fun j => ih j _ (fun n y i => f n y ⟨j,i⟩) (fun n => good n j)⟩

theorem extendMarkedProfile (T : Tree P x) {a : D x} {g : Marks z T → D z} (h : Profile z T a g) :
    ∃ f : LeafTable T, AllProfile T a f ∧ ∀ i, f z i = g i := by
  induction T with
  | leaf _ => exact ⟨fun _ i => i.down ▸ a,fun _ _ => rfl,fun i => (h i).symm⟩
  | glue L R l r =>
    obtain ⟨f,hf,ef⟩ := l h.1
    obtain ⟨g,hg,eg⟩ := r h.2
    exact ⟨fun y => Sum.elim (f y) (g y),⟨hf,hg⟩,fun i => by cases i with
      | inl i => exact ef i
      | inr j => exact eg j⟩
  | atom c i F ih =>
    obtain ⟨t,ht,eq,ok⟩ := h
    choose f hf ef using fun j => ih j (ok j)
    exact ⟨fun y i => f i.1 y i.2,⟨t,ht,eq,hf⟩,fun i => ef i.1 i.2⟩

private theorem atRoot {U : Domains D} (one : OneConsistent P U) (T : Tree P x) (a : D x) (ha : a ∈ U x) :
    ∃ f : LeafTable T, AllProfile T a f ∧ InBox U f :=
  (allProfile_iff U T a).mp (le_hull_of_consistent (le_refl U) one x ha T)

theorem tableAtLeaf {U : Domains D} (one : OneConsistent P U) (T : Tree P x) (m : Marks z T)
    (b : D z) (hb : b ∈ U z) : ∃ a ∈ U x, ∃ f : LeafTable T, AllProfile T a f ∧ InBox U f ∧ f z m = b := by
  classical
  induction T with
  | leaf _ =>
    obtain ⟨rfl⟩ := m
    exact ⟨b,hb,fun _ e => e.down ▸ b,fun _ _ => rfl,fun _ e => by obtain ⟨rfl⟩ := e; exact hb,rfl⟩
  | glue L R l r =>
    cases m with
    | inl m =>
      obtain ⟨a,ha,f,hf,bf,eq⟩ := l m
      obtain ⟨g,hg,bg⟩ := atRoot one R a ha
      exact ⟨a,ha,fun y => Sum.elim (f y) (g y),⟨hf,hg⟩,(fun y i => by cases i with
        | inl i => exact bf y i
        | inr j => exact bg y j),eq⟩
    | inr m =>
      obtain ⟨a,ha,g,hg,bg,eq⟩ := r m
      obtain ⟨f,hf,bf⟩ := atRoot one L a ha
      exact ⟨a,ha,fun y => Sum.elim (f y) (g y),⟨hf,hg⟩,(fun y i => by cases i with
        | inl i => exact bf y i
        | inr j => exact bg y j),eq⟩
  | atom c i F ih =>
    obtain ⟨k,m⟩ := m
    obtain ⟨a,ha,f,hf,bf,eq⟩ := ih k m
    obtain ⟨t,legal,ek,bt⟩ := one c k a ha
    choose g hg bg using fun j => atRoot one (F j) (t j) (bt j)
    let row := Function.update g k f
    have ok (j) : AllProfile (F j) (t j) (row j) := by
      by_cases e : j = k
      · subst j; simpa only [row,Function.update_self,ek] using hf
      · simpa only [row,Function.update_of_ne e] using hg j
    have bound (j) : InBox U (row j) := by
      by_cases e : j = k
      · subst j; simpa only [row,Function.update_self] using bf
      · simpa only [row,Function.update_of_ne e] using bg j
    exact ⟨t i,bt i,fun y v => row v.1 y v.2,⟨t,legal,rfl,ok⟩,fun y v => bound v.1 y v.2,
      by simpa only [row,Function.update_self] using eq⟩

end
end Question13.Geometry.TreeReduction.PairTrials

