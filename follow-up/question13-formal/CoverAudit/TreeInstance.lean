import CoverAudit.TreeReduction

/-! Realise the rooted trees as finite, many-sorted CSP instances. Each row
is an actual copy of an input atom, with one fresh variable per unattached
position. Attaching branches uses disjoint private variables and a shared
root. No equality constraints or new relation symbols are needed. -/
namespace Question13.Geometry.TreeReduction
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D}

abbrev Port (x : X) (V : X → Type) (y : X) := PLift (x = y) ⊕ V y

private def readPort {x : X} {V : X → Type} (a : D x) (f : (y : X) → V y → D y)
    {y : X} : Port x V y → D y
  | .inl ⟨h⟩ => h ▸ a
  | .inr v => f y v

private def bindPort {x z : X} {V W : X → Type} (anchor : Port x W z)
    (rename : (y : X) → V y → W y) {y : X} : Port z V y → Port x W y
  | .inl ⟨h⟩ => h ▸ anchor
  | .inr v => .inr (rename y v)

private theorem read_bind {x z y : X} {V W : X → Type} (a : D x)
    (f : (y : X) → W y → D y) (anchor : Port x W z) (rename : (y : X) → V y → W y)
    (p : Port z V y) : readPort a f (bindPort anchor rename p) =
      readPort (readPort a f anchor) (fun y v => f y (rename y v)) p := by
  cases p with
  | inr => rfl
  | inl e => obtain ⟨rfl⟩ := e; rfl

/-- A rooted presentation of copies of original atoms. A port names the
root or a private variable of the input sort at that occurrence. -/
structure Query (P : Instance X D) (x : X) where
  V : X → Type
  [finV : ∀ y, Finite (V y)]
  Row : Type
  [finRow : Finite Row]
  source : Row → P.C
  port : (c : Row) → (j : P.scope (source c)) → Port x V j.1
attribute [instance] Query.finV Query.finRow

namespace Query
variable {x : X}

private def fits (A : Query P x) (a : D x) (f : (y : X) → A.V y → D y) : Prop :=
  ∀ c, (fun j => readPort a f (A.port c j)) ∈ P.rel (A.source c)

private def safe {V : X → Type} (U : Domains D) (f : (y : X) → V y → D y) : Prop :=
  ∀ y v, f y v ∈ U y

def acceptsRoot (A : Query P x) (U : Domains D) (a : D x) : Prop :=
  a ∈ U x ∧ ∃ f, safe U f ∧ A.fits a f

private def basePort (A : Query P x) {K : Type} {z : K → X} (B : (k : K) → Query P (z k))
    {y : X} (p : Port x A.V y) :
    Port x (fun y => A.V y ⊕ ((k : K) × (B k).V y)) y :=
  bindPort (.inl ⟨rfl⟩) (fun _ => Sum.inl) p

private def graft (A : Query P x) {K : Type} [Finite K] {z : K → X}
    (B : (k : K) → Query P (z k)) (atRoot : (k : K) → Port x A.V (z k)) : Query P x where
  V y := A.V y ⊕ ((k : K) × (B k).V y)
  Row := A.Row ⊕ ((k : K) × (B k).Row)
  source
    | .inl c => A.source c
    | .inr ⟨k,c⟩ => (B k).source c
  port
    | .inl c, j => basePort A B (A.port c j)
    | .inr ⟨k,c⟩, j => bindPort (basePort A B (atRoot k))
        (fun _ v => .inr ⟨k,v⟩) ((B k).port c j)

private theorem read_base (A : Query P x) {K : Type} {z : K → X}
    (B : (k : K) → Query P (z k)) (a : D x)
    (f : (y : X) → (A.V y ⊕ ((k : K) × (B k).V y)) → D y)
    {y : X} (p : Port x A.V y) :
    readPort a f (basePort A B p) = readPort a (fun y v => f y (.inl v)) p :=
  read_bind a f (.inl ⟨rfl⟩) _ p

private theorem safe_port (A : Query P x) {U : Domains D} {a : D x}
    {f : (y : X) → A.V y → D y} (ha : a ∈ U x) (hf : safe U f)
    {y : X} (p : Port x A.V y) : readPort a f p ∈ U y := by
  cases p with
  | inl e => obtain ⟨rfl⟩ := e; exact ha
  | inr v => exact hf y v

private theorem fits_graft (A : Query P x) {K : Type} [Finite K] {z : K → X}
    (B : (k : K) → Query P (z k)) (atRoot : (k : K) → Port x A.V (z k))
    (a : D x) (g : (y : X) → (A.V y ⊕ ((k : K) × (B k).V y)) → D y) :
    (graft A B atRoot).fits a g ↔
      A.fits a (fun y v => g y (.inl v)) ∧ ∀ k, (B k).fits
        (readPort a (fun y v => g y (.inl v)) (atRoot k)) (fun y v => g y (.inr ⟨k,v⟩)) := by
  let G := graft A B atRoot
  have left (c : A.Row) :
      (fun j => readPort a g (G.port (.inl c) j)) =
        (fun j => readPort a (fun y v => g y (.inl v)) (A.port c j)) :=
    funext fun j => read_base A B a g (A.port c j)
  have right (k : K) (c : (B k).Row) :
      (fun j => readPort a g (G.port (.inr ⟨k,c⟩) j)) =
        (fun j => readPort (readPort a (fun y v => g y (.inl v)) (atRoot k))
          (fun y v => g y (.inr ⟨k,v⟩)) ((B k).port c j)) := by
    funext j
    exact (read_bind a g (basePort A B (atRoot k)) (fun _ v => .inr ⟨k,v⟩)
      ((B k).port c j)).trans (congrArg
        (fun b => readPort b (fun y v => g y (.inr ⟨k,v⟩)) ((B k).port c j))
        (read_base A B a g (atRoot k)))
  constructor
  · intro h
    exact ⟨fun c => (congrArg (· ∈ P.rel (A.source c)) (left c)).mp (h (.inl c)),
      fun k c => (congrArg (· ∈ P.rel ((B k).source c)) (right k c)).mp (h (.inr ⟨k,c⟩))⟩
  · rintro ⟨hl,hr⟩ (c | ⟨k,c⟩)
    · exact (congrArg (· ∈ P.rel (A.source c)) (left c)).mpr (hl c)
    · exact (congrArg (· ∈ P.rel ((B k).source c)) (right k c)).mpr (hr k c)

/-- Branch interiors are disjoint. The same base valuation is used at all
attachment sites, even when several branches are attached to one variable. -/
private theorem accepts_graft (A : Query P x) {K : Type} [Finite K] {z : K → X}
    (B : (k : K) → Query P (z k)) (atRoot : (k : K) → Port x A.V (z k))
    (U : Domains D) (a : D x) :
    (graft A B atRoot).acceptsRoot U a ↔ a ∈ U x ∧
      ∃ f, safe U f ∧ A.fits a f ∧ ∀ k, (B k).acceptsRoot U (readPort a f (atRoot k)) := by
  constructor
  · rintro ⟨ha, g, hg, rows⟩
    let f (y : X) (v : A.V y) := g y (.inl v)
    have hf : safe U f := fun y v => hg y (.inl v)
    obtain ⟨base,child⟩ := (fits_graft A B atRoot a g).mp rows
    exact ⟨ha, f, hf, base, fun k => ⟨safe_port A ha hf (atRoot k),
      fun y v => g y (.inr ⟨k,v⟩), fun y v => hg y (.inr ⟨k,v⟩), child k⟩⟩
  · rintro ⟨ha, f, hf, rows, branches⟩
    choose g hg localRows using fun k => (branches k).2
    let v (y : X) : (A.V y ⊕ ((k : K) × (B k).V y)) → D y
      | .inl b => f y b
      | .inr ⟨k,b⟩ => g k y b
    refine ⟨ha, v, ?_, ?_⟩
    · intro y p
      rcases p with b | ⟨k,b⟩
      · exact hf y b
      · exact hg k y b
    · exact (fits_graft A B atRoot a v).mpr ⟨rows,localRows⟩

private def point (P : Instance X D) (x : X) : Query P x where
  V _ := Empty
  Row := Empty
  source := Empty.elim
  port c := c.elim

private theorem accepts_point (U : Domains D) (a : D x) :
    (point P x).acceptsRoot U a ↔ a ∈ U x :=
  ⟨And.left, fun h => ⟨h, fun _ => Empty.elim, fun _ v => v.elim, fun c => c.elim⟩⟩

private abbrev Extra (P : Instance X D) (c : P.C) (i : P.scope c) (y : X) :=
  PLift (y ∈ P.scope c ∧ y ≠ i.1)

private def position [DecidableEq X] (c : P.C) (i j : P.scope c) :
    Port i.1 (Extra P c i) j.1 :=
  if e : i.1 = j.1 then .inl ⟨e⟩ else .inr ⟨j.2, Ne.symm e⟩

private def single [DecidableEq X] (c : P.C) (i : P.scope c) : Query P i.1 where
  V := Extra P c i
  Row := Unit
  source _ := c
  port _ j := position c i j

private theorem read_position [DecidableEq X] (c : P.C) (i j : P.scope c)
    (t : Local D (P.scope c)) :
    readPort (t i) (fun y v => t ⟨y,v.down.1⟩) (position c i j) = t j := by
  by_cases h : i.1 = j.1
  · obtain rfl := Subtype.ext h
    simp [position,readPort]
  · simp [position,h,readPort]

def compile [DecidableEq X] : {x : X} → Tree P x → Query P x
  | x, .leaf _ => point P x
  | _, .glue l r => graft (compile l) (fun _ : Unit => compile r) (fun _ => .inl ⟨rfl⟩)
  | _, .atom c i branches => graft (single c i) (fun j => compile (branches j)) (position c i)

theorem accepts_compile [DecidableEq X] {x : X} (T : Tree P x) (U : Domains D) (a : D x) :
    (compile T).acceptsRoot U a ↔ Realizes U T a := by
  induction T with
  | leaf x => exact accepts_point U a
  | @glue x l r left right =>
    rw [compile,accepts_graft]
    constructor
    · rintro ⟨ha,f,hf,rows,g⟩
      exact ⟨(left a).mp ⟨ha,f,hf,rows⟩,(right a).mp (g ())⟩
    · rintro ⟨hl,hr⟩
      obtain ⟨ha,f,hf,rows⟩ := (left a).mpr hl
      exact ⟨ha,f,hf,rows,fun _ => (right a).mpr hr⟩
  | atom c i branches ih =>
    refine (accepts_graft (single c i) (fun j : P.scope c => compile (branches j))
      (position c i) U a).trans ?_
    constructor
    · rintro ⟨ha,f,hf,rows,g⟩
      let t (j : P.scope c) := readPort a f (position c i j)
      exact ⟨t,rows (),by simp [t,position,readPort],
        fun j => (ih j (t j)).mp (g j)⟩
    · rintro ⟨t,ht,rfl,each⟩
      let f (y : X) (v : Extra P c i y) : D y := t ⟨y,v.down.1⟩
      have h (j : P.scope c) : readPort (t i) f (position c i j) = t j := read_position c i j t
      refine ⟨root_mem (each i), f, fun y v => root_mem (each ⟨y,v.down.1⟩), ?_, ?_⟩
      · intro _
        change (fun j => readPort (t i) f (position c i j)) ∈ P.rel c
        simpa only [h] using ht
      · intro j
        exact (congrArg ((compile (branches j)).acceptsRoot U) (h j)).mpr
          ((ih j (t j)).mpr (each j))

abbrev Vertex (A : Query P x) := Sigma (Port x A.V)
abbrev parent (A : Query P x) (v : A.Vertex) : X := v.1
def root (A : Query P x) : A.Vertex := ⟨x,.inl ⟨rfl⟩⟩

private def vertexAt (A : Query P x) (c : A.Row) (j : P.scope (A.source c)) : A.Vertex :=
  ⟨j.1,A.port c j⟩

private def rowScope (A : Query P x) (c : A.Row) : Finset A.Vertex := by
  classical exact Finset.univ.image (A.vertexAt c)

private def slot (A : Query P x) (c : A.Row) (j : P.scope (A.source c)) : A.rowScope c := by
  classical exact ⟨A.vertexAt c j, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

private theorem slot_surjective (A : Query P x) (c : A.Row) : Function.Surjective (A.slot c) := by
  classical
  intro v
  obtain ⟨j,_,h⟩ := Finset.mem_image.mp (show v.1 ∈ Finset.univ.image (A.vertexAt c) from v.2)
  exact ⟨j,Subtype.ext h⟩

/-- Every constraint scope is in bijection with its source scope; port
positions of different original sorts cannot become equal on gluing. -/
theorem slot_bijective (A : Query P x) (c : A.Row) : Function.Bijective (A.slot c) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun v : A.rowScope c => v.1.1) h), A.slot_surjective c⟩

def toInstance (A : Query P x) : Instance A.Vertex (D ∘ A.parent) where
  C := A.Row
  scope := A.rowScope
  rel c := {t | (fun j => t (A.slot c j)) ∈ P.rel (A.source c)}

theorem expanded (A : Query P x) : ExpandedAtoms P A.parent A.toInstance := by
  intro c
  have inc (v : A.rowScope c) : A.parent v.1 ∈ P.scope (A.source c) := by
    obtain ⟨j,rfl⟩ := A.slot_surjective c v
    exact j.2
  exact Or.inr ⟨A.source c,inc,fun _ ht => ht⟩

theorem root_projection (A : Query P x) (U : Domains D) (a : D x) :
    A.acceptsRoot U a ↔ ∃ v ∈ A.toInstance.Sol, v A.root = a ∧
      ∀ y : A.Vertex, v y ∈ U (A.parent y) := by
  constructor
  · rintro ⟨ha,f,hf,rows⟩
    exact ⟨fun y => readPort a f y.2, rows, rfl,
      fun y => safe_port A ha hf y.2⟩
  · rintro ⟨v,rows,rfl,hv⟩
    let f (y : X) (b : A.V y) : D y := v ⟨y,.inr b⟩
    have eq {y : X} (p : Port x A.V y) : readPort (D := D) (x := x) (v A.root) f p = v ⟨y,p⟩ := by
      cases p with
      | inl e => obtain ⟨rfl⟩ := e; rfl
      | inr => rfl
    refine ⟨hv A.root, f, fun y b => hv ⟨y,.inr b⟩, fun c => ?_⟩
    exact (congrArg (· ∈ P.rel (A.source c)) (funext fun j => eq (A.port c j))).mpr (rows c)

end Query

/-- The common tree of Lemma 35, as a concrete finite instance in the
cover-reduction API. Its ordinary solutions compute all the unary hulls. -/
theorem uniformCover35 [Finite X] [DecidableEq X] [∀ y, Finite (D y)]
    (P : Instance X D) (x : X) :
    ∃ T : Tree P x, let A := Query.compile T
      Finite A.Vertex ∧ ExpandedAtoms P A.parent A.toInstance ∧ ∀ (U : Domains D) (a : D x),
        a ∈ Hull P U x ↔ ∃ v ∈ A.toInstance.Sol, v A.root = a ∧
          ∀ y : A.Vertex, v y ∈ U (A.parent y) := by
  obtain ⟨T,h⟩ := treeForAllDomains P x
  refine ⟨T, inferInstance, (Query.compile T).expanded, fun U a => ?_⟩
  exact ((h U).1 a).symm.trans (((Query.accepts_compile T U a).symm).trans
    ((Query.compile T).root_projection U a))

/-- An ordinary tree alone cannot furnish a missing root value in a fully
subdirect instance. A proof of the crucial-cover alternative must use the
interaction between restrictions and other components of the expansion. -/
theorem fullTreeRoot [DecidableEq X] (P : Instance X D) (sd : SubdirectAtoms P)
    {x : X} (T : Tree P x) (a : D x) :
    ∃ v ∈ (Query.compile T).toInstance.Sol, v (Query.compile T).root = a := by
  let U : Domains D := fun _ => Set.univ
  have consistent : OneConsistent P U := by
    intro c i b _
    obtain ⟨t,ht,e⟩ := sd c i b
    exact ⟨t,ht,e,fun _ => Set.mem_univ _⟩
  have h : a ∈ Hull P U x := le_hull_of_consistent (le_refl U) consistent x (Set.mem_univ a)
  obtain ⟨v,hv,e,_⟩ := ((Query.compile T).root_projection U a).mp
    ((Query.accepts_compile T U a).mpr (h T))
  exact ⟨v,hv,e⟩

end
end Question13.Geometry.TreeReduction

namespace Question13.Geometry.TreeReduction.Query
open Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {x : X}

private def AllPorts (A : Query P x) : Prop :=
  ∀ {y} (v : Port x A.V y) (b : D y), ∃ a f, A.fits a f ∧ readPort a f v = b

private theorem AllPorts.rootRows {A : Query P x} (all : AllPorts A) (a : D x) :
    ∃ f, A.fits a f := by
  obtain ⟨a',f,h,e⟩ := all (.inl ⟨rfl⟩) a
  exact (show a' = a from e) ▸ ⟨f,h⟩

private theorem graftAllPorts (A : Query P x) {I : Type} [Finite I] {z : I → X}
    (B : (i : I) → Query P (z i)) (joint : (i : I) → Port x A.V (z i))
    (ha : AllPorts A) (hb : ∀ i, AllPorts (B i)) : AllPorts (graft A B joint) := by
  classical
  let combine (f : (y : X) → A.V y → D y) (g : (i : I) → (y : X) → (B i).V y → D y)
      (y : X) : A.V y ⊕ ((i : I) × (B i).V y) → D y
    | .inl v => f y v
    | .inr ⟨i,v⟩ => g i y v
  have rows {a : D x} {f : (y : X) → A.V y → D y} (base : A.fits a f)
      {g : (i : I) → (y : X) → (B i).V y → D y}
      (child : ∀ i, (B i).fits (readPort a f (joint i)) (g i)) :
      (graft A B joint).fits a (combine f g) :=
    (fits_graft A B joint _ _).mpr ⟨base,child⟩
  have extend (a : D x) (f : (y : X) → A.V y → D y) :
      ∃ g : (i : I) → (y : X) → (B i).V y → D y,
        ∀ i, (B i).fits (readPort a f (joint i)) (g i) :=
    Classical.axiomOfChoice fun i => AllPorts.rootRows (A := B i) (hb i) _
  rintro y (e | v) b
  · obtain ⟨rfl⟩ := e
    obtain ⟨f,base⟩ := AllPorts.rootRows (A := A) ha b
    obtain ⟨g,child⟩ := extend b f
    exact ⟨b,combine f g,rows base child,rfl⟩
  · rcases v with v | ⟨i,v⟩
    · obtain ⟨a,f,base,hit⟩ := ha (.inr v) b
      obtain ⟨g,child⟩ := extend a f
      exact ⟨a,combine f g,rows base child,hit⟩
    · obtain ⟨r,t,localRows,hit⟩ := hb i (.inr v) b
      obtain ⟨a,f,base,atJoint⟩ := ha (joint i) r
      obtain ⟨g,child⟩ := extend a f
      let u := Function.update g i t
      have good (j : I) : (B j).fits (readPort a f (joint j)) (u j) := by
        by_cases e : j = i
        · subst j; simpa [u,atJoint] using localRows
        · simpa [u,Function.update_of_ne e] using child j
      exact ⟨a,combine f u,rows base good,by simpa [combine,u,readPort] using hit⟩

private theorem singleAllPorts [DecidableEq X] (sd : SubdirectAtoms P) (c : P.C) (i : P.scope c) :
    AllPorts (single c i) := by
  have rows (t : Local D (P.scope c)) (ht : t ∈ P.rel c) :
      (single c i).fits (t i) (fun y v => t ⟨y,v.down.1⟩) := by
    intro _
    change (fun j => readPort (t i) (fun y v => t ⟨y,v.down.1⟩) (position c i j)) ∈ P.rel c
    simpa only [read_position] using ht
  rintro y (h | v) b
  · obtain ⟨rfl⟩ := h
    obtain ⟨t,ht,e⟩ := sd c i b
    exact ⟨_,_,rows t ht,e⟩
  · obtain ⟨t,ht,e⟩ := sd c ⟨y,v.down.1⟩ b
    exact ⟨_,_,rows t ht,e⟩

/-- Every vertex, including a private vertex deep in a grafted branch,
has every value in a global solution of the unrestricted tree. -/
theorem fullTreeVertex [DecidableEq X] (sd : SubdirectAtoms P) (T : Tree P x)
    (v : (compile T).Vertex) (b : D v.1) :
    ∃ f ∈ (compile T).toInstance.Sol, f v = b := by
  have h : AllPorts (compile T) := by
    clear b v
    induction T with
    | leaf x =>
      rintro y (e | u) b
      · obtain ⟨rfl⟩ := e
        exact ⟨b,fun _ => Empty.elim,fun c => c.elim,rfl⟩
      · exact u.elim
    | glue l r hl hr => exact graftAllPorts _ _ _ hl (fun _ => hr)
    | atom c i branch ih => exact graftAllPorts _ _ _ (singleAllPorts sd c i) ih
  obtain ⟨a,g,rows,e⟩ := h v.2 b
  exact ⟨fun j => readPort a g j.2,rows,e⟩

theorem distinctParents (A : Query P x) (c : A.toInstance.C) :
    Function.Injective (fun j : A.toInstance.scope c => A.parent j.1) := by
  intro u v e
  obtain ⟨i,rfl⟩ := A.slot_surjective c u
  obtain ⟨j,rfl⟩ := A.slot_surjective c v
  exact congrArg (A.slot c) (Subtype.ext e)

end
end Question13.Geometry.TreeReduction.Query
