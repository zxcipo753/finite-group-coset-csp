import IdentityExpansion

/-! Cycle consistency identifies the components of two copies of the same
parent value. Folding the copies then turns an unlinked obstruction in an
expanded instance into an obstruction on genuine projections of the parent.
This is the irreducibility assertion of Zhuk's Lemma 30. -/
namespace Question13.Geometry
open Coh Paths
noncomputable section
variable {X Y Z : Type} {D : X → Type} {P : Instance X D} {p : Y → X}
  {J : Instance Y (D ∘ p)}

namespace ExpandedAtoms

theorem compose {q : Z → Y} {K : Instance Z ((D ∘ p) ∘ q)}
    (h : ExpandedAtoms P p J) (g : ExpandedAtoms J q K) : ExpandedAtoms P (p ∘ q) K := by
  intro c
  rcases g c with ⟨same,diag⟩ | ⟨d,inc,takes⟩
  · exact Or.inl ⟨fun i j => congrArg p (same i j),fun f => diag (fun y => f (p y))⟩
  · rcases h d with ⟨same,diag⟩ | ⟨e,sub,lift⟩
    · exact Or.inl ⟨fun i j => same ⟨_,inc i⟩ ⟨_,inc j⟩,fun f => takes _ (diag f)⟩
    · exact Or.inr ⟨e,fun i => sub ⟨_,inc i⟩,fun t ht => takes _ (lift t ht)⟩

private def stationary {x y : X} (h : x = y) : Pattern P x y := h ▸ Pattern.nil

private theorem stationaryEnd {x y : X} (e : x = y) (f : Assign D) {b : D y}
    (h : Realizes (stationary (P := P) e) (f x) b) : f y = b := by
  subst y
  exact h

/-- Each prescribed walk upstairs can be tested on one walk downstairs. -/
theorem pullPattern (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    {i j : Y} (t : Pattern J i j) :
    ∃ q : Pattern P (p i) (p j), ∀ a b, Realizes q a b → Realizes t a b := by
  classical
  induction t with
  | nil => exact ⟨.nil,fun _ _ v => v⟩
  | @snoc y z pre c iy iz ih =>
    obtain ⟨q,hq⟩ := ih
    let i₀ : J.scope c := ⟨y,iy⟩
    let i₁ : J.scope c := ⟨z,iz⟩
    rcases h c with ⟨same,diag⟩ | ⟨d,inc,takes⟩
    · let e := same i₀ i₁
      refine ⟨appendPattern q (stationary e),?_⟩
      intro a b hab
      obtain ⟨v,first,last⟩ := dividePattern q (stationary e) hab
      let f := Function.update (fun x => Classical.choice (inh x)) (p y) v
      have eq : f (p y) = v := Function.update_self ..
      refine ⟨_,diag f,(congrArg (Realizes pre a) eq).mpr (hq a v first),?_⟩
      exact stationaryEnd e f (eq.symm ▸ last)
    · refine ⟨.snoc q d (inc i₀) (inc i₁),?_⟩
      rintro a b ⟨r,hr,first,last⟩
      exact ⟨_,takes r hr,hq a _ first,last⟩

theorem cycles (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (cc : ClosedPaths P) : ClosedPaths J := by
  intro x a t
  obtain ⟨q,pass⟩ := h.pullPattern inh t
  exact pass _ _ (cc _ a q)

theorem subdirect (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (sd : SubdirectAtoms P) : SubdirectAtoms J := by
  classical
  intro c i a
  rcases h c with ⟨_,diag⟩ | ⟨d,inc,takes⟩
  · let f := Function.update (fun x => Classical.choice (inh x)) (p i.1) a
    exact ⟨_,diag f,Function.update_self ..⟩
  · obtain ⟨t,ht,e⟩ := sd d ⟨_,inc i⟩ a
    exact ⟨_,takes t ht,e⟩

private theorem patternOfPath {i j : Y} (h : Path J i j) : Nonempty (Pattern J i j) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail _ h ih =>
    obtain ⟨c,hy,hz⟩ := h
    exact ih.elim fun t => ⟨.snoc t c hy hz⟩

private theorem colorsAlong {θ : Setoid (Sigma (D ∘ p))} (same : SameComponent J θ)
    {i j : Y} (t : Pattern J i j) {a : D (p i)} {b : D (p j)} (real : Realizes t a b) :
    θ.r ⟨i,a⟩ ⟨j,b⟩ := by
  induction t with
  | nil => exact (show a = b from real) ▸ θ.refl _
  | snoc _ c u v ih =>
    obtain ⟨r,hr,pre,eq⟩ := real
    exact eq ▸ θ.trans (ih pre) (same c r hr ⟨_,u⟩ ⟨_,v⟩)

private theorem closedAt {x y : X} (cc : ClosedPaths P) (e : x = y) (t : Pattern P x y)
    (f : Assign D) : Realizes t (f x) (f y) := by
  subst y
  exact cc _ _ t

/-- In a connected expansion, copies of the same labelled parent lie in
the same component even when their variable names are different. -/
theorem sameParent (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x)) (cc : ClosedPaths P)
    {θ : Setoid (Sigma (D ∘ p))} (same : SameComponent J θ) {i j : Y}
    (path : Path J i j) (e : p i = p j) (f : Assign D) : θ.r ⟨i,f (p i)⟩ ⟨j,f (p j)⟩ := by
  obtain ⟨t⟩ := patternOfPath path
  obtain ⟨q,pass⟩ := h.pullPattern inh t
  exact colorsAlong same t (pass _ _ (closedAt cc e q f))

private def backed (P : Instance X D) (p : Y → X) (J : Instance Y (D ∘ p)) (c : J.C) : Prop :=
  ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
    ∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c

/-- Fold a connected unlinked expanded instance missing a value. The
folded instance has distinct parent variables and uses true projections. -/
theorem foldFailure [Finite X] (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (cc : ClosedPaths P) (conn : ∀ i j, Path J i j)
    (θ : Setoid (Sigma (D ∘ p))) (same : SameComponent J θ)
    (apart : ∃ i a b, ¬ θ.r ⟨i,a⟩ ⟨i,b⟩) (z : Y) (a : D (p z))
    (miss : ∀ v ∈ J.Sol, v z ≠ a) : Nonempty (ProjectedFailure P) := by
  classical
  let V := Set.range p
  let own (i : Y) : V := ⟨p i,i,rfl⟩
  let Row := {c : J.C // backed P p J c}
  choose parent inc takes using fun c : Row => c.2
  let scope (c : Row) := (J.scope c.1).image own
  let slot (c : Row) (j : J.scope c.1) : scope c :=
    ⟨own j.1,Finset.mem_image.mpr ⟨j.1,j.2,rfl⟩⟩
  have onto (c : Row) : Function.Surjective (slot c) := by
    intro i
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp i.2
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  have incl (c : Row) (i : scope c) : i.1.1 ∈ P.scope (parent c) := by
    obtain ⟨j,rfl⟩ := onto c i
    exact inc c j
  let G : Instance V (fun y => D y.1) := {
    C := Row
    scope := scope
    rel c := (fun t : Local D (P.scope (parent c)) => fun i : scope c => t ⟨_,incl c i⟩) ''
      P.rel (parent c) }
  have connected {i j : Y} (walk : Path J i j) : Path G (own i) (own j) := by
    induction walk with
    | refl => exact .refl
    | @tail y z pre edge ih =>
      obtain ⟨c,hy,hz⟩ := edge
      by_cases backedC : backed P p J c
      · let k : Row := ⟨c,backedC⟩
        exact ih.tail ⟨k,(slot k ⟨y,hy⟩).2,(slot k ⟨z,hz⟩).2⟩
      · have eq := ((h c).resolve_right backedC).1 ⟨y,hy⟩ ⟨z,hz⟩
        exact (show own y = own z from Subtype.ext eq) ▸ ih
  let rep (x : V) := Classical.choose x.2
  have rep_eq (x : V) : p (rep x) = x.1 := Classical.choose_spec x.2
  let seed := fun x => Classical.choice (inh x)
  let tag (v : Sigma (fun x : V => D x.1)) : Quotient θ :=
    Quotient.mk θ ⟨rep v.1,Function.update seed v.1.1 v.2 (p (rep v.1))⟩
  have atChild (i : Y) (b : D (p i)) : tag ⟨own i,b⟩ = Quotient.mk θ ⟨i,b⟩ := by
    apply Quotient.sound
    have H := h.sameParent inh cc same (conn (rep (own i)) i) (rep_eq (own i))
      (Function.update seed (p i) b)
    simpa only [Function.update_self] using H
  have foldSol (v : (x : V) → D x.1) (hv : v ∈ G.Sol) : (fun i => v (own i)) ∈ J.Sol := by
    intro c
    by_cases backedC : backed P p J c
    · let k : Row := ⟨c,backedC⟩
      obtain ⟨t,ht,e⟩ := hv k
      have eq (j : J.scope c) : t ⟨_,inc k j⟩ = v (own j.1) := congrFun e (slot k j)
      exact (congrArg (· ∈ J.rel c) (funext eq)).mp (takes k t ht)
    · let f (x : X) := if hx : x ∈ V then v ⟨x,hx⟩ else seed x
      have eq (i : J.scope c) : f (p i.1) = v (own i.1) := by simp [f,(own i.1).2,own]
      exact (congrArg (· ∈ J.rel c) (funext eq)).mp (((h c).resolve_right backedC).2 f)
  refine ⟨{
    Y := V
    p := Subtype.val
    injective := Subtype.val_injective
    J := G
    projected := fun c => ⟨parent c,incl c,rfl⟩
    connected := ?_
    component := Setoid.ker tag
    respects := ?_
    notLinked := ?_
    y := own z
    a := a
    missing := fun v hv => miss _ (foldSol v hv) }⟩
  · rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    exact connected (conn i j)
  · rintro c _ ⟨t,ht,rfl⟩ i j
    obtain ⟨i,rfl⟩ := onto c i
    obtain ⟨j,rfl⟩ := onto c j
    exact (atChild i.1 _).trans ((Quotient.sound (same c.1 _ (takes c t ht) i j)).trans
      (atChild j.1 _).symm)
  · obtain ⟨i,b,e,no⟩ := apart
    exact ⟨own i,b,e,fun eq => no (Quotient.exact ((atChild i b).symm.trans (eq.trans (atChild i e))))⟩

/-- Irreducibility in the projected-subsystem sense is inherited by
expanded coverings of a cycle-consistent instance. -/
theorem irreducible [Finite X] (h : ExpandedAtoms P p J) (inh : ∀ x, Nonempty (D x))
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P)) : ¬ Nonempty (ProjectedFailure J) := by
  rintro ⟨F⟩
  have exp : ExpandedAtoms J F.p F.J := fun c => Or.inr (F.weaker c)
  exact irr ((h.compose exp).foldFailure inh cc F.connected F.component F.respects F.notLinked F.y F.a F.missing)
end ExpandedAtoms
end
end Question13.Geometry
