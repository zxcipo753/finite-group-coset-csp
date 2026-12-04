import CoverAudit.CentralRelationImages
import CoverAudit.NestedLinearTrials

/-! Simultaneous binary-absorbing or central cuts induce a chain of the
same two kinds on every actual witness projection. Processing one sort
at a time permits different binary terms and different kinds of cuts. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A E K X : Type} {D : X → Type} {s : ℕ}

structure UnaryStep (w : (Fin s → A) → A) (U V : Set A) : Prop where
  le : V ⊆ U
  closed : Closed w V
  kind : (∃ t : WTerm s (Fin 2), UnaryAbsorbs w t V U) ∨
    ((∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs w t V U) ∧ Separated w V U)

theorem UnaryStep.absorber {w : (Fin s → A) → A} {U V : Set A} (cut : UnaryStep w U V) :
    ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs w t V U := by
  rcases cut.kind with ⟨t,h⟩ | ⟨h,_⟩
  · exact ⟨2,t,h⟩
  · exact h

private theorem pushTerm {w : (Fin s → E) → E} {v : (Fin s → K) → K}
    (f : E → K) (hom : ∀ a, f (w a) = v (fun j => f (a j)))
    {R T : Set E} (sub : T ⊆ R) {m : ℕ} (t : WTerm s (Fin m)) (absorb : UnaryAbsorbs w t T R) :
    UnaryAbsorbs v t (f '' T) (f '' R) := by
  classical
  intro a h i rest
  have both (j : Fin m) : a j ∈ f '' (if j = i then R else T) := by
    by_cases eq : j = i
    · simpa [eq] using h j
    · simpa [eq] using rest j eq
  choose b hb eq using both
  have big (j : Fin m) : b j ∈ R := by
    by_cases same : j = i
    · simpa [same] using hb j
    · exact sub (by simpa [same] using hb j)
  exact ⟨_,absorb b big i (fun j ne => by simpa [ne] using hb j),
    (evalMap f hom t b).trans (congrArg (t.eval v) (funext eq))⟩

theorem imageClosed {w : (Fin s → E) → E} {v : (Fin s → K) → K}
    (f : E → K) (hom : ∀ a, f (w a) = v (fun j => f (a j))) {R : Set E} (cl : Closed w R) :
    Closed v (f '' R) := by
  intro a h
  choose b hb eq using h
  exact ⟨_,cl b hb,(hom b).trans (congrArg v (funext eq))⟩

theorem UnaryStep.image [Finite E] {w : (Fin s → E) → E} {v : (Fin s → K) → K}
    (idem : ∀ a, w (fun _ => a) = a) (f : E → K) (hom : ∀ a, f (w a) = v (fun j => f (a j)))
    {U V : Set E} (closed : Closed w U) (cut : UnaryStep w U V) : UnaryStep v (f '' U) (f '' V) := by
  refine ⟨Set.image_mono cut.le,imageClosed f hom cut.closed,?_⟩
  rcases cut.kind with ⟨t,absorbs⟩ | ⟨⟨m,t,absorbs⟩,sep⟩
  · exact Or.inl ⟨t,pushTerm f hom cut.le t absorbs⟩
  · exact Or.inr ⟨⟨m,t,pushTerm f hom cut.le t absorbs⟩,separatedImage idem f hom cut.le closed sep⟩

theorem UnaryStep.filter {op : (Fin s → E) → E} {w : (Fin s → A) → A}
    {R : Set E} (cl : Closed op R) (f : E → A) (hom : ∀ a, f (op a) = w (fun j => f (a j)))
    {U V : Set A} (prior : ∀ e ∈ R, f e ∈ U) (cut : UnaryStep w U V) :
    UnaryStep op R {e | e ∈ R ∧ f e ∈ V} := by
  let T : Set E := {e | e ∈ R ∧ f e ∈ V}
  have term {m} (t : WTerm s (Fin m)) (absorb : UnaryAbsorbs w t V U) : UnaryAbsorbs op t T R := by
    intro a big i rest
    exact ⟨evalClosed t cl big,(evalMap f hom t a) ▸ absorb _ (fun j => prior _ (big j)) i
      (fun j ne => (rest j ne).2)⟩
  refine ⟨fun _ h => h.1,fun a h => ⟨cl a (fun j => (h j).1),(hom a) ▸ cut.closed _ (fun j => (h j).2)⟩,?_⟩
  rcases cut.kind with ⟨t,absorb⟩ | ⟨⟨m,t,absorb⟩,sep⟩
  · exact Or.inl ⟨t,term t absorb⟩
  · refine Or.inr ⟨⟨m,t,term t absorb⟩,?_⟩
    intro e he off
    obtain ⟨S,stable,cross,no⟩ := sep (f e) (prior e he) (fun h => off ⟨he,h⟩)
    refine ⟨fun u v => S (f u) (f v),fun a b h => ?_,fun c h => cross _ h.2,no⟩
    change S (f (op a)) (f (op b))
    rw [hom,hom]
    exact stable _ _ h

/-- Unary spectra of actual candidates before and after all final cuts.
Every arrow in the output chain has a genuine binary term or a genuine
central separator on the previous image. -/
theorem projectedChain [Finite X] [Finite E] {op : (Fin s → E) → E} {v : (Fin s → K) → K}
    {w : Operation D (Fin s)} (idem : ∀ e, op (fun _ => e) = e)
    (port : E → K) (portMap : ∀ a, port (op a) = v (fun j => port (a j)))
    (pick : E → Assign D) (natural : ∀ a x, pick (op a) x = w x (fun j => pick (a j) x))
    (R : Set E) (closedR : Closed op R) {U V : Restriction D} (big : ClosedBox w U)
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) :
    Relation.ReflTransGen (UnaryStep v) (port '' {e | e ∈ R ∧ Inside U (pick e)})
      (port '' {e | e ∈ R ∧ Inside V (pick e)}) := by
  classical
  let _ := Fintype.ofFinite X
  let S (T : Finset X) : Set E := {e | e ∈ R ∧ Inside U (pick e) ∧ ∀ x ∈ T, pick e x ∈ V x}
  have closed (T : Finset X) : Closed op (S T) := by
    intro a h
    refine ⟨closedR a (fun j => (h j).1),fun x => ?_,fun x hx => ?_⟩
    · rw [natural]; exact big x _ (fun j => (h j).2.1 x)
    · rw [natural]; exact (each x).closed _ (fun j => (h j).2.2 x hx)
  have sweep (T : Finset X) : Relation.ReflTransGen (UnaryStep v) (port '' S ∅) (port '' S T) := by
    induction T using Finset.induction_on with
    | empty => exact .refl
    | @insert x T absent ih =>
      have next := UnaryStep.filter (closed T) (fun e => pick e x) (fun a => natural a x)
        (fun _ h => h.2.1 x) (each x)
      have identify : {e | e ∈ S T ∧ pick e x ∈ V x} = S (insert x T) := by
        ext e
        simp [S,and_assoc,and_left_comm,and_comm]
      rw [identify] at next
      exact ih.tail (next.image idem port portMap (closed T))
  have first : S ∅ = {e | e ∈ R ∧ Inside U (pick e)} := by
    ext e
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by simp⟩⟩
  have last : S Finset.univ = {e | e ∈ R ∧ Inside V (pick e)} := by
    ext e
    exact ⟨fun h => ⟨h.1,fun x => h.2.2 x (Finset.mem_univ _)⟩,
      fun h => ⟨h.1,fun x => (each x).le (h.2 x),fun x _ => h.2 x⟩⟩
  simpa only [first,last] using sweep Finset.univ

/-- A dividing quotient has no proper nonempty binary-absorbing or
central subuniverse. The ambient carrier can be the image of a domain. -/
def Free (w : (Fin s → A) → A) (U : Set A) : Prop :=
  ∀ V : Set A, V.Nonempty → UnaryStep w U V → V = U

theorem chainLe {w : (Fin s → A) → A} {U V : Set A}
    (h : Relation.ReflTransGen (UnaryStep w) U V) : V ⊆ U := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ last ih => exact last.le.trans ih

theorem freeChain {w : (Fin s → A) → A} {K U V : Set A} (free : Free w K)
    (shape : U.Subsingleton ∨ U = K) (h : Relation.ReflTransGen (UnaryStep w) U V) (live : V.Nonempty) :
    V = U := by
  rcases shape with one | rfl
  · obtain ⟨c,hc⟩ := live
    exact Set.Subset.antisymm (chainLe h) (fun a ha => (one (chainLe h hc) ha) ▸ hc)
  · induction h with
    | refl => rfl
    | tail _ last ih =>
      have before := ih (live.mono last.le)
      exact free _ live (before ▸ last)

structure CommonCore (w : (Fin s → A) → A) (C U : Set A) : Prop where
  le : C ⊆ U
  closed : Closed w C
  binary : ∃ t : WTerm s (Fin 2), UnaryAbsorbs w t C U
  separated : Separated w C U

theorem commonCoreThroughChain [Finite A] {w : (Fin s → A) → A} (idem : ∀ a, w (fun _ => a) = a)
    {K C U V : Set A} (core : CommonCore w C K) (inc : U ⊆ K) (closed : Closed w U)
    (hit : (C ∩ U).Nonempty) (path : Relation.ReflTransGen (UnaryStep w) U V) (live : V.Nonempty) :
    (C ∩ V).Nonempty := by
  have sweep {T : Set A} (p : Relation.ReflTransGen (UnaryStep w) U T) :
      Closed w T ∧ (T.Nonempty → (C ∩ T).Nonempty) := by
    induction p with
    | refl => exact ⟨closed,fun _ => hit⟩
    | @tail S T pre step ih =>
      refine ⟨step.closed,fun ne => ?_⟩
      have old := ih.2 (ne.mono step.le)
      have sk : S ⊆ K := (chainLe pre).trans inc
      have cc : Closed w (C ∩ S) := fun a h => ⟨core.closed a (fun j => (h j).1),ih.1 a (fun j => (h j).2)⟩
      have sep : Separated w (C ∩ S) S := by
        intro e he off
        obtain ⟨R,stable,axes,no⟩ := core.separated e (sk he) (fun hc => off ⟨hc,he⟩)
        exact ⟨R,stable,fun c h => axes c h.1,no⟩
      rcases step.kind with ⟨t,term⟩ | ⟨_,central⟩
      · obtain ⟨v,hv,hc,_⟩ := binaryMeetsCentral idem ih.1 step.closed step.le (Set.inter_subset_right)
          ne old sep t term
        exact ⟨v,hc,hv⟩
      · obtain ⟨t,term⟩ := core.binary
        have absorbs : UnaryAbsorbs w t (C ∩ S) S := by
          intro a large i small
          exact ⟨term a (fun j => sk (large j)) i (fun j ne => (small j ne).1),evalClosed t ih.1 large⟩
        obtain ⟨v,hc,hv⟩ := binaryMeetsCentral idem ih.1 cc Set.inter_subset_right step.le
          old ne central t absorbs
        exact ⟨v,hc.1,hv⟩
  exact (sweep path).2 live

end
end Question13.Geometry.LinearDescent

