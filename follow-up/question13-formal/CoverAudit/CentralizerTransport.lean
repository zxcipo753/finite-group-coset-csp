import CoverAudit.CommonCentralizer

/-! Transport the common centralizer quotient across two zero forks of the
same essential relation. Parameters in one monolith lift to pairs of
tuples differing only at the two marked coordinates, with a monolith
pair on the other side. This transports all unary equality tests. -/
namespace Question13.Geometry
open Coh Descent
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)} {R : Set (Assign D)}

def RespectsTernary {A : Type} (m : A → A → A → A) (θ : Setoid A) : Prop :=
  ∀ {a b c a' b' c'}, θ.r a a' → θ.r b b' → θ.r c c' → θ.r (m a b c) (m a' b' c')

private def pairedChange (R : Set (Assign D)) (i j : I) (β : Setoid (D j)) (a b : D i) : Prop :=
  ∃ u ∈ R, ∃ v ∈ R, u i = a ∧ v i = b ∧ β.r (u j) (v j) ∧
    ∀ n, n ≠ i → n ≠ j → u n = v n

theorem liftMonolithPair (m : MalcevOnRelation R) (closed : GloballyClosed w R) (ess : EssentialTuple R)
    (i j : I) (ne : i ≠ j) (sd : ∀ n (a : D n), ∃ r ∈ R, r n = a)
    (α : Congruence (w i)) (β : Congruence (w j)) (ma : Monolith α) (mb : Monolith β)
    (stable : RespectsTernary (m.op j) β.toSetoid) (zero : ∀ a b, Fork R j a b → a = b) :
    ∀ a b, α.r a b → pairedChange R i j β.toSetoid a b := by
  let H : Congruence (w i) := {
    r := pairedChange R i j β.toSetoid
    iseqv := {
      refl := fun a => by
        obtain ⟨r,h,e⟩ := sd i a
        exact ⟨r,h,r,h,e,e,β.refl _,fun _ _ _ => rfl⟩
      symm := fun ⟨u,hu,v,hv,a,b,beta,off⟩ => ⟨v,hv,u,hu,b,a,β.symm beta,fun n h e => (off n h e).symm⟩
      trans := fun ⟨u,hu,v,hv,ui,vi,uv,off⟩ ⟨t,ht,q,hq,ti,qi,tq,other⟩ => by
        refine ⟨_,m.closed u hu v hv t ht,q,hq,?_,qi,?_,?_⟩
        · rw [vi,ti,m.right,ui]
        · have first := stable uv (β.refl (v j)) (β.refl (t j))
          rw [m.left] at first
          exact β.trans first tq
        · intro n ni nj; rw [off n ni nj,m.left,other n ni nj] }
    stable := fun h => by
      choose u hu v hv a b beta off using h
      exact ⟨_,closed u hu,_,closed v hv,congrArg (w i) (funext a),congrArg (w i) (funext b),
        β.stable beta,fun n ni nj => congrArg (w n) (funext fun h => off h n ni nj)⟩ }
  have nonzero : H.toSetoid ≠ ⊥ := by
    obtain ⟨a,b,ab,apart⟩ : ∃ a b, β.r a b ∧ a ≠ b := by
      by_contra! h
      exact mb.nonzero (le_antisymm (fun a b e => h a b e) bot_le)
    obtain ⟨u,hu,v,hv,ua,vb,off⟩ := mb.least (supportCongruence m closed j i (sd j))
      (twoSupportNonzero m closed ess j i ne.symm (sd j)) ab
    intro bot
    have related : H.r (u i) (v i) := ⟨u,hu,v,hv,rfl,rfl,ua ▸ vb ▸ ab,fun n ni nj => off n nj ni⟩
    have same : u i = v i := (show (⊥ : Setoid (D i)).r (u i) (v i) from bot ▸ related)
    exact apart (zero a b ⟨u,hu,v,hv,ua,vb,fun n nj => by
      by_cases ni : n = i; exact ni ▸ same; exact off n nj ni⟩)
  exact fun _ _ h => ma.least H nonzero h

private structure LiftedTest (R : Set (Assign D)) (i j : I) (β : Congruence (w j))
    (f g : D i → D i) where
  F : (n : I) → D n → D n
  G : (n : I) → D n → D n
  atI : ∀ x, F i x = f x ∧ G i x = g x
  atJ : UnaryPair (w j) β.toSetoid (F j) (G j)
  off : ∀ n, n ≠ i → n ≠ j → ∀ x, F n x = G n x
  rows : ∀ r ∈ R, (fun n => F n (r n)) ∈ R ∧ (fun n => G n (r n)) ∈ R

private theorem liftTest (closed : GloballyClosed w R) {i j : I} {α : Congruence (w i)}
    {β : Congruence (w j)} (paired : ∀ a b, α.r a b → pairedChange R i j β.toSetoid a b)
    {f g : D i → D i} (test : UnaryPair (w i) α.toSetoid f g) :
    Nonempty (LiftedTest R i j β f g) := by
  induction test with
  | var => exact ⟨⟨fun _ => id,fun _ => id,fun _ => ⟨rfl,rfl⟩,.var,fun _ _ _ _ => rfl,
      fun _ h => ⟨h,h⟩⟩⟩
  | param eq =>
    obtain ⟨u,hu,v,hv,ei,ei',beta,off⟩ := paired _ _ eq
    exact ⟨⟨fun n _ => u n,fun n _ => v n,fun _ => ⟨ei,ei'⟩,.param beta,
      fun n ni nj _ => off n ni nj,fun _ _ => ⟨hu,hv⟩⟩⟩
  | node _ ih =>
    let t (n : Fin s) := (ih n).some
    refine ⟨⟨fun n x => w n (fun h => (t h).F n x),fun n x => w n (fun h => (t h).G n x),?_,
      .node (fun h => (t h).atJ),?_,?_⟩⟩
    · exact fun x => ⟨congrArg _ (funext fun h => ((t h).atI x).1),congrArg _ (funext fun h => ((t h).atI x).2)⟩
    · exact fun n ni nj x => congrArg _ (funext fun h => (t h).off n ni nj x)
    · exact fun r hr => ⟨closed _ (fun h => ((t h).rows r hr).1),closed _ (fun h => ((t h).rows r hr).2)⟩

theorem centralizerTransfers (m : MalcevOnRelation R) (closed : GloballyClosed w R) (ess : EssentialTuple R)
    (i j : I) (ne : i ≠ j) (sd : ∀ n (a : D n), ∃ r ∈ R, r n = a)
    (α : Congruence (w i)) (β : Congruence (w j)) (ma : Monolith α) (mb : Monolith β)
    (stable : RespectsTernary (m.op j) β.toSetoid)
    (zi : ∀ a b, Fork R i a b → a = b) (zj : ∀ a b, Fork R j a b → a = b)
    {u v : Assign D} (hu : u ∈ R) (hv : v ∈ R) (related : (termCentralizer β).r (u j) (v j)) :
    (termCentralizer α).r (u i) (v i) := by
  intro f g test
  obtain ⟨t⟩ := liftTest closed (liftMonolithPair m closed ess i j ne sd α β ma mb stable zj) test
  have compare (r : Assign D) (hr : r ∈ R) : f (r i) = g (r i) ↔ t.F j (r j) = t.G j (r j) := by
    obtain ⟨F,G⟩ := t.rows r hr
    constructor
    · intro eq
      apply zj _ _ ⟨_,F,_,G,rfl,rfl,?_⟩
      intro n nj
      by_cases ni : n = i
      · subst n; exact ((t.atI _).1.trans eq).trans (t.atI _).2.symm
      · exact t.off n ni nj _
    · intro eq
      rw [← (t.atI _).1,← (t.atI _).2]
      apply zi _ _ ⟨_,F,_,G,rfl,rfl,?_⟩
      intro n ni
      by_cases nj : n = j
      · exact nj ▸ eq
      · exact t.off n ni nj _
  exact (compare u hu).trans ((related _ _ t.atJ).trans (compare v hv).symm)

/-- Two zero-fork coordinates carry isomorphic canonical centralizer
quotients. Every tuple of the relation obeys this same isomorphism. -/
theorem centralizerQuotientIso (m : MalcevOnRelation R) (closed : GloballyClosed w R) (ess : EssentialTuple R)
    (i j : I) (ne : i ≠ j) (sd : ∀ n (a : D n), ∃ r ∈ R, r n = a)
    (α : Congruence (w i)) (β : Congruence (w j)) (ma : Monolith α) (mb : Monolith β)
    (stableI : RespectsTernary (m.op i) α.toSetoid) (stableJ : RespectsTernary (m.op j) β.toSetoid)
    (zi : ∀ a b, Fork R i a b → a = b) (zj : ∀ a b, Fork R j a b → a = b) :
    let C := termCentralizer α
    let E := termCentralizer β
    ∃ e : Quotient C.toSetoid ≃ Quotient E.toSetoid, (∀ r ∈ R, e (C.label (r i)) = E.label (r j)) ∧
      ∀ a, e (C.onQuotient a) = E.onQuotient (fun n => e (a n)) := by
  let C := termCentralizer α
  let E := termCentralizer β
  choose pick valid value using sd i
  let f : Quotient C.toSetoid → Quotient E.toSetoid := Quotient.map (fun a => pick a j)
    (fun {a b} eq => centralizerTransfers m closed ess j i ne.symm sd β α mb ma stableI zj zi
      (valid a) (valid b) (by simpa only [value] using eq))
  have law (r : Assign D) (hr : r ∈ R) : f (C.label (r i)) = E.label (r j) := Quotient.sound
    (centralizerTransfers m closed ess j i ne.symm sd β α mb ma stableI zj zi (valid _) hr
      (show C.r (pick (r i) i) (r i) from (value _).symm ▸ C.refl _))
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      obtain ⟨b,rfl⟩ := Quotient.exists_rep y
      apply Quotient.sound
      have h := centralizerTransfers m closed ess i j ne sd α β ma mb stableJ zi zj (valid a) (valid b)
        (show E.r (pick a j) (pick b j) from Quotient.exact eq)
      simpa only [value] using h
    · intro y
      obtain ⟨b,rfl⟩ := Quotient.exists_rep y
      obtain ⟨r,hr,e⟩ := sd j b
      exact ⟨C.label (r i),(law r hr).trans (congrArg E.label e)⟩
  refine ⟨Equiv.ofBijective f bij,law,?_⟩
  intro a
  choose u reps using fun n => Quotient.exists_rep (a n)
  let t (n : Fin s) := pick (u n)
  let r (k : I) := w k (fun n => t n k)
  have atI (n : Fin s) : C.label (t n i) = a n := (congrArg C.label (value _)).trans (reps n)
  have atJ (n : Fin s) : E.label (t n j) = f (a n) := (law _ (valid _)).symm.trans (congrArg f (atI n))
  change f (C.onQuotient a) = E.onQuotient (fun n => f (a n))
  exact (congrArg f ((C.map_op (fun n => t n i)).trans (congrArg C.onQuotient (funext atI))).symm).trans
    ((law r (closed t (fun n => valid _))).trans
      ((E.map_op (fun n => t n j)).trans (congrArg E.onQuotient (funext atJ))))
end
end Question13.Geometry
