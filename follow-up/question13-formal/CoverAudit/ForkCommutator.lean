import CoverAudit.PCProjection

/-! Differences supported at two coordinates. At a fixed coordinate,
two such differences with distinct second coordinates centralize each
other modulo the one-coordinate fork. This uses one common Mal'cev
polymorphism of the relation; the matrices may use any designated
compatible operation. -/
namespace Question13.Geometry
open Coh Descent
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)} {R : Set (Assign D)}

def supportedChange (R : Set (Assign D)) (i : I) (fixed : I → Prop) (a b : D i) : Prop :=
  ∃ u ∈ R, ∃ v ∈ R, u i = a ∧ v i = b ∧ ∀ k, k ≠ i → fixed k → u k = v k

abbrev twoSupport (R : Set (Assign D)) (i j : I) := supportedChange R i (fun k => k ≠ j)

def supportOnCongruence (m : MalcevOnRelation R) (closed : GloballyClosed w R) (i : I) (fixed : I → Prop)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) : Congruence (w i) where
  r := supportedChange R i fixed
  iseqv := {
    refl := fun a => by
      obtain ⟨u,hu,eq⟩ := onto a
      exact ⟨u,hu,u,hu,eq,eq,fun _ _ _ => rfl⟩
    symm := fun ⟨u,hu,v,hv,a,b,off⟩ => ⟨v,hv,u,hu,b,a,fun k h g => (off k h g).symm⟩
    trans := fun ⟨u,hu,v,hv,ui,vi,off⟩ ⟨t,ht,q,hq,ti,qi,other⟩ => by
      refine ⟨_,m.closed u hu v hv t ht,q,hq,?_,qi,?_⟩
      · rw [vi,ti,m.right,ui]
      · intro k a b; rw [off k a b,m.left,other k a b] }
  stable := fun h => by
    choose u hu v hv left right off using h
    exact ⟨_,closed u hu,_,closed v hv,congrArg (w i) (funext left),congrArg (w i) (funext right),
      fun k a b => congrArg (w k) (funext fun n => off n k a b)⟩

abbrev supportCongruence (m : MalcevOnRelation R) (closed : GloballyClosed w R) (i j : I)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) :=
  supportOnCongruence m closed i (fun k => k ≠ j) onto

/-- Term matrices with a specified relation on each of the two axes. -/
inductive AxisMatrix {A : Type} (op : (Fin s → A) → A) (α β : A → A → Prop) : A → A → A → A → Prop
  | row {a c} : α a c → AxisMatrix op α β a a c c
  | col {a b} : β a b → AxisMatrix op α β a b a b
  | mix {a b c d : Fin s → A} : (∀ n, AxisMatrix op α β (a n) (b n) (c n) (d n)) →
      AxisMatrix op α β (op a) (op b) (op c) (op d)

theorem AxisMatrix.mono {A : Type} {op : (Fin s → A) → A} {α β α' β' : A → A → Prop}
    (left : ∀ a b, α a b → α' a b) (right : ∀ a b, β a b → β' a b) {a b c d}
    (M : AxisMatrix op α β a b c d) : AxisMatrix op α' β' a b c d := by
  induction M with
  | row h => exact .row (left _ _ h)
  | col h => exact .col (right _ _ h)
  | mix _ ih => exact .mix ih

private structure Corners (R : Set (Assign D)) (i : I) (left right : I → Prop) (a b c d : D i) where
  nw : Assign D
  ne : Assign D
  sw : Assign D
  se : Assign D
  valid : nw ∈ R ∧ ne ∈ R ∧ sw ∈ R ∧ se ∈ R
  reads : nw i = a ∧ ne i = b ∧ sw i = c ∧ se i = d
  rows : ∀ n, n ≠ i → left n → nw n = sw n ∧ ne n = se n
  cols : ∀ n, n ≠ i → right n → nw n = ne n ∧ sw n = se n

private theorem liftMatrix (closed : GloballyClosed w R) (i : I) (left right : I → Prop) {a b c d}
    (M : AxisMatrix (w i) (supportedChange R i left) (supportedChange R i right) a b c d) :
    Nonempty (Corners R i left right a b c d) := by
  induction M with
  | row hit =>
    obtain ⟨u,hu,v,hv,ui,vi,h⟩ := hit
    exact ⟨⟨u,u,v,v,⟨hu,hu,hv,hv⟩,⟨ui,ui,vi,vi⟩,
      fun n hi hj => ⟨h n hi hj,h n hi hj⟩,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  | col hit =>
    obtain ⟨u,hu,v,hv,ui,vi,h⟩ := hit
    exact ⟨⟨u,v,u,v,⟨hu,hv,hu,hv⟩,⟨ui,vi,ui,vi⟩,
      fun _ _ _ => ⟨rfl,rfl⟩,fun n hi hk => ⟨h n hi hk,h n hi hk⟩⟩⟩
  | @mix a b c d _ ih =>
    let t (n : Fin s) := (ih n).some
    let combine (f : Fin s → Assign D) (x : I) := w x (fun n => f n x)
    exact ⟨⟨combine (fun n => (t n).nw),combine (fun n => (t n).ne),
      combine (fun n => (t n).sw),combine (fun n => (t n).se),
      ⟨closed _ (fun n => (t n).valid.1),closed _ (fun n => (t n).valid.2.1),
        closed _ (fun n => (t n).valid.2.2.1),closed _ (fun n => (t n).valid.2.2.2)⟩,
      ⟨congrArg _ (funext fun n => (t n).reads.1),congrArg _ (funext fun n => (t n).reads.2.1),
        congrArg _ (funext fun n => (t n).reads.2.2.1),congrArg _ (funext fun n => (t n).reads.2.2.2)⟩,
      fun x h e => ⟨congrArg _ (funext fun n => ((t n).rows x h e).1),
        congrArg _ (funext fun n => ((t n).rows x h e).2)⟩,
      fun x h e => ⟨congrArg _ (funext fun n => ((t n).cols x h e).1),
        congrArg _ (funext fun n => ((t n).cols x h e).2)⟩⟩⟩

/-- The repaired and original fourth corners differ at most at i. -/
theorem complementCorner (m : MalcevOnRelation R) (closed : GloballyClosed w R) (i : I)
    {left right : I → Prop} (covers : ∀ n, n ≠ i → left n ∨ right n) {a b c d : D i}
    (M : AxisMatrix (w i) (supportedChange R i left) (supportedChange R i right) a b c d) :
    Fork R i (m.op i c a b) d := by
  obtain ⟨t⟩ := liftMatrix closed i left right M
  refine ⟨_,m.closed t.sw t.valid.2.2.1 t.nw t.valid.1 t.ne t.valid.2.1,
    t.se,t.valid.2.2.2,?_,t.reads.2.2.2,?_⟩
  · rw [t.reads.2.2.1,t.reads.1,t.reads.2.1]
  · intro n hi
    rcases covers n hi with l | r
    · obtain ⟨eq,eq'⟩ := t.rows n hi l
      rw [eq,m.left,eq']
    · obtain ⟨eq,eq'⟩ := t.cols n hi r
      rw [eq,m.right,eq']

theorem twoSupportCorner (m : MalcevOnRelation R) (closed : GloballyClosed w R) (i : I) {j k : I}
    (distinct : j ≠ k) {a b c d : D i}
    (M : AxisMatrix (w i) (twoSupport R i j) (twoSupport R i k) a b c d) :
    Fork R i (m.op i c a b) d :=
  complementCorner m closed i (fun n _ => by
    by_cases e : n = j; exact Or.inr (fun h => distinct (e.symm.trans h)); exact Or.inl e) M

theorem twoSupportNonzero (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (ess : EssentialTuple R) (i j : I) (ne : i ≠ j) (onto : ∀ a : D i, ∃ r ∈ R, r i = a) :
    (supportCongruence m closed i j onto).toSetoid ≠ ⊥ := by
  obtain ⟨t,miss,rep⟩ := ess
  obtain ⟨u,hu,ru⟩ := rep i
  obtain ⟨v,hv,rv⟩ := rep j
  intro bot
  have edge : (supportCongruence m closed i j onto).r (u i) (t i) :=
    ⟨u,hu,v,hv,rfl,rv i ne,fun n hi hj => (ru n hi).trans (rv n hj).symm⟩
  have eq : u i = t i := (show (⊥ : Setoid (D i)).r (u i) (t i) from bot ▸ edge)
  exact miss ((funext fun n => by by_cases h : n = i; exact h ▸ eq; exact ru n h) ▸ hu)

/-- A monolith with a nonzero self-commutator lies in the fork of
every essential subdirect atom of arity at least three. Equivalently,
when its one-coordinate fork is zero the monolith must be abelian. -/
theorem nonabelianMonolithInFork (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (ess : EssentialTuple R) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) (θ δ : Congruence (w i)) (mono : Monolith θ)
    (fork : ∀ a b, δ.r a b ↔ Fork R i a b)
    (nonabelian : ∃ a b c d, AxisMatrix (w i) θ.r θ.r a b c d ∧ a = b ∧ c ≠ d) :
    θ.toSetoid ≤ δ.toSetoid := by
  by_cases bot : δ.toSetoid = ⊥
  · obtain ⟨a,b,c,d,M,rfl,ne⟩ := nonabelian
    let H := supportCongruence m closed i j onto
    let K := supportCongruence m closed i k onto
    have inH : θ.toSetoid ≤ H.toSetoid := mono.least H (twoSupportNonzero m closed ess i j ij onto)
    have inK : θ.toSetoid ≤ K.toSetoid := mono.least K (twoSupportNonzero m closed ess i k ik onto)
    have edge := twoSupportCorner m closed i jk (M.mono (fun _ _ h => inH h) (fun _ _ h => inK h))
    rw [m.right] at edge
    exact (ne (show (⊥ : Setoid (D i)).r c d from bot ▸ (fork c d).mpr edge)).elim
  · exact mono.least δ bot

private theorem freeAxis {A : Type} {op : (Fin s → A) → A} {θ : Setoid A} {u v : A → A → Prop}
    (all : ∀ a b, u a b) (incl : ∀ a b, θ.r a b → v a b) {a b c d}
    (M : Square op θ a b c d) : AxisMatrix op u v a b c d := by
  induction M with
  | row a c => exact .row (all a c)
  | col h => exact .col (incl _ _ h)
  | op _ ih => exact .mix ih

/-- At a zero fork with noncentral monolith, holding any one other
coordinate fixed induces a proper congruence, including for an
abelian noncentral monolith. A third coordinate makes it nonzero. -/
theorem noncentralNeighborFactor (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (ess : EssentialTuple R) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) (θ : Congruence (w i)) (mono : Monolith θ)
    (nc : ¬ CentralMod (w i) θ.toSetoid ⊥) (zeroFork : ∀ a b, Fork R i a b → a = b) :
    let H := supportOnCongruence m closed i (fun n => n = j) onto
    ⊥ < H.toSetoid ∧ H.toSetoid < ⊤ := by
  let H := supportOnCongruence m closed i (fun n => n = j) onto
  have strict : H.toSetoid ≠ ⊥ := by
    intro bot
    apply twoSupportNonzero m closed ess i k ik onto
    apply le_antisymm ?_ bot_le
    rw [← bot]
    rintro a b ⟨f,hf,g,hg,fa,gb,off⟩
    exact ⟨f,hf,g,hg,fa,gb,fun n ni nj => off n ni (fun e => jk (nj.symm.trans e))⟩
  refine ⟨bot_lt_iff_ne_bot.mpr strict,lt_top_iff_ne_top.mpr ?_⟩
  intro top
  apply nc
  intro a b c d M eq
  have all (x y : D i) : H.r x y := by
    rw [top]
    trivial
  have admits := mono.least (supportCongruence m closed i j onto) (twoSupportNonzero m closed ess i j ij onto)
  have matrix := freeAxis (u := H.r) (v := twoSupport R i j) all (fun _ _ e => admits e) M
  have down := complementCorner m closed i (left := fun n => n = j) (right := fun n => n ≠ j)
    (fun n _ => Classical.em (n = j)) matrix
  have same : a = b := eq
  rw [same,m.right] at down
  exact zeroFork _ _ down

/-- The factor is read from the single neighbouring value via an
onto homomorphism. The output includes the exact primitive row law. -/
theorem noncentralNeighborRead (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (ess : EssentialTuple R) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sd : ∀ n (a : D n), ∃ r ∈ R, r n = a) (θ : Congruence (w i)) (mono : Monolith θ)
    (nc : ¬ CentralMod (w i) θ.toSetoid ⊥) (zeroFork : ∀ a b, Fork R i a b → a = b) :
    ∃ H : Congruence (w i), ⊥ < H.toSetoid ∧ H.toSetoid < ⊤ ∧
      ∃ f : D j → Quotient H.toSetoid, Function.Surjective f ∧
        (∀ a, f (w j a) = H.onQuotient (fun n => f (a n))) ∧
        ∀ r ∈ R, f (r j) = H.label (r i) := by
  let H := supportOnCongruence m closed i (fun n => n = j) (sd i)
  obtain ⟨lower,upper⟩ := noncentralNeighborFactor m closed ess i j k ij ik jk (sd i) θ mono nc zeroFork
  choose pick valid val using sd j
  let f (a : D j) := H.label (pick a i)
  have reads (r : Assign D) (h : r ∈ R) : f (r j) = H.label (r i) := by
    apply Quotient.sound
    exact ⟨pick (r j),valid _,r,h,rfl,rfl,fun n _ eq => eq ▸ val (r j)⟩
  refine ⟨H,lower,upper,f,?_,?_,reads⟩
  · intro b
    obtain ⟨a,rfl⟩ := Quotient.exists_rep b
    obtain ⟨r,hr,hit⟩ := sd i a
    exact ⟨r j,(reads r hr).trans (congrArg H.label hit)⟩
  · intro a
    let u (n : Fin s) := pick (a n)
    let row (x : I) := w x (fun n => u n x)
    have vj : row j = w j a := congrArg (w j) (funext fun n => val (a n))
    exact (congrArg f vj.symm).trans ((reads row (closed u (fun n => valid (a n)))).trans
      (H.map_op _))
end
end Question13.Geometry
