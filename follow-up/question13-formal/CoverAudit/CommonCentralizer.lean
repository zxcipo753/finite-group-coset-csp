import CoverAudit.ForkCommutator

/-! Use one quotient for every neighbouring variable of every essential
row at the same noncentral sort. Its congruence depends only on the
operation and monolith on that sort. Unary polynomial equality tests
construct it directly from the term condition. -/
namespace Question13.Geometry
open Coh Descent Descent.AbsorbingTrace
noncomputable section
variable {A I : Type} {s : ℕ} {w : (Fin s → A) → A}

inductive UnaryPair (w : (Fin s → A) → A) (θ : Setoid A) : (A → A) → (A → A) → Prop
  | var : UnaryPair w θ id id
  | param {a b} : θ.r a b → UnaryPair w θ (fun _ => a) (fun _ => b)
  | node {f g : Fin s → A → A} : (∀ n, UnaryPair w θ (f n) (g n)) →
      UnaryPair w θ (fun x => w (fun n => f n x)) (fun x => w (fun n => g n x))

private theorem varyOne [Finite I] (F : (I → A) → Prop) (a b : I → A)
    [DecidableEq I] (step : ∀ u j, F (Function.update u j (a j)) ↔ F (Function.update u j (b j))) :
    F a ↔ F b := by
  classical
  let _ := Fintype.ofFinite I
  let mix (S : Finset I) (j : I) := if j ∈ S then b j else a j
  have go (S : Finset I) : F a ↔ F (mix S) := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert j S out ih =>
      have old : Function.update (mix S) j (a j) = mix S := by
        funext n; by_cases eq : n = j
        · subst n; simp [mix,out]
        · exact Function.update_of_ne eq .. 
      have next : Function.update (mix S) j (b j) = mix (insert j S) := by
        funext n; by_cases eq : n = j
        · subst n; simp [mix]
        · simp [mix,eq]
      exact ih.trans (by simpa only [old,next] using step (mix S) j)
  simpa [mix] using go Finset.univ

private theorem UnaryPair.subst {θ : Setoid A} {f g u : A → A} (outer : UnaryPair w θ f g)
    (inner : UnaryPair w θ u u) : UnaryPair w θ (f ∘ u) (g ∘ u) := by
  induction outer with
  | var => exact inner
  | param h => exact .param h
  | node _ ih => exact .node ih

private theorem updateUnary (θ : Setoid A) (v : Fin s → A) (j : Fin s) :
    UnaryPair w θ (fun a => w (Function.update v j a)) (fun a => w (Function.update v j a)) := by
  let f (n : Fin s) (a : A) := Function.update v j a n
  apply UnaryPair.node (f := f) (g := f)
  intro n
  by_cases eq : n = j
  · subst n
    have same : f j = (id : A → A) := funext fun a => Function.update_self j a v
    rw [same]
    exact .var
  · simpa [f,Function.update_of_ne eq] using (UnaryPair.param (w := w) (θ := θ) (θ.refl (v n)))

/-- Indistinguishability by the equalizer of every pair of unary term
functions obtained by changing parameters along the given congruence. -/
def termCentralizer (θ : Congruence w) : Congruence w where
  r a b := ∀ f g, UnaryPair w θ.toSetoid f g → (f a = g a ↔ f b = g b)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl,fun h f g u => (h f g u).symm,
    fun h k f g u => (h f g u).trans (k f g u)⟩
  stable := fun {a b} h f g test => by
    apply varyOne (fun v => f (w v) = g (w v)) a b
    intro v j
    exact h j _ _ (test.subst (updateUnary θ.toSetoid v j))

private abbrev Vars (θ : Setoid A) := (A × A) ⊕ {p : A × A // θ.r p.1 p.2}
private def readVars (θ : Setoid A) (rows : A × A → A) (right : Bool) : Vars θ → A
  | .inl a => rows a
  | .inr a => if right then a.1.2 else a.1.1

private theorem asWord {θ : Setoid A} {a b c d : A} (sq : Square w θ a b c d) :
    ∃ t : WTerm s (Vars θ), t.eval w (readVars θ Prod.fst false) = a ∧
      t.eval w (readVars θ Prod.fst true) = b ∧ t.eval w (readVars θ Prod.snd false) = c ∧
      t.eval w (readVars θ Prod.snd true) = d := by
  induction sq with
  | row a c => exact ⟨.var (.inl (a,c)),rfl,rfl,rfl,rfl⟩
  | @col a b h => exact ⟨.var (.inr ⟨(a,b),h⟩),rfl,rfl,rfl,rfl⟩
  | op _ ih =>
    choose t h₁ h₂ h₃ h₄ using ih
    exact ⟨.node t,congrArg w (funext h₁),congrArg w (funext h₂),
      congrArg w (funext h₃),congrArg w (funext h₄)⟩

private theorem wordTest (θ : Setoid A) (t : WTerm s (Vars θ)) (f : A × A → A) (v : A × A)
    [DecidableEq (A × A)] : UnaryPair w θ
    (fun x => t.eval w (readVars θ (Function.update f v x) false))
    (fun x => t.eval w (readVars θ (Function.update f v x) true)) := by
  induction t with
  | var a =>
    rcases a with a | a
    · by_cases eq : a = v
      · subst a
        change UnaryPair w θ (fun x => Function.update f v x v) (fun x => Function.update f v x v)
        rw [show (fun x => Function.update f v x v) = (id : A → A) from
          funext fun x => Function.update_self v x f]
        exact .var
      · simpa [WTerm.eval,readVars,Function.update_of_ne eq] using
          (UnaryPair.param (w := w) (θ := θ) (θ.refl (f a)))
    · exact .param a.2
  | node _ ih => exact .node ih

theorem termCentralizer_proper [Finite A] (θ : Congruence w) (nc : ¬ CentralMod w θ.toSetoid ⊥) :
    (termCentralizer θ).toSetoid < ⊤ := by
  classical
  apply lt_top_iff_ne_top.mpr
  intro top
  apply nc
  intro a b c d sq eq
  obtain ⟨t,ha,hb,hc,hd⟩ := asWord sq
  let F (f : A × A → A) := t.eval w (readVars θ.toSetoid f false) = t.eval w (readVars θ.toSetoid f true)
  have changes := varyOne F Prod.fst Prod.snd (fun f v => by
    have rel : (termCentralizer θ).toSetoid.r v.1 v.2 := by rw [top]; trivial
    exact rel _ _ (wordTest θ.toSetoid t f v))
  exact hc.symm.trans ((changes.mp ((ha.trans eq).trans hb.symm)).trans hd)

private theorem UnaryPair.matrix {θ : Setoid A} {f g : A → A} (test : UnaryPair w θ f g)
    {α : A → A → Prop} {a b : A} (ab : α a b) : AxisMatrix w α θ.r (f a) (g a) (f b) (g b) := by
  induction test with
  | var => exact .row ab
  | param h => exact .col h
  | node _ ih => exact .mix ih

theorem termCentralizer_contains (θ α : Congruence w) (central : ∀ {a b c d},
    AxisMatrix w α.r θ.r a b c d → a = b → c = d) : α.toSetoid ≤ (termCentralizer θ).toSetoid :=
  fun _ _ ab _ _ test => ⟨central (test.matrix ab),central (test.matrix (α.symm ab))⟩

variable {D : I → Type} {v : Operation D (Fin s)} {R : Set (Assign D)}

/-- All these neighbour maps have exactly the same codomain at i, even
when they arise from different primitive relations. -/
theorem commonNoncentralFactor [∀ n, Finite (D n)] (m : MalcevOnRelation R) (closed : GloballyClosed v R)
    (ess : EssentialTuple R) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sd : ∀ n (a : D n), ∃ r ∈ R, r n = a) (θ : Congruence (v i)) (mono : Monolith θ)
    (nc : ¬ CentralMod (v i) θ.toSetoid ⊥) (zeroFork : ∀ a b, Fork R i a b → a = b) :
    let C := termCentralizer θ
    ⊥ < C.toSetoid ∧ C.toSetoid < ⊤ ∧
      ∃ f : D j → Quotient C.toSetoid, Function.Surjective f ∧
        (∀ a, f (v j a) = C.onQuotient (fun n => f (a n))) ∧
        ∀ r ∈ R, f (r j) = C.label (r i) := by
  let H := supportOnCongruence m closed i (fun n => n = j) (sd i)
  let K := supportCongruence m closed i j (sd i)
  have nonzero : K.toSetoid ≠ ⊥ := twoSupportNonzero m closed ess i j ij (sd i)
  have incl : H.toSetoid ≤ (termCentralizer θ).toSetoid := by
    apply termCentralizer_contains
    intro a b c d mat equal
    have M := mat.mono (fun _ _ h => h) (fun _ _ e => mono.least K nonzero e)
    have edge := complementCorner m closed i (left := fun n => n = j) (right := fun n => n ≠ j)
      (fun n _ => Classical.em (n = j)) M
    rw [equal,m.right] at edge
    exact zeroFork _ _ edge
  obtain ⟨hH,_⟩ := noncentralNeighborFactor m closed ess i j k ij ik jk (sd i) θ mono nc zeroFork
  let C := termCentralizer θ
  choose pick valid value using sd j
  let f (x : D j) := C.label (pick x i)
  have law (r : Assign D) (hr : r ∈ R) : f (r j) = C.label (r i) := Quotient.sound
    (incl (show H.r (pick (r j) i) (r i) from
      ⟨pick (r j),valid _,r,hr,rfl,rfl,fun n _ eq => eq ▸ value (r j)⟩))
  refine ⟨lt_of_lt_of_le hH incl,termCentralizer_proper θ nc,f,?_,?_,law⟩
  · intro b
    obtain ⟨a,rfl⟩ := Quotient.exists_rep b
    obtain ⟨r,hr,hit⟩ := sd i a
    exact ⟨r j,(law r hr).trans (congrArg C.label hit)⟩
  · intro a
    let t (n : I) := v n (fun h => pick (a h) n)
    have atJ : t j = v j a := congrArg (v j) (funext fun h => value (a h))
    exact (congrArg f atJ.symm).trans ((law t (closed _ (fun h => valid (a h)))).trans (C.map_op _))
end
end Question13.Geometry
