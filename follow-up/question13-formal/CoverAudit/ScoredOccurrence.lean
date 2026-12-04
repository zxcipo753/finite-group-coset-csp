import CoverAudit.AffineSplitTrace
import CoverAudit.CriticalRetention

/-! Construct the common split pair and its label relation from actual
CSP assignments. A common zero on all unrestricted solutions supplies
the diagonal whenever the unrestricted solution projection is subdirect. -/
namespace Question13.Geometry
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {X K : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
  (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] {δ : Congruence (w i.1)}

theorem commonCriticalSplit (poly : Preserves P w)
    (sd : ∀ b : D i.1, ∃ t ∈ P.rel c, t i = b) (fork : ∀ a b, Fork (P.rel c) i a b ↔ δ.r a b)
    {U : Restriction D} (crit : CriticalIn P w c U) :
    ∃ (f : Assign D) (v : D i.1), (∀ x, f x ∈ U x) ∧
      (∀ d, d ≠ c → proj (P.scope d) f ∈ P.rel d) ∧
      Function.update (proj (P.scope c) f) i v ∈ P.rel c ∧ commonAnchor δ (f i.1) v := by
  classical
  obtain ⟨f,inside,others,_,allStrict⟩ := crit.witness
  let a := proj (P.scope c) f
  let relax (R : D i.1 → D i.1 → Prop) : Set (Local D (P.scope c)) :=
    {z | ∃ t ∈ P.rel c, R (z i) (t i) ∧ ∀ j, j ≠ i → t j = z j}
  have closed {R} (h : ∀ b e, (∀ j, R (b j) (e j)) → R (w i.1 b) (w i.1 e))
      (u : Fin s → Local D (P.scope c)) (hu : ∀ n, u n ∈ relax R) : onScope w u ∈ relax R := by
    choose t ht hit side using hu
    exact ⟨onScope w t,poly c t ht,h _ _ hit,fun j ne => congrArg (w j.1) (funext fun n => side n j ne)⟩
  have weakening (R : AnchorRelation δ) : a ∈ relax R.rel := by
    have sub : P.rel c ⊆ relax R.rel := fun t ht => ⟨t,ht,R.diagonal _,fun _ _ => rfl⟩
    apply allStrict (relax R.rel) (lt_of_le_not_ge sub ?_) (closed R.closed)
    obtain ⟨x,y,xy,apart⟩ := R.off
    obtain ⟨t,ht,ti⟩ := sd y
    let v := Function.update t i x
    have vi : v i = x := Function.update_self ..
    have side (j : P.scope c) (ne : j ≠ i) : v j = t j := Function.update_of_ne ne _ _
    have belongs : v ∈ relax R.rel := ⟨t,ht,vi ▸ ti ▸ xy,fun j ne => (side j ne).symm⟩
    exact fun back => apart ((fork x y).mp ⟨v,back belongs,t,ht,vi,ti,side⟩)
  have universal : a ∈ relax (fun _ _ => True) := by
    have sub : P.rel c ⊆ relax (fun _ _ => True) := fun t ht => ⟨t,ht,trivial,fun _ _ => rfl⟩
    apply allStrict _ (lt_of_le_not_ge sub ?_) (closed (R := fun _ _ => True) (fun _ _ _ => trivial))
    obtain ⟨t,ht,v,off⟩ := crit.essential i
    exact fun back => off (back ⟨t,ht,trivial,fun j ne => (Function.update_of_ne ne _ _).symm⟩)
  obtain ⟨t,ht,_,agree⟩ := universal
  have eq : Function.update a i (t i) = t := by
    funext j
    by_cases ne : j = i
    · subst j; exact Function.update_self ..
    · exact (Function.update_of_ne ne _ _).trans (agree j ne).symm
  refine ⟨f,t i,inside,others,(congrArg (· ∈ P.rel c) eq).mpr ht,fun R => ?_⟩
  obtain ⟨u,hu,edge,other⟩ := weakening R
  have same : δ.r (u i) (t i) := (fork _ _).mp ⟨u,hu,t,ht,rfl,rfl,fun j ne => (other j ne).trans (agree j ne).symm⟩
  exact R.saturated edge (δ.refl _) same

/-- Data of a score on complete assignments. It may, for instance, be
an affine functional of several occurrences of the same root quotient. -/
structure AssignmentScore (w : Operation D (Fin s)) (K : Type) where
  score : Assign D → K
  op : (Fin s → K) → K
  zero : K
  zeroOp : op (fun _ => zero) = zero
  cancel : ∀ (i : Fin s) (u v : Fin s → K), (∀ j, j ≠ i → u j = v j) →
    op u = op v → u i = v i
  mix : ∀ f : Fin s → Assign D, score (fun x => w x (fun n => f n x)) = op (fun n => score (f n))

private def splitRow (f : Assign D) (b : D i.1) : Prop :=
  (∀ d, d ≠ c → proj (P.scope d) f ∈ P.rel d) ∧ Function.update (proj (P.scope c) f) i b ∈ P.rel c

private theorem splitRowMix (poly : Preserves P w) (f : Fin s → Assign D) (b : Fin s → D i.1)
    (h : ∀ n, splitRow c i (f n) (b n)) :
    splitRow c i (fun x => w x (fun n => f n x)) (w i.1 b) := by
  refine ⟨fun d ne => poly d (fun n => proj _ (f n)) (fun n => (h n).1 d ne),?_⟩
  let t (n : Fin s) := Function.update (proj (P.scope c) (f n)) i (b n)
  have eq : onScope w t = Function.update (proj (P.scope c) (fun x => w x (fun n => f n x))) i (w i.1 b) := by
    funext j
    by_cases e : j = i
    · subst j; simp [t,onScope]
    · simp [t,onScope,proj,Function.update_of_ne e]
  exact eq ▸ poly c t (fun n => (h n).2)

private theorem repaired (rect : Rectangular (P.rel c) i) (fork : ∀ a b, δ.r a b → Fork (P.rel c) i a b)
    {f : Assign D} {b : D i.1} (h : splitRow c i f b) (e : δ.r b (f i.1)) : f ∈ P.Sol := by
  intro d
  by_cases equal : d = c
  · subst d
    obtain ⟨u,hu,v,hv,ui,vi,away⟩ := fork _ _ e
    let t := proj (P.scope c) f
    have back := rect (Function.update t i b) h.2 u hu v hv ((Function.update_self ..).trans ui.symm) away
    have eq : Function.update (Function.update t i b) i (v i) = t := by
      funext j
      by_cases same : j = i
      · subst j; exact (Function.update_self ..).trans vi
      · simp [Function.update_of_ne same]
    exact (congrArg (· ∈ P.rel c) eq).mp back
  · exact h.1 d equal

/-- At a critical occurrence a separating score produces the actual
full-trace self-bridge, without assuming that the fork is linear. -/
theorem faithfulLabelsOfScore (hw : WNU (w i.1)) (poly : Preserves P w)
    (sd : ∀ a : D i.1, ∃ f ∈ P.Sol, f i.1 = a)
    (rect : Rectangular (P.rel c) i) (fork : ∀ a b, Fork (P.rel c) i a b ↔ δ.r a b)
    (L : AssignmentScore w K) (zero : ∀ f ∈ P.Sol, L.score f = L.zero)
    {U : Restriction D} (crit : CriticalIn P w c U)
    (excludes : ∀ f : Assign D, (∀ x, f x ∈ U x) → L.score f ≠ L.zero) :
    Nonempty (FaithfulLabels (w i.1) δ L.op L.zero) := by
  let V (a b : D i.1) (k : K) := ∃ (f : Assign D) (y : D i.1), δ.r a (f i.1) ∧ δ.r b y ∧
    splitRow c i f y ∧ L.score f = k
  have saturate {a b u v k} (hit : V a b k) (hu : δ.r a u) (hv : δ.r b v) : V u v k := by
    obtain ⟨f,y,fa,by',h,ek⟩ := hit
    exact ⟨f,y,δ.trans (δ.symm hu) fa,δ.trans (δ.symm hv) by',h,ek⟩
  let S : SplitLabels (w i.1) δ K := {
    op := L.op, zero := L.zero, zeroOp := L.zeroOp, cancel := L.cancel, rel := V
    stable := fun a b k hit => by
      choose f y fa by' sp ek using hit
      exact ⟨_,_,δ.stable fa,δ.stable by',splitRowMix c i poly f y sp,(L.mix f).trans (congrArg L.op (funext ek))⟩
    diagonal := fun a => by
      obtain ⟨f,h,atI⟩ := sd a
      refine ⟨f,f i.1,atI ▸ δ.refl _,atI ▸ δ.refl _,⟨fun d _ => h d,?_⟩,zero f h⟩
      simpa [proj] using h c
    glued := fun ⟨f,y,fa,by',h,ek⟩ ab => ek.symm.trans (zero f (repaired c i rect (fun a b => (fork a b).mpr) h
      (δ.trans (δ.symm by') (δ.trans (δ.symm ab) fa))))
    saturateZero := saturate }
  obtain ⟨f,v,inside,others,row,core⟩ := commonCriticalSplit c i poly (fun b => by
    obtain ⟨g,hg,atI⟩ := sd b; exact ⟨proj _ g,hg c,atI⟩) fork crit
  exact S.faithfulOfSplit hw saturate ⟨f i.1,v,L.score f,core,
    ⟨f,v,δ.refl _,δ.refl _,⟨others,row⟩,rfl⟩,excludes f inside⟩
end
end Question13.Geometry
