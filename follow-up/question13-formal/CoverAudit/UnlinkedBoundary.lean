import CoverAudit.ComponentProjection

/-! Joint boundary pins on a path-disconnected set of variable-value
pairs. The row incidence graph may have cycles of arbitrary length.
One pin confines all active sorts to one proper class. -/
namespace Question13.Geometry.ComponentPins
open Coh Descent Relational Paths Induction ComponentAssembly
noncomputable section
variable {X : Type} {D : X → Type} {Q : Instance X D} {s r n k l : ℕ}

private def slot (Q : Instance X D) (c : Q.C) (i : Q.scope c) : (ActiveRows.instanceOf Q).scope c := by
  classical exact ⟨ActiveRows.var Q c i,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩

/-- Unused ambient variables do not enter the smaller-domain induction. -/
theorem widthOnActive [Finite X] [∀ x, Finite (D x)]
    (width : Width n s r l) (inh : ∀ x, Nonempty (D x)) (w : Operation D (Fin s))
    (hw : ∀ x, WNU (w x)) (poly : Preserves Q w) (arity : Q.Arity r) (rl : r ≤ l)
    (small : ∀ c (i : Q.scope c), Nat.card (D i.1) ≤ n) (F : Family Q l) : Q.Sol.Nonempty := by
  classical
  let J := ActiveRows.instanceOf Q
  let owner : ActiveRows.V Q → X := Subtype.val
  have inc (c : Q.C) (j : J.scope c) : owner j.val ∈ Q.scope c := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (show j.val ∈ (Q.scope c).attach.image (ActiveRows.var Q c) from j.2)
    exact (congrArg owner eq) ▸ i.2
  have weak : Weaker Q owner J := fun c => ⟨c,inc c,fun _ h => h⟩
  have jArity : J.Arity r := by
    intro c
    have e : (Q.scope c).attach.card = (Q.scope c).card := Finset.card_attach
    exact Finset.card_image_le.trans (e.le.trans (arity c))
  have hp : Preserves J (fun x => w x.1) := fun c t ht => poly c (fun j i => t j (slot Q c i)) ht
  obtain ⟨g,hg⟩ := width J (fun x => w x.1)
    (fun ⟨x,c,h⟩ => small c ⟨x,h⟩) (fun x => hw x.1) hp jArity
    ((accepts_iff _ _).mpr ⟨family Q owner J weak (fun c => (arity c).trans rl) F⟩)
  let f (x : X) := if h : ∃ c : Q.C, x ∈ Q.scope c then g ⟨x,h⟩ else Classical.choice (inh x)
  refine ⟨f,fun c => ?_⟩
  have eq : proj (Q.scope c) f = fun i => g (ActiveRows.var Q c i) := by
    funext i
    simp only [proj,f,dite_eq_left (show ∃ d : Q.C, i.val ∈ Q.scope d from ⟨c,i.2⟩)]
    rfl
  exact eq ▸ hg c

/-- A separate class at one sort, together with subdirect solutions and
ordinary incidence connectivity, provides a value outside the pinned
class at every active sort. Unused ambient sorts need no such value. -/
structure SplitPaths (Q : Instance X D) where
  classes : Setoid (Sigma D)
  respects : SameComponent Q classes
  connected : ∀ (c d : Q.C) (i : Q.scope c) (j : Q.scope d), Path Q i.val j.val
  separate : ∃ (c : Q.C) (i : Q.scope c) (a b : D i.val), ¬ classes.r ⟨i.val,a⟩ ⟨i.val,b⟩

private theorem follows {f : Assign D} (hf : f ∈ Q.Sol) (θ : Setoid (Sigma D))
    (same : SameComponent Q θ) {x y : X} (path : Path Q x y) : θ.r ⟨x,f x⟩ ⟨y,f y⟩ := by
  induction path with
  | refl => exact θ.refl _
  | tail _ edge ih =>
    obtain ⟨c,hx,hy⟩ := edge
    exact θ.trans ih (same c _ (hf c) ⟨_,hx⟩ ⟨_,hy⟩)

theorem separateAt (split : SplitPaths Q) (full : SolutionSubdirect Q) (x : X) (a : D x)
    (c : Q.C) (i : Q.scope c) : ∃ b : D i.val, ¬ split.classes.r ⟨i.val,b⟩ ⟨x,a⟩ := by
  obtain ⟨d,j,u,v,apart⟩ := split.separate
  obtain ⟨b,out⟩ : ∃ b : D j.val, ¬ split.classes.r ⟨j.val,b⟩ ⟨x,a⟩ := by
    by_cases h : split.classes.r ⟨j.val,u⟩ ⟨x,a⟩
    · exact ⟨v,fun hv => apart (split.classes.trans h (split.classes.symm hv))⟩
    · exact ⟨u,h⟩
  obtain ⟨g,sol,hit⟩ := full j.val b
  have edge := follows sol split.classes split.respects (split.connected d c j i)
  exact ⟨g i.val,fun same => out (hit ▸ split.classes.trans edge same)⟩

theorem pinnedProjection [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (width : Width n s r l) (w : Operation D (Fin s)) (hw : ∀ x, WNU (w x))
    (poly : Preserves Q w) (size : ∀ x, Nat.card (D x) ≤ n+1) (hr : 1 ≤ r) (rl : r ≤ l)
    (arity : Q.Arity r) (split : SplitPaths Q) (full : SolutionSubdirect Q)
    (F : Family Q k) (T : Finset X) (active : ∀ x ∈ T, ∃ c : Q.C, x ∈ Q.scope c)
    (budget : T.card + l ≤ k) (t : Local D T)
    (kept : t ∈ F.kept ⟨T,(Nat.le_add_right _ _).trans budget⟩) :
    ∃ g ∈ Q.Sol, proj T g = t := by
  classical
  obtain ⟨src,port,a,_,_⟩ := split.separate
  by_cases nonempty : T.Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    obtain ⟨origin,atX⟩ := active x hx
    let J := Q.pin T t
    let one := hr.trans rl
    let G := F.slice T budget t kept
    have jr : J.Arity r := Retraction.pinArity arity hr T t
    have jl : J.Arity l := fun c => (jr c).trans rl
    have jp := preservesPin Q w hw poly T t
    have same : SameComponent J split.classes := by
      rintro (c | v) u hu i j
      · exact split.respects c u hu i j
      · have e : i = j := Subsingleton.elim (α := ↥({v.val} : Finset X)) i j
        exact e ▸ split.classes.refl _
    have pinnedPath {y z : X} (walk : Path Q y z) : Path J y z := by
      induction walk with
      | refl => exact .refl
      | tail _ edge ih =>
        obtain ⟨d,hy,hz⟩ := edge
        exact ih.tail ⟨.inl d,hy,hz⟩
    have trapped (c : Q.C) (i : Q.scope c) (z : D i.val)
        (live : z ∈ Normalize.unary (P := J) one i.val) :
        split.classes.r ⟨i.val,z⟩ ⟨x,t ⟨x,hx⟩⟩ := by
      obtain ⟨u,⟨H,hu⟩,hit⟩ := live
      have path : Path J i.val x := pinnedPath (split.connected c origin i ⟨x,atX⟩)
      obtain ⟨b,⟨v,hv,eq⟩,rel⟩ := along H one jl same path (show Alive H one i.val z from ⟨u,hu,hit⟩)
      have fixed : b = t ⟨x,hx⟩ := eq.symm.trans
        (H.legal ⟨{x},by simpa using one⟩ v hv (.inr ⟨x,hx⟩) (by rfl))
      exact fixed ▸ rel
    have shrinks (c : Q.C) (i : Q.scope c) : Nat.card (Normalize.Dom (P := J) one i.val) ≤ n := by
      obtain ⟨b,out⟩ := separateAt split full x (t ⟨x,hx⟩) c i
      have lt : Nat.card (Normalize.Dom (P := J) one i.val) < Nat.card (D i.val) := by
        apply lt_of_not_ge
        intro le
        obtain ⟨v,eq⟩ := (Subtype.val_injective (p := fun z => z ∈ Normalize.unary (P := J) one i.val)
          ).bijective_of_nat_card_le le |>.2 b
        exact out (trapped c i b (eq ▸ v.2))
      exact Nat.lt_succ_iff.mp (lt.trans_le (size i.val))
    have small (d : J.C) (i : J.scope d) : Nat.card (Normalize.Dom (P := J) one i.val) ≤ n := by
      cases d with
      | inl c => exact shrinks c i
      | inr v =>
        obtain ⟨c,h⟩ := active v.val v.2
        have e : i.val = v.val := Finset.mem_singleton.mp i.2
        exact e ▸ shrinks c ⟨v.val,h⟩
    let N := Normalize.instanceOf (P := J) one jl
    have inh (y : X) : Nonempty (Normalize.Dom (P := J) one y) := by
      obtain ⟨u,hu⟩ := G.inhabited ⟨{y},by simpa using one⟩
      exact ⟨_,u,⟨G,hu⟩,rfl⟩
    obtain ⟨g,hg⟩ := widthOnActive (Q := N) width inh (Normalize.restrictOp one w jp)
      (restrictedWNU J one w hw jp) (Normalize.compatible one jl w jp) jr rl small (Normalize.family G one jl)
    exact ⟨_,(Instance.sol_pin.mp (Normalize.decode G one jl g hg)).1,
      (Instance.sol_pin.mp (Normalize.decode G one jl g hg)).2⟩
  · obtain ⟨g,hg,_⟩ := full port.val a
    exact ⟨g,hg,funext fun i => (nonempty ⟨i.val,i.2⟩).elim⟩

end
end Question13.Geometry.ComponentPins
