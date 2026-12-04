import CoverAudit.LinkedFreeBlock

/-! A linked square on the free quotient of a strong domain is already
visible in the original reflexive relation, with both representatives
inside the prescribed domain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

def labelEdge (δ : Congruence w) (H : Set A) (R : A → A → Prop)
    (q r : Quotient δ.toSetoid) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, R a b ∧ classMap δ a = q ∧ classMap δ b = r

def LabelSquare (δ : Congruence w) (H : Set A) (R : A → A → Prop) : Prop :=
  ∀ q ∈ classMap δ '' H, ∀ r ∈ classMap δ '' H, labelEdge δ H R q r

private theorem linkSquareDown [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {H : Set A} (strong : Strong w H) (live : H.Nonempty) (δ : Congruence w)
    (free : Free (classOperation δ) (classMap δ '' H)) (R : A → A → Prop)
    (diag : ∀ x, R x x) (mix : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (w b))
    (square : LabelSquare δ H (fun a b => ∃ c, R a c ∧ R b c)) : LabelSquare δ H R := by
  let K := classMap δ '' H
  let E (c : A) (q : Quotient δ.toSetoid) := ∃ a ∈ H, R a c ∧ classMap δ a = q
  have cl := strong.closed hw
  have qcl := imageClosed _ (classMap_op δ) cl
  have wn := quotientWNU hw δ
  have stable (c q) (e : ∀ j, E (c j) (q j)) : E (w c) (classOperation δ q) := by
    choose a ha edge value using e
    exact ⟨w a,cl _ ha,mix _ _ edge,(classMap_op δ _).trans (congrArg _ (funext value))⟩
  have pairs (q) (hq : q ∈ K) (r) (hr : r ∈ K) : ∃ c, E c q ∧ E c r := by
    obtain ⟨a,ha,b,hb,⟨c,ac,bc⟩,eq,er⟩ := square q hq r hr
    exact ⟨c,⟨a,ha,ac,eq⟩,b,hb,bc,er⟩
  obtain ⟨x,hx⟩ := live
  obtain ⟨c,hc,all⟩ := restrictRelationWitness hw hw sp sp R mix
    (fun a => ⟨a,diag a⟩) (fun a => ⟨a,diag a⟩) strong strong δ free ⟨x,hx,x,hx,diag x⟩
    (uniformLabels wn qcl free ⟨_,x,hx,rfl⟩ E stable pairs)
  let S (q r : Quotient δ.toSetoid) := labelEdge δ H R r q
  have sm (q r) (h : ∀ j, S (q j) (r j)) : S (classOperation δ q) (classOperation δ r) := by
    choose a ha b hb edge left right using h
    exact ⟨w a,cl _ ha,w b,cl _ hb,mix _ _ edge,(classMap_op δ _).trans (congrArg _ (funext left)),
      (classMap_op δ _).trans (congrArg _ (funext right))⟩
  have rows (q) (h : q ∈ K) : ∃ r ∈ K, S q r := by
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨_,⟨a,ha,rfl⟩,a,ha,a,ha,diag a,rfl,rfl⟩
  have column (q) (hq : q ∈ K) : S (classMap δ c) q := by
    obtain ⟨a,ha,ac,eq⟩ := all q hq
    exact ⟨a,ha,c,hc,ac,eq,rfl⟩
  have whole := fullRectangle wn wn qcl qcl free free S sm rows ⟨_,⟨c,hc,rfl⟩,column⟩
  exact fun q hq r hr => whole r hr q hq

theorem linkedQuotientSquare [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {H : Set A} (strong : Strong w H) (live : H.Nonempty) (δ : Congruence w)
    (free : Free (classOperation δ) (classMap δ '' H)) (R : A → A → Prop)
    (diag : ∀ x, R x x) (mix : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (w b))
    (linked : LabelSquare δ H (linkCongruence R diag mix).r) : LabelSquare δ H R := by
  classical
  let K := classMap δ '' H
  let I := ↥K × ↥K
  let _ := Fintype.ofFinite I
  have each (p : I) : ∃ n, labelEdge δ H (linkPower R n) p.1.val p.2.val := by
    obtain ⟨a,ha,b,hb,⟨n,edge⟩,left,right⟩ := linked _ p.1.property _ p.2.property
    exact ⟨n,a,ha,b,hb,edge,left,right⟩
  choose n hit using each
  have bounded : LabelSquare δ H (linkPower R (Finset.univ.sup n)) := by
    intro q hq r hr
    let p : I := (⟨q,hq⟩,⟨r,hr⟩)
    obtain ⟨a,ha,b,hb,edge,left,right⟩ := hit p
    exact ⟨a,ha,b,hb,linkPowerMono diag (Finset.le_sup (f := n) (Finset.mem_univ p)) edge,left,right⟩
  have descend (k) : LabelSquare δ H (linkPower R k) → LabelSquare δ H R := by
    induction k with
    | zero => exact id
    | succ k prev =>
      exact fun hk => prev (linkSquareDown hw sp strong live δ free (linkPower R k)
        (linkPowerRefl diag k) (linkPowerClosed mix k) hk)
  exact descend _ bounded

end
end Question13.Geometry.LinearDescent.Fibres
