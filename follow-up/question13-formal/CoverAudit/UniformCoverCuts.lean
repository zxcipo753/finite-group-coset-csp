import CoverAudit.UniformDivisorLabels
import CoverAudit.FreeQuotientPowers

/-! Transport a simultaneous class witness through one restriction.
The power is indexed by all labels of the finite dividing quotient. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A J : Type} {s : ℕ} {w : (Fin s → A) → A}

private def coherent (κ δ : Congruence w) (K : Set (Quotient δ.toSetoid)) : Set (J → A) :=
  {a | (∃ c, ∀ i, classMap κ (a i) = c) ∧ ∀ i, classMap δ (a i) ∈ K}

private theorem coherentClosed (κ δ : Congruence w) {K : Set (Quotient δ.toSetoid)}
    (closed : Closed (classOperation δ) K) : Closed (powerOp (I := J) w) (coherent κ δ K) := by
  intro a h
  choose c hc using fun j => (h j).1
  refine ⟨⟨classOperation κ c,fun i => (classMap_op κ _).trans
    (congrArg _ (funext fun j => hc j i))⟩,fun i => ?_⟩
  exact (classMap_op δ _).symm ▸ closed _ (fun j => (h j).2 i)

theorem unaryCover [Finite A] (hw : WNU w) (κ δ : Congruence w)
    {K : Set (Quotient δ.toSetoid)} (ck : Closed (classOperation δ) K)
    (fk : Free (classOperation δ) K) {U V : Set A} (cu : Closed w U) (step : UnaryStep w U V)
    (old : SameClassCover κ δ U K) (live : ∃ x ∈ V, classMap δ x ∈ K) :
    SameClassCover κ δ V K := by
  classical
  let J := ↥K
  let port (a : J → A) (i : J) := classMap δ (a i)
  let rows (T : Set A) := port '' {a : J → A | a ∈ coherent κ δ K ∧ ∀ i, a i ∈ T}
  have path : Relation.ReflTransGen (UnaryStep (powerOp (classOperation δ))) (rows U) (rows V) :=
    projectedChain (op := powerOp w) (v := powerOp (classOperation δ)) (w := fun _ : J => w)
      (powerWNU hw).2.1 port (fun a => funext fun i => classMap_op δ (fun j => a j i)) id
      (fun _ _ => rfl) (coherent κ δ K)
      (coherentClosed κ δ ck) (U := fun _ => U) (V := fun _ => V) (fun _ => cu) (fun _ => step)
  obtain ⟨c,all⟩ := old
  have before : rows U = box J K := by
    apply Set.Subset.antisymm
    · rintro f ⟨a,ha,rfl⟩; exact ha.1.2
    · intro f hf
      choose a ha same label using fun i => all (f i) (hf i)
      exact ⟨a,⟨⟨⟨c,same⟩,fun i => (label i).symm ▸ hf i⟩,ha⟩,funext label⟩
  obtain ⟨b,hb,qb⟩ := live
  have after : (rows V).Nonempty :=
    ⟨_,fun _ : J => b,⟨⟨⟨classMap κ b,fun _ => rfl⟩,fun _ => qb⟩,fun _ => hb⟩,rfl⟩
  have eq := (freeChain (freePower (I := J) (quotientWNU hw δ) ck fk) (Or.inr before) path after).trans before
  have demand : (fun j : J => j.val) ∈ rows V := eq.symm ▸ (show (fun j : J => j.val) ∈ box J K from fun j => j.property)
  obtain ⟨a,⟨⟨⟨c',same⟩,_⟩,bounded⟩,label⟩ := demand
  exact ⟨c',fun q hq => ⟨a ⟨q,hq⟩,bounded _,same _,congrFun label ⟨q,hq⟩⟩⟩

def activeClasses (δ γ : Congruence w) (W : Set A) (K : Set (Quotient δ.toSetoid)) :=
  classMap γ '' {x | x ∈ W ∧ classMap δ x ∈ K}

/-- At a dividing cut, all labels survive in the selected class when its
active quotient has singleton-or-full shape. The same finer class
realizes the entire tuple of target labels. -/
theorem dividingCover [Finite A] (hw : WNU w) (κ δ γ : Congruence w)
    (refines : κ.toSetoid ≤ γ.toSetoid) {K : Set (Quotient δ.toSetoid)}
    (ck : Closed (classOperation δ) K) (fk : Free (classOperation δ) K)
    {W Y : Set A} (cw : Closed w W) (d : Divides w Y γ)
    (shape : (activeClasses δ γ W K).Subsingleton ∨ activeClasses δ γ W K = classMap γ '' Y)
    (old : SameClassCover κ δ W K) (b : A) (live : classMap γ b ∈ activeClasses δ γ W K) :
    SameClassCover κ δ (cutClass W γ b) K := by
  classical
  let J := ↥K
  let U := activeClasses δ γ W K
  have cU : Closed (classOperation γ) U :=
    imageClosed _ (classMap_op γ) (fun a h => ⟨cw _ (fun j => (h j).1),
      (classMap_op δ a).symm ▸ ck _ (fun j => (h j).2)⟩)
  have fU : Free (classOperation γ) U := by
    rcases shape with one | eq
    · intro T ne step
      obtain ⟨t,ht⟩ := ne
      exact Set.Subset.antisymm step.le (fun q hq => (one (step.le ht) hq) ▸ ht)
    · change Free (classOperation γ) (activeClasses δ γ W K)
      rw [eq]; exact d.free
  let R (g : Quotient γ.toSetoid) (f : J → Quotient δ.toSetoid) :=
    ∃ a : J → A, a ∈ coherent κ δ K ∧ ∀ i, a i ∈ W ∧ classMap γ (a i) = g ∧ classMap δ (a i) = f i
  have compat (g f) (h : ∀ j, R (g j) (f j)) : R (classOperation γ g) (powerOp (classOperation δ) f) := by
    choose a coh ha using h
    refine ⟨powerOp w a,coherentClosed κ δ ck a coh,fun i => ⟨cw _ (fun j => (ha j i).1),
      (classMap_op γ _).trans (congrArg _ (funext fun j => (ha j i).2.1)),
      (classMap_op δ _).trans (congrArg _ (funext fun j => (ha j i).2.2))⟩⟩
  have rows : ∀ g ∈ U, ∃ f ∈ box J K, R g f := by
    rintro _ ⟨x,⟨hx,qx⟩,rfl⟩
    exact ⟨fun _ => classMap δ x,fun _ => qx,fun _ => x,
      ⟨⟨classMap κ x,fun _ => rfl⟩,fun _ => qx⟩,fun _ => ⟨hx,rfl,rfl⟩⟩
  obtain ⟨c,hc⟩ := old
  have chosen := live
  obtain ⟨r,⟨_,qr⟩,_⟩ := chosen
  obtain ⟨x,hx,cx,qx⟩ := hc _ qr
  have full : ∃ g ∈ U, ∀ f ∈ box J K, R g f := by
    refine ⟨classMap γ x,⟨x,⟨hx,qx.symm ▸ qr⟩,rfl⟩,?_⟩
    intro f hf
    choose a ha ca label using fun i => hc (f i) (hf i)
    exact ⟨a,⟨⟨c,ca⟩,fun i => (label i).symm ▸ hf i⟩,fun i => ⟨ha i,
      Quotient.sound (refines (Quotient.exact ((ca i).trans cx.symm))),label i⟩⟩
  obtain ⟨a,⟨⟨c',same⟩,_⟩,ha⟩ := fullRectangle (quotientWNU hw γ) (powerWNU (quotientWNU hw δ))
    cU (boxClosed ck) fU (freePower (quotientWNU hw δ) ck fk) R compat rows full
    (classMap γ b) live (fun i : J => i.val) (fun i => i.property)
  exact ⟨c',fun q hq => ⟨a ⟨q,hq⟩,⟨(ha _).1,(ha _).2.1⟩,same _,(ha _).2.2⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres

