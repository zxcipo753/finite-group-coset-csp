import CoverAudit.UnlinkedBoundary

/-! In a linked canonical component the primitive rows themselves are
saturated by the selected noncentral monoliths. Such a component requires
no relation on its whole boundary. -/
namespace Question13.Geometry.ComponentPins
open Coh Descent Paths Relational
noncomputable section
variable {X : Type} {D : X → Type} {Q : Instance X D} {s : ℕ} {w : Operation D (Fin s)}

private def step (Q : Instance X D) (u v : Sigma D) : Prop :=
  ∃ (c : Q.C) (hu : u.1 ∈ Q.scope c) (hv : v.1 ∈ Q.scope c) (t : Local D (Q.scope c)),
    t ∈ Q.rel c ∧ t ⟨u.1,hu⟩ = u.2 ∧ t ⟨v.1,hv⟩ = v.2

private def pathClasses (Q : Instance X D) : Setoid (Sigma D) where
  r := Relation.ReflTransGen (step Q)
  iseqv := ⟨fun _ => .refl,by
    intro a b path
    induction path with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨c,hy,hz,t,ht,fy,fz⟩ := edge
      exact (Relation.ReflTransGen.single (show step Q _ _ from ⟨c,hz,hy,t,ht,fz,fy⟩)).trans ih,
    fun h g => h.trans g⟩

private theorem realizesClass {a b : Sigma D} (path : (pathClasses Q).r a b) :
    ∃ q : Pattern Q a.1 b.1, Realizes q a.2 b.2 := by
  change Relation.ReflTransGen _ _ _ at path
  induction path with
  | refl => exact ⟨.nil,rfl⟩
  | tail _ edge ih =>
    obtain ⟨q,walk⟩ := ih
    obtain ⟨c,hy,hz,t,ht,first,last⟩ := edge
    exact ⟨.snoc q c hy hz,t,ht,first.symm ▸ walk,last⟩

def LinkedAtPorts (Q : Instance X D) : Prop :=
  ∀ (i : Node Q) (a b : D i.1), ∃ p : Pattern Q i.1 i.1, Realizes p a b

theorem linkedOrSplit [DecidableEq X] (H : ConnectedForks Q w) :
    LinkedAtPorts Q ∨ Nonempty (SplitPaths Q) := by
  classical
  by_cases linked : LinkedAtPorts Q
  · exact Or.inl linked
  right
  unfold LinkedAtPorts at linked
  push Not at linked
  obtain ⟨⟨x,c,hx⟩,a,b,apart⟩ := linked
  refine ⟨⟨pathClasses Q,?_,?_,c,⟨x,hx⟩,a,b,fun e => ?_⟩⟩
  · intro d t ht i j
    exact Relation.ReflTransGen.single ⟨d,i.2,j.2,t,ht,rfl,rfl⟩
  · intro d f i
    induction H.connected d f with
    | refl => exact fun j => Relation.ReflTransGen.single ⟨d,i.2,j.2⟩
    | tail _ edge ih =>
      obtain ⟨y,hy,hz,_,_⟩ := edge
      exact fun j => (ih ⟨y,hy⟩).tail ⟨_,hz,j.2⟩
  · obtain ⟨pat,yes⟩ := realizesClass e
    exact apart pat yes

theorem linkedRowsSaturated [DecidableEq X] [∀ x, Finite (D x)]
    (H : ConnectedForks Q w) (hw : ∀ x, WNU (w x)) (special : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves Q w) (sd : SubdirectAtoms Q) (ess : ∀ c, EssentialTuple (Q.rel c))
    (cc : ClosedPaths Q) (linked : LinkedAtPorts Q) (θ : ∀ x, Congruence (w x))
    (selection : Selection w θ) (c : Q.C) {t u : Local D (Q.scope c)} (ht : t ∈ Q.rel c)
    (labels : point (fun x => (θ x).label) t = point (fun x => (θ x).label) u) : u ∈ Q.rel c := by
  apply saturate t u _ (fun i => (θ i.val).toSetoid) ht (fun i => Quotient.exact (congrFun labels i))
  intro v hv i z e
  let port := node Q c i
  obtain ⟨trace⟩ := H.properTrace poly sd ess cc port (linked port)
  obtain ⟨ν,lt,cent⟩ := trace.largerCentral (hw _) (special _)
  have le : (θ i.val).toSetoid ≤ (H.δ port).toSetoid := by
    rcases selection i.val with eq | ⟨m,nc⟩
    · rw [eq]; exact bot_le
    · exact noncentralMonolith _ _ ν m nc lt cent
  obtain ⟨a,ha,b,hb,left,right,away⟩ := (H.fork c i _ _).mp (le e)
  exact right ▸ H.rect c i v hv a ha b hb left.symm away

end
end Question13.Geometry.ComponentPins
