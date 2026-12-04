import CoverAudit.RelativeExpansion

/-! The common-root bridge argument at the end of Zhuk's Theorem 41.
Two bridges whose traces contain different paths are composed at their
root. Going round the resulting closed path makes the composite reflexive.
Variables outside the selected rows can be discarded when testing linkage. -/
namespace Question13.Geometry
open Coh Descent Paths Relational
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D}

def RowMeeting (P : Instance X D) (c d : P.C) : Prop :=
  ∃ x, x ∈ P.scope c ∧ x ∈ P.scope d

/-- Two disconnected sets of rows can be satisfied by combining the
witnesses for one weakened constraint on each side. -/
theorem crucialRowsConnected [Finite X] [DecidableEq X] {w : Operation D (Fin s)}
    (critical : Crucial P w) (c d : P.C) : Relation.ReflTransGen (RowMeeting P) c d := by
  classical
  by_contra separated
  obtain ⟨u,_,otherU,_⟩ := critical.2.2.2 c
  obtain ⟨v,_,otherV,_⟩ := critical.2.2.2 d
  let near (x : X) := ∃ k, Relation.ReflTransGen (RowMeeting P) c k ∧ x ∈ P.scope k
  let a (x : X) := if near x then v x else u x
  apply critical.2.1
  refine ⟨a,fun e => ?_⟩
  by_cases within : Relation.ReflTransGen (RowMeeting P) c e
  · have eq (i : P.scope e) : a i.1 = v i.1 := by
      have hn : near i.1 := ⟨e,within,i.2⟩
      simp [a,hn]
    exact (congrArg (· ∈ P.rel e) (show proj (P.scope e) a = proj (P.scope e) v from funext eq)).mpr
      (otherV e (fun h => separated (h ▸ within)))
  · have eq (i : P.scope e) : a i.1 = u i.1 := by
      have hn : ¬ near i.1 := fun ⟨k,hk,mem⟩ => within (hk.tail ⟨i.1,mem,i.2⟩)
      simp [a,hn]
    exact (congrArg (· ∈ P.rel e) (show proj (P.scope e) a = proj (P.scope e) u from funext eq)).mpr
      (otherU e (fun h => within (h ▸ Relation.ReflTransGen.refl)))

namespace ActiveRows
abbrev V (P : Instance X D) := {x : X // ∃ c : P.C, x ∈ P.scope c}
def var (P : Instance X D) (c : P.C) (i : P.scope c) : V P := ⟨i.1,c,i.2⟩
private def scope (P : Instance X D) (c : P.C) : Finset (V P) := by
  classical exact (P.scope c).attach.image (var P c)
private def slot (P : Instance X D) (c : P.C) (i : P.scope c) : scope P c := by
  classical exact ⟨var P c i,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩
private theorem slotSurjective (P : Instance X D) (c : P.C) : Function.Surjective (slot P c) := by
  classical
  intro i
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp i.2
  exact ⟨j,Subtype.ext e⟩
private def orig (P : Instance X D) (c : P.C) (i : scope P c) : P.scope c := by
  refine ⟨i.1.1,?_⟩
  obtain ⟨j,rfl⟩ := slotSurjective P c i
  exact j.2

def instanceOf (P : Instance X D) : Instance (V P) (fun y => D y.1) where
  C := P.C
  scope := scope P
  rel c := {t | (fun i : P.scope c => t (slot P c i)) ∈ P.rel c}

theorem expanded (P : Instance X D) : ExpandedAtoms P Subtype.val (instanceOf P) := by
  intro c
  exact Or.inr ⟨c,fun i => (orig P c i).2,fun _ ht => ht⟩

theorem connected (all : ∀ c d : P.C, Relation.ReflTransGen (RowMeeting P) c d) :
    ∀ x y, Path (instanceOf P) x y := by
  have follow {c d : P.C} (walk : Relation.ReflTransGen (RowMeeting P) c d) (i : P.scope c) :
      ∀ j : P.scope d, Path (instanceOf P) (var P c i) (var P d j) := by
    induction walk with
    | refl => exact fun j => Relation.ReflTransGen.single ⟨c,(slot P c i).2,(slot P c j).2⟩
    | @tail k d pre meet ih =>
      obtain ⟨z,hk,hd⟩ := meet
      exact fun j => (ih ⟨z,hk⟩).tail ⟨d,(slot P d ⟨z,hd⟩).2,(slot P d j).2⟩
  rintro ⟨x,c,hc⟩ ⟨y,d,hd⟩
  exact follow (all c d) ⟨x,hc⟩ ⟨y,hd⟩

private def extend (inh : ∀ x, Nonempty (D x)) (f : (i : V P) → D i.1) : Assign D := by
  classical exact fun x => if h : ∃ c : P.C, x ∈ P.scope c then f ⟨x,h⟩ else Classical.choice (inh x)

private theorem atVar (inh : ∀ x, Nonempty (D x)) (f : (i : V P) → D i.1) (i : V P) :
    extend inh f i.1 = f i := by simp [extend,i.2]

private theorem decode (inh : ∀ x, Nonempty (D x)) {f : (i : V P) → D i.1}
    (hf : f ∈ (instanceOf P).Sol) : extend inh f ∈ P.Sol := by
  intro c
  have eq (i : P.scope c) : extend inh f i.1 = f (var P c i) := atVar inh f (var P c i)
  exact (congrArg (· ∈ P.rel c) (show proj (P.scope c) (extend inh f) = _ from funext eq)).mpr (hf c)

private theorem forget {x y : V P} (t : Pattern (instanceOf P) x y) :
    ∃ q : Pattern P x.1 y.1, ∀ a b, Realizes t a b → Realizes q a b := by
  induction t with
  | nil => exact ⟨.nil,fun _ _ h => h⟩
  | @snoc y z pre c hy hz ih =>
    obtain ⟨q,hq⟩ := ih
    let l := orig P c ⟨y,hy⟩
    let r := orig P c ⟨z,hz⟩
    refine ⟨.snoc q c l.2 r.2,?_⟩
    rintro a b ⟨v,hv,first,last⟩
    exact ⟨fun i => v (slot P c i),hv,hq a _ first,last⟩

/-- Incidence linkage for a missing-value subsystem, allowing unused
ambient variables and allowing the missing variable itself to be unused. -/
theorem linked [Finite X] [DecidableEq X] {w : Operation D (Fin s)} (S : Set P.C)
    (H : ConnectedForks (subsystem P S) w) (inh : ∀ x, Nonempty (D x))
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (z : X) (a : D z) (miss : ∀ t ∈ (subsystem P S).Sol, t z ≠ a)
    (i : Node (subsystem P S)) (b e : D i.1) :
    ∃ q : Pattern (subsystem P S) i.1 i.1, Realizes q b e := by
  classical
  let J := subsystem P S
  let x : V J := ⟨i.1,i.2.1,i.2.2⟩
  have base : ExpandedAtoms P id J := fun c => Or.inr ⟨c.1,fun j => j.2,fun _ h => h⟩
  have exp : ExpandedAtoms P (fun y : V J => y.1) (instanceOf J) := base.compose (expanded J)
  have graph : ∀ c d : J.C, Relation.ReflTransGen (RowMeeting J) c d := by
    intro c d
    induction H.connected c d with
    | refl => exact .refl
    | tail _ step ih => obtain ⟨y,hy,hz,_,_⟩ := step; exact ih.tail ⟨y,hy,hz⟩
  have missingActive : ∃ (y : V J) (v : D y.1), ∀ t ∈ (instanceOf J).Sol, t y ≠ v := by
    by_cases active : ∃ c : J.C, z ∈ J.scope c
    · let y : V J := ⟨z,active⟩
      exact ⟨y,a,fun t ht eq => miss _ (decode inh ht) ((atVar inh t y).trans eq)⟩
    · refine ⟨x,b,fun t ht _ => ?_⟩
      let f := extend inh t
      have hf := decode inh ht
      have sol : Function.update f z a ∈ J.Sol := by
        intro c
        have eq (j : J.scope c) : Function.update f z a j.1 = f j.1 :=
          Function.update_of_ne (show j.1 ≠ z from fun h => active ⟨c,h ▸ j.2⟩) _ _
        exact (congrArg (· ∈ J.rel c) (show proj (J.scope c) (Function.update f z a) = _ from funext eq)).mpr (hf c)
      exact miss _ sol (Function.update_self ..)
  obtain ⟨y,v,missY⟩ := missingActive
  obtain ⟨t,ht⟩ := exp.linkedOfMissing inh cc irr (connected graph) y v missY x b e
  obtain ⟨q,hq⟩ := forget t
  exact ⟨q,hq _ _ ht⟩
end ActiveRows

section
variable [DecidableEq X]

/-- The ambient instance itself is an expanded covering as soon as one
algebraically connected subsystem misses a value. -/
theorem expansionOfComponent [Finite X] [∀ x, Finite (D x)] (w : Operation D (Fin s))
    (poly : Preserves P w) (critical : Crucial P w) (inh : ∀ x, Nonempty (D x))
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P)) (S : Set P.C)
    (H : ConnectedForks (subsystem P S) w) (z : X) (a : D z)
    (miss : ∀ t ∈ (subsystem P S).Sol, t z ≠ a) : Nonempty (CrucialExpansion P w) := by
  exact ⟨{
    Y := X
    p := id
    J := P
    expanded := fun c => Or.inr ⟨c,fun i => i.2,fun _ h => h⟩
    compatible := poly
    crucial := critical
    selected := S
    algebraic := H
    linked := ActiveRows.linked S H inh cc irr z a miss
    y := z
    a := a
    missing := miss }⟩
end

namespace RootBridge
private def reversed {x y : X} : Pattern P x y → Pattern P y x
  | .nil => .nil
  | .snoc t c hx hy => appendPattern (.snoc .nil c hy hx) (reversed t)

private theorem reversedReal {x y : X} (q : Pattern P x y) {a : D x} {b : D y}
    (h : Realizes (reversed q) b a) : Realizes q a b := by
  induction q with
  | nil => exact (show b = a from h).symm
  | @snoc y z t c hy hz ih =>
    obtain ⟨m,edge,pre⟩ := dividePattern (.snoc .nil c hz hy) (reversed t) h
    obtain ⟨v,hv,hz',hy'⟩ := edge
    exact ⟨v,hv,hy'.symm ▸ ih pre,(show b = _ from hz').symm⟩

/-- Two paths to the same endpoint have a common root value for every
prescribed endpoint value. The paths need not coincide. -/
theorem commonValue (cc : ClosedPaths P) {x z : X} (p q : Pattern P z x) (a : D x) :
    ∃ b : D z, Realizes p b a ∧ Realizes q b a := by
  obtain ⟨b,first,last⟩ := dividePattern (reversed p) q (cc x a (appendPattern (reversed p) q))
  exact ⟨b,reversedReal p first,last⟩

theorem adjacent {w : Operation D (Fin s)} {δ : (i : Node P) → Congruence (w i.1)}
    (cc : ClosedPaths P) (z : X) (ρ : Congruence (w z)) (rootIrr : IrreducibleFork ρ)
    (through : ∀ (c : P.C) (i : P.scope c), ∃ T : Bridge ρ (δ (node P c i)),
      ∃ q : Pattern P z i.1, ∀ a b, Realizes q a b → T.trace a b)
    {c d : P.C} (share : RowMeeting P c d) : Adjacent δ c d := by
  obtain ⟨x,hc,hd⟩ := share
  obtain ⟨L,p,left⟩ := through c ⟨x,hc⟩
  obtain ⟨R,q,right⟩ := through d ⟨x,hd⟩
  refine ⟨x,hc,hd,L.flip.comp R rootIrr,fun a => ?_⟩
  obtain ⟨b,l,r⟩ := commonValue cc p q a
  exact L.flip.joinTrace R rootIrr (left b a l) (right b a r)
end RootBridge

/-- At a rectangular crucial instance, the common-root bridges constructed
in the linear alternative of Theorem 41 give the required expanded cover.
They need only contain the chosen path relations in their traces. -/
theorem expansionOfRootPaths [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    {w : Operation D (Fin s)} (poly : Preserves P w) (critical : Crucial P w)
    (inh : ∀ x, Nonempty (D x)) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P))
    (rect : ∀ (c : P.C) (i : P.scope c), Rectangular (P.rel c) i)
    (z : X) (ρ : Congruence (w z)) (rootIrr : IrreducibleFork ρ)
    (through : ∀ (c : P.C) (i : P.scope c), ∃ T : Bridge ρ (relativeFork P w poly sd rect (node P c i)),
      ∃ q : Pattern P z i.1, ∀ a b, Realizes q a b → T.trace a b) : Nonempty (CrucialExpansion P w) := by
  let S : Set P.C := Set.univ
  let J := subsystem P S
  let put (c : P.C) : J.C := ⟨c,Set.mem_univ _⟩
  let δ := subsystemFork P w poly sd S (fun c i => rect c.1 i)
  have convert {c d : P.C} (walk : Relation.ReflTransGen (RowMeeting P) c d) :
      Relation.ReflTransGen (Adjacent (P := J) δ) (put c) (put d) := by
    induction walk with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨x,hc,hd,B,diag⟩ := RootBridge.adjacent cc z ρ rootIrr through step
      exact ih.tail ⟨x,hc,hd,B,diag⟩
  let H : ConnectedForks J w := {
    δ := δ
    fork := fun _ _ _ _ => Iff.rfl
    rect := fun c i => rect c.1 i
    irreducible := fun u => irreducibleCriticalFork P w poly sd critical u.2.1.1 ⟨u.1,u.2.2⟩ (rect _ _)
    connected := fun c d => convert (crucialRowsConnected critical c.1 d.1) }
  exact expansionOfComponent w poly critical inh cc irr S H z (Classical.choice (inh z))
    (fun t ht _ => critical.2.1 ⟨t,fun c => ht (put c)⟩)
end
end Question13.Geometry
