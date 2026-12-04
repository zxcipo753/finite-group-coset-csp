import CoverAudit.ComponentProjection

/-! A single fixed template with two essential binary relations. The
two canonical components share the centre and every leaf of the star.
The instances are satisfiable; they test the arity of the construction. -/
namespace Question13.Geometry.BoundaryArity
open Coh Descent ForkComponents
noncomputable section
abbrev A := Bool × Bool
def op (v : Fin 3 → A) : A :=
  ((v 0).1 ^^ (v 1).1 ^^ (v 2).1, if (v 1).2 = (v 2).2 then (v 1).2 else (v 0).2)
def bit : Bool → A → Bool | false => Prod.fst | true => Prod.snd
def kernel (b : Bool) : Congruence op where
  toSetoid := Setoid.ker (bit b)
  stable := by
    intro v u h
    cases b
    · change ((v 0).1 ^^ (v 1).1 ^^ (v 2).1) = ((u 0).1 ^^ (u 1).1 ^^ (u 2).1)
      exact congrArg₂ Bool.xor (congrArg₂ Bool.xor (h 0) (h 1)) (h 2)
    · change (if (v 1).2 = (v 2).2 then (v 1).2 else (v 0).2) =
        (if (u 1).2 = (u 2).2 then (u 1).2 else (u 0).2)
      rw [show (v 0).2 = (u 0).2 from h 0,show (v 1).2 = (u 1).2 from h 1,
        show (v 2).2 = (u 2).2 from h 2]

theorem specialWNU : Relational.WNU op ∧ Special.IsSpecial op := by
  constructor
  · unfold Relational.WNU; decide
  · intro a b i
    have e (x y : A) (j : Fin 3) : Special.exceptAt x y j = Function.update (fun _ : Fin 3 => x) j y := by
      funext n; by_cases h : n = j <;> simp [Special.exceptAt,Function.update,h]
    simp only [e]
    revert a b i
    decide

private theorem forbidden (B : Bridge (kernel false) (kernel true)) : False := by
  obtain ⟨a,b,c,d,h,ne⟩ := B.proper
  obtain ⟨z,diag⟩ := B.leftDiag (false,false)
  have e := B.op ![a,(false,false),(false,false)] ![b,(false,false),(false,false)]
    ![c,z,z] ![d,z,z] (by intro i; fin_cases i <;> assumption)
  have same := (B.reflects e).mpr (show bit true (op ![c,z,z]) = bit true (op ![d,z,z]) by simp [bit,op])
  change (op ![a,(false,false),(false,false)]).1 = (op ![b,(false,false),(false,false)]).1 at same
  exact ne (show bit false a = bit false b by simpa [bit,op] using same)

abbrev X (n : ℕ) := Option (Fin (n+1))
abbrev Row (n : ℕ) := Bool × Fin (n+1)
def scope {n : ℕ} (c : Row n) : Finset (X n) := {none,some c.2}
def star (n : ℕ) : Instance (X n) (fun _ => A) where
  C := Row n
  scope := scope
  rel c := {t | ∀ i j, bit c.1 (t i) = bit c.1 (t j)}

private def hub {n : ℕ} (c : Row n) : scope c := ⟨none,by simp [scope]⟩
private def leaf {n : ℕ} (c : Row n) : scope c := ⟨some c.2,by simp [scope]⟩
private theorem other {n : ℕ} (c : Row n) (i : scope c) : ∃ j : scope c, j ≠ i := by
  by_cases e : i = hub c
  · exact ⟨leaf c, fun h => Option.some_ne_none _ (congrArg Subtype.val (h.trans e))⟩
  · exact ⟨hub c,Ne.symm e⟩

theorem subdirect (n : ℕ) : SubdirectAtoms (star n) := fun _ _ a => ⟨fun _ => a,fun _ _ => rfl,rfl⟩
theorem compatible (n : ℕ) : Preserves (star n) (fun _ => op) := by
  intro c v hv i j
  exact (kernel c.1).stable (fun k => hv k i j)

theorem actualFork {n : ℕ} (c : Row n) (i : scope c) (a b : A) :
    Fork ((star n).rel c) i a b ↔ (kernel c.1).r a b := by
  constructor
  · rintro ⟨v,hv,u,hu,rfl,rfl,off⟩
    obtain ⟨j,ne⟩ := other c i
    exact (hv i j).trans ((congrArg (bit c.1) (off j ne)).trans (hu j i))
  · intro eq
    let v (j : scope c) := if j = i then b else a
    have constant (j : scope c) : bit c.1 (v j) = bit c.1 a := by
      by_cases e : j = i
      · simpa [v,e] using eq.symm
      · simp [v,e]
    exact ⟨fun _ => a,fun _ _ => rfl,v,fun j k => (constant j).trans (constant k).symm,
      rfl,by simp [v],fun j ne => (ite_eq_right ne).symm⟩

theorem rectangular (n : ℕ) : RectangularAtoms (star n) := by
  intro c i a ha u hu v hv hit away
  have same := (actualFork c i (u i) (v i)).mp ⟨u,hu,v,hv,rfl,rfl,away⟩
  have unchanged (j : scope c) : bit c.1 (Function.update a i (v i) j) = bit c.1 (a j) := by
    by_cases e : j = i
    · subst j; rw [Function.update_self,hit]; exact same.symm
    · exact congrArg (bit c.1) (Function.update_of_ne e (v i) a)
  exact fun j k => (unchanged j).trans ((ha j k).trans (unchanged k).symm)

private abbrev δ (n : ℕ) := relativeFork (star n) (fun _ => op) (compatible n) (subdirect n) (rectangular n)
private theorem portEq {n : ℕ} (i : Node (star n)) : δ n i = kernel i.2.1.1 := by
  have e : (δ n i).toSetoid = (kernel i.2.1.1).toSetoid := Setoid.ext (actualFork i.2.1 ⟨i.1,i.2.2⟩)
  exact (show ∀ a b : Congruence op, a.toSetoid = b.toSetoid → a = b by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl) _ _ e

private theorem sameKind {n : ℕ} {c d : Row n} (adj : Adjacent (P := star n) (w := fun _ => op) (δ n) c d) : c.1 = d.1 := by
  obtain ⟨x,hc,hd,B,_⟩ := adj
  rw [portEq,portEq] at B
  change Bridge (kernel c.1) (kernel d.1) at B
  cases h : c.1 <;> cases q : d.1 <;> first | rfl | rw [h,q] at B
  · exact (forbidden B).elim
  · exact (forbidden B.flip).elim

private def seed (n : ℕ) (b : Bool) : Row n := (b,0)
private def part (n : ℕ) (b : Bool) : Pieces (P := star n) (w := fun _ => op) (δ n) :=
  ⟨piece (P := star n) (w := fun _ => op) (δ n) (seed n b),seed n b,rfl⟩

private theorem inPart {n : ℕ} (b : Bool) (i : Fin (n+1)) : (b,i) ∈ (part n b).val := by
  apply Relation.ReflTransGen.single
  let c := seed n b
  let d : Row n := (b,i)
  refine ⟨none,(hub c).2,(hub d).2,?_⟩
  rw [portEq,portEq]
  have off : ∃ a u, ¬ (kernel b).r a u := by
    refine ⟨(false,false),(true,true),?_⟩
    change bit b (false,false) ≠ bit b (true,true)
    cases b <;> decide
  exact ⟨Bridge.ident _ off,fun a => ⟨(kernel b).refl a,(kernel b).refl a⟩⟩

private theorem different (n : ℕ) : part n false ≠ part n true := by
  intro eq
  have h := inPart (n := n) true 0
  rw [← eq] at h
  let adj := Adjacent (P := star n) (w := fun _ => op) (δ n)
  change Relation.ReflTransGen adj (seed n false) (seed n true) at h
  have preserves {a b : Row n} (p : Relation.ReflTransGen adj a b) : a.1 = b.1 := by
    induction p with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (sameKind edge)
  exact Bool.false_ne_true (preserves h)

/-- For every proposed bound n, a relation of the true quotient problem
on this one fixed binary template has strictly more than n positions. -/
theorem unboundedSharedArity (n : ℕ) :
    let Q := quotientProblem (δ n) (fun _ => kernel false)
    ¬ Q.Arity n := by
  classical
  intro Q bound
  have active (b : Bool) (i : Fin (n+1)) : ComponentAssembly.Active (star n) (part n b).val (some i) :=
    ⟨(b,i),inPart b i,(leaf (b,i)).2⟩
  have mem (i : Fin (n+1)) : some i ∈ Q.scope (part n false) :=
    (quotientScope _ _ _ _).mpr ⟨active false i,part n false,part n true,different n,active false i,active true i⟩
  let embed (i : Fin (n+1)) : Q.scope (part n false) := ⟨some i,mem i⟩
  have inj : Function.Injective embed := fun _ _ e => Option.some.inj (congrArg Subtype.val e)
  have le := Fintype.card_le_of_injective embed inj
  simp only [Fintype.card_fin,Fintype.card_coe] at le
  exact Nat.not_succ_le_self n (le.trans (bound _))

end
end Question13.Geometry.BoundaryArity
