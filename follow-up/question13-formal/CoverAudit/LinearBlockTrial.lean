import CoverAudit.CriticalRetention
import CoverAudit.TreeReduction

/-! Test the linear alternative in the solution-preservation induction.
The affine blocks of this special ternary WNU have dimensions zero and one
over the two-element field. Across different blocks the operation takes
the first finite entry. A one-consistent binary-absorbing restriction can
lose all solutions if its predecessor is allowed to be an arbitrary
compatible domain. Zhuk's Corollary 40 includes a strong-chain hypothesis. -/
namespace Question13.Geometry.LinearBlockTrial
open Coh Descent Relational TreeReduction
abbrev A := Option Bool
abbrev X := Fin 4
def tri : A → A → A → A
  | some a, some b, some c => some (a ^^ b ^^ c)
  | a,b,c => a.or (b.or c)
def op (u : Fin 3 → A) := tri (u 0) (u 1) (u 2)
def polyOp : Operation (fun _ : X => A) (Fin 3) := fun _ => op

theorem specialWNU : WNU op ∧ Special.IsSpecial op := by
  constructor
  · unfold WNU
    decide
  · intro a b i
    have h (x y : A) (n : Fin 3) : Special.exceptAt x y n = Function.update (fun _ => x) n y := by
      funext j; by_cases e : j = n <;> simp [Special.exceptAt,Function.update,e]
    simp only [h]
    revert a b i
    decide

abbrev Code := Option (Bool × Bool × Bool)
def decode : Code → X → A
  | none,_ => none
  | some (a,b,c),i => ![some a,some b,some c,some (a ^^ b ^^ c)] i

private def blend : Code → Code → Code → Code
  | some (a,b,c),some (d,e,f),some (g,h,i) => some (a ^^ d ^^ g,b ^^ e ^^ h,c ^^ f ^^ i)
  | a,b,c => a.or (b.or c)

private theorem blendValue : ∀ (a b c : Code) (i : X),
    tri (decode a i) (decode b i) (decode c i) = decode (blend a b c) i := by decide

def pairScope : Finset X := {0,1}
def zeroSlot : pairScope := ⟨0,by decide⟩
def oneSlot : pairScope := ⟨1,by decide⟩

def problem : Instance X (fun _ => A) where
  C := Bool
  scope | false => pairScope | true => Finset.univ
  rel
    | false => {t | t zeroSlot = t oneSlot}
    | true => {t | ∃ b : Code, ∀ i : X, t ⟨i,Finset.mem_univ _⟩ = decode b i}

theorem compatible : Preserves problem polyOp := by
  rintro (_ | _) u hu
  · exact congrArg op (funext hu)
  · choose b hb using hu
    refine ⟨blend (b 0) (b 1) (b 2),fun i => ?_⟩
    exact (congrArg op (funext fun j => hb j i)).trans (blendValue _ _ _ _)

theorem allConstantSolutions (a : A) : (fun _ => a) ∈ problem.Sol := by
  have existsCode : ∀ v : A, ∃ c : Code, ∀ i : X, v = decode c i := by decide
  rintro (_ | _)
  · rfl
  · exact existsCode a

/-- The equal coordinate tag identifies the affine blocks. Every nontrivial
reflexive compatible binary relation contains both ordered unequal bits. -/
def sameBlock (a b : A) : Prop := a.isSome = b.isSome
def delta : Congruence op where
  toSetoid := Setoid.ker id
  stable h := congrArg op (funext h)

def tag : Congruence op where
  toSetoid := Setoid.ker Option.isSome
  stable := by
    change ∀ {a b : Fin 3 → A}, (∀ i, (a i).isSome = (b i).isSome) → (op a).isSome = (op b).isSome
    decide

/-- Inside the bit block differences are affine. A polynomial with a
parameter from the other block fails the unrestricted term condition. -/
theorem notCentralAcrossBlocks : ¬ CentralMod op tag.toSetoid delta.toSetoid := by
  let x : Fin 3 → A := ![some false,some false,none]
  let y : Fin 3 → A := ![some false,some true,none]
  let u : Fin 3 → A := ![none,some false,none]
  let v : Fin 3 → A := ![none,some true,none]
  have sq : Square op tag.toSetoid (op x) (op y) (op u) (op v) := by
    apply Square.op (a := x) (b := y) (c := u) (d := v)
    intro i; fin_cases i
    · exact Square.row _ _
    · exact Square.col (show tag.r (some false) (some true) from rfl)
    · exact Square.row _ _
  intro central
  have bad : (some false : A) = some true := central sq rfl
  contradiction

private theorem normalizePair : ∀ x y : A, x ≠ y → ∃ a b : A,
    tri x a b = some false ∧ tri y a b = some true := by decide

private theorem triClosed {K : Set (A × A)}
    (h : ∀ u v : Fin 3 → A, (∀ i, (u i,v i) ∈ K) → (op u,op v) ∈ K)
    {a b c d e f : A} (p : (a,b) ∈ K) (q : (c,d) ∈ K) (r : (e,f) ∈ K) :
    (tri a c e,tri b d f) ∈ K := by
  apply h ![a,c,e] ![b,d,f]
  intro i; fin_cases i <;> assumption

theorem leastStrictFork (L : AnchorRelation delta) {u v : A} (uv : sameBlock u v) : L.rel u v := by
  obtain ⟨x,y,h,ne⟩ := L.off
  obtain ⟨a,b,h₀,h₁⟩ := normalizePair x y ne
  let K : Set (A × A) := {p | L.rel p.1 p.2}
  have closed : ∀ u v : Fin 3 → A, (∀ i, (u i,v i) ∈ K) → (op u,op v) ∈ K := L.closed
  have h01 : L.rel (some false) (some true) := h₀ ▸ h₁ ▸
    triClosed (K := K) closed h (L.diagonal a) (L.diagonal b)
  have h10 : L.rel (some true) (some false) :=
    triClosed (K := K) closed h01 (L.diagonal (some false)) (L.diagonal (some true))
  cases u with
  | none => cases v <;> first | exact L.diagonal _ | contradiction
  | some u =>
    cases v with
    | none => contradiction
    | some v => cases u <;> cases v <;> first | exact L.diagonal _ | exact h01 | exact h10

theorem irreducible : IrreducibleFork delta := fun L R =>
  ⟨some false,some true,leastStrictFork L rfl,leastStrictFork R rfl,
    show (some false : A) ≠ some true by decide⟩

private def row (a b c d : A) := ∃ z : Code,
  decode z 0 = a ∧ decode z 1 = b ∧ decode z 2 = c ∧ decode z 3 = d

private theorem readBlend (z : Fin 3 → Code) (j : X) (u : Fin 3 → A)
    (eq : ∀ n, decode (z n) j = u n) :
    decode (blend (z 0) (z 1) (z 2)) j = op u :=
  (blendValue _ _ _ _).symm.trans (congrArg op (funext eq))

private def differenceBridge : Bridge delta delta where
  rel := row
  op a b c d h := by
    choose z za zb zc zd using h
    exact ⟨blend (z 0) (z 1) (z 2),readBlend z 0 a za,readBlend z 1 b zb,
      readBlend z 2 c zc,readBlend z 3 d zd⟩
  changeL {a b c d a' b'} h e f := (show a = a' from e) ▸ (show b = b' from f) ▸ h
  changeR {a b c d c' d'} h e f := (show c = c' from e) ▸ (show d = d' from f) ▸ h
  reflects := by
    change ∀ {a b c d : A}, row a b c d → (a = b ↔ c = d)
    unfold row
    decide
  leftDiag := by unfold row; decide
  rightDiag := by unfold row; decide
  proper := by
    change ∃ a b c d : A, row a b c d ∧ a ≠ b
    unfold row
    decide

/-- The self-bridge detects exactly the two affine blocks. Its trace
contains unequal bits and omits every pair of different tags. -/
theorem linearWitness : ∃ B : Bridge delta delta, (∀ a b, B.trace a b ↔ sameBlock a b) ∧
    B.trace (some false) (some true) ∧ ¬ B.trace none (some false) := by
  have eq : ∀ a b, row a a b b ↔ sameBlock a b := by unfold row sameBlock; decide
  exact ⟨differenceBridge,eq,(eq _ _).mpr rfl,fun h => Bool.false_ne_true ((eq _ _).mp h)⟩

theorem equalityFork (i : pairScope) (a b : A) :
    Fork (problem.rel false) i a b ↔ delta.r a b := by
  have coords : ∀ j : pairScope, j = zeroSlot ∨ j = oneSlot := by decide
  have constant (t : Local (fun _ : X => A) pairScope) (h : t ∈ problem.rel false) (j k : pairScope) :
      t j = t k := by
    rcases coords j with e | e <;> rcases coords k with f | f <;> subst_vars <;>
      first | rfl | exact h | exact h.symm
  constructor
  · rintro ⟨t,ht,p,hp,lv,rv,away⟩
    obtain ⟨j,ne⟩ := (show ∀ i : pairScope, ∃ j : pairScope, j ≠ i by decide) i
    exact lv.symm.trans ((constant t ht i j).trans ((away j ne).trans ((constant p hp j i).trans rv)))
  · intro e
    exact ⟨fun _ => a,rfl,fun _ => a,rfl,rfl,e,fun _ _ => rfl⟩

def permitted (small : Bool) (j : X) (a : A) : Bool :=
  (!small && a.isNone) || (if j = 2 then a == some false else if j = 3 then a == some true else a.isSome)
def domain (small : Bool) : Domains (fun _ : X => A) := fun j => {a | permitted small j a = true}

theorem oneConsistent (k : Bool) : OneConsistent problem (domain k) := by
  have same : ∀ (k : Bool) (i j : pairScope) a,
      permitted k i.1 a = true → permitted k j.1 a = true := by decide
  have support : ∀ (k : Bool) (i : X) a, permitted k i a = true →
      ∃ z : Code, decode z i = a ∧ ∀ j : X, permitted k j (decode z j) = true := by decide
  rintro (_ | _) i a ha
  · exact ⟨fun _ => a,rfl,rfl,fun j => same k i j a ha⟩
  · obtain ⟨z,eq,legal⟩ := support k i.1 a ha
    exact ⟨fun j => decode z j.1,⟨z,fun _ => rfl⟩,eq,fun j => legal j.1⟩

theorem closedDomains : ∀ k i (u : Fin 3 → A), (∀ n, u n ∈ domain k i) → op u ∈ domain k i := by
  change ∀ k i (u : Fin 3 → A), (∀ n, permitted k i (u n) = true) → permitted k i (op u) = true
  decide

/-- The same binary minor of the WNU absorbs from either side at every sort. -/
theorem binaryAbsorption : ∀ (i : X) (a b : A), a ∈ domain false i → b ∈ domain false i →
    (a ∈ domain true i ∨ b ∈ domain true i) → tri a a b ∈ domain true i := by
  change ∀ i a b, permitted false i a = true → permitted false i b = true →
    (permitted true i a = true ∨ permitted true i b = true) → permitted true i (tri a a b) = true
  decide

theorem largeSol : TrialSol problem (domain false) := by
  refine ⟨fun _ => none,allConstantSolutions _,?_⟩
  change ∀ i, permitted false i none = true
  decide

theorem largeOnly {a : X → A} (sol : a ∈ problem.Sol) (inside : ∀ i, a i ∈ domain false i) :
    ∀ j, a j = none := by
  obtain ⟨b,h⟩ := sol true
  have test : ∀ z : Code, decode z 0 = decode z 1 → permitted false 2 (decode z 2) = true →
      permitted false 3 (decode z 3) = true → ∀ j, decode z j = none := by decide
  have noneAt := test b ((h 0).symm.trans ((sol false).trans (h 1))) ((h 2) ▸ inside 2) ((h 3) ▸ inside 3)
  exact fun j => (h j).trans (noneAt j)

theorem smallUnsolvable : ¬ TrialSol problem (domain true) := by
  rintro ⟨v,sol,legal⟩
  obtain ⟨b,h⟩ := sol true
  have conflict : ∀ c : Code, decode c 0 = decode c 1 →
      permitted true 2 (decode c 2) = true → permitted true 3 (decode c 3) = true → False := by decide
  exact conflict b ((h 0).symm.trans ((sol false).trans (h 1)))
    ((h 2) ▸ legal 2) ((h 3) ▸ legal 3)

theorem equalityCritical : AbsorbingTrace.CriticalIn problem polyOp false (domain true) := by
  let f := decode (some (false,true,false))
  have miss : f 0 ≠ f 1 := by decide
  have coords : ∀ j : pairScope, j = zeroSlot ∨ j = oneSlot := by decide
  constructor
  · intro i
    refine ⟨fun _ => some false,rfl,some true,?_⟩
    change Function.update (fun _ : pairScope => some false) i (some true) zeroSlot ≠
      Function.update (fun _ : pairScope => some false) i (some true) oneSlot
    rcases coords i with e | e <;> subst i <;> decide
  · refine ⟨f,?_,?_,miss,?_⟩
    · change ∀ i, permitted true i (f i) = true
      decide
    · rintro (_ | _) ne
      · exact (ne rfl).elim
      · exact ⟨some (false,true,false),fun _ => rfl⟩
    · intro L larger closed
      obtain ⟨t,ht,off⟩ : ∃ t ∈ L, t zeroSlot ≠ t oneSlot := by
        by_contra! no
        exact larger.not_ge (fun t ht => no t ht)
      obtain ⟨a,b,e₀,e₁⟩ := normalizePair _ _ off
      let line (x : A) : Local (fun _ : X => A) pairScope := fun _ => x
      let inputs : Fin 3 → Local (fun _ : X => A) pairScope := ![t,line a,line b]
      have hit : ∀ n, inputs n ∈ L := by
        intro n; fin_cases n
        · exact ht
        · exact larger.le (show line a ∈ problem.rel false from rfl)
        · exact larger.le (show line b ∈ problem.rel false from rfl)
      have eq : onScope polyOp inputs = proj pairScope f := by
        funext j
        rcases coords j with e | e
        · subst j; exact e₀
        · subst j; exact e₁
      exact (congrArg (· ∈ L) eq).mp (closed inputs hit)

end Question13.Geometry.LinearBlockTrial
