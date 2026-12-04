import CoverAudit.PrimeObservation
import CoverAudit.MarkedChild
import CoverAudit.RootBridges
import CoverAudit.PrimeRoot

/-! A subdirect expansion that rejects every common value on copies of
a prime affine root suffices for the actual cohomological missing cover.
Only the parent rows are assumed rectangular. The auxiliary weakenings
need no preassigned fork type, bridges, or affine score. -/
namespace Question13.Geometry.AffineRoot
open Coh Descent Relational AbsorbingTrace
open scoped BigOperators
noncomputable section
variable {X Y : Type} {D : X → Type} {s p : ℕ} [Fact p.Prime]
  {P : Instance X D} {w : Operation D (Fin s)} {parent : Y → X}

def trial {E : Y → Type} (T : Finset Y) (π : (i : T) → E i.1 → ZMod p) (b : ZMod p) : Restriction E :=
  fun y => {a | ∀ h : y ∈ T, π ⟨y,h⟩ a = b}

private def joined {I : Type} [Finite I] {E : Y → Type} (L : I → Instance Y E)
    (T : Finset Y) (π : (i : T) → E i.1 → ZMod p) : Instance Y E where
  C := ((k : I) × (L k).C) ⊕ Unit
  scope | .inl ⟨k,d⟩ => (L k).scope d | .inr _ => T
  rel | .inl ⟨k,d⟩ => (L k).rel d | .inr _ => {t | ∃ b, ∀ i : T, π i (t i) = b}

private theorem childRect {I K : Type} [DecidableEq I] [DecidableEq K] {E : I → Type}
    (key : K → I) (bij : Function.Bijective key) (R : Set ((i : I) → E i))
    (S : Set ((j : K) → E (key j))) (rows : ∀ t, (fun j => t (key j)) ∈ S ↔ t ∈ R)
    (i : K) (rect : Rectangular R (key i)) : Rectangular S i := by
  let e := Equiv.ofBijective key bij
  have pull : Function.Surjective (fun f : (i : I) → E i => fun j => f (key j)) :=
    (Equiv.piCongrLeft E e).symm.surjective
  rintro a ha u hu v hv hit other
  obtain ⟨f,rfl⟩ := pull a
  obtain ⟨g,rfl⟩ := pull u
  obtain ⟨h,rfl⟩ := pull v
  have side (k : I) (ne : k ≠ key i) : g k = h k := by
    obtain ⟨j,rfl⟩ := bij.2 k
    exact other j (fun h => ne (congrArg key h))
  have result := (rows _).mpr (rect f ((rows f).mp ha) g ((rows g).mp hu) h ((rows h).mp hv) hit side)
  have eq : (fun j => Function.update f (key i) (h (key i)) (key j)) =
      Function.update (fun j => f (key j)) i (h (key i)) := by
    funext j
    by_cases same : j = i
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne same,Function.update_of_ne (fun eq => same (bij.1 eq))]
  exact (congrArg (· ∈ S) eq).mp result

/-- A prime-field synchronization obstruction in a subdirect expansion
yields a missing cover of the full-domain crucial parent. The starting
expansion may have arbitrarily many variables and repeated root copies. -/
theorem incidenceLabels [Finite X] [DecidableEq X] [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (arity : (s : ZMod p) = 1)
    (pp : Preserves P w) (crucial : Crucial P w) (sdP : SubdirectAtoms P)
    (rect : ∀ (c : P.C) (i : P.scope c), Rectangular (P.rel c) i)
    (J : Instance Y (D ∘ parent)) (exp : ExpandedAtoms P parent J) (jp : Preserves J (fun y => w (parent y)))
    (subdirect : ∀ (y : Y) (a : D (parent y)), ∃ g ∈ J.Sol, g y = a)
    (distinct : ∀ c : J.C, (∃ f : Assign D, proj (J.scope c) (fun y => f (parent y)) ∉ J.rel c) →
      Function.Injective (fun i : J.scope c => parent i.1))
    (T : Finset Y) (π : (i : T) → D (parent i.1) → ZMod p)
    (oneOwner : ∀ i j : T, parent i.1 = parent j.1)
    (diagonal : ∀ f : Assign D, ∃ b, ∀ i : T, π i (f (parent i.1)) = b)
    (linear : ∀ i : T, ∀ u, π i (w (parent i.1) u) = ∑ n, π i (u n))
    (blocked : ∀ b, ¬ TrialSol J (trial T π b)) : ∀ (c : P.C) (i : P.scope c),
    Nonempty (FaithfulLabels (w i.1) (forkCongruence P w pp sdP c i (rect c i))
      (fun v : Fin s → ZMod p => ∑ n, v n) 0) := by
  classical
  let finiteE (y : Y) : Finite ((D ∘ parent) y) := inferInstanceAs (Finite (D (parent y)))
  obtain ⟨I,fin,L,data,dead,priv⟩ :=
    simultaneousCrucialWeakening J (fun y => w (parent y)) (fun y => inh (parent y)) jp (trial T π) blocked
  let G := joined L T π
  have lifted (k : I) : ExpandedAtoms P parent (L k) :=
    exp.compose (p := parent) (q := id) (fun c => Or.inr ((data k).1 c))
  have allRows : ExpandedAtoms P parent G := by
    rintro (⟨k,d⟩ | u)
    · exact lifted k d
    · exact Or.inl ⟨oneOwner,diagonal⟩
  have compatible : Preserves G (fun y => w (parent y)) := by
    rintro (⟨k,d⟩ | u) a ha
    · exact (data k).2 d a ha
    · choose b hb using ha
      exact ⟨∑ n, b n,fun j => (linear j _).trans (Finset.sum_congr rfl (fun n _ => hb n j))⟩
  have no : ¬ G.Sol.Nonempty := by
    rintro ⟨f,hf⟩
    obtain ⟨b,hb⟩ := hf (.inr ())
    obtain ⟨k,hk⟩ := dead b
    exact hk ⟨f,fun c => hf (.inl ⟨k,c⟩),fun _ h => hb ⟨_,h⟩⟩
  have inject : ∀ c : G.C, (∃ f : Assign D, proj (G.scope c) (fun y => f (parent y)) ∉ G.rel c) →
      Function.Injective (fun j : G.scope c => parent j.1) := by
    rintro (⟨k,d⟩ | u) ⟨f,miss⟩
    · obtain ⟨c,inc,takes⟩ := (data k).1 d
      have inj := distinct c ⟨f,fun h => miss (takes _ h)⟩
      intro a b eq
      exact Subtype.ext (congrArg (fun t : J.scope c => t.1)
        (inj (a₁ := ⟨a.1,inc a⟩) (a₂ := ⟨b.1,inc b⟩) eq))
    · exact (miss (diagonal f)).elim
  intro c
  obtain ⟨d,inc,bij,rows,forks⟩ := fullMarkedChild crucial allRows compatible no inject c
  cases d with
  | inr u =>
    obtain ⟨f,hf,_,_⟩ := crucial.2.2.2 c
    exact (hf ((rows (proj _ f)).mp (diagonal f))).elim
  | inl pair =>
    obtain ⟨k,d⟩ := pair
    let key (j : (L k).scope d) : P.scope c := ⟨parent j.1,inc j⟩
    obtain ⟨b,missing,critical,_⟩ := priv k
    let read (f : Assign (D ∘ parent)) (j : T) := π j (f j.1)
    have hom (f : Fin s → Assign (D ∘ parent)) :
        read (fun y => w (parent y) (fun n => f n y)) = ∑ n, read (f n) := by
      funext j; simpa [read,Finset.sum_apply] using linear j (fun n => f n j.1)
    have absent : (fun _ : T => b) ∉ read '' (L k).Sol := by
      rintro ⟨f,h,eq⟩
      exact missing ⟨f,h,fun y h => congrFun eq ⟨y,h⟩⟩
    intro i
    obtain ⟨j,rfl⟩ := bij.2 i
    let δ := forkCongruence P w pp sdP c (key j) (rect c _)
    let child := childRect key bij (P.rel c) ((L k).rel d) rows j (rect c _)
    have linkedFork (a v : D (parent j.1)) : Fork ((L k).rel d) j a v ↔ δ.r a v := by
      change Fork ((L k).rel d) j a v ↔ Fork (P.rel c) (key j) a v
      exact forks j a v
    have sdL (v : D (parent j.1)) : ∃ f ∈ (L k).Sol, f j.1 = v := by
      obtain ⟨f,h,e⟩ := subdirect j.1 v
      refine ⟨f,fun t => ?_,e⟩
      obtain ⟨r,inc,takes⟩ := (data k).1 t
      exact takes _ (h r)
    exact labelsOfPrimeObservation (P := L k) (w := fun y => w (parent y))
      d j (δ := δ) (hw _) arity (data k).2 sdL child linkedFork read hom (critical d) (fun _ => b)
      (fun f h => funext fun z => h z.1 z.2) absent

theorem labelRange {A : Type} {op : (Fin s → A) → A} {δ : Congruence op} (hs : 2 ≤ s)
    (arity : (s : ZMod p) = 1) (L : FaithfulLabels op δ (fun v : Fin s → ZMod p => ∑ n, v n) 0)
    (v : ZMod p) : ∃ a b, L.rel a b v := by
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let R : Set (ZMod p) := {k | ∃ a b, L.rel a b k}
  have shape := ClassGluing.primeAffineSubset (L := R) (by
    rintro x ⟨a,b,hx⟩ z ⟨c,d,hz⟩ y ⟨e,f,hy⟩
    let m {B : Type} (u v t : B) (n : Fin s) := if n = i then u else if n = j then t else v
    have good (n : Fin s) : L.rel (m a c e n) (m b d f n) (m x z y n) := by
      dsimp [m]; split_ifs <;> assumption
    have sum : (∑ n, m x z y n) = x+(y-z) := (sumTwoExceptions arity i j ne x z y).trans (by abel)
    exact ⟨_,_,(congrArg (L.rel (op (m a c e)) (op (m b d f))) sum).mp (L.closed _ _ _ good)⟩)
  obtain ⟨a,b,k,hk,off⟩ := L.nonzero
  rcases shape with one | all
  · exact (off (one (show k ∈ R from ⟨a,b,hk⟩) (show 0 ∈ R from ⟨a,a,L.diagonal a⟩))).elim
  · exact (Set.ext_iff.mp all v).mpr trivial

/-- A common prime of the incidence tables connects any two rows sharing
a variable. Their bridge has every diagonal pair in its trace. -/
theorem expansionOfLabels [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (z : X) (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (arity : (s : ZMod p) = 1) (pp : Preserves P w) (critical : Crucial P w) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (rect : ∀ (c : P.C) (i : P.scope c), Rectangular (P.rel c) i)
    (labels : ∀ (c : P.C) (i : P.scope c), Nonempty (FaithfulLabels (w i.1)
      (forkCongruence P w pp sd c i (rect c i)) (fun v : Fin s → ZMod p => ∑ n, v n) 0)) :
    Nonempty (CrucialExpansion P w) := by
  let S : Set P.C := Set.univ
  let J := subsystem P S
  let put (c : P.C) : J.C := ⟨c,Set.mem_univ _⟩
  let θ := subsystemFork P w pp sd S (fun c i => rect c.1 i)
  have walk {c d : P.C} (path : Relation.ReflTransGen (RowMeeting P) c d) :
      Relation.ReflTransGen (Adjacent (P := J) θ) (put c) (put d) := by
    induction path with
    | refl => exact .refl
    | @tail e f _ step ih =>
      obtain ⟨x,hx,hy⟩ := step
      obtain ⟨L⟩ := labels e ⟨x,hx⟩
      obtain ⟨M⟩ := labels f ⟨x,hy⟩
      have hs := Nat.le_trans (by decide : 2 ≤ 3) (hw x).1
      obtain ⟨B,full⟩ := L.bridgeOfCommonLabel M
        ⟨1,one_ne_zero,labelRange hs arity L 1,labelRange hs arity M 1⟩
      exact ih.tail ⟨x,hx,hy,B,fun a => full a a⟩
  let H : ConnectedForks J w := {
    δ := θ
    fork := fun _ _ _ _ => Iff.rfl
    rect := fun c i => rect c.1 i
    irreducible := fun u => irreducibleCriticalFork P w pp sd critical u.2.1.1 ⟨u.1,u.2.2⟩ (rect _ _)
    connected := fun c d => walk (crucialRowsConnected critical c.1 d.1) }
  exact expansionOfComponent w pp critical inh cc irr S H z (Classical.choice (inh z))
    (fun f hf _ => critical.2.1 ⟨f,fun c => hf (put c)⟩)
end
end Question13.Geometry.AffineRoot
