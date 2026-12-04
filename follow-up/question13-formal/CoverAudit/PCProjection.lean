import CoverAudit.PCPrime
import CoverAudit.PrimeTrials

/-! A polynomially complete coordinate in a Mal'cev-compatible subdirect
relation needs only binary projections. The other coordinates can be kept
as one joint projection. Polynomial parameters at the distinguished
coordinate are lifted independently to tuples of the original relation. -/
namespace Question13.Geometry
open Coh Descent.AbsorbingTrace
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)} {R : Set (Assign D)}

structure MalcevOnRelation (R : Set (Assign D)) where
  op : (i : I) → D i → D i → D i → D i
  left : ∀ i a b, op i a a b = b
  right : ∀ i a b, op i a b b = a
  closed : ∀ u ∈ R, ∀ v ∈ R, ∀ t ∈ R, (fun i => op i (u i) (v i) (t i)) ∈ R

theorem liftBinaryPolynomial (closed : GloballyClosed w R) (i : I)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) (pc : BinaryPolynomialComplete (w i))
    (g : D i → D i → D i) :
    ∃ f : (j : I) → D j → D j → D j, (∀ x y, f i x y = g x y) ∧
      ∀ u ∈ R, ∀ v ∈ R, (fun j => f j (u j) (v j)) ∈ R := by
  choose par member value using onto
  obtain ⟨word,rep⟩ := pc g
  let env (j : I) (x y : D j) : D i ⊕ Bool → D j
    | .inl a => par a j
    | .inr false => x
    | .inr true => y
  refine ⟨fun j x y => word.eval (w j) (env j x y),fun x y => ?_,?_⟩
  · have eq : env i x y = polynomialArgs x y := by
      funext a; rcases a with a | (_ | _)
      · exact value a
      · rfl
      · rfl
    exact (congrArg (word.eval (w i)) eq).trans (rep x y)
  · intro u hu v hv
    clear rep
    induction word with
    | var x =>
      rcases x with x | (_ | _)
      · exact member x
      · exact hu
      · exact hv
    | node args ih => exact closed (fun n j => (args n).eval (w j) (env j (u j) (v j))) ih

/-- Three solutions that respectively repair one exceptional position
can be merged on their common scope. Only the first exceptional sort
is assumed polynomially complete. -/
theorem mergeThreeRepairs (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (S : Set I) (t : Assign D) {i j k : I} (hi : i ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (onto : ∀ a : D i, ∃ r ∈ R, r i = a) (pc : BinaryPolynomialComplete (w i))
    {u v q : Assign D} (hu : u ∈ R) (hv : v ∈ R) (hq : q ∈ R)
    (ru : ∀ n ∈ S, n ≠ i → u n = t n) (rv : ∀ n ∈ S, n ≠ j → v n = t n)
    (rq : ∀ n ∈ S, n ≠ k → q n = t n) : ∃ h ∈ R, ∀ n ∈ S, h n = t n := by
  classical
  by_cases equal : u i = t i
  · exact ⟨u,hu,fun n hn => by by_cases e : n = i; exact e ▸ equal; exact ru n hn e⟩
  let g (a b : D i) := if a = t i ∧ b = t i then t i else u i
  obtain ⟨f,atI,fp⟩ := liftBinaryPolynomial closed i onto pc g
  let F (a b : Assign D) : Assign D := fun n => f n (a n) (b n)
  let l := F u u
  let r := F v u
  let q' := F u q
  let h := F v q
  let e (n : I) := m.op n (r n) (l n) (q' n)
  have he : e ∈ R := m.closed r (fp _ hv _ hu) l (fp _ hu _ hu) q' (fp _ hu _ hq)
  refine ⟨fun n => m.op n (u n) (e n) (h n),m.closed u hu e he h (fp _ hv _ hq),?_⟩
  intro n hn
  by_cases atRoot : n = i
  · subst n
    simp only [e,r,l,q',h,F,atI,rv i hi ij,rq i hi ik,g,equal,
      false_and,and_false,and_self,ite_false,ite_true,m.left]
  · have corner : e n = h n := by
      by_cases atSecond : n = j
      · have same : q n = u n := (rq n hn (fun eq => jk (atSecond.symm.trans eq))).trans (ru n hn atRoot).symm
        simp only [e,r,l,q',h,F,same,m.right]
      · have same : v n = u n := (rv n hn atSecond).trans (ru n hn atRoot).symm
        simp only [e,r,l,q',h,F,same,m.left]
    change m.op n (u n) (e n) (h n) = t n
    rw [corner,m.right,ru n hn atRoot]

/-- In a finite relation the entire projection on the non-PC sorts and
all binary projections incident with a PC sort determine membership. -/
theorem mixedProjectionExact [Finite I] (m : MalcevOnRelation R) (closed : GloballyClosed w R)
    (pcSort : I → Prop) (complete : ∀ i, pcSort i → BinaryPolynomialComplete (w i))
    (onto : ∀ i, pcSort i → ∀ a : D i, ∃ r ∈ R, r i = a) (t : Assign D) :
    t ∈ R ↔ (∃ r ∈ R, ∀ i, ¬ pcSort i → r i = t i) ∧
      ∀ i, pcSort i → ∀ j, ∃ r ∈ R, r i = t i ∧ r j = t j := by
  classical
  constructor
  · exact fun h => ⟨⟨t,h,fun _ _ => rfl⟩,fun _ _ _ => ⟨t,h,rfl,rfl⟩⟩
  rintro ⟨⟨base,hbase,agrees⟩,pair⟩
  have extend (U : Finset I) : ∃ r ∈ R, ∀ i ∈ U, r i = t i := by
    induction U using Finset.strongInductionOn with | _ U ih
    by_cases any : ∃ i ∈ U, pcSort i
    · obtain ⟨i,hi,pc⟩ := any
      by_cases second : ∃ j ∈ U, j ≠ i
      · obtain ⟨j,hj,ji⟩ := second
        by_cases third : ∃ k ∈ U, k ≠ i ∧ k ≠ j
        · obtain ⟨k,hk,ki,kj⟩ := third
          have repair (n : I) (hn : n ∈ U) : ∃ u ∈ R, ∀ a ∈ U, a ≠ n → u a = t a := by
            obtain ⟨u,hu,good⟩ := ih (U.erase n) (Finset.erase_ssubset hn)
            exact ⟨u,hu,fun a mem ne => good a (Finset.mem_erase.mpr ⟨ne,mem⟩)⟩
          obtain ⟨u,hu,ru⟩ := repair i hi
          obtain ⟨v,hv,rv⟩ := repair j hj
          obtain ⟨q,hq,rq⟩ := repair k hk
          exact mergeThreeRepairs m closed (U : Set I) t hi ji.symm ki.symm kj.symm
            (onto i pc) (complete i pc) hu hv hq ru rv rq
        · obtain ⟨u,hu,atI,atJ⟩ := pair i pc j
          refine ⟨u,hu,fun n hn => ?_⟩
          by_cases a : n = i
          · exact a ▸ atI
          by_cases b : n = j
          · exact b ▸ atJ
          · exact (third ⟨n,hn,a,b⟩).elim
      · obtain ⟨u,hu,atI,_⟩ := pair i pc i
        exact ⟨u,hu,fun n hn => (Classical.byContradiction fun ne => second ⟨n,hn,ne⟩ : n = i) ▸ atI⟩
    · exact ⟨base,hbase,fun i hi => agrees i (fun h => any ⟨i,hi,h⟩)⟩
  let _ := Fintype.ofFinite I
  obtain ⟨u,hu,good⟩ := extend Finset.univ
  exact (funext fun i => good i (Finset.mem_univ _)) ▸ hu

/-- When a full-domain crucial atom retains a Mal'cev polymorphism,
the occurrence of even one polynomially complete sort forces arity
at most two. The other sorts have no polynomial-completeness assumption. -/
theorem criticalRowBinaryAtPC {X : Type} [Finite X] [DecidableEq X] {E : X → Type}
    {P : Instance X E} {v : Operation E (Fin s)} (mal : Retraction.MalcevCompatible P)
    (poly : Preserves P v) (critical : Crucial P v) (sd : SubdirectAtoms P)
    (c : P.C) (i : P.scope c) (pc : BinaryPolynomialComplete (v i.1)) : (P.scope c).card ≤ 2 := by
  classical
  obtain ⟨m,ml,mr,mh⟩ := mal
  let op : Operation (fun j : P.scope c => E j.1) (Fin s) := fun j => v j.1
  let M : MalcevOnRelation (P.rel c) := {
    op := fun j => m j.1, left := fun j => ml j.1, right := fun j => mr j.1
    closed := fun a ha b hb e he => mh c a b e ha hb he }
  by_contra! large
  have outside (j : P.scope c) : ∃ k : P.scope c, k ≠ i ∧ k ≠ j := by
    by_contra! no
    have small : P.scope c ⊆ {i.1,j.1} := by
      intro a ha
      by_cases atI : a = i.1
      · simp [atI]
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (congrArg Subtype.val (no ⟨a,ha⟩ (fun e => atI (congrArg Subtype.val e)))))
    have le := (Finset.card_le_card small).trans (Finset.card_insert_le i.1 {j.1})
    simp only [Finset.card_singleton] at le
    omega
  obtain ⟨j,ji,_⟩ := outside i
  obtain ⟨k,ki,kj⟩ := outside j
  obtain ⟨t,missing,repair⟩ := crucialTuple P v poly critical c
  obtain ⟨u,hu,ru⟩ := repair i
  obtain ⟨b,hb,rb⟩ := repair j
  obtain ⟨a,ha,ra⟩ := repair k
  obtain ⟨row,hrow,all⟩ := mergeThreeRepairs (w := op) M (poly c) Set.univ t (Set.mem_univ i)
    ji.symm ki.symm kj.symm (sd c i) pc hu hb ha (fun n _ => ru n) (fun n _ => rb n) (fun n _ => ra n)
  exact missing ((funext fun n => all n (Set.mem_univ _)) ▸ hrow)

/-- Pairwise synchronization of a finite family of observed PC copies
is sufficient for one genuine global solution with that root label. -/
theorem pcSynchronizedCopies {X T A : Type} [Finite T] {E : X → Type} {P : Instance X E}
    {v : Operation E (Fin s)} (poly : Preserves P v) (m : MalcevOnRelation P.Sol)
    (op : (Fin s → A) → A) (pc : BinaryPolynomialComplete op) (d : A → A → A → A)
    (left : ∀ a b, d a a b = b) (right : ∀ a b, d a b b = a)
    (read : Assign E → T → A)
    (linear : ∀ u : Fin s → Assign E, ∀ j, read (fun x => v x (fun n => u n x)) j =
      op (fun n => read (u n) j))
    (ternary : ∀ u u' u'' : Assign E, ∀ j, read (fun x => m.op x (u x) (u' x) (u'' x)) j =
      d (read u j) (read u' j) (read u'' j))
    (live : P.Sol.Nonempty) (onto : ∀ j a, ∃ f ∈ P.Sol, read f j = a) (b : A) :
    (∃ f ∈ P.Sol, ∀ j, read f j = b) ↔
      ∀ i j, ∃ f ∈ P.Sol, read f i = b ∧ read f j = b := by
  let S := read '' P.Sol
  have closed : GloballyClosed (fun _ : T => op) S := by
    intro u hu
    choose f good eq using hu
    exact ⟨_,(fun c => poly c (fun n => proj _ (f n)) (fun n => good n c)),
      funext fun j => (linear f j).trans (congrArg op (funext fun n => congrFun (eq n) j))⟩
  let M : MalcevOnRelation S := {
    op := fun _ => d, left := fun _ => left, right := fun _ => right
    closed := by
      rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
      exact ⟨_,m.closed f hf g hg h hh,funext (ternary f g h)⟩ }
  constructor
  · rintro ⟨f,h,all⟩ i j
    exact ⟨f,h,all i,all j⟩
  · intro pair
    obtain ⟨u,hu⟩ := live
    have surj (i : T) (_ : True) (a : A) : ∃ r ∈ S, r i = a := by
      obtain ⟨g,hg,atI⟩ := onto i a
      exact ⟨read g,⟨g,hg,rfl⟩,atI⟩
    obtain ⟨f,hf,eq⟩ := (mixedProjectionExact M closed (fun _ => True) (fun _ _ => pc) surj
      (fun _ => b)).mpr ⟨⟨read u,⟨u,hu,rfl⟩,fun _ h => (h trivial).elim⟩,fun i _ j => by
        obtain ⟨g,hg,a,c⟩ := pair i j
        exact ⟨read g,⟨g,hg,rfl⟩,a,c⟩⟩
    exact ⟨f,hf,fun j => congrFun eq j⟩

end
end Question13.Geometry
