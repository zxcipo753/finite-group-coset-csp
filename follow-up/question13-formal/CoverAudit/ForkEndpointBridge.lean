import CoverAudit.ReachableStrongClasses
import CoverAudit.MixedDivisorConflicts

/-! The decisive step in a chain to a single fork class. When the two
split values already agree modulo every strictly larger congruence,
the last conflicting quotient congruence has to be equality. Its
bridge lifts to the original fork and retains all ambient endpoint pairs. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section

theorem firstFailedStep {A : Type} {r : A → A → Prop} {a b : A} (p : A → Prop)
    (chain : Relation.ReflTransGen r a b) (start : p a) (stop : ¬ p b) :
    ∃ x y, Relation.ReflTransGen r a x ∧ r x y ∧ Relation.ReflTransGen r y b ∧ p x ∧ ¬ p y := by
  induction chain with
  | refl => exact (stop start).elim
  | @tail x y pre last ih =>
    by_cases ok : p x
    · exact ⟨x,y,pre,last,.refl,ok,stop⟩
    · obtain ⟨m,n,toM,step,fromN,yes,no⟩ := ih ok
      exact ⟨m,n,toM,step,fromN.tail last,yes,no⟩

variable {E A B : Type} {s : ℕ} {op : (Fin s → E) → E} {u : (Fin s → A) → A} {v : (Fin s → B) → B}

private def pullRight {δ : Congruence u} {γ : Congruence v} {ζ : Congruence (classOperation γ)}
    (T : Bridge δ ζ) (eq : ∀ q r, ζ.r q r ↔ q = r) : Bridge δ γ where
  rel a b x y := T.rel a b (classMap γ x) (classMap γ y)
  op a b x y h := by simpa only [classMap_op] using T.op a b (fun j => classMap γ (x j)) (fun j => classMap γ (y j)) h
  changeL := fun edge l r => T.changeL edge l r
  changeR := fun edge l r => T.changeR edge ((eq _ _).mpr (Quotient.sound l)) ((eq _ _).mpr (Quotient.sound r))
  reflects := fun h => (T.reflects h).trans ((eq _ _).trans ⟨Quotient.exact,Quotient.sound⟩)
  leftDiag a := by
    obtain ⟨q,hit⟩ := T.leftDiag a
    exact ⟨q.out,by simpa only [classMap,Quotient.out_eq] using hit⟩
  rightDiag x := T.rightDiag (classMap γ x)
  proper := by
    obtain ⟨a,b,q,r,hit,off⟩ := T.proper
    exact ⟨a,b,q.out,r.out,by simpa only [classMap,Quotient.out_eq] using hit,off⟩

theorem bridgeToReachableFork [Finite E] [Finite B] (he : WNU op) (se : Special.IsSpecial op)
    (hv : WNU v) {f : E → A} {g : E → B} (hf : OpHom f op u) (hg : OpHom g op v)
    (fo : Function.Surjective f) (go : Function.Surjective g) {H : Set E} (strong : Strong op H)
    (δ : Congruence u) (div : Divides op H (pullCongr hf δ)) (γ : Congruence v)
    (a : A) (b : B) (point : Strong (classOperation γ) {classMap γ b})
    (anchor : ∀ t ∈ H, commonAnchor γ (g t) b)
    (left : ∃ t ∈ H, δ.r (f t) a) (right : ∃ t ∈ H, γ.r (g t) b)
    (dead : ∀ t ∈ H, δ.r (f t) a → ¬ γ.r (g t) b) :
    ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ x y, T.trace x y ↔ ∃ t, δ.r (f t) x ∧ γ.r (g t) y := by
  classical
  let label := classMap γ ∘ g
  have hom : OpHom label op (classOperation γ) := fun m =>
    (congrArg (classMap γ) (hg m)).trans (classMap_op γ (g ∘ m))
  have onto : Function.Surjective label := (show Function.Surjective (classMap γ) from
    fun q => ⟨q.out,Quotient.out_eq _⟩).comp go
  let viable (Q : Set (Quotient γ.toSetoid)) := ∃ t ∈ H, δ.r (f t) a ∧ label t ∈ Q
  obtain ⟨t,ht,atA⟩ := left
  have init : viable Set.univ := ⟨t,ht,atA,trivial⟩
  have endNo : ¬ viable {classMap γ b} := by
    rintro ⟨e,eh,ea,eb⟩
    exact dead e eh ea (Quotient.exact (show classMap γ (g e) = classMap γ b from eb))
  obtain ⟨W,C,prefixPath,step,suffixPath,⟨q,hq,qa,qW⟩,failed⟩ :=
    firstFailedStep viable point init endNo
  have bc : classMap γ b ∈ C := descending suffixPath (Set.mem_singleton _)
  let M := H ∩ label ⁻¹' W
  have mq : q ∈ M := ⟨hq,qW⟩
  have wn := quotientWNU hv γ
  have pre := Strong.preimage hom onto he wn (show Strong (classOperation γ) W from prefixPath)
  have sm := strong.intersection (strongIntersections_of_divisor divisorIntersection) he se pre ⟨q,mq⟩
  obtain ⟨r,hr,rb⟩ := right
  have labelR : label r = classMap γ b := Quotient.sound rb
  have rC : label r ∈ C := labelR ▸ bc
  have divM := dividesOnStrongSubset he se strong sm Set.inter_subset_left ⟨q,mq⟩ div
  obtain ⟨ζ,z,_,cut,T,ends,trace⟩ := divisorAgainstCut he se wn sm hf hom fo onto δ divM prefixPath step
    (show M ⊆ label ⁻¹' W from Set.inter_subset_right) mq ⟨r,⟨hr,step.le rC⟩,rC⟩
    (fun m inM inC h => failed ⟨m,inM.1,δ.trans h qa,inC⟩)
  have eq (l k : Quotient γ.toSetoid) : ζ.r l k ↔ l=k := by
    refine ⟨fun rel => ?_,fun h => h ▸ ζ.refl _⟩
    by_contra apart
    let S : AnchorRelation γ := {
      rel x y := ζ.r (classMap γ x) (classMap γ y)
      closed x y h := by rw [classMap_op,classMap_op]; exact ζ.stable h
      saturated := fun {a b c d} edge l r => by
        have el : classMap γ a = classMap γ c := Quotient.sound l
        have er : classMap γ b = classMap γ d := Quotient.sound r
        exact (congrArg₂ ζ.r el er).mp edge
      diagonal x := ζ.refl _
      off := ⟨l.out,k.out,by simpa only [classMap,Quotient.out_eq] using rel,
        fun h => apart ((Quotient.out_eq l).symm.trans ((Quotient.sound h).trans (Quotient.out_eq k)))⟩ }
    have qeq := anchor q hq S
    have bz := (cut.le bc).2
    exact failed ⟨q,hq,qa,cut.ge ⟨qW,Quotient.sound (ζ.trans qeq (Quotient.exact bz))⟩⟩
  refine ⟨pullRight T eq,fun h => ends h,fun x y => ?_⟩
  exact (trace x (classMap γ y)).trans ⟨fun ⟨e,left,right⟩ => ⟨e,left,Quotient.exact ((eq _ _).mp right)⟩,
    fun ⟨e,left,right⟩ => ⟨e,left,(eq _ _).mpr (Quotient.sound right)⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres
