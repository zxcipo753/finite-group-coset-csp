import StructuralBoundary

/-! The terminal instance retains a WNU operation of the input arity.
Retracting an input polymorphism preserves each of its height-one identities
on the core. On a full sort it still respects the inherited congruence, and
on a smaller sort the terminal congruence is equality. This lets both
quotient calls use the very same smaller WNU width. -/
namespace Question13.Induction
open Coh Relational Retraction Descent Central
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ}

theorem quotientOperation (P : Instance X D) (w : Operation D (Fin s))
    (hw : ∀ x, WNU (w x)) (hp : Preserves P w) (η : ∀ x, Setoid (D x))
    (compat : ∀ x (a b : Fin s → D x), (∀ i, (η x).r (a i) (b i)) → (η x).r (w x a) (w x b)) :
    ∃ v : Operation (fun x => Quotient (η x)) (Fin s), (∀ x, WNU (v x)) ∧
      Preserves (P.image (fun x => Quotient.mk (η x))) v := by
  let γ (x : X) : Congruence (w x) := ⟨η x,fun {_ _} => compat x _ _⟩
  let π (x : X) := Quotient.mk (η x)
  let v (x : X) := (γ x).onQuotient
  have hom (x : X) (a : Fin s → D x) : π x (w x a) = v x (π x ∘ a) := (γ x).map_op a
  refine ⟨v,fun x => imageWNU _ _ _ (show Function.Surjective (π x) from Quotient.exists_rep)
    (hom x) (hw x),?_⟩
  intro c t ht
  choose a ha eq using ht
  refine ⟨onScope w a,hp c a ha,funext fun i => ?_⟩
  exact (hom i.1 _).trans (congrArg (v i.1) (funext fun j => congrFun (eq j) i))

def retractOp (P : Instance X D) (C : Core P) (w : Operation D (Fin s)) :
    Operation (E P C) (Fin s) := fun x a => C.retract x (w x (fun i => (a i).1))

theorem retained (P : Instance X D) (C : Core P) (w : Operation D (Fin s))
    (hw : ∀ x, WNU (w x)) (hp : Preserves P w) :
    (∀ x, WNU (retractOp P C w x)) ∧ Preserves C.word.induced (retractOp P C w) := by
  constructor
  · intro x
    refine ⟨(hw x).1,fun a => (congrArg (C.retract x) ((hw x).2.1 a.1)).trans (C.fixes x a),?_⟩
    intro a b i j
    have u (i : Fin s) : (fun l => ((Function.update (fun _ : Fin s => a) i b) l).1) =
        Function.update (fun _ => a.1) i b.1 := by
      funext l
      by_cases h : l = i <;> simp [Function.update_apply,h]
    unfold retractOp
    rw [u,u,(hw x).2.2 a.1 b.1 i j]
  · intro c a ha
    exact C.preserves c _ (hp c (fun j => point (fun _ => Subtype.val) (a j)) ha)

theorem preventsCentral {n s r k q g : ℕ} (hr : 1 ≤ r)
    (first : Width n s r q) (groups : GroupWidth (n+1).factorial r g)
    (b₁ : 1+q ≤ k) (b₂ : max (q+r) g ≤ k) (R : CentralResidual (n+1) s r k) : False := by
  classical
  obtain ⟨L,eqL,poly⟩ := Special.commonLayers R.P R.w R.arityW R.wnu R.special R.poly R.η R.central
  have comp (x : R.X) (a b : Fin s → R.D x) (h : ∀ i, (L x).η.r (a i) (b i)) :
      (L x).η.r (R.w x a) (R.w x b) := by
    rw [eqL] at *
    exact (R.η x).stable h
  have nz : NonzeroAt L (n+1) := by
    intro x h
    obtain ⟨a,b,ne,ok⟩ := R.nonzero x h
    exact ⟨a,b,ne,by rw [eqL]; exact ok⟩
  letI (x : R.X) : Finite (Quotient (L x).η) :=
    Finite.of_surjective (Retraction.π L x) Quotient.mk_surjective
  have small (x : R.X) : Nat.card (Quotient (L x).η) ≤ n := by
    have onto : Function.Surjective (Retraction.π L x) := Quotient.exists_rep
    apply Nat.lt_succ_iff.mp
    by_cases h : Nat.card (R.D x) = n+1
    · obtain ⟨a,b,ne,hab⟩ := nz x h
      exact lt_of_not_ge (fun le => ne ((onto.bijective_of_nat_card_le (h.symm ▸ le)).1 (Quotient.sound hab)))
    · exact (Nat.card_le_card_of_surjective _ onto).trans_lt (lt_of_le_of_ne (R.size x) h)
  obtain ⟨v,hwv,pv⟩ := quotientOperation R.P R.w R.wnu R.poly (fun x => (L x).η) comp
  have through := throughOfPins R.P L b₁ R.stable (fun x a => (R.full x a).choose_spec)
    (fun T _ z => first _ v small hwv (preservesPin _ v hwv pv T z)
      (pinArity (P := Retraction.quotient R.P L) R.arity hr T z))
  obtain ⟨C,M,⟨F⟩,hm,cut,shape⟩ := terminalQuotientWithShape R.P L poly through R.size nz R.stable
  let W := retractOp R.P C R.w
  obtain ⟨wlaw,wp⟩ := retained R.P C R.w R.wnu R.poly
  have wc (x : R.X) (a b : Fin s → E R.P C x) (h : ∀ i, (M x).η.r (a i) (b i)) :
      (M x).η.r (W x a) (W x b) := by
    by_cases full : Nat.card (E R.P C x) = n+1
    · have e := (shape x).1 full
      rw [e]
      have onto : Function.Surjective (Subtype.val : E R.P C x → R.D x) :=
        (Subtype.val_injective.bijective_of_nat_card_le (full.symm ▸ R.size x)).2
      have fixes (t : R.D x) : (C.retract x t).1 = t := by
        obtain ⟨u,rfl⟩ := onto t
        exact congrArg Subtype.val (C.fixes x u)
      change (L x).η.r ((C.retract x _).1) ((C.retract x _).1)
      simp only [fixes]
      apply comp x
      intro i
      have related := h i
      rw [e] at related
      exact related
    · have e := (shape x).2 full
      rw [e]
      apply congrArg (W x)
      funext i
      have related := h i
      rw [e] at related
      exact related
  obtain ⟨u,hu,pu⟩ := quotientOperation C.word.induced W wlaw wp (fun x => (M x).η) wc
  letI (x : R.X) : Finite (M x).Label := Finite.of_surjective (M x).label Quotient.mk_surjective
  have solver := centralLifting C.word.induced M hm hr
    (fun x => (Nat.card_le_card_of_injective (Subtype.val : E R.P C x → R.D x)
      Subtype.val_injective).trans (R.size x)) R.arity
    (fun T _ z => first _ u (fun x => Nat.lt_succ_iff.mp (cut x)) hu
      (preservesPin _ u hu pu T z) (pinArity (P := Encoding.quotient C.word.induced M) R.arity hr T z)) groups
  obtain ⟨a,ha⟩ := solver.mp ((accepts_iff _ _).mpr ⟨F.lower b₂⟩)
  exact R.empty ⟨_,C.decode a ha⟩

/-- Only the special-WNU structural reduction and the separate group
decision certificate are logical inputs to the fixed-template conclusion. -/
theorem question13_of_structural_reduction (groups : GroupInterface.DecisionStatement)
    (reduce : WNUStructuralReduction) : Question13Statement := by
  apply fixedTemplate
  intro n
  induction n with
  | zero =>
    intro s r
    exact ⟨max 1 r,fun P w size => size_one s r P w (fun x => (size x).trans (by decide))⟩
  | succ n ih =>
    intro s r
    by_cases hs : 3 ≤ s
    · obtain ⟨s',hs',prepare⟩ := Special.preprocess (n+1) s hs
      obtain ⟨t,a,hr,reduce'⟩ := reduce n s' r hs'
      obtain ⟨q,first⟩ := ih t a
      obtain ⟨g,_,gg⟩ := GroupInterface.groupWidth_of_decides groups (n+1).factorial a hr
      let target := max (1+q) (max (q+a) g)
      obtain ⟨k,transform⟩ := reduce' q target
      refine ⟨k,?_⟩
      intro X _ _ D _ P w size hw hp ar accepted
      obtain ⟨v,hv,pv⟩ := prepare P w size hw hp
      obtain ⟨F⟩ := (accepts_iff _ _).mp accepted
      by_contra no
      let I : Obstruction (n+1) s' r k := ⟨X,D,P,v,size,fun x => (hv x).1,pv,ar,F,no⟩
      rcases transform I (fun x => (hv x).2) with small | center
      · obtain ⟨J⟩ := small
        exact J.empty (first J.P J.w J.size J.wnu J.poly J.arity ((accepts_iff _ _).mpr ⟨J.stable⟩))
      · obtain ⟨J⟩ := center
        exact preventsCentral hr first gg (le_max_left _ _) (le_max_right _ _) J
    · refine ⟨max 1 r,?_⟩
      intro X _ _ D _ P w _ law _ ar accepted
      letI (x : X) : Subsingleton (D x) := (hs (law x).1).elim
      exact (subsingleton_decides P (le_max_left _ _) (fun c => (ar c).trans (le_max_right _ _))).mp accepted
end
end Question13.Induction
