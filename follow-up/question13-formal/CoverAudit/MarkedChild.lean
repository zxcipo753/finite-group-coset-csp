import CoverAudit.CriticalRetention

/-! Reading a marked parent constraint from an arbitrary inconsistent
expansion. If the substantive child rows have distinct parent positions,
the recovered row has the same fork at every position. -/
namespace Question13.Geometry
open Coh Descent AbsorbingTrace
noncomputable section
variable {X Y : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

theorem fullCriticalRow [Finite X] [DecidableEq X] (h : Crucial P w) (c : P.C) :
    CriticalIn P w c (fun _ => Set.univ) := by
  classical
  obtain ⟨a,missing,others,lift⟩ := h.2.2.2 c
  constructor
  · intro i
    obtain ⟨b,ok,u,no⟩ := mem_essential.mp (show i.1 ∈ essential (cylinder P c) from
      (h.2.2.1 c).symm ▸ i.2)
    refine ⟨proj _ b,ok,u,fun restored => no ?_⟩
    have eq : proj (P.scope c) (Function.update b i.1 u) = Function.update (proj _ b) i u := by
      funext j
      by_cases same : j = i
      · subst j; exact (Function.update_self ..).trans (show Function.update (proj _ b) i u i = u from
          Function.update_self ..).symm
      · exact (Function.update_of_ne (fun e => same (Subtype.ext e)) _ _).trans
          (Function.update_of_ne same u (proj (P.scope c) b)).symm
    exact (congrArg (· ∈ P.rel c) eq).mpr restored
  · refine ⟨a,fun _ => trivial,others,missing,fun L larger closed => ?_⟩
    let T : Set (Assign D) := {f | proj (P.scope c) f ∈ L}
    have support : essential T ⊆ P.scope c := by
      intro x hx
      obtain ⟨f,hf,b,no⟩ := mem_essential.mp hx
      by_contra outside
      have eq : proj (P.scope c) (Function.update f x b) = proj (P.scope c) f :=
        funext fun j => Function.update_of_ne (show j.1 ≠ x from fun e => outside (e ▸ j.2)) _ _
      exact no ((congrArg (· ∈ L) eq).mpr hf)
    apply lift T support (fun u hu => closed (fun j => proj _ (u j)) hu)
      (lt_of_le_not_ge (fun f hf => larger.le (show proj (P.scope c) f ∈ P.rel c from hf)) ?_)
    intro back
    apply larger.not_ge
    intro t ht
    let f (x : X) := if h : x ∈ P.scope c then t ⟨x,h⟩ else a x
    have eq : proj (P.scope c) f = t := by funext j; simp [f,proj,j.2]
    have yes : f ∈ T := (congrArg (· ∈ L) eq).mpr ht
    exact (congrArg (· ∈ P.rel c) eq).mp (back yes)

private theorem forkChange {I K : Type} {E : I → Type} (key : K → I) (bij : Function.Bijective key)
    (R : Set ((i : I) → E i)) (S : Set ((j : K) → E (key j)))
    (rows : ∀ t, (fun j => t (key j)) ∈ S ↔ t ∈ R)
    (i : K) (a b : E (key i)) : Fork S i a b ↔ Fork R (key i) a b := by
  let e := Equiv.ofBijective key bij
  have pull : Function.Surjective (fun t : (i : I) → E i => fun j => t (key j)) :=
    (Equiv.piCongrLeft E e).symm.surjective
  constructor
  · rintro ⟨p,hp,q,hq,v,u,other⟩
    obtain ⟨f,rfl⟩ := pull p
    obtain ⟨g,rfl⟩ := pull q
    refine ⟨f,(rows f).mp hp,g,(rows g).mp hq,v,u,?_⟩
    intro k ne
    obtain ⟨j,rfl⟩ := bij.2 k
    exact other j (fun h => ne (congrArg key h))
  · rintro ⟨f,hf,g,hg,v,u,other⟩
    exact ⟨_,(rows f).mpr hf,_,(rows g).mpr hg,v,u,fun j ne => other _ (fun h => ne (bij.1 h))⟩

/-- Every marked row of an unsatisfiable full-domain crucial parent is
present in the expansion up to renaming, with its original forks.
Only children that a parent assignment can violate need distinct labels. -/
theorem fullMarkedChild [Finite X] [DecidableEq X] {p : Y → X} {J : Instance Y (D ∘ p)}
    (crucial : Crucial P w) (exp : ExpandedAtoms P p J) (poly : Preserves J (fun y => w (p y)))
    (unsat : ¬ J.Sol.Nonempty)
    (distinct : ∀ d : J.C, (∃ f : Assign D, proj (J.scope d) (fun y => f (p y)) ∉ J.rel d) →
      Function.Injective (fun j : J.scope d => p j.1)) (c : P.C) :
    ∃ (d : J.C) (inc : ∀ i : J.scope d, p i.1 ∈ P.scope c),
      Function.Bijective (fun i : J.scope d => (⟨p i.1,inc i⟩ : P.scope c)) ∧
      (∀ t : Local D (P.scope c), (fun i : J.scope d => t ⟨p i.1,inc i⟩) ∈ J.rel d ↔ t ∈ P.rel c) ∧
      ∀ (i : J.scope d) a b, Fork (J.rel d) i a b ↔ Fork (P.rel c) ⟨p i.1,inc i⟩ a b := by
  let h := fullCriticalRow crucial c
  obtain ⟨d,inc,onto,rows⟩ := criticalPullback h exp poly (fun ⟨v,sol,_⟩ => unsat ⟨v,sol⟩)
  obtain ⟨a,_,_,no,_⟩ := h.witness
  have inj := distinct d ⟨a,fun ok => no ((rows (proj _ a)).mp ok)⟩
  let key (i : J.scope d) : P.scope c := ⟨p i.1,inc i⟩
  have bij : Function.Bijective key := ⟨fun _ _ e => inj (congrArg Subtype.val e),onto⟩
  exact ⟨d,inc,bij,rows,forkChange key bij (P.rel c) (J.rel d) rows⟩

end
end Question13.Geometry
