import ZhukCoverLinked

/-! At a rectangular atom of a crucial instance the fork is an actual
congruence irreducible among compatible saturated binary relations. Two
strict relaxations share the same critical tuple. -/
namespace Question13.Geometry
open Coh Descent
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} [DecidableEq X]

def forkCongruence (P : Instance X D) (w : Operation D (Fin s)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (c : P.C) (i : P.scope c) (rect : Rectangular (P.rel c) i) :
    Congruence (w i.1) where
  r := Fork (P.rel c) i
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro a
      obtain ⟨t,ht,e⟩ := sd c i a
      exact ⟨t,ht,t,ht,e,e,fun _ _ => rfl⟩
    · rintro _ _ ⟨t,ht,u,hu,e,f,same⟩
      exact ⟨u,hu,t,ht,f,e,fun j h => (same j h).symm⟩
    · rintro _ _ _ ⟨t,ht,u,hu,e,f,same⟩ ⟨v,hv,z,hz,g,h,off⟩
      exact ⟨t,ht,_,rect u hu v hv z hz (f.trans g.symm) off,e,(Function.update_self ..).trans h,
        fun j ne => (same j ne).trans (Function.update_of_ne ne _ _).symm⟩
  stable := by
    intro a b h
    choose t ht u hu e f off using h
    exact ⟨_,poly c t ht,_,poly c u hu,congrArg _ (funext e),congrArg _ (funext f),
      fun j ne => congrArg (w j.1) (funext fun z => off z j ne)⟩

private def relax (P : Instance X D) (c : P.C) (i : P.scope c) (L : D i.1 → D i.1 → Prop) :
    Set (Assign D) := {a | ∃ t ∈ P.rel c, L (t i) (a i.1) ∧ ∀ j : P.scope c, j ≠ i → t j = a j.1}

private theorem relaxStrict [Finite X] (P : Instance X D) (w : Operation D (Fin s))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (c : P.C) (i : P.scope c)
    (rect : Rectangular (P.rel c) i) (L : AnchorRelation (forkCongruence P w poly sd c i rect))
    (base : Assign D) :
    essential (relax P c i L.rel) ⊆ P.scope c ∧ GloballyClosed w (relax P c i L.rel) ∧
      cylinder P c ⊂ relax P c i L.rel := by
  classical
  refine ⟨?_,?_,lt_of_le_not_ge ?_ ?_⟩
  · intro x hx
    obtain ⟨g,⟨t,ht,atI,off⟩,b,bad⟩ := mem_essential.mp hx
    by_contra outside
    have untouched (j : P.scope c) : Function.update g x b j.1 = g j.1 :=
      Function.update_of_ne (show j.1 ≠ x from fun e => outside (e ▸ j.2)) _ _
    exact bad ⟨t,ht,(untouched i).symm ▸ atI,fun j ne => (off j ne).trans (untouched j).symm⟩
  · intro a h
    choose t ht localL off using h
    exact ⟨_,poly c t ht,L.closed _ _ localL,fun j ne => congrArg _ (funext fun z => off z j ne)⟩
  · intro a ha
    exact ⟨proj _ a,ha,L.diagonal _,fun _ _ => rfl⟩
  · intro back
    obtain ⟨a,b,edge,apart⟩ := L.off
    obtain ⟨t,ht,ti⟩ := sd c i a
    let u := Function.update t i b
    let f (x : X) := if h : x ∈ P.scope c then u ⟨x,h⟩ else base x
    have entry (j : P.scope c) : f j.1 = u j := by simp [f,j.2]
    have atI : f i.1 = b := (entry i).trans (Function.update_self ..)
    have off (j : P.scope c) (ne : j ≠ i) : t j = f j.1 :=
      (Function.update_of_ne ne _ _).symm.trans (entry j).symm
    have possible : f ∈ relax P c i L.rel := ⟨t,ht,by rw [ti,atI]; exact edge,off⟩
    exact apart ⟨t,ht,proj _ f,back possible,ti,atI,off⟩

theorem irreducibleCriticalFork [Finite X] (P : Instance X D) (w : Operation D (Fin s))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (crit : Crucial P w) (c : P.C) (i : P.scope c)
    (rect : Rectangular (P.rel c) i) : IrreducibleFork (forkCongruence P w poly sd c i rect) := by
  intro L R
  obtain ⟨a,missing,_,permits⟩ := crit.2.2.2 c
  have inRelax (T : AnchorRelation (forkCongruence P w poly sd c i rect)) : a ∈ relax P c i T.rel := by
    obtain ⟨sub,closed,strict⟩ := relaxStrict P w poly sd c i rect T a
    exact permits _ sub closed strict
  obtain ⟨u,hu,left,uOff⟩ := inRelax L
  obtain ⟨v,hv,right,vOff⟩ := inRelax R
  let δ := forkCongruence P w poly sd c i rect
  have vu : δ.r (v i) (u i) := ⟨v,hv,u,hu,rfl,rfl,fun j ne => (vOff j ne).trans (uOff j ne).symm⟩
  refine ⟨u i,a i.1,left,R.saturated right vu (δ.refl _),?_⟩
  rintro ⟨z,hz,t,ht,e,f,eq⟩
  have ok := rect u hu z hz t ht e.symm eq
  have same : Function.update u i (t i) = proj (P.scope c) a := by
    funext j
    by_cases ne : j = i
    · subst j; simpa [proj] using f
    · simpa [Function.update_of_ne ne,proj] using uOff j ne
  exact missing (show proj (P.scope c) a ∈ P.rel c from same ▸ ok)
end
end Question13.Geometry
