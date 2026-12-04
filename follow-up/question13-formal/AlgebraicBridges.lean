import WNUBridgeAnchor

/-! Proper bridge composition and aggregation over finitely many value pairs.
The intermediate projection need only be irreducible among compatible
saturated binary relations, as in Zhuk's definition. -/
namespace Question13.Geometry
open Descent
noncomputable section
variable {A B C : Type} {s : ℕ} {w : (Fin s → A) → A}
  {v : (Fin s → B) → B} {u : (Fin s → C) → C}

structure AnchorRelation {A : Type} {s : ℕ} {w : (Fin s → A) → A} (δ : Congruence w) where
  rel : A → A → Prop
  closed : ∀ (a b : Fin s → A), (∀ i, rel (a i) (b i)) → rel (w a) (w b)
  saturated : ∀ {a b c d}, rel a b → δ.r a c → δ.r b d → rel c d
  diagonal : ∀ a, rel a a
  off : ∃ a b, rel a b ∧ ¬ δ.r a b

def IrreducibleFork (δ : Congruence w) : Prop :=
  ∀ L R : AnchorRelation δ, ∃ a b, L.rel a b ∧ R.rel a b ∧ ¬ δ.r a b

structure Bridge (δ : Congruence w) (γ : Congruence v) where
  rel : A → A → B → B → Prop
  op : ∀ (a b : Fin s → A) (c d : Fin s → B), (∀ i, rel (a i) (b i) (c i) (d i)) →
    rel (w a) (w b) (v c) (v d)
  changeL : ∀ {a b c d a' b'}, rel a b c d → δ.r a a' → δ.r b b' → rel a' b' c d
  changeR : ∀ {a b c d c' d'}, rel a b c d → γ.r c c' → γ.r d d' → rel a b c' d'
  reflects : ∀ {a b c d}, rel a b c d → (δ.r a b ↔ γ.r c d)
  leftDiag : ∀ a, ∃ c, rel a a c c
  rightDiag : ∀ c, ∃ a, rel a a c c
  proper : ∃ a b c d, rel a b c d ∧ ¬ δ.r a b

namespace Bridge
variable {δ : Congruence w} {γ : Congruence v} {ξ : Congruence u}

def left (T : Bridge δ γ) : AnchorRelation δ where
  rel a b := ∃ c d, T.rel a b c d
  closed a b h := by
    choose c d p using h
    exact ⟨_,_,T.op a b c d p⟩
  saturated := fun ⟨c,d,p⟩ h h' => ⟨c,d,T.changeL p h h'⟩
  diagonal a := (T.leftDiag a).elim fun c h => ⟨c,c,h⟩
  off := T.proper.elim fun a ⟨b,c,d,p,q⟩ => ⟨a,b,⟨c,d,p⟩,q⟩

def flip (T : Bridge δ γ) : Bridge γ δ where
  rel a b c d := T.rel c d a b
  op a b c d := T.op c d a b
  changeL := T.changeR
  changeR := T.changeL
  reflects h := (T.reflects h).symm
  leftDiag := T.rightDiag
  rightDiag := T.leftDiag
  proper := T.proper.elim fun a ⟨b,c,d,p,q⟩ => ⟨c,d,a,b,p,fun h => q ((T.reflects p).mpr h)⟩

def ident (δ : Congruence w) (strict : ∃ a b, ¬ δ.r a b) : Bridge δ δ where
  rel a b c d := δ.r a c ∧ δ.r b d
  op _ _ _ _ h := ⟨δ.stable (fun i => (h i).1),δ.stable (fun i => (h i).2)⟩
  changeL h ac bd := ⟨δ.trans (δ.symm ac) h.1,δ.trans (δ.symm bd) h.2⟩
  changeR h ac bd := ⟨δ.trans h.1 ac,δ.trans h.2 bd⟩
  reflects h := ⟨fun a => δ.trans (δ.symm h.1) (δ.trans a h.2),
    fun b => δ.trans h.1 (δ.trans b (δ.symm h.2))⟩
  leftDiag a := ⟨a,δ.refl a,δ.refl a⟩
  rightDiag a := ⟨a,δ.refl a,δ.refl a⟩
  proper := strict.elim fun a ⟨b,ne⟩ => ⟨a,b,a,b,⟨δ.refl a,δ.refl b⟩,ne⟩

def comp (T : Bridge δ γ) (S : Bridge γ ξ) (irr : IrreducibleFork γ) : Bridge δ ξ where
  rel a b e f := ∃ c d, T.rel a b c d ∧ S.rel c d e f
  op a b e f h := by
    choose c d ht hs using h
    exact ⟨v c,v d,T.op a b c d ht,S.op c d e f hs⟩
  changeL := fun ⟨c,d,ht,hs⟩ ac bd => ⟨c,d,T.changeL ht ac bd,hs⟩
  changeR := fun ⟨c,d,ht,hs⟩ ac bd => ⟨c,d,ht,S.changeR hs ac bd⟩
  reflects := fun ⟨_,_,t,r⟩ => (T.reflects t).trans (S.reflects r)
  leftDiag a := by
    obtain ⟨c,h⟩ := T.leftDiag a
    obtain ⟨e,g⟩ := S.leftDiag c
    exact ⟨e,c,c,h,g⟩
  rightDiag e := by
    obtain ⟨c,h⟩ := S.rightDiag e
    obtain ⟨a,g⟩ := T.rightDiag c
    exact ⟨a,c,c,g,h⟩
  proper := by
    obtain ⟨c,d,⟨a,b,h⟩,⟨e,f,g⟩,off⟩ := irr T.flip.left S.left
    exact ⟨a,b,e,f,⟨c,d,h,g⟩,fun ok => off ((T.reflects h).mp ok)⟩

def trace (T : Bridge δ γ) (a : A) (b : B) := T.rel a a b b

theorem joinTrace (T : Bridge δ γ) (S : Bridge γ ξ) (irr : IrreducibleFork γ)
    {a : A} {b : B} {c : C} (h : T.trace a b) (g : S.trace b c) : (T.comp S irr).trace a c :=
  ⟨b,b,h,g⟩

/-- Compose one reflexive self-bridge per ordered pair. Transversality of
the middle projections preserves an off-fork pair at every composition. -/
theorem collect [Finite A] (δ : Congruence w) (irr : IrreducibleFork δ)
    (strict : ∃ a b, ¬ δ.r a b)
    (through : ∀ a b, ∃ T : Bridge δ δ, (∀ z, T.trace z z) ∧ T.trace a b) :
    Nonempty (ProperTrace w δ) := by
  classical
  let _ := Fintype.ofFinite A
  have batch (F : Finset (A × A)) : ∃ T : Bridge δ δ, (∀ a, T.trace a a) ∧
      ∀ q ∈ F, T.trace q.1 q.2 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨ident δ strict,fun a => ⟨δ.refl a,δ.refl a⟩,by simp⟩
    | @insert q F _ ih =>
      obtain ⟨T,reflT,old⟩ := ih
      obtain ⟨S,reflS,new⟩ := through q.1 q.2
      refine ⟨T.comp S irr,fun a => joinTrace T S irr (reflT a) (reflS a),?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with e | h
      · subst p; exact joinTrace T S irr (reflT _) new
      · exact joinTrace T S irr (old p h) (reflS _)
  obtain ⟨T,_,all⟩ := batch Finset.univ
  let full : FullTrace w δ := ⟨T.rel,T.op,fun a b => all (a,b) (Finset.mem_univ _),T.reflects⟩
  exact ⟨⟨full,T.left.saturated,T.left.off⟩⟩
end Bridge
end
end Question13.Geometry
