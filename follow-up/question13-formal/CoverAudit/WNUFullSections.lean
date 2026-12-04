import CoverAudit.DividingFibreTest

/-! A finite WNU algebra without a proper binary absorbing subuniverse
has a term whose output is unrestricted after pinning any one input. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A I : Type} {s : ℕ} {w : (Fin s → A) → A}

private def minor (i : Fin s) : WTerm s (Fin 2) :=
  .node (fun j => .var (if j = i then 1 else 0))

private theorem minor_eval (hw : WNU w) (i j : Fin s) (a : Fin 2 → A) :
    (minor i).eval w a = w (Function.update (fun _ => a 0) j (a 1)) := by
  rw [← hw.2.2 (a 0) (a 1) i j]
  apply congrArg w
  funext l
  by_cases h : l = i <;> simp [WTerm.eval,h]

private def spread (w : (Fin s → A) → A) (V S : Set A) (i : Fin s) : Set A :=
  {z | ∃ a : Fin s → A, (∀ j, a j ∈ V) ∧ a i ∈ S ∧ w a = z}

private theorem spread_le {S V : Set A} (closed : Closed w V) (i : Fin s) :
    spread w V S i ⊆ V := fun _ ⟨a,ha,_,eq⟩ => eq ▸ closed a ha

private theorem le_spread {S V : Set A} (hw : WNU w) (sub : S ⊆ V) (i : Fin s) :
    S ⊆ spread w V S i := fun x hx => ⟨fun _ => x,fun _ => sub hx,hx,hw.2.1 x⟩

private theorem spread_fixed {S V : Set A} (hw : WNU w) (sub : S ⊆ V)
    (ne : S.Nonempty) (free : Free w V) (i : Fin s) (fixed : spread w V S i ⊆ S) : S = V := by
  have ar := hw.1
  let j : Fin s := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have diff : i ≠ j := by
    intro eq
    have e := congrArg Fin.val eq
    by_cases h : i.val = 0 <;> simp [j,h] at e
  refine free S ne ⟨sub,fun a ha => fixed ⟨a,fun k => sub (ha k),ha i,rfl⟩,
    Or.inl ⟨minor i,?_⟩⟩
  intro a ha exceptional rest
  have inside (l k : Fin s) : Function.update (fun _ => a 0) l (a 1) k ∈ V := by
    by_cases eq : k = l <;> simp [eq,ha]
  by_cases e : exceptional = 0
  · have hit : a 1 ∈ S := rest 1 (by simp [e])
    exact fixed ⟨_,inside i,by simpa using hit,(minor_eval hw i i a).symm⟩
  · have hit : a 0 ∈ S := rest 0 (Ne.symm e)
    exact fixed ⟨_,inside j,by simpa [Function.update_apply,diff] using hit,(minor_eval hw i j a).symm⟩

private def pinned (w : (Fin s → A) → A) (V : Set A) (b : A) (e : ℕ)
    (i : Special.Leaves s e) : Set A :=
  {z | ∃ a : Special.Leaves s e → A, (∀ j, a j ∈ V) ∧ a i = b ∧ Special.tree w e a = z}

private theorem tree_closed {V : Set A} (closed : Closed w V) (e : ℕ)
    (a : Special.Leaves s e → A) (h : ∀ j, a j ∈ V) : Special.tree w e a ∈ V := by
  induction e with
  | zero => exact h ()
  | succ e ih => exact closed _ (fun j => ih _ (fun k => h (j,k)))

private theorem pinned_le {V : Set A} (closed : Closed w V) (b : A) (e : ℕ)
    (i : Special.Leaves s e) : pinned w V b e i ⊆ V :=
  fun _ ⟨a,ha,_,eq⟩ => eq ▸ tree_closed closed e a ha

private theorem pinned_live {V : Set A} (hw : WNU w) {b : A} (hb : b ∈ V) (e : ℕ)
    (i : Special.Leaves s e) : b ∈ pinned w V b e i :=
  ⟨fun _ => b,fun _ => hb,rfl,Special.constant w hw e b⟩

private theorem spread_pinned {V : Set A} (hw : WNU w) (b : A) (e : ℕ)
    (i : Special.Leaves s e) (j : Fin s) :
    spread w V (pinned w V b e i) j ⊆ pinned w V b (e+1) (j,i) := by
  rintro z ⟨u,hu,⟨a,ha,atPin,result⟩,rfl⟩
  let v (k : Fin s × Special.Leaves s e) := if k.1 = j then a k.2 else u k.1
  refine ⟨v,fun k => ?_,by simpa [v] using atPin,congrArg w (funext fun k => ?_)⟩
  · by_cases h : k.1 = j <;> simp [v,h,ha,hu]
  · by_cases h : k = j
    · subst k; simpa [v] using result
    · simpa [v,h] using Special.constant w hw e (u k)

private theorem pinned_full [Finite A] {V : Set A} (hw : WNU w) (cl : Closed w V)
    (free : Free w V) {b : A} (hb : b ∈ V) (i : Special.Leaves s V.ncard) :
    pinned w V b V.ncard i = V := by
  have grow (e : ℕ) (i : Special.Leaves s e) : pinned w V b e i = V ∨ e < (pinned w V b e i).ncard := by
    induction e with
    | zero => exact Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨b,pinned_live hw hb 0 i⟩)
    | succ e ih =>
      obtain ⟨j,i⟩ := i
      let S := pinned w V b e i
      let T := pinned w V b (e+1) (j,i)
      have sub : S ⊆ V := pinned_le cl b e i
      have next : spread w V S j ⊆ T := spread_pinned hw b e i j
      have st : S ⊆ T := (le_spread hw sub j).trans next
      rcases ih i with full | small
      · exact Or.inl (Set.Subset.antisymm (pinned_le cl b _ _) (full.ge.trans st))
      · by_cases eq : S = V
        · exact Or.inl (Set.Subset.antisymm (pinned_le cl b _ _) (eq.ge.trans st))
        · have lt : S ⊂ T := Set.ssubset_iff_subset_ne.mpr ⟨st,fun h => eq
                (spread_fixed hw sub ⟨b,pinned_live hw hb _ i⟩ free j (h ▸ next))⟩
          have card := Set.ncard_lt_ncard lt
          change e < S.ncard at small
          exact Or.inr (by change e+1 < T.ncard; omega)
  exact (grow V.ncard i).resolve_right (Nat.not_lt_of_ge (Set.ncard_le_ncard (pinned_le cl b _ _)))

private def labelled {I : Type} (e : ℕ) : (Special.Leaves s e → I) → WTerm s I :=
  match e with
  | 0 => fun f => .var (f ())
  | n+1 => fun f => .node (fun j => labelled n (fun k => f (j,k)))

private theorem labelled_eval (e : ℕ) (f : Special.Leaves s e → I) (a : I → A) :
    (labelled e f).eval w a = Special.tree w e (fun k => a (f k)) := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg w (funext fun j => ih (fun k => f (j,k)))

/-- All pins and all choices of their values use the same finite term. -/
theorem fullSections [Finite A] {V : Set A} (hw : WNU w) (cl : Closed w V)
    (free : Free w V) : ∃ m, ∃ t : WTerm s (Fin m), ∀ i b, b ∈ V → ∀ z ∈ V,
    ∃ a : Fin m → A, (∀ j, a j ∈ V) ∧ a i = b ∧ t.eval w a = z := by
  classical
  let e := V.ncard
  let f := Fintype.equivFin (Special.Leaves s e)
  refine ⟨_,labelled e f,?_⟩
  intro i b hb z hz
  obtain ⟨a,ha,atPin,eq⟩ := (pinned_full hw cl free hb (f.symm i)).symm ▸ hz
  refine ⟨fun j => a (f.symm j),fun _ => ha _,atPin,?_⟩
  simpa [labelled_eval] using eq

end
end Question13.Geometry.LinearDescent.Fibres

