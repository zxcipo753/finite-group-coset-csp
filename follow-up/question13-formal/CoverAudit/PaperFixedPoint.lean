import RelationalQuestion
import Mathlib.Data.Fintype.Powerset

/-! Ó Conghaile, MFCS 2022, Definition 4. A deletion round keeps the
largest subpresheaf whose sections pass the one-variable forth test and
extend to compatible formal integer sums. This formulation does not
impose normalization on those sums. -/
namespace Question13.Coh.Paper
open Question13.Coh
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {k : ℕ}

def Forth (S : Kept D k) (U : Ctx X k) (s : Local D U.1) : Prop :=
  ∀ (V : Ctx X k) (inc : U.1 ⊆ V.1) (x : X), V.1 = insert x U.1 →
    ∃ t ∈ S V, res inc t = s

def ZExt (S : Kept D k) (U : Ctx X k) (s : Local D U.1) : Prop :=
  ∃ w : Weights D k, (∀ V t, t ∈ (w V).support → t ∈ S V) ∧
    (∀ (V W : Ctx X k) (h : V.1 ⊆ W.1), Finsupp.mapDomain (res h) (w W) = w V) ∧
    w U = Finsupp.single s 1

def deletion (P : Instance X D) (S : Kept D k) : Kept D k :=
  fun U => {s | ∀ (V : Ctx X k) (inc : V.1 ⊆ U.1),
    res inc s ∈ S V ∧ P.Legal (res inc s) ∧ Forth S V (res inc s) ∧ ZExt S V (res inc s)}

theorem deletion_mono (P : Instance X D) : Monotone (deletion (k := k) P) := by
  intro S T sub U s good V inc
  obtain ⟨kept,legal,forth,w,support,marg,pin⟩ := good V inc
  refine ⟨sub V kept,legal,?_,w,fun C t m => sub C (support C t m),marg,pin⟩
  intro W below x step
  obtain ⟨t,ht,e⟩ := forth W below x step
  exact ⟨t,sub W ht,e⟩

/-- The union of the postfixed families. The next two theorems give
the defining universal property of the greatest fixed point. -/
def greatest (P : Instance X D) (k : ℕ) : Kept D k :=
  fun U => {s | ∃ S : Kept D k, S ≤ deletion P S ∧ s ∈ S U}

theorem greatest_fixed (P : Instance X D) :
    deletion P (greatest P k) = greatest P k := by
  apply le_antisymm
  · intro U s h
    exact (h U le_rfl).1
  · rintro U s ⟨S,post,hs⟩
    exact deletion_mono P (show S ≤ greatest P k from fun V _ m => ⟨S,post,m⟩) U (post U hs)

theorem greatest_of_fixed (P : Instance X D) {S : Kept D k} (fixed : deletion P S = S) : S ≤ greatest P k :=
  fun _ _ h => ⟨S,le_of_eq fixed.symm,h⟩

def rounds (P : Instance X D) (k : ℕ) : ℕ → Kept D k
  | 0 => fun _ => {s | P.Legal s}
  | n + 1 => deletion P (rounds P k n)

theorem rounds_stabilize [Finite X] [∀ x, Finite (D x)] (P : Instance X D) :
    ∃ n, ∀ m ≥ n, rounds P k m = greatest P k := by
  classical
  have smaller (S : Kept D k) : deletion P S ≤ S := fun U _ h => (h U le_rfl).1
  have below (n : ℕ) : greatest P k ≤ rounds P k n := by
    induction n with
    | zero =>
      intro U s h
      have post := (le_of_eq (greatest_fixed P (k := k)).symm) U h
      exact (post U le_rfl).2.1
    | succ n ih =>
      exact (le_of_eq (greatest_fixed P).symm).trans (deletion_mono P ih)
  let _ := Fintype.ofFinite X
  let run := rounds P k
  let images := Set.range run
  obtain ⟨S,⟨n,eq⟩,minimal⟩ := Set.Finite.exists_minimalFor id images (Set.toFinite _) ⟨run 0,0,rfl⟩
  subst S
  have reverse : run n ≤ run (n+1) := minimal (show run (n+1) ∈ images from ⟨n+1,rfl⟩) (smaller (run n))
  have fixed : deletion P (run n) = run n := le_antisymm (smaller _) reverse
  have atN : run n = greatest P k := le_antisymm (greatest_of_fixed P fixed) (below n)
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction j with
  | zero => exact atN
  | succ j ih =>
    change deletion P (rounds P k (n+j)) = greatest P k
    exact (congrArg (deletion P) ih).trans (greatest_fixed P)

private theorem extendsTo {S : Kept D k} (forth : ∀ U s, s ∈ S U → Forth S U s)
    (U V : Ctx X k) (inc : U.1 ⊆ V.1) {s : Local D U.1} (start : s ∈ S U) :
    ∃ t ∈ S V, res inc t = s := by
  classical
  have go (n : ℕ) : ∀ (W : Ctx X k), W.1.card = n → ∀ (sub : U.1 ⊆ W.1), ∃ t ∈ S W, res sub t = s := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro W size sub
      by_cases same : U.1 = W.1
      · obtain rfl := Subtype.ext same
        exact ⟨s,start,rfl⟩
      obtain ⟨x,hx,out⟩ : ∃ x ∈ W.1, x ∉ U.1 := by
        by_contra! no
        exact same (le_antisymm sub no)
      let V' : Ctx X k := ⟨W.1.erase x,(Finset.card_le_card (Finset.erase_subset ..)).trans W.2⟩
      have prior : U.1 ⊆ V'.1 := fun y hy => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hy),sub hy⟩
      have strict := Finset.card_lt_card (Finset.erase_ssubset hx)
      obtain ⟨t,ok,atU⟩ := prev V'.1.card (size ▸ strict) V' rfl prior
      obtain ⟨r,yes,atV⟩ := forth V' t ok W (Finset.erase_subset ..) x (Finset.insert_erase hx).symm
      exact ⟨r,yes,funext fun i => (congrFun atV ⟨i.val,prior i.property⟩).trans (congrFun atU i)⟩
  exact go _ V rfl inc

omit [DecidableEq X] in
/-- A pinned compatible formal sum automatically has mass one on every
context, by restricting to the empty context. -/
private theorem normalized {S : Kept D k} {U : Ctx X k} {s : Local D U.1} (z : ZExt S U s) :
    ∃ w, Witness S w ∧ w U = Finsupp.single s 1 := by
  obtain ⟨w,support,marg,pin⟩ := z
  let E : Ctx X k := ⟨∅,by simp⟩
  have massE (V : Ctx X k) : mass (w V) = mass (w E) := by
    rw [← marg E V (Finset.empty_subset _)]
    unfold mass
    rw [← Finsupp.mapDomain_comp]
  refine ⟨w,⟨support,fun V => (massE V).trans ((massE U).symm.trans ?_),marg⟩,pin⟩
  rw [pin]
  exact Finsupp.mapDomain_single

theorem family_postfixed {P : Instance X D} (F : Family P k) : F.kept ≤ deletion P F.kept := by
  intro U s hs V inc
  have hr := F.down V U inc s hs
  obtain ⟨w,valid,pin⟩ := F.pinned V _ hr
  exact ⟨hr,F.legal V _ hr,fun W sub _ _ => F.up V W sub _ hr,w,valid.support,valid.marginal,pin⟩

/-- Nonemptiness can be tested at any context of the greatest subpresheaf. -/
def acceptsDefinition4 (P : Instance X D) (k : ℕ) : Prop :=
  ∃ U : Ctx X k, (greatest P k U).Nonempty

theorem acceptsDefinition4_iff (P : Instance X D) :
    acceptsDefinition4 P k ↔ accepts P k := by
  constructor
  · rintro ⟨U,s,hs⟩
    let S := greatest P k
    have post : S ≤ deletion P S := le_of_eq (greatest_fixed P).symm
    have forth (V : Ctx X k) (t : Local D V.1) (ht : t ∈ S V) : Forth S V t :=
      (post V ht V le_rfl).2.2.1
    let E : Ctx X k := ⟨∅,by simp⟩
    have he := (post U hs E (Finset.empty_subset _)).1
    apply (accepts_iff _ _).mpr
    exact ⟨{ kept := S
             inhabited := fun V => (extendsTo forth E V (Finset.empty_subset _) he).imp (fun _ h => h.1)
             legal := fun V _ ht => (post V ht V le_rfl).2.1
             down := fun V W h _ ht => (post W ht V h).1
             up := fun V W h _ ht => extendsTo forth V W h ht
             pinned := fun V _ ht => normalized (post V ht V le_rfl).2.2.2 }⟩
  · intro h
    obtain ⟨F⟩ := (accepts_iff _ _).mp h
    let E : Ctx X k := ⟨∅,by simp⟩
    obtain ⟨s,hs⟩ := F.inhabited E
    exact ⟨E,s,F.kept,family_postfixed F,hs⟩

end
end Question13.Coh.Paper
