import AlgebraicBridges

/-! A cancellative label on a split occurrence yields a full-trace
self-bridge at a critical fork. Exchanging a pair and its reverse in two
exceptional positions makes the WNU outputs equal. This forces uniqueness
of labels and yields both directions of the zero-defect test. -/
namespace Question13.Geometry
open Descent Relational
noncomputable section
variable {A K : Type} {s : ℕ} {w : (Fin s → A) → A} {δ : Congruence w}

structure SplitLabels (w : (Fin s → A) → A) (δ : Congruence w) (K : Type) where
  op : (Fin s → K) → K
  zero : K
  zeroOp : op (fun _ => zero) = zero
  cancel : ∀ (i : Fin s) (u v : Fin s → K), (∀ j, j ≠ i → u j = v j) →
    op u = op v → u i = v i
  rel : A → A → K → Prop
  stable : ∀ (a b : Fin s → A) (k : Fin s → K), (∀ i, rel (a i) (b i) (k i)) →
    rel (w a) (w b) (op k)
  diagonal : ∀ a, rel a a zero
  glued : ∀ {a b k}, rel a b k → δ.r a b → k = zero
  saturateZero : ∀ {a b u v}, rel a b zero → δ.r a u → δ.r b v → rel u v zero

namespace SplitLabels
variable (L : SplitLabels w δ K)
private def supported : Set (A × A) := {p | ∃ k, L.rel p.1 p.2 k}
private def ambiguous : Set (A × A) := {p | ∃ k l, L.rel p.1 p.2 k ∧ L.rel p.1 p.2 l ∧ k ≠ l}

private theorem spread (a b : Fin s → A) (large : ∀ j, (a j,b j) ∈ L.supported)
    (i : Fin s) (varies : (a i,b i) ∈ L.ambiguous) : (w a,w b) ∈ L.ambiguous := by
  classical
  choose k hk using large
  obtain ⟨u,v,hitU,hitV,ne⟩ := varies
  let change (l : K) := Function.update k i l
  have good (v : K) (h : L.rel (a i) (b i) v) : L.rel (w a) (w b) (L.op (change v)) := by
    apply L.stable
    intro j
    by_cases e : j = i
    · subst j; simpa [change] using h
    · simpa [change,Function.update_of_ne e] using hk j
  refine ⟨L.op (change u),L.op (change v),good u hitU,good v hitV,fun eq => ne ?_⟩
  have h := L.cancel i (change u) (change v) (fun j e => by simp [change,Function.update_of_ne e]) eq
  simpa [change] using h

/-- The reverse supported pair suffices. Put the two orientations into
different exceptional positions. Both output coordinates are the same
WNU value, so two distinct labels would occur on a glued pair. -/
theorem uniqueOfReverse (hw : WNU w) {a b : A} (reverse : ∃ u, L.rel b a u)
    {k l} (hk : L.rel a b k) (hl : L.rel a b l) : k = l := by
  classical
  by_contra ne
  let i : Fin s := ⟨0,by have := hw.1; omega⟩
  let j : Fin s := ⟨1,by have := hw.1; omega⟩
  have diff : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let u := Function.update (fun _ : Fin s => a) j b
  let v := Function.update (fun _ : Fin s => a) i b
  have ui : u i = a := Function.update_of_ne diff _ _
  have vi : v i = b := Function.update_self ..
  have good (n : Fin s) : (u n,v n) ∈ L.supported := by
    by_cases e : n = i
    · subst n; exact ui ▸ vi ▸ (show (a,b) ∈ L.supported from ⟨k,hk⟩)
    by_cases e' : n = j
    · subst n; simpa [u,v,Function.update_of_ne diff.symm] using (show (b,a) ∈ L.supported from reverse)
    · simpa [u,v,Function.update_of_ne e,Function.update_of_ne e'] using
        (show (a,a) ∈ L.supported from ⟨L.zero,L.diagonal a⟩)
  have atI : (u i,v i) ∈ L.ambiguous := by
    rw [ui,vi]; exact ⟨k,l,hk,hl,ne⟩
  obtain ⟨r,t,hr,ht,apart⟩ := L.spread u v good i atI
  have same : w u = w v := hw.2.2 a b j i
  have rel : δ.r (w u) (w v) := same ▸ δ.refl _
  exact apart ((L.glued hr rel).trans (L.glued ht rel).symm)

end SplitLabels

/-- Membership in every strictly larger compatible saturated reflexive
binary relation. The definition does not assume that this intersection
is a congruence or even contains a pair outside the fork. -/
def commonAnchor (δ : Congruence w) (a b : A) := ∀ R : AnchorRelation δ, R.rel a b

/-- The basic label operation and its zero stay visible when comparing
tables at different incidences. -/
structure FaithfulLabels (w : (Fin s → A) → A) (δ : Congruence w)
    {K : Type} (g : (Fin s → K) → K) (zero : K) where
  rel : A → A → K → Prop
  closed : ∀ a b k, (∀ i, rel (a i) (b i) (k i)) → rel (w a) (w b) (g k)
  diagonal : ∀ a, rel a a zero
  saturate : ∀ {a b u v k}, rel a b k → δ.r a u → δ.r b v → rel u v k
  detects : ∀ {a b k}, rel a b k → (δ.r a b ↔ k = zero)
  nonzero : ∃ a b k, rel a b k ∧ k ≠ zero

namespace FaithfulLabels
variable {g : (Fin s → K) → K} {zero : K} (L : FaithfulLabels w δ g zero)

def properTrace : ProperTrace w δ := by
  let table : DefectTable w δ := {
    K := K, op := g, zero := zero, cell := L.rel, closed := L.closed,
    diagonal := fun a => ⟨zero,L.diagonal a⟩, atZero := L.detects }
  apply table.properTrace
  obtain ⟨a,b,k,h,ne⟩ := L.nonzero
  exact ⟨a,b,⟨k,h⟩,fun ab => ne ((L.detects h).mp ab)⟩

theorem bridgeOfCommonLabel {B : Type} {v : (Fin s → B) → B} {γ : Congruence v}
    (M : FaithfulLabels v γ g zero)
    (common : ∃ k, k ≠ zero ∧ (∃ a b, L.rel a b k) ∧ ∃ c d, M.rel c d k) :
    ∃ T : Bridge δ γ, ∀ a b, T.trace a b := by
  obtain ⟨k,off,⟨a,b,h⟩,c,d,h'⟩ := common
  let T : Bridge δ γ := {
    rel := fun a b c d => ∃ t, L.rel a b t ∧ M.rel c d t
    op := fun a b c d good => by
      choose t left right using good
      exact ⟨g t,L.closed a b t left,M.closed c d t right⟩
    changeL := fun ⟨t,hit,other⟩ a b => ⟨t,L.saturate hit a b,other⟩
    changeR := fun ⟨t,other,hit⟩ a b => ⟨t,other,M.saturate hit a b⟩
    reflects := fun ⟨_,left,right⟩ => (L.detects left).trans (M.detects right).symm
    leftDiag := fun u => ⟨c,zero,L.diagonal u,M.diagonal c⟩
    rightDiag := fun v => ⟨a,zero,L.diagonal a,M.diagonal v⟩
    proper := ⟨a,b,c,d,⟨k,h,h'⟩,fun ab => off ((L.detects h).mp ab)⟩ }
  exact ⟨T,fun u v => ⟨zero,L.diagonal u,M.diagonal v⟩⟩
end FaithfulLabels

namespace SplitLabels
variable (L : SplitLabels w δ K)

/-- A nonzero split label on a pair in every strict anchor yields a
full-trace self-bridge. Only the WNU identities on the variable sort
and coordinate cancellation on the label sort are required. -/
theorem faithfulOfSplit (hw : WNU w)
    (saturated : ∀ {a b u v k}, L.rel a b k → δ.r a u → δ.r b v → L.rel u v k)
    (nonzero : ∃ x y k, commonAnchor δ x y ∧ L.rel x y k ∧ k ≠ L.zero) :
    Nonempty (FaithfulLabels w δ L.op L.zero) := by
  obtain ⟨x,y,k,core,hk,off⟩ := nonzero
  have apart : ¬ δ.r x y := fun edge => off (L.glued hk edge)
  let reverse : AnchorRelation δ := {
    rel := fun a b => ∃ t, L.rel b a t
    closed := fun a b h => by
      choose t hit using h
      exact ⟨_,L.stable b a t hit⟩
    saturated := fun ⟨t,h⟩ x y => ⟨t,saturated h y x⟩
    diagonal := fun a => ⟨L.zero,L.diagonal a⟩
    off := ⟨y,x,⟨k,hk⟩,fun h => apart (δ.symm h)⟩ }
  have back : ∃ u, L.rel y x u := core reverse
  have faithful {a b u} (h : L.rel a b u) (hz : u = L.zero) : δ.r a b := by
    subst u
    by_contra gap
    let Z : AnchorRelation δ := {
      rel := fun a b => L.rel a b L.zero
      closed := fun a b good => L.zeroOp ▸ L.stable a b (fun _ => L.zero) good
      saturated := L.saturateZero
      diagonal := L.diagonal
      off := ⟨a,b,h,gap⟩ }
    exact off (L.uniqueOfReverse hw back hk (core Z))
  exact ⟨{ rel := L.rel, closed := L.stable, diagonal := L.diagonal, saturate := saturated,
           detects := fun h => ⟨L.glued h,faithful h⟩, nonzero := ⟨x,y,k,hk,off⟩ }⟩
end SplitLabels
end
end Question13.Geometry
