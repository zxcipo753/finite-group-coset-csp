import CentralEncoding
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Pointwise

namespace Question13
noncomputable section
open Coh CentralTransporters MinimumImage

/-- Fixed-width decision on all multi-sorted finite group coset instances
with the given order and arity bounds. The groups can differ by variable. -/
def GroupWidth (N r k : ℕ) : Prop :=
  ∀ {X : Type} [Finite X] (G : X → Type) [∀ x, Group (G x)] [∀ x, Finite (G x)]
    (P : Instance X G), (∀ x, Nat.card (G x) ≤ N) → P.Arity r →
    (∀ c, ∃ (H : Subgroup (Local G (P.scope c))) (g : Local G (P.scope c)),
      P.rel c = (fun h => g * h) '' (H : Set _)) → accepts P k → P.Sol.Nonempty

namespace Central.Encoding
variable {X : Type} {A : X → Type} [Finite X] [∀ x, Finite (A x)]
variable (P : Instance X A) (alg : (x : X) → Algebra (A x)) (o : ∀ x, A x)
variable (hc : Compatible P alg) (M : CoreWord (system P alg hc))

def transporter : Instance X (Groups P alg o hc M) where
  C := P.C
  scope := P.scope
  rel c := {g | (Equiv.piCongrRight g) '' source P alg o hc M c = target P alg o hc M c}

def unary (x : X) (a : A x) : Groups P alg o hc M x :=
  encode P alg o hc M x ((alg x).label a) ((alg x).coord (o x) a)

theorem encodesSection (c : P.C) (s : Local A (P.scope c)) (hs : s ∈ P.rel c)
    (q : Ω P alg hc) (hq : proj (P.scope c) q.1 = point (π alg) s) :
    point (unary P alg o hc M) s ∈ (transporter P alg o hc M).rel c := by
  let z := point (fun x => (alg x).coord (o x)) s
  have hz : row P alg o c z = value P alg o hc c q := by
    unfold value
    rw [hq]
    exact ((Rows.primitiveRow _ _ _ (hc c) _ _).mp (location P alg o c s hs)).2
  have eg : point (unary P alg o hc M) s =
      fun i : P.scope c => encode P alg o hc M i.1 (q.1 i.1) (z i) := by
    funext i
    exact congrArg (fun a => encode P alg o hc M i.1 a (z i)) (congrFun hq i).symm
  rw [eg]
  exact encoded P alg o hc M c q z hz

theorem transporterIsCoset {I : Type} {D : I → Type} (L H : Set ((i : I) → D i))
    (g : (i : I) → Equiv.Perm (D i)) (hg : (Equiv.piCongrRight g) '' L = H) :
    ∃ (K : Subgroup ((i : I) → Equiv.Perm (D i))),
      {f : (i : I) → Equiv.Perm (D i) | (Equiv.piCongrRight f) '' L = H} =
        (fun h => g * h) '' (K : Set _) := by
  letI : MulAction ((i : I) → Equiv.Perm (D i)) (Set ((i : I) → D i)) := {
    smul f Z := (Equiv.piCongrRight f) '' Z
    one_smul Z := Set.image_id Z
    mul_smul f h Z := (Set.image_image (Equiv.piCongrRight f) (Equiv.piCongrRight h) Z).symm }
  exact ⟨MulAction.stabilizer _ L,transporter_coset L H g hg⟩

def decode (x : X) (a : Y P alg o hc M x) : A x :=
  ((alg x).chart (o x)).symm (a.1.1,a.2)

theorem decode_injective (x : X) : Function.Injective (decode P alg o hc M x) := by
  intro a b e
  have h := ((alg x).chart (o x)).symm.injective e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (congrArg (Prod.snd : QuotDom alg x × V alg o x → _) h)

theorem finiteCarrier (x : X) : Finite (Y P alg o hc M x) :=
  Finite.of_injective _ (decode_injective P alg o hc M x)

theorem order_bound (x : X) :
    Nat.card (Groups P alg o hc M x) ≤ (Nat.card (A x)).factorial := by
  classical
  letI := finiteCarrier P alg o hc M x
  letI := Fintype.ofFinite (Y P alg o hc M x)
  have h : Nat.card (Y P alg o hc M x) ≤ Nat.card (A x) :=
    Nat.card_le_card_of_injective _ (decode_injective P alg o hc M x)
  change Nat.card (Equiv.Perm _) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Nat.factorial_le h

def anchorPoint (x : X) : Y P alg o hc M x := (M.coordinate M.reference x,0)

theorem anchor_mem (c : P.C) : proj (P.scope c) (anchorPoint P alg o hc M) ∈
    source P alg o hc M c := by
  refine ⟨⟨M.reference,rfl⟩,?_⟩
  change row P alg o c 0 = value P alg o hc c M.anchor - value P alg o hc c M.anchor
  simp

theorem target_legal (c : P.C) (a : Local (Y P alg o hc M) (P.scope c))
    (ha : a ∈ target P alg o hc M c) : point (decode P alg o hc M) a ∈ P.rel c := by
  obtain ⟨⟨u,eu⟩,hr⟩ := ha
  have eq : proj (P.scope c) u.1.1 = fun i : P.scope c => (a i).1.1 :=
    funext fun i => congrArg Subtype.val (congrFun eu i)
  have hsup := supported P alg o hc c u.1
  rw [eq] at hsup
  exact (Rows.primitiveRow _ _ _ (hc c) _ _).mpr ⟨hsup,hr⟩

theorem decoded (g : ∀ x, Groups P alg o hc M x)
    (hg : g ∈ (transporter P alg o hc M).Sol) : P.Sol.Nonempty := by
  let v := anchorPoint P alg o hc M
  refine ⟨fun x => decode P alg o hc M x (g x (v x)),fun c => ?_⟩
  apply target_legal P alg o hc M c (fun i => g i.1 (v i.1))
  have h : (Equiv.piCongrRight (proj (P.scope c) g)) '' source P alg o hc M c =
      target P alg o hc M c := hg c
  rw [← h]
  exact ⟨_,anchor_mem P alg o hc M c,rfl⟩

end Central.Encoding

open Central Central.Encoding in
/-- The central lifting theorem on actual finite relational instances.
The only decision inputs are completeness on the pinned quotient and the
bounded-order finite-group coset decision theorem at the indicated width. -/
theorem centralLifting {X : Type} {A : X → Type} [Finite X] [∀ x, Finite (A x)]
    [DecidableEq X] (P : Instance X A) (alg : ∀ x, Algebra (A x))
    (hc : Compatible P alg) {n r kQ kG : ℕ} (hr : 1 ≤ r)
    (hn : ∀ x, Nat.card (A x) ≤ n) (arity : P.Arity r)
    (quotientSolver : ∀ (T : Finset X) (_ : T.card ≤ r) (s : Local (QuotDom alg) T),
      accepts ((quotient P alg).pin T s) kQ → ((quotient P alg).pin T s).Sol.Nonempty)
    (groupSolver : GroupWidth n.factorial r kG) :
    accepts P (max (kQ + r) kG) ↔ P.Sol.Nonempty := by
  classical
  let k := max (kQ + r) kG
  have budget (T : Finset X) (h : T.card ≤ r) : T.card + kQ ≤ k :=
    (Nat.add_le_add_right h kQ).trans (by rw [Nat.add_comm r]; exact le_max_left _ _)
  constructor
  · intro accepted
    obtain ⟨F⟩ := (accepts_iff _ _).mp accepted
    have through (T : Finset X) (h : T.card ≤ r) (s : Local A T)
        (hs : s ∈ F.kept ⟨T,(Nat.le_add_right _ kQ).trans (budget T h)⟩) :=
      trueProjection (π alg) quotientSolver F T h (budget T h) s hs
    have one : 1 ≤ k := hr.trans ((Nat.le_add_left r kQ).trans (le_max_left _ _))
    let o (x : X) : A x := (F.inhabited ⟨{x},by simpa only [Finset.card_singleton] using one⟩
      ).choose ⟨x,Finset.mem_singleton_self _⟩
    obtain ⟨s,hs⟩ := F.inhabited ⟨∅,by simp⟩
    obtain ⟨q,hq,_⟩ := through ∅ (by simp) s hs
    letI : Nonempty (system P alg hc).Ω := ⟨⟨q,hq⟩⟩
    let M := chooseCore (system P alg hc)
    let G := transporter P alg o hc M
    have localOK (c : P.C) (s : Local A (P.scope c))
        (hs : s ∈ F.kept ⟨P.scope c,(Nat.le_add_right _ kQ).trans (budget _ (arity c))⟩) :
        point (unary P alg o hc M) s ∈ G.rel c := by
      obtain ⟨v,hv,e⟩ := through (P.scope c) (arity c) s hs
      exact encodesSection P alg o hc M c s (F.legal _ _ hs c (by rfl)) ⟨v,hv⟩ e
    let E := F.push G (fun _ => point (unary P alg o hc M)) (fun _ _ _ _ => rfl)
      (fun U t ht c h => localOK c (res h t) (F.down _ _ h _ ht))
    have cosets (c : G.C) : ∃ (H : Subgroup (Local (Groups P alg o hc M) (G.scope c)))
        (g : Local (Groups P alg o hc M) (G.scope c)),
        G.rel c = (fun h => g * h) '' (H : Set _) := by
      obtain ⟨t,ht⟩ := F.inhabited ⟨P.scope c,(Nat.le_add_right _ kQ).trans (budget _ (arity c))⟩
      obtain ⟨H,hH⟩ := transporterIsCoset _ _ _ (localOK c t ht)
      exact ⟨H,_,hH⟩
    letI (x : X) : Finite (Groups P alg o hc M x) := by
      letI := finiteCarrier P alg o hc M x
      letI := Fintype.ofFinite (Y P alg o hc M x)
      change Finite (Equiv.Perm _)
      infer_instance
    obtain ⟨g,hg⟩ := groupSolver _ G (fun x => (order_bound P alg o hc M x).trans
      (Nat.factorial_le (hn x))) arity cosets
      ((accepts_iff _ _).mpr ⟨E.lower (le_max_right _ _)⟩)
    exact decoded P alg o hc M g hg
  · rintro ⟨a,ha⟩
    exact (accepts_iff _ _).mpr ⟨dirac a ha _⟩
end
end Question13
