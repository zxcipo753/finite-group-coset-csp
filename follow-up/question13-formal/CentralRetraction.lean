import RelationalCore
import QuotientSupport
import TermCondition
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Simultaneous central retraction at the original width. The minimum
endomorphism image allows the proof to dispense with a sequence of changing
ternary operations. Bijectivity is used on this one relational core. -/
namespace Question13.Retraction
open Coh
noncomputable section

structure Layer (D : Type) where
  d : D → D → D → D
  η : Setoid D
  compatible : ∀ {a b c e f g}, η.r a e → η.r b f → η.r c g → η.r (d a b c) (d e f g)
  central : ∀ {a b c e}, Central.Matrix d η a b c e → a = b → c = e
  left : ∀ {a b}, η.r a b → d a a b = b
  right : ∀ {a b}, η.r a b → d a b b = a

def side {D : Type} (d : D → D → D → D) (right : Bool) (b t : D) : D :=
  if right then d b b t else d t b b

theorem sameSide {D : Type} (L : Layer D) (right : Bool) {a b : D} (h : L.η.r a b)
    (t : D) : side L.d right a t = side L.d right b t := by
  cases right
  · exact L.central (Central.Matrix.app (.row a t) (.col h) (.col h))
      ((L.right (L.η.refl a)).trans (L.right h).symm)
  · exact L.central (Central.Matrix.app (.col h) (.col h) (.row a t))
      ((L.left (L.η.refl a)).trans (L.left (L.η.symm h)).symm)

variable {X : Type} {D : X → Type}
variable (P : Instance X D) (L : (x : X) → Layer (D x))
abbrev π (x : X) : D x → Quotient (L x).η := Quotient.mk _
abbrev quotient := P.image (π L)
abbrev Compatible := ∀ c (a b e : Local D (P.scope c)), a ∈ P.rel c →
  b ∈ P.rel c → e ∈ P.rel c → P.rel c (fun i => (L i.1).d (a i) (b i) (e i))

def originalMap (poly : Compatible P L) (q : ∀ x, Quotient (L x).η)
    (hq : q ∈ (quotient P L).Sol) (b : Bool) : Endomorphism P where
  app x := side (L x).d b (q x).out
  preserves c t ht := by
    obtain ⟨v,hv,eq⟩ := hq c
    have rep (i : P.scope c) : (L i.1).η.r (q i.1).out (v i) :=
      Quotient.exact ((Quotient.out_eq _).trans (congrFun eq i).symm)
    have ee : point (fun x => side (L x).d b (q x).out) t =
        fun i => side (L i.1).d b (v i) (t i) :=
      funext fun i => sameSide _ b (rep i) _
    rw [ee]
    cases b
    · exact poly c t v v ht hv hv
    · exact poly c v v t hv hv ht

variable (C : Core P)
abbrev E (x : X) := C.word.carrier x
def compressed (x : X) (a b e : E P C x) : E P C x := C.retract x ((L x).d a.1 b.1 e.1)

theorem compressedIdem (x : X) (a : E P C x) :
    compressed P L C x a a a = a := by
  unfold compressed
  rw [(L x).left ((L x).η.refl _),C.fixes]

theorem compressedPreserves (poly : Compatible P L) (c : P.C)
    (a b e : Local (E P C) (P.scope c)) (ha : a ∈ C.word.induced.rel c)
    (hb : b ∈ C.word.induced.rel c) (he : e ∈ C.word.induced.rel c) :
    C.word.induced.rel c (fun i => compressed P L C i.1 (a i) (b i) (e i)) :=
  C.preserves _ _ (poly c _ _ _ ha hb he)

abbrev Through := ∀ x (a : D x), ∃ q ∈ (quotient P L).Sol, q x = π L x a

theorem sideBijective (poly : Compatible P L) (through : Through P L)
    (x : X) (a : E P C x) (b : Bool) :
    Function.Bijective (side (compressed P L C x) b a) := by
  obtain ⟨q,hq,eq⟩ := through x a.1
  let f := originalMap P L poly q hq b
  let h : Endomorphism C.word.induced :=
    ⟨fun y t => C.retract y (f.app y t.1),
     fun c t ht => C.preserves _ _ (f.preserves c _ ht)⟩
  have hv : side (compressed P L C x) b a = h.app x := by
    funext t
    have e' := congrArg (C.retract x) (sameSide (L x) b
      (Quotient.exact (eq.symm.trans (Quotient.out_eq (q x)).symm)) t.1)
    cases b <;> exact e'
  rw [hv]
  exact C.bijective h x

theorem periodic {D : Type} [Finite D] {n : ℕ} (bound : Nat.card D ≤ n) (f : D → D)
    (inj : Function.Injective f) : f^[n.factorial] = id := by
  classical
  letI := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card] at bound
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial bound
  rw [hb,Function.iterate_mul,Function.injective_iff_iterate_factorial_card_eq_id.mp inj,
    Function.iterate_id]

/-- A single ternary term word for all terminal sorts. -/
def word {A : Type} (d : A → A → A → A) (l : ℕ) (a b c : A) : A :=
  d ((side d false b)^[l] a) b ((side d true b)^[l] c)

theorem wordLaws {A : Type} [Finite A] (d : A → A → A → A) {n : ℕ} (hn : Nat.card A ≤ n)
    (idem : ∀ a, d a a a = a) (h : ∀ a b, Function.Injective (side d b a)) :
    (∀ a b, word d (n.factorial - 1) a a b = b) ∧
    (∀ a b, word d (n.factorial - 1) a b b = a) := by
  have pos := Nat.factorial_pos n
  have next : (n.factorial - 1).succ = n.factorial := by omega
  have full (a : A) (b : Bool) (x : A) :
      side d b a ((side d b a)^[n.factorial - 1] x) = x := by
    rw [← Function.iterate_succ_apply' (side d b a) (n.factorial - 1) x,next,periodic hn _ (h a b)]
    rfl
  constructor
  · intro a b
    unfold word
    rw [Function.iterate_fixed (show side d false a a = a from idem a)]
    exact full a true b
  · intro a b
    unfold word
    rw [Function.iterate_fixed (show side d true b b = b from idem b)]
    exact full b false a

theorem termPreserves {A : X → Type} (T : Instance X A) (d : ∀ x, A x → A x → A x → A x)
    (hd : ∀ c (a b e : Local A (T.scope c)), a ∈ T.rel c → b ∈ T.rel c → e ∈ T.rel c →
      T.rel c (fun i => d i.1 (a i) (b i) (e i))) (l : ℕ) (c : T.C)
    (a b e : Local A (T.scope c)) (ha : a ∈ T.rel c) (hb : b ∈ T.rel c) (he : e ∈ T.rel c) :
    T.rel c (fun i => word (d i.1) l (a i) (b i) (e i)) := by
  have iter (s : Bool) (t : Local A (T.scope c)) (ht : t ∈ T.rel c) (j : ℕ) :
      T.rel c (fun i => (side (d i.1) s (b i))^[j] (t i)) := by
    induction j with
    | zero => exact ht
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      cases s
      · exact hd c _ b b ih hb hb
      · exact hd c b b _ hb hb ih
  exact hd c _ b _ (iter false a ha l) hb (iter true e he l)

theorem retractToMalcev [Finite X] [∀ x, Finite (D x)] (poly : Compatible P L)
    (through : Through P L) {n k : ℕ} (hn : ∀ x, Nat.card (D x) ≤ n) (F : Family P k) :
    ∃ (C : Core P) (m : ∀ x, E P C x → E P C x → E P C x → E P C x),
      Nonempty (Family C.word.induced k) ∧
      (∀ x a b, m x a a b = b) ∧ (∀ x a b, m x a b b = a) ∧
      (∀ c (a b e : Local (E P C) (P.scope c)), a ∈ C.word.induced.rel c →
        b ∈ C.word.induced.rel c → e ∈ C.word.induced.rel c →
        C.word.induced.rel c (fun i => m i.1 (a i) (b i) (e i))) ∧
      (∀ x, m x = word (compressed P L C x) (n.factorial - 1)) := by
  let C := Coh.chooseCore P
  let m x := word (compressed P L C x) (n.factorial - 1)
  have laws x := wordLaws (compressed P L C x)
    ((Nat.card_le_card_of_injective (Subtype.val : E P C x → D x) Subtype.val_injective).trans (hn x))
    (compressedIdem P L C x) (fun a b => (sideBijective P L C poly through x a b).1)
  exact ⟨C,m,⟨C.transfer F⟩,fun x => (laws x).1,fun x => (laws x).2,
    termPreserves C.word.induced (compressed P L C) (compressedPreserves P L C poly) (n.factorial - 1),fun _ => rfl⟩
end
end Question13.Retraction
