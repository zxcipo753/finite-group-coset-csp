import MinimumImage
import PrimitiveRows
import QuotientSupport
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi

namespace Question13.Central.Encoding
noncomputable section
open Coh CentralTransporters MinimumImage

variable {X : Type} {A : X → Type} [Finite X] [∀ x, Finite (A x)]
variable (P : Instance X A) (alg : (x : X) → Algebra (A x))

abbrev QuotDom (x : X) := (alg x).Label
abbrev π (x : X) := (alg x).label
abbrev quotient := P.image (π alg)
abbrev Compatible := ∀ c, Rows.Compatible (fun i : P.scope c => alg i.1) (P.rel c)

def system (hc : Compatible P alg) : System X (QuotDom alg) where
  Ω := (quotient P alg).Sol
  finite := by
    classical
    letI : Fintype X := Fintype.ofFinite X
    letI : ∀ x, Fintype ((alg x).Label) := fun x => by
      letI : Finite ((alg x).Label) := Finite.of_surjective (π alg x) Quotient.mk_surjective
      exact Fintype.ofFinite _
    exact Finite.of_injective (Subtype.val : (quotient P alg).Sol → ∀ x, QuotDom alg x)
      Subtype.val_injective
  read u := u.1
  localM x := (alg x).labelOp
  m u v w := by
    refine ⟨fun x => (alg x).labelOp (u.1 x) (v.1 x) (w.1 x),fun c => ?_⟩
    obtain ⟨a,ha,ea⟩ := u.2 c
    obtain ⟨b,hb,eb⟩ := v.2 c
    obtain ⟨d,hd,ed⟩ := w.2 c
    refine ⟨_,hc c ha hb hd,funext fun i => ?_⟩
    apply ((alg i.1).label_m _ _ _).trans
    change (alg i.1).labelOp (point (π alg) a i) (point (π alg) b i) (point (π alg) d i) = _
    rw [ea,eb,ed]
  commutes _ _ _ _ := rfl

variable (o : (x : X) → A x) (hc : Compatible P alg)
abbrev V (x : X) := (alg x).Fiber (o x)
abbrev fibre (c : P.C) := Rows.holds (fun i : P.scope c => alg i.1)
  (fun i : P.scope c => o i.1) (P.rel c)
abbrev row (c : P.C) := Affine.row (fibre P alg o c)
abbrev offset (c : P.C) := Affine.offset (fibre P alg o c)
abbrev Ω := (system P alg hc).Ω
abbrev value (c : P.C) (q : Ω P alg hc) := offset P alg o c (proj (P.scope c) q.1)
abbrev twists (c : P.C) (u v w : Ω P alg hc) : Local (V alg o) (P.scope c) :=
  fun i => (alg i.1).twist (o i.1) (u.1 i.1) (v.1 i.1) (w.1 i.1)

omit [Finite X] [∀ x, Finite (A x)] in
theorem location (c : P.C) (s : Local A (P.scope c)) (hs : s ∈ P.rel c) :
    fibre P alg o c (point (π alg) s) (point (fun x => (alg x).coord (o x)) s) := by
  have eq : Rows.readTuple (fun i : P.scope c => alg i.1) (fun i : P.scope c => o i.1)
      (point (π alg) s) (point (fun x => (alg x).coord (o x)) s) = s :=
    funext fun i => ((alg i.1).chart (o i.1)).symm_apply_apply _
  change Rows.readTuple _ _ _ _ ∈ P.rel c
  rw [eq]
  exact hs

theorem supported (c : P.C) (q : Ω P alg hc) :
    Affine.Supported (fibre P alg o c) (proj (P.scope c) q.1) := by
  obtain ⟨s,hs,eq⟩ := q.2 c
  change point (π alg) s = proj (P.scope c) q.1 at eq
  rw [← eq]
  exact ⟨_,location P alg o c s hs⟩

theorem rowLaw (c : P.C) (u v w : Ω P alg hc) :
    value P alg o hc c ((system P alg hc).m u v w) =
      value P alg o hc c u - value P alg o hc c v + value P alg o hc c w +
        row P alg o c (twists P alg o hc c u v w) :=
  Rows.primitiveLaw (fun i : P.scope c => alg i.1) (fun i : P.scope c => o i.1)
    (P.rel c) (hc c) (supported P alg o hc c u) (supported P alg o hc c v)
    (supported P alg o hc c w)

variable (M : CoreWord (system P alg hc))
abbrev Y (x : X) := M.Unary x × V alg o x
abbrev Groups (x : X) := Equiv.Perm (Y P alg o hc M x)

def localTwist (x : X) :=
  wordTwist (alg x).labelOp ((alg x).twist (o x))
    (projected (system P alg hc) M.word x)
def correction (x : X) (q u : QuotDom alg x) : V alg o x :=
  (alg x).twist (o x) u (M.j.1 x) q +
    localTwist P alg o hc M x ((alg x).labelOp u (M.j.1 x) q) -
    localTwist P alg o hc M x (M.anchor.1 x)
def encode (x : X) (q : QuotDom alg x) (z : V alg o x) : Groups P alg o hc M x :=
  skewPerm (M.perm x q) (fun a => z + correction P alg o hc M x q a.1)

abbrev coreValue (c : P.C) (u : Local (fun x => M.Unary x) (P.scope c)) :=
  offset P alg o c (fun i => (u i).1)
def source (c : P.C) : Set (Local (Y P alg o hc M) (P.scope c)) :=
  {a | (fun i => (a i).1) ∈ M.support (P.scope c) ∧
    row P alg o c (fun i => (a i).2) =
      coreValue P alg o hc M c (fun i => (a i).1) - value P alg o hc c M.anchor}
def target (c : P.C) : Set (Local (Y P alg o hc M) (P.scope c)) :=
  {a | (fun i => (a i).1) ∈ M.support (P.scope c) ∧
    row P alg o c (fun i => (a i).2) = coreValue P alg o hc M c (fun i => (a i).1)}

theorem wordTwist_at (c : P.C) (w : Word (system P alg hc)) (u : Ω P alg hc) (i : P.scope c) :
    wordTwist (system P alg hc).m (twists P alg o hc c) w u i =
      wordTwist (alg i.1).labelOp ((alg i.1).twist (o i.1))
        (projected (system P alg hc) w i.1) (u.1 i.1) := by
  induction w generalizing u with
  | nil => rfl
  | cons ac w ih =>
    change _ + wordTwist (system P alg hc).m (twists P alg o hc c) w _ i = _ + _
    rw [ih]
    rfl

theorem encoded (c : P.C) (q : Ω P alg hc) (z : Local (V alg o) (P.scope c))
    (hz : row P alg o c z = value P alg o hc c q) :
    (Equiv.piCongrRight (fun i : P.scope c => encode P alg o hc M i.1 (q.1 i.1) (z i))) ''
        source P alg o hc M c = target P alg o hc M c := by
  let T := P.scope c
  apply encoded_transporter (fun u => u ∈ M.support T) (coreValue P alg o hc M c)
    (row P alg o c) (fun i : T => M.coordinate M.reference i.1)
    (fun i : T => M.perm i.1 (q.1 i.1)) z
    (fun i a => correction P alg o hc M i.1 (q.1 i.1) a.1)
    (value P alg o hc c q) (M.support_perm q T) hz
  rintro _ ⟨u,rfl⟩
  have eh : (fun i : T => M.perm i.1 (q.1 i.1) (M.coordinate u i.1)) =
      fun i : T => M.coordinate (M.move q u) i.1 := funext (fun i => M.perm_coord q _ u)
  rw [eh]
  have h := anchor_law (system P alg hc).m (twists P alg o hc c) (value P alg o hc c)
    (row P alg o c) (rowLaw P alg o hc c) M.word u.1 M.anchor q
  refine h.trans ?_
  apply congrArg (fun v => value P alg o hc c u.1 - value P alg o hc c M.anchor +
    value P alg o hc c q + row P alg o c v)
  funext i
  change _ + wordTwist (system P alg hc).m (twists P alg o hc c) M.word _ i -
    wordTwist (system P alg hc).m (twists P alg o hc c) M.word _ i = _
  rw [wordTwist_at,wordTwist_at]
  rfl

end
end Question13.Central.Encoding
