import BridgeTrace

/-! The label relation in Zhuk's definition of a perfect linear congruence
gives a full-trace self-bridge by pairing two entries with the same label.
The label algebra is arbitrary here. Only its distinguished element matters. -/
namespace Question13.Descent
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A} {δ : Congruence w}

structure DefectTable {A : Type} {s : ℕ} (w : (Fin s → A) → A) (δ : Congruence w) where
  K : Type
  op : (Fin s → K) → K
  zero : K
  cell : A → A → K → Prop
  closed : ∀ (a b : Fin s → A) (k : Fin s → K), (∀ i, cell (a i) (b i) (k i)) →
    cell (w a) (w b) (op k)
  diagonal : ∀ a, ∃ k, cell a a k
  atZero : ∀ {a b k}, cell a b k → (δ.r a b ↔ k = zero)

namespace DefectTable
variable (L : DefectTable w δ)

/-- Saturation by the incidence congruence, in both original coordinates. -/
def cellMod (a b : A) (k : L.K) : Prop :=
  ∃ u v, δ.r a u ∧ δ.r b v ∧ L.cell u v k

def support (a b : A) : Prop := ∃ k, L.cell a b k

theorem cellMod_zero {a b k} (h : L.cellMod a b k) : δ.r a b ↔ k = L.zero := by
  obtain ⟨u,v,au,bv,h⟩ := h
  exact Iff.trans ⟨fun ab => δ.trans (δ.symm au) (δ.trans ab bv),
    fun uv => δ.trans au (δ.trans uv (δ.symm bv))⟩ (L.atZero h)

theorem cellMod_closed (a b : Fin s → A) (k : Fin s → L.K)
    (h : ∀ i, L.cellMod (a i) (b i) (k i)) : L.cellMod (w a) (w b) (L.op k) := by
  choose u v au bv legal using h
  exact ⟨w u,w v,δ.stable au,δ.stable bv,L.closed u v k legal⟩

theorem cellMod_change {a b u v k} (h : L.cellMod a b k) (au : δ.r a u) (bv : δ.r b v) :
    L.cellMod u v k := by
  obtain ⟨i,j,ai,bj,legal⟩ := h
  exact ⟨i,j,δ.trans (δ.symm au) ai,δ.trans (δ.symm bv) bj,legal⟩

theorem diagonal_zero (a : A) : L.cellMod a a L.zero := by
  obtain ⟨k,h⟩ := L.diagonal a
  exact ⟨a,a,δ.refl a,δ.refl a,(L.atZero h).mp (δ.refl a) ▸ h⟩

def shared : FullTrace w δ where
  rel a b c d := ∃ k, L.cellMod a b k ∧ L.cellMod c d k
  closed := by
    intro a b c d h
    choose k left right using h
    exact ⟨L.op k,L.cellMod_closed a b k left,L.cellMod_closed c d k right⟩
  trace a b := ⟨L.zero,L.diagonal_zero a,L.diagonal_zero b⟩
  reflects := by
    rintro a b c d ⟨k,h,g⟩
    exact (L.cellMod_zero h).trans (L.cellMod_zero g).symm

theorem shared_saturated {a b c d a' b' c' d'} (h : L.shared.rel a b c d)
    (ha : δ.r a a') (hb : δ.r b b') (hc : δ.r c c') (hd : δ.r d d') :
    L.shared.rel a' b' c' d' := by
  obtain ⟨k,u,v⟩ := h
  exact ⟨k,L.cellMod_change u ha hb,L.cellMod_change v hc hd⟩

theorem support_anchor {a b} (h : L.support a b) : L.shared.anchor a b := by
  obtain ⟨k,h⟩ := h
  have p : L.cellMod a b k := ⟨a,b,δ.refl a,δ.refl b,h⟩
  exact ⟨a,b,k,p,p⟩

/-- If the projection is already stable, both anchors are exactly that projection. -/
theorem exact_anchors (stable : ∀ {a b u v}, δ.r a u → δ.r b v →
    L.support u v → L.support a b) (a b : A) :
    (L.shared.anchor a b ↔ L.support a b) ∧
    ((∃ u v, L.shared.rel u v a b) ↔ L.support a b) := by
  have read {k} (h : L.cellMod a b k) : L.support a b := by
    obtain ⟨u,v,au,bv,p⟩ := h
    exact stable au bv ⟨k,p⟩
  constructor
  · exact ⟨fun ⟨_,_,_,p,_⟩ => read p,L.support_anchor⟩
  · refine ⟨fun ⟨_,_,_,_,p⟩ => read p,?_⟩
    rintro ⟨k,h⟩
    have p : L.cellMod a b k := ⟨a,b,δ.refl a,δ.refl b,h⟩
    exact ⟨a,b,k,p,p⟩

theorem central (ν : Congruence w) (sub : ∀ {a b}, ν.r a b → L.support a b) :
    CentralMod w ν.toSetoid δ.toSetoid :=
  L.shared.centralMod ν (fun h => L.support_anchor (sub h))
end DefectTable

open Coh
variable {X Y : Type} {D : X → Type} (ops : ∀ x, (Fin s → D x) → D x)
variable (P : Instance X D) (p : Y → X) (J : Instance Y (fun y => D (p y))) [DecidableEq Y]

/-- Each ordinary child incidence carries a strictly larger congruence whose
pairs occur in the compatible label relation. -/
def LabelIncidences : Prop := ∀ c : J.C,
  (∀ a : (x : X) → D x, proj (J.scope c) (fun y => a (p y)) ∈ J.rel c) ∨
  ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
    (∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c) ∧
    ∀ i : J.scope c, Rectangular (J.rel c) i ∧
      ∃ δ ν : Congruence (ops (p i.1)), ∃ L : DefectTable _ δ,
        δ.toSetoid < ν.toSetoid ∧ (∀ {a b}, ν.r a b → L.support a b) ∧
        ∀ a b, δ.r a b ↔ Fork (J.rel c) i a b

theorem incidencesOfLabels (h : LabelIncidences ops P p J) : Incidences ops P p J := by
  intro c
  rcases h c with diag | ⟨d,inc,weak,forks⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,weak,?_⟩
    intro i
    obtain ⟨rect,δ,ν,L,lt,sub,fork⟩ := forks i
    exact ⟨rect,δ,ν,lt,L.central ν sub,fork⟩

end
end Question13.Descent
