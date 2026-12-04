import CoverIncidences

/-! The precise direction of centralization used by the noncentral
descent follows from a full trace once a suitable congruence sits in
the left anchor. All right-hand comparisons use the same pair at both rows. -/
namespace Question13.Descent
noncomputable section
variable {A : Type} {s : ℕ} (w : (Fin s → A) → A) (δ : Congruence w)

/-- The three properties used of a full-trace self-bridge.
The original bridge definition additionally specifies both anchors and
saturation. A producer may retain that extra information. -/
structure FullTrace where
  rel : A → A → A → A → Prop
  closed : ∀ (a b c d : Fin s → A), (∀ i, rel (a i) (b i) (c i) (d i)) →
    rel (w a) (w b) (w c) (w d)
  trace : ∀ a b, rel a a b b
  reflects : ∀ {a b c d}, rel a b c d → (δ.r a b ↔ δ.r c d)

namespace FullTrace
variable {w δ} (T : FullTrace w δ)
def anchor (a b : A) : Prop := ∃ u v, T.rel a b u v

/-- An arbitrary term matrix with columns in the left anchor has a common
right comparison for its two rows. -/
theorem centralMod (ν : Congruence w) (incl : ∀ {a b}, ν.r a b → T.anchor a b) :
    CentralMod w ν.toSetoid δ.toSetoid := by
  intro a b c d sq top
  have lift : ∃ u v, T.rel a b u v ∧ T.rel c d u v := by
    clear top
    induction sq with
    | row x y => exact ⟨x,x,T.trace x x,T.trace y x⟩
    | col h => obtain ⟨u,v,ok⟩ := incl h; exact ⟨u,v,ok,ok⟩
    | @op a b c d _ ih =>
        choose u v top bot using ih
        exact ⟨w u,w v,T.closed a b u v top,T.closed c d u v bot⟩
  obtain ⟨u,v,l,r⟩ := lift
  exact (T.reflects r).mpr ((T.reflects l).mp top)

/-- For a Mal'tsev-compatible anchor, reflexivity and closure already make
the left anchor a congruence. -/
def anchorCongruence (m : A → A → A → A) (left : ∀ a b, m a a b = b)
    (right : ∀ a b, m a b b = a)
    (hm : ∀ {a b c d e f}, T.anchor a b → T.anchor c d → T.anchor e f →
      T.anchor (m a c e) (m b d f)) : Congruence w where
  r := T.anchor
  iseqv := by
    have refl (a : A) : T.anchor a a := ⟨a,a,T.trace a a⟩
    refine ⟨refl,?_,?_⟩
    · intro a b h
      simpa only [left,right] using hm (refl b) h (refl a)
    · intro a b c ab bc
      simpa only [left,right] using hm ab (refl b) bc
  stable := by
    intro a b h
    choose u v eq using h
    exact ⟨w u,w v,T.closed a b u v eq⟩

theorem containsNoncentral (θ ν : Congruence w) (mono : Monolith θ)
    (nc : ¬ CentralMod w θ.toSetoid ⊥) (larger : δ.toSetoid < ν.toSetoid)
    (incl : ∀ {a b}, ν.r a b → T.anchor a b) : θ.toSetoid ≤ δ.toSetoid :=
  noncentralMonolith θ δ ν mono nc larger (T.centralMod ν incl)
end FullTrace

open Coh
variable {X Y : Type} {D : X → Type} (ops : ∀ x, (Fin s → D x) → D x)
variable (P : Instance X D) (p : Y → X) (J : Instance Y (fun y => D (p y))) [DecidableEq Y]

/-- Concrete bridge data for each rectangular incidence. The upper relation
must be a genuine congruence strictly above the fork and contained in the anchor. -/
def BridgeIncidences : Prop := ∀ c : J.C,
  (∀ a : (x : X) → D x, proj (J.scope c) (fun y => a (p y)) ∈ J.rel c) ∨
  ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
    (∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c) ∧
    ∀ i : J.scope c, Rectangular (J.rel c) i ∧
      ∃ δ ν : Congruence (ops (p i.1)), ∃ T : FullTrace _ δ,
        δ.toSetoid < ν.toSetoid ∧ (∀ {a b}, ν.r a b → T.anchor a b) ∧
        ∀ a b, δ.r a b ↔ Fork (J.rel c) i a b

theorem incidencesOfBridges (h : BridgeIncidences ops P p J) : Incidences ops P p J := by
  intro c
  rcases h c with diag | ⟨d,inc,weak,atScope⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,weak,?_⟩
    intro i
    obtain ⟨rect,δ,ν,T,lt,sub,fork⟩ := atScope i
    exact ⟨rect,δ,ν,lt,T.centralMod ν sub,fork⟩

end
end Question13.Descent
