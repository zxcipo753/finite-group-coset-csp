import CentralMinor
import DefectBridge

/-! A full-trace bridge for a special WNU has a congruence as its saturated
left projection. Neither an upper congruence nor a Mal'tsev operation on the
whole algebra is assumed. The identities of the WNU minor are needed only
along pairs in the projection. -/
namespace Question13.Descent
open Special Relational Coh
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A} {δ : Congruence w}

namespace FullTrace
variable (T : FullTrace w δ)

private theorem anchorRefl (a : A) : T.anchor a a := ⟨a,a,T.trace a a⟩

private theorem anchorStable {u v : Fin s → A} (h : ∀ i, T.anchor (u i) (v i)) :
    T.anchor (w u) (w v) := by
  choose a b hab using h
  exact ⟨w a,w b,T.closed u v a b hab⟩

/-- Replace the two exceptional entries in any surrounding tuple. The witness
in the right half of the bridge is independent of the surrounding tuple. -/
private theorem exchange {a u v : A} {j : Fin s} (uv : T.anchor u v)
    (base : δ.r (w (exceptAt a u j)) (w (exceptAt a v j))) (p : Fin s → A) :
    δ.r (w (Function.update p j u)) (w (Function.update p j v)) := by
  classical
  obtain ⟨c,d,h⟩ := uv
  have lift (q : Fin s → A) : T.rel (w (Function.update q j u)) (w (Function.update q j v))
      (w (exceptAt a c j)) (w (exceptAt a d j)) := by
    apply T.closed
    intro t
    by_cases e : t = j
    · subst t; simpa [exceptAt] using h
    · simpa [exceptAt,Function.update_apply,e] using T.trace (q t) a
  exact (T.reflects (lift p)).mpr ((T.reflects (lift (fun _ => a))).mp (by
    simpa only [except_eq] using base))

private theorem cancelException (hw : WNU w) (a : A) (i : Fin s) {u v : A}
    (uv : T.anchor u v) (base : δ.r (w (exceptAt a u i)) (w (exceptAt a v i))) : δ.r u v := by
  classical
  have atPos (j : Fin s) : δ.r (w (exceptAt a u j)) (w (exceptAt a v j)) := by
    simp only [except_eq] at base ⊢
    rwa [hw.2.2 a u j i, hw.2.2 a v j i]
  let hybrid (S : Finset (Fin s)) (j : Fin s) := if j ∈ S then v else u
  have walk (S : Finset (Fin s)) : δ.r u (w (hybrid S)) := by
    induction S using Finset.induction_on with
    | empty => simp [hybrid,hw.2.1 u]
    | @insert j S hj ih =>
      have pre : Function.update (hybrid S) j u = hybrid S := by
        funext z
        by_cases e : z = j
        · subst z; simp [hybrid,hj]
        · simp [Function.update_of_ne e]
      have post : Function.update (hybrid S) j v = hybrid (insert j S) := by
        funext z
        by_cases e : z = j
        · subst z; simp [hybrid]
        · simp [hybrid,e]
      exact δ.trans ih (by simpa only [pre,post] using T.exchange uv (atPos j) (hybrid S))
  simpa [hybrid,hw.2.1 v] using walk Finset.univ

private theorem edgeExceptions (hw : WNU w) (sp : IsSpecial w) {a b : A}
    (ab : T.anchor a b) (i : Fin s) :
    δ.r (w (exceptAt a b i)) b ∧ δ.r (w (exceptAt b a i)) a := by
  have left : T.anchor (w (exceptAt a b i)) (w (fun _ => b)) := by
    apply T.anchorStable
    intro j
    by_cases e : j = i
    · subst j; simpa [exceptAt] using T.anchorRefl b
    · simpa [exceptAt,Function.update_apply,e] using ab
  have right : T.anchor (w (fun _ => a)) (w (exceptAt b a i)) := by
    apply T.anchorStable
    intro j
    by_cases e : j = i
    · subst j; simpa [exceptAt] using T.anchorRefl a
    · simpa [exceptAt,Function.update_apply,e] using ab
  rw [hw.2.1 b] at left
  rw [hw.2.1 a] at right
  constructor
  · exact T.cancelException hw a i left (by rw [sp a b i])
  · exact δ.symm (T.cancelException hw b i right (by rw [sp b a i]))

/-- The saturated projection is already transitive. The minor acts as a
Mal'tsev operation modulo the fork along each individual anchored edge. -/
def specialAnchor (hw : WNU w) (sp : IsSpecial w)
    (saturated : ∀ {a b c d}, T.anchor a b → δ.r a c → δ.r b d → T.anchor c d) :
    Congruence w where
  r := T.anchor
  stable := T.anchorStable
  iseqv := by
    let i : Fin s := ⟨0,by have := hw.1; omega⟩
    let j : Fin s := ⟨1,by have := hw.1; omega⟩
    have ne : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have first (a b : A) : triple i j a b b = exceptAt b a i := by
      funext t; simp [triple,exceptAt,Function.update_apply]
    have last (a b : A) : triple i j a a b = exceptAt a b j := by
      funext t
      by_cases e : t = i
      · subst t; simp [triple,exceptAt,ne]
      · simp [triple,exceptAt,Function.update_apply,e]
    have op {a b c d e f : A} (h₁ : T.anchor a b) (h₂ : T.anchor c d) (h₃ : T.anchor e f) :
        T.anchor (w (triple i j a c e)) (w (triple i j b d f)) := by
      apply T.anchorStable
      intro t
      unfold triple
      split_ifs <;> assumption
    refine ⟨T.anchorRefl,?_,?_⟩
    · intro a b ab
      have sq := op (T.anchorRefl b) ab (T.anchorRefl a)
      rw [first,last] at sq
      exact saturated sq (T.edgeExceptions hw sp ab i).1 (T.edgeExceptions hw sp ab j).2
    · intro a b c ab bc
      have sq := op ab (T.anchorRefl b) bc
      rw [first,last] at sq
      exact saturated sq (T.edgeExceptions hw sp ab i).2 (T.edgeExceptions hw sp bc j).1

theorem specialAnchorCentral (hw : WNU w) (sp : IsSpecial w)
    (sat : ∀ {a b c d}, T.anchor a b → δ.r a c → δ.r b d → T.anchor c d) :
    CentralMod w (T.specialAnchor hw sp sat).toSetoid δ.toSetoid :=
  T.centralMod _ (fun h => h)

end FullTrace

/-- Only the left projection and one off-fork pair are needed for descent. -/
structure ProperTrace (w : (Fin s → A) → A) (δ : Congruence w) extends FullTrace w δ where
  saturated : ∀ {a b c d}, toFullTrace.anchor a b → δ.r a c → δ.r b d → toFullTrace.anchor c d
  proper : ∃ a b, toFullTrace.anchor a b ∧ ¬ δ.r a b

theorem ProperTrace.largerCentral (B : ProperTrace w δ) (hw : WNU w) (sp : IsSpecial w) :
    ∃ ν : Congruence w, δ.toSetoid < ν.toSetoid ∧ CentralMod w ν.toSetoid δ.toSetoid := by
  let T := B.toFullTrace
  let ν := T.specialAnchor hw sp B.saturated
  refine ⟨ν,lt_of_le_not_ge ?_ ?_,T.specialAnchorCentral hw sp B.saturated⟩
  · intro a b ab
    exact B.saturated (T.anchorRefl a) (δ.refl a) ab
  · intro le
    obtain ⟨a,b,h,ne⟩ := B.proper
    exact ne (le (show ν.r a b from h))

namespace DefectTable
variable (L : DefectTable w δ)

private theorem leftSaturated {a b c d : A} (h : L.shared.anchor a b) (ac : δ.r a c)
    (bd : δ.r b d) : L.shared.anchor c d := by
  obtain ⟨u,v,t⟩ := h
  exact ⟨u,v,L.shared_saturated t ac bd (δ.refl u) (δ.refl v)⟩

/-- A single nonzero defect suffices. No theorem identifying the projection
with an upper cover in a congruence lattice is needed. -/
def properTrace (proper : ∃ a b, L.support a b ∧ ¬ δ.r a b) : ProperTrace w δ :=
  ⟨L.shared,L.leftSaturated,proper.elim fun a ⟨b,h,ne⟩ => ⟨a,b,L.support_anchor h,ne⟩⟩

theorem largerCentral (hw : WNU w) (sp : IsSpecial w)
    (proper : ∃ a b, L.support a b ∧ ¬ δ.r a b) :
    ∃ ν : Congruence w, δ.toSetoid < ν.toSetoid ∧ CentralMod w ν.toSetoid δ.toSetoid :=
  (L.properTrace proper).largerCentral hw sp
end DefectTable
end
end Question13.Descent
