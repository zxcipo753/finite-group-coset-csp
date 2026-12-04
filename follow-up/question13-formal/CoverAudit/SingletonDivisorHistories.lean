import CoverAudit.PushFreeLabels

/-! The additional containment in the singleton clause of Lemma 78(d).
Both recorded histories are arbitrary, and the divisor splits its domain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem singletonRecordsDivisors [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {B T : Set A} {LB LT : List (Site w)} (p : History w B LB) (t : History w T LT)
    (hit : (B ∩ T).Nonempty) {δ : Congruence w} (d : Divides w B δ)
    (splits : ¬ (classMap δ '' B).Subsingleton) (singleton : (classMap δ '' (B ∩ T)).Subsingleton) :
    (commonCong (historyCong LB) (historyCong LT)).toSetoid ≤ δ.toSetoid := by
  classical
  let κ := commonCong (historyCong LB) (historyCong LT)
  by_contra none
  obtain ⟨a,ha⟩ := hit
  have initial := coverAtEnd hw p ⟨a,ha.1⟩ κ δ d (fun e m _ _ h => h.1 e m) none (selfIntersection hw p δ)
  obtain ⟨_,all⟩ := pushFreeLabels hw sp κ δ p.strong t (fun e m _ _ h => h.2 e m) ⟨a,ha⟩ d.free initial
  apply splits
  intro x hx y hy
  obtain ⟨b,hb,_,ex⟩ := all x hx
  obtain ⟨c,hc,_,ey⟩ := all y hy
  exact singleton ⟨b,hb,ex⟩ ⟨c,hc,ey⟩

end
end Question13.Geometry.LinearDescent.Fibres

