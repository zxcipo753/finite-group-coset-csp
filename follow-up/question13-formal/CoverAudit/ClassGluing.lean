import CoverAudit.TreeAttachment
import CoverAudit.TrialWeakening

/-! Simultaneous assembly of expanded instances over one congruence
class. A fresh copy of the distinguished sort records the common class.
Universal restriction trees then give the greatest one-consistent trial
on every part of the assembled instance. -/
namespace Question13.Geometry.ClassGluing
open Coh Descent TreeReduction
noncomputable section
variable {X I : Type} {D : X → Type} {Y : I → Type} {s : ℕ} {P : Instance X D}

abbrev Vertex (Y : I → Type) := Option (Sigma Y)
def owner (z : X) (p : (i : I) → Y i → X) : Vertex Y → X
  | none => z
  | some ⟨i,y⟩ => p i y

private def move {x z : X} (h : x = z) (a : D x) : D z := h ▸ a
private theorem moveSection (f : Assign D) {x z : X} (h : x = z) :
    move h (f x) = f z := by cases h; rfl
private theorem moveOperation {K : Type} (w : Operation D K) {x z : X} (h : x = z)
    (a : K → D x) : move h (w x a) = w z (fun k => move h (a k)) := by cases h; rfl

abbrev RootCopy (z : X) (p : (i : I) → Y i → X) := {v : Sigma Y // p v.1 v.2 = z}
variable (z : X) (p : (i : I) → Y i → X) (J : (i : I) → Instance (Y i) (D ∘ p i))

private def partScope (i : I) (c : (J i).C) : Finset (Vertex Y) := by
  classical exact ((J i).scope c).image (fun y => some ⟨i,y⟩)
private def port (i : I) (c : (J i).C) (j : (J i).scope c) : partScope p J i c := by
  classical exact ⟨some ⟨i,j.1⟩,Finset.mem_image.mpr ⟨j.1,j.2,rfl⟩⟩
private theorem allPorts (i : I) (c : (J i).C) : Function.Surjective (port p J i c) := by
  classical
  intro u
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp u.2
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩
private def keyScope (v : Sigma Y) : Finset (Vertex Y) := by classical exact {none,some v}
private def keySlot (v : Sigma Y) : keyScope v := ⟨none,by classical simp [keyScope]⟩
private def copySlot (v : Sigma Y) : keyScope v := ⟨some v,by classical simp [keyScope]⟩

def assemble [Finite I] [∀ i, Finite (Y i)] (ρ : Setoid (D z)) : Instance (Vertex Y) (D ∘ owner z p) where
  C := ((i : I) × (J i).C) ⊕ RootCopy z p
  finiteC := by classical exact inferInstance
  scope
    | .inl ⟨i,c⟩ => partScope p J i c
    | .inr v => keyScope v.1
  rel
    | .inl ⟨i,c⟩ => {t | (fun j => t (port p J i c j)) ∈ (J i).rel c}
    | .inr v => {t | ρ.r (t (keySlot v.1)) (move v.2 (t (copySlot v.1)))}

variable [Finite I] [∀ i, Finite (Y i)]

theorem expanded (ρ : Setoid (D z)) (exp : ∀ i, ExpandedAtoms P (p i) (J i)) :
    ExpandedAtoms P (owner z p) (assemble z p J ρ) := by
  rintro (⟨i,c⟩ | ⟨v,hv⟩)
  · rcases exp i c with ⟨same,diag⟩ | ⟨d,inc,takes⟩
    · refine Or.inl ⟨?_,fun f => diag f⟩
      intro u v
      obtain ⟨u,rfl⟩ := allPorts p J i c u
      obtain ⟨v,rfl⟩ := allPorts p J i c v
      exact same u v
    · have incl (k : partScope p J i c) : owner z p k.1 ∈ P.scope d := by
        obtain ⟨j,rfl⟩ := allPorts p J i c k
        exact inc j
      exact Or.inr ⟨d,incl,fun t ht => takes t ht⟩
  · have eq (i : keyScope v) : owner z p i.1 = z := by
      classical
      rcases (show i.1 = none ∨ i.1 = some v by simpa [keyScope] using i.2) with a | a
      · exact a ▸ rfl
      · exact a ▸ hv
    refine Or.inl ⟨fun i j => (eq i).trans (eq j).symm,fun f => ?_⟩
    change ρ.r (f z) (move hv (f (p v.1 v.2)))
    rw [moveSection]

theorem preserves {w : Operation D (Fin s)} (ρ : Congruence (w z))
    (poly : ∀ i, Preserves (J i) (fun y => w (p i y))) :
    Preserves (assemble z p J ρ.toSetoid) (fun v => w (owner z p v)) := by
  rintro (⟨i,c⟩ | v) a ha
  · exact poly i c (fun n j => a n (port p J i c j)) ha
  · change ρ.r (w z (fun n => a n (keySlot v.1))) (move v.2 (w _ (fun n => a n (copySlot v.1))))
    let left : Fin s → D z := fun n => a n (keySlot v.1)
    let right : Fin s → D (p v.1.1 v.1.2) := fun n => a n (copySlot v.1)
    have good : ρ.r (w z left) (w z (fun n => move v.2 (right n))) := ρ.stable ha
    exact (congrArg (ρ.r (w z left)) (moveOperation w v.2 right)).mpr good

/-- Restrict a trial to the congruence class of its root value. -/
def inClass (ρ : Setoid (D z)) (U : Domains D) (b : D z) : Domains D :=
  fun x => {a | a ∈ U x ∧ ∀ h : x = z, ρ.r b (move h a)}

/-- Exact projection of the assembled solution set at the extra root.
The same class is enforced in every piece and at every child of the root. -/
theorem rootProjection (ρ : Setoid (D z)) (U : Domains D) (b : D z) :
    (∃ f ∈ (assemble z p J ρ).Sol, f none = b ∧ ∀ v, f v ∈ U (owner z p v)) ↔
    b ∈ U z ∧ ∀ i, TrialSol (J i) (fun y => inClass z ρ U b (p i y)) := by
  constructor
  · rintro ⟨f,hf,rfl,inside⟩
    refine ⟨inside none,fun i => ⟨fun y => f (some ⟨i,y⟩),fun c => hf (.inl ⟨i,c⟩),
      fun y => ⟨inside (some ⟨i,y⟩),fun h => hf (.inr ⟨⟨i,y⟩,h⟩)⟩⟩⟩
  · rintro ⟨hb,alive⟩
    choose a sol legal using alive
    let f : (v : Vertex Y) → D (owner z p v)
      | none => b
      | some ⟨i,y⟩ => a i y
    refine ⟨f,?_,rfl,?_⟩
    · rintro (⟨i,c⟩ | ⟨⟨i,y⟩,eq⟩)
      · exact sol i c
      · exact (legal i y).2 eq
    · rintro (_ | ⟨i,y⟩)
      · exact hb
      · exact (legal i y).1

/-- A single finite compatible expansion realizes the intersection of
all the trial solution sets after one-consistency. The equivalence holds
for every outer restriction and each prescribed representative. -/
theorem assembleHulls [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    {w : Operation D (Fin s)} (ρ : Congruence (w z)) (poly : Preserves P w)
    (exp : ∀ i, ExpandedAtoms P (p i) (J i)) (parts : ∀ i, Preserves (J i) (fun y => w (p i y))) :
    ∃ (V : Type) (_ : Finite V) (parent : V → X) (G : Instance V (D ∘ parent))
      (root : V) (atRoot : parent root = z),
      ExpandedAtoms P parent G ∧ Preserves G (fun v => w (parent v)) ∧
      ∀ U b, (∃ f ∈ G.Sol, move atRoot (f root) = b ∧ ∀ v, f v ∈ U (parent v)) ↔
        b ∈ U z ∧ ∀ i, TrialSol (J i) (fun y => Hull P (inClass z ρ.toSetoid U b) (p i y)) := by
  choose T hT using fun i => attachUniversalTrees P (p i) (J i) (exp i)
  let Q (i : I) (y : Y i) := Query.compile (T i y)
  let S (i : I) := Attachment.instanceOf (Q i) (J i)
  let f (i : I) := Attachment.parent (Q i)
  let fin (i : I) : Finite (Attachment.Vertex (Q i)) := (hT i).1
  let root : Vertex (fun i => Attachment.Vertex (Q i)) := none
  refine ⟨_,inferInstance,owner z f,assemble z f S ρ.toSetoid,root,rfl,
    expanded z f S _ (fun i => (hT i).2.1),
    preserves z f S ρ (fun i => Attachment.preserves (Q i) (J i) w poly (parts i)),?_⟩
  intro U b
  apply (rootProjection z f S ρ.toSetoid U b).trans
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  let R := inClass z ρ.toSetoid U b
  constructor
  · rintro ⟨v,hv,inR⟩
    let old (y : Y i) := v (Attachment.base (Q i) y)
    have h := ((hT i).2.2 R old).mpr ⟨v,hv,fun _ => rfl,inR⟩
    exact ⟨old,h.1,h.2⟩
  · rintro ⟨a,ha,inR⟩
    obtain ⟨v,hv,_,inside⟩ := ((hT i).2.2 R a).mp ⟨ha,inR⟩
    exact ⟨v,hv,inside⟩
end
end Question13.Geometry.ClassGluing
