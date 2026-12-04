import CentralTransporters

/-! One minimum word acts on the global quotient solution set. Its
coordinate permutations depend only on the label at that coordinate. -/
namespace Question13
namespace MinimumImage
noncomputable section
open CentralTransporters

structure System (X : Type) (Q : X → Type) where
  Ω : Type
  [finite : Finite Ω]
  read : Ω → (x : X) → Q x
  m : Ω → Ω → Ω → Ω
  localM : (x : X) → Q x → Q x → Q x → Q x
  commutes : ∀ u v w x, read (m u v w) x = localM x (read u x) (read v x) (read w x)
attribute [instance] System.finite

variable {X : Type} {Q : X → Type} (S : System X Q)
abbrev Word := List (S.Ω × S.Ω)
def projected (w : Word S) (x : X) := w.map fun ac => (S.read ac.1 x,S.read ac.2 x)

theorem word_read (w : Word S) (q : S.Ω) (x : X) :
    S.read (wordAction S.m w q) x =
      wordAction (S.localM x) (projected S w x) (S.read q x) := by
  induction w generalizing q with
  | nil => rfl
  | cons ac w ih => simp [wordAction, projected, ih, S.commutes]

theorem word_append (w t : Word S) (q : S.Ω) :
    wordAction S.m (w ++ t) q = wordAction S.m t (wordAction S.m w q) := by
  induction w generalizing q with
  | nil => rfl
  | cons ac w ih => exact ih _

def rank (w : Word S) : ℕ := by
  classical
  letI := Fintype.ofFinite S.Ω
  exact (imageSet (wordAction S.m w)).card

structure CoreWord where
  word : Word S
  minimal : ∀ t, rank S word ≤ rank S t
  anchor : S.Ω
  inImage : anchor ∈ Set.range (wordAction S.m word)

def chooseCore [Nonempty S.Ω] : CoreWord S := by
  classical
  letI := Fintype.ofFinite S.Ω
  have h := hasMinimumWord (wordAction S.m : Word S → S.Ω → S.Ω)
  let w := Classical.choose h
  let v := wordAction S.m w (Classical.arbitrary S.Ω)
  exact ⟨w,Classical.choose_spec h,v,⟨_,rfl⟩⟩

namespace CoreWord
variable {S} (M : CoreWord S)
abbrev Core := Set.range (wordAction S.m M.word)
abbrev Unary (x : X) := Set.range (fun u : M.Core => S.read u.1 x)
def coordinate (u : M.Core) (x : X) : M.Unary x := ⟨S.read u.1 x,u,rfl⟩
def reference : M.Core := ⟨M.anchor,M.inImage⟩
def j := wordAction S.m M.word M.anchor

def move (q : S.Ω) (u : M.Core) : M.Core :=
  ⟨wordAction S.m M.word (S.m u.1 M.j q),_,rfl⟩

theorem onto (q : S.Ω) : Function.Surjective (M.move q) := by
  classical
  letI := Fintype.ofFinite S.Ω
  let e := wordAction S.m M.word
  let f := fun u => S.m u M.j q
  have low : (imageSet e).card ≤ (imageSet (fun u => e (f (e u)))).card := by
    have eq : wordAction S.m (M.word ++ [(M.j,q)] ++ M.word) = fun u => e (f (e u)) := by
      funext u
      simp [word_append,wordAction,e,f]
    simpa only [rank,eq] using M.minimal (M.word ++ [(M.j,q)] ++ M.word)
  have eq := sandwich_image e f low
  intro u
  obtain ⟨v,hv⟩ := u.2
  have hu : u.1 ∈ imageSet e := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩
  rw [← eq] at hu
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hu
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hw
  exact ⟨⟨w,z,hz⟩,Subtype.ext he⟩

def raw (x : X) (q u : Q x) : Q x :=
  wordAction (S.localM x) (projected S M.word x) (S.localM x u (S.read M.j x) q)

theorem read_move (q : S.Ω) (u : M.Core) (x : X) :
    S.read (M.move q u).1 x = M.raw x (S.read q x) (S.read u.1 x) := by
  unfold move raw
  rw [word_read,S.commutes]

def unaryMap (q : S.Ω) (x : X) (u : M.Unary x) : M.Unary x := by
  refine ⟨M.raw x (S.read q x) u.1,?_⟩
  obtain ⟨v,hv⟩ := u.2
  exact ⟨M.move q v, (M.read_move q v x).trans (congrArg (M.raw x (S.read q x)) hv)⟩

theorem unaryMap_coord (q : S.Ω) (x : X) (u : M.Core) :
    M.unaryMap q x (M.coordinate u x) = M.coordinate (M.move q u) x :=
  Subtype.ext (M.read_move q u x).symm

def unaryEquiv (q : S.Ω) (x : X) : Equiv.Perm (M.Unary x) := by
  classical
  have cover : Function.Surjective (fun u : M.Core => M.coordinate u x) := by
    intro a
    obtain ⟨u,e⟩ := a.2
    exact ⟨u,Subtype.ext e⟩
  letI : Finite (M.Unary x) := Finite.of_surjective _ cover
  exact Equiv.ofBijective (M.unaryMap q x) (coordinate_bijective
    (fun u : M.Core => M.coordinate u x) (M.move q) (M.unaryMap q x) cover (M.onto q)
    (fun u => (M.unaryMap_coord q x u).symm))

/-- A total map can be used on all assignment tables. The default case
never occurs on a retained unary section with true quotient support. -/
def perm (x : X) (a : Q x) : Equiv.Perm (M.Unary x) := by
  classical
  exact if h : ∃ q : S.Ω, S.read q x = a then M.unaryEquiv h.choose x else Equiv.refl _

theorem perm_value (q : S.Ω) (x : X) (u : M.Unary x) :
    (M.perm x (S.read q x) u).1 = M.raw x (S.read q x) u.1 := by
  classical
  have h : ∃ v : S.Ω, S.read v x = S.read q x := ⟨q,rfl⟩
  rw [perm,dif_pos h]
  exact congrArg (fun a => M.raw x a u.1) h.choose_spec

theorem perm_coord (q : S.Ω) (x : X) (u : M.Core) :
    M.perm x (S.read q x) (M.coordinate u x) = M.coordinate (M.move q u) x := by
  apply Subtype.ext
  exact (M.perm_value q x _).trans (M.read_move q u x).symm

def support (T : Finset X) : Set (∀ i : T, M.Unary i.1) :=
  Set.range (fun u : M.Core => fun i : T => M.coordinate u i.1)

theorem support_perm (q : S.Ω) (T : Finset X) (a : ∀ i : T, M.Unary i.1) :
    (fun i : T => M.perm i.1 (S.read q i.1) (a i)) ∈ M.support T ↔ a ∈ M.support T := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := M.onto q u
    refine ⟨v,funext fun i => (M.perm i.1 (S.read q i.1)).injective ?_⟩
    exact (M.perm_coord q _ v).trans (congrFun hu i)
  · rintro ⟨u,rfl⟩
    exact ⟨M.move q u,funext fun i => (M.perm_coord q _ u).symm⟩
end CoreWord
end
end MinimumImage
end Question13
