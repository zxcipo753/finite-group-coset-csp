import CoverAudit.UnlinkedBoundary

/-! Fixed-width witness transfer for bounded portions of a component
boundary. Longer primitive projections are intentionally absent here.
The projected rows of the original instance are retained as well. -/
namespace Question13.Geometry.ForkComponents
open Coh Descent ComponentPins Relational Induction
noncomputable section
variable {X : Type} {D E : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
variable (δ : (v : Node P) → Congruence (w v.1))

abbrev Window (b : ℕ) := {p : Pieces δ × Finset X //
  Nonempty (SplitPaths (subsystem P p.1.val)) ∧ p.2.card ≤ b ∧
    ∀ x ∈ p.2, ComponentAssembly.Active P p.1.val x ∧ Shared δ x}

def windowProblem [Finite X] (f : ∀ x, D x → E x) (b : ℕ) : Instance X E where
  C := P.C ⊕ Window δ b
  scope
    | .inl c => P.scope c
    | .inr p => p.val.2
  rel
    | .inl c => point f '' P.rel c
    | .inr p => {t | ∃ g ∈ (subsystem P p.val.1.val).Sol, point f (proj p.val.2 g) = t}

theorem windowArity [Finite X] (f : ∀ x, D x → E x) {r b : ℕ} (ar : P.Arity r) :
    (windowProblem δ f b).Arity (max r b) := by
  rintro (c | p)
  · exact (ar c).trans (le_max_left _ _)
  · exact p.2.2.1.trans (le_max_right _ _)

private def restrictRows {k : ℕ} (F : Family P k) (S : Set P.C) : Family (subsystem P S) k where
  kept := F.kept
  inhabited := F.inhabited
  legal U t ht d inc := F.legal U t ht d.val inc
  up := F.up
  down := F.down
  pinned := F.pinned

/-- The image family supplies a marginally compatible integer system
at each kept quotient assignment. The input budget is max(q,b+l),
independent of the number of cycles and the size of the full boundary. -/
def windowFamily [Finite X] [DecidableEq X] [∀ x, Finite (D x)] {k l b q n r : ℕ}
    (width : Width n s r l) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (size : ∀ x, Nat.card (D x) ≤ n+1) (hr : 1 ≤ r) (rl : r ≤ l) (ar : P.Arity r)
    (full : ∀ S : Pieces δ, SolutionSubdirect (subsystem P S.val)) (f : ∀ x, D x → E x)
    (budget : max q (b+l) ≤ k) (F : Family P k) : Family (windowProblem δ f b) q := by
  let qk := (le_max_left q (b+l)).trans budget
  apply (F.lower qk).push _ (fun _ => point f) (fun _ _ _ _ => rfl)
  rintro U v hv (c | p) inc
  · exact ⟨_,F.legal ⟨U.val,U.2.trans qk⟩ v hv c inc,rfl⟩
  · let S := p.val.1
    let T := p.val.2
    have cost : T.card+l ≤ k := (Nat.add_le_add_right p.2.2.1 l).trans ((le_max_right _ _).trans budget)
    let K := restrictRows F S.val
    have support := F.down ⟨T,(Nat.le_add_right _ _).trans cost⟩ ⟨U.val,U.2.trans qk⟩ inc v hv
    have active (x : X) (h : x ∈ T) : ∃ d : (subsystem P S.val).C, x ∈ (subsystem P S.val).scope d := by
      obtain ⟨d,member,hx⟩ := (p.2.2.2 x h).1
      exact ⟨⟨d,member⟩,hx⟩
    obtain ⟨g,hg,eq⟩ := pinnedProjection (Q := subsystem P S.val) width w hw (fun d => poly d.val) size hr rl
      (fun d => ar d.val) p.2.1.some (full S) K T active cost (res inc v) support
    exact ⟨g,hg,congrArg (point f) eq⟩

theorem acceptsWindows [Finite X] [DecidableEq X] [∀ x, Finite (D x)] {k l b q n r : ℕ}
    (width : Width n s r l) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (size : ∀ x, Nat.card (D x) ≤ n+1) (hr : 1 ≤ r) (rl : r ≤ l) (ar : P.Arity r)
    (full : ∀ S : Pieces δ, SolutionSubdirect (subsystem P S.val)) (f : ∀ x, D x → E x)
    (budget : max q (b+l) ≤ k) (ok : accepts P k) : accepts (windowProblem δ f b) q := by
  obtain ⟨F⟩ := (accepts_iff _ _).mp ok
  exact (accepts_iff _ _).mpr ⟨windowFamily δ width hw poly size hr rl ar full f budget F⟩

end
end Question13.Geometry.ForkComponents
