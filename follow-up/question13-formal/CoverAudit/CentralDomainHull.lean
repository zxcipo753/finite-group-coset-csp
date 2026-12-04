import CoverAudit.TernaryCenterTerm
import CoverAudit.TerminalUnaryTrials

/-! On a cycle-consistent instance the full-domain hull of a central
root is itself central at each sort. At nested domains the same proof
applies whenever the restricted instance is cycle-consistent. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles TreeReduction.PairTrials
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D}
  {w : Operation D (Fin s)} {x z : X}

private theorem markedProfile {B : Set (D z)} (T : Tree P x) (a : D x)
    (h : Realizes (rootBox z B) T a) :
    ∃ f : Marks z T → D z, Profile z T a f ∧ ∀ i, f i ∈ B := by
  induction T with
  | leaf y => exact ⟨fun i => i.down ▸ a,fun _ => rfl,fun i => h i.down⟩
  | glue L R l r =>
    obtain ⟨f,hf,wf⟩ := l a h.1
    obtain ⟨g,hg,wg⟩ := r a h.2
    exact ⟨Sum.elim f g,⟨hf,hg⟩,fun i => by cases i with | inl i => exact wf i | inr j => exact wg j⟩
  | atom c i branches ih =>
    obtain ⟨t,ht,eq,ok⟩ := h
    choose f hf bounds using fun j => ih j (t j) (ok j)
    exact ⟨fun p => f p.1 p.2,⟨t,ht,eq,hf⟩,fun p => bounds p.1 p.2⟩

theorem separatedHull [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) {B : Set (D z)} (sep : Separated (w z) B Set.univ) (x : X) :
    Separated (w x) (Hull P (rootBox z B) x) Set.univ := by
  classical
  obtain ⟨T,exactT⟩ := uniformTree (P := P) (fun _ : Unit => rootBox z B) x
  let E := D x × (Marks z T → D z)
  let op (a : Fin s → E) : E := (w x (fun j => (a j).1),fun i => w z (fun j => (a j).2 i))
  let R : Set E := {p | Profile z T p.1 p.2}
  let S : Set E := {p | p ∈ R ∧ ∀ i, p.2 i ∈ B}
  have closed : Closed op R := fun a h => profileMix w poly T _ _ h
  have idem (e : E) : op (fun _ => e) = e := Prod.ext ((hw x).2.1 _) (funext fun _ => (hw z).2.1 _)
  have axes : Separated op S R := by
    intro e he off
    obtain ⟨i,missing⟩ := Classical.not_forall.mp (show ¬ ∀ i, e.2 i ∈ B from fun all => off ⟨he,all⟩)
    obtain ⟨L,mix,cross,no⟩ := sep (e.2 i) trivial missing
    exact ⟨fun p q => L (p.2 i) (q.2 i),fun a b edge => mix _ _ edge,fun c hc => cross _ (hc.2 i),no⟩
  have pushed := separatedImage (v := w x) idem Prod.fst (fun _ => rfl) (fun _ h => (show _ ∈ S from h).1)
    closed axes
  have big : Prod.fst '' R = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨f,hf⟩ := PairTrials.free (z := z) sd T a
    exact ⟨(a,f),hf,rfl⟩
  have small : Prod.fst '' S = Hull P (rootBox z B) x := by
    ext a
    constructor
    · rintro ⟨⟨a,f⟩,⟨fits,inside⟩,rfl⟩
      exact (exactT () a).mp (profileRealizes T fits inside)
    · intro ha
      obtain ⟨f,fit,all⟩ := markedProfile T a ((exactT () a).mpr ha)
      exact ⟨(a,f),⟨fit,all⟩,rfl⟩
  simpa only [big,small] using pushed

theorem centralHull [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P) {B : Set (D z)}
    (ne : B.Nonempty) (closed : Closed (w z) B) (sep : Separated (w z) B Set.univ)
    (absorbs : ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w z) t B Set.univ) :
    let H := Hull P (rootBox z B)
    H ≤ rootBox z B ∧ (∀ x, (H x).Nonempty) ∧ OneConsistent P H ∧ ∀ x, UnaryStep (w x) Set.univ (H x) := by
  obtain ⟨t,term⟩ := ternaryCenterTerm (U := Set.univ) (hw z) (fun _ _ => trivial)
    closed (Set.subset_univ _) sep absorbs
  obtain ⟨le,one,live,repair⟩ := ternaryHull sd cc poly inh B ne t term
  have closedH : ClosedBox w (Hull P (rootBox z B)) := by
    apply ClassGluing.hullMix poly (U := fun _ => rootBox z B)
    intro y v hv eq
    subst y
    exact closed _ (fun i => hv i rfl)
  exact ⟨le,live,one,fun x => ⟨Set.subset_univ _,closedH x,
    Or.inr ⟨⟨3,t,repair x⟩,separatedHull hw poly sd sep x⟩⟩⟩

/-- On the original full domains the terminal condition excludes every
proper nonempty unary cut, including centers with any absorbing arity. -/
theorem fullTerminalFree [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (terminal : ∀ V, ¬ Admissible P w (fun _ => Set.univ) V) (z : X) : Free (w z) Set.univ := by
  classical
  intro B ne cut
  by_contra neq
  have proper := (Set.subset_univ B).ssubset_of_ne neq
  rcases cut.kind with ⟨t,term⟩ | ⟨absorb,sep⟩
  · have oc : OneConsistent P (fun _ => Set.univ) := by
      intro c i a _
      obtain ⟨u,hu,eq⟩ := sd c i a
      exact ⟨u,hu,eq,fun _ => trivial⟩
    obtain ⟨V,lt,live,one,each,_⟩ := binaryTrialCut poly (U := fun _ => Set.univ) (fun _ _ _ => trivial)
      (fun x => ⟨Classical.choice (inh x),trivial⟩) oc ⟨z,B,proper,ne,cut.closed,t,term⟩
    exact terminal V ⟨lt,live,one,each⟩
  · obtain ⟨le,live,one,each⟩ := centralHull inh hw poly sd cc ne cut.closed sep absorb
    let V := Hull P (rootBox z B)
    have smaller : V z ⊂ Set.univ := lt_of_le_of_lt (show V z ⊆ B from fun _ h => le z h rfl) proper
    exact terminal V ⟨strictSize (fun x => (each x).le) z smaller,live,one,each⟩

end
end Question13.Geometry.LinearDescent.Fibres

