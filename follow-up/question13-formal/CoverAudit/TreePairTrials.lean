import CoverAudit.RootBridges
import CoverAudit.TreeReduction

/-! Record all leaf occurrences of one original sort in a restriction
tree. A prescribed value can be realized simultaneously on any pair of
these occurrences, using cycle consistency on the original instance. -/
namespace Question13.Geometry.TreeReduction.PairTrials
open Coh Paths
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {x z : X}

def Marks (z : X) : {x : X} → Tree P x → Type
  | x, .leaf _ => PLift (x = z)
  | _, .glue L R => Marks z L ⊕ Marks z R
  | _, .atom _ _ B => (j : _) × Marks z (B j)

instance (T : Tree P x) : Finite (Marks z T) := by
  induction T with
  | leaf y => exact inferInstanceAs (Finite (PLift (y = z)))
  | glue L R l r => exact inferInstanceAs (Finite (Marks z L ⊕ Marks z R))
  | atom c i B ih => exact inferInstanceAs (Finite ((j : P.scope c) × Marks z (B j)))

def Profile (z : X) : {x : X} → (T : Tree P x) → D x → (Marks z T → D z) → Prop
  | _, .leaf _, a, f => ∀ e : PLift (_ = z), f e = e.down ▸ a
  | _, .glue L R, a, f => Profile z L a (f ∘ Sum.inl) ∧ Profile z R a (f ∘ Sum.inr)
  | _, .atom c i B, a, f => ∃ t ∈ P.rel c, t i = a ∧ ∀ j, Profile z (B j) (t j) (fun v => f ⟨j,v⟩)

theorem free (sd : SubdirectAtoms P) (T : Tree P x) (a : D x) : ∃ f, Profile z T a f := by
  induction T with
  | leaf y => exact ⟨fun e => e.down ▸ a,fun _ => rfl⟩
  | glue L R l r =>
    obtain ⟨f,hf⟩ := l a
    obtain ⟨g,hg⟩ := r a
    exact ⟨Sum.elim f g,hf,hg⟩
  | atom c i B ih =>
    obtain ⟨t,ht,rfl⟩ := sd c i a
    choose f hf using fun j => ih j (t j)
    exact ⟨fun j => f j.1 j.2,t,ht,rfl,hf⟩

private theorem attach (sd : SubdirectAtoms P) {c : P.C} (i : P.scope c)
    (B : (j : P.scope c) → Tree P j.val) (t : Local D (P.scope c)) (ht : t ∈ P.rel c)
    {K : Set (P.scope c)} (g : (j : P.scope c) → j ∈ K → Marks z (B j) → D z)
    (good : ∀ j (h : j ∈ K), Profile z (B j) (t j) (g j h)) :
    ∃ f, Profile z (.atom c i B) (t i) f ∧ ∀ j (h : j ∈ K) v, f ⟨j,v⟩ = g j h v := by
  classical
  choose other fits using fun j => free (z := z) sd (B j) (t j)
  let u (j : P.scope c) := if h : j ∈ K then g j h else other j
  refine ⟨fun p => u p.1 p.2,⟨t,ht,rfl,?_⟩,fun j h v => by simp [u,h]⟩
  intro j
  by_cases h : j ∈ K
  · simpa only [u,dite_eq_left h] using good j h
  · simpa only [u,dite_eq_right h] using fits j

private theorem one (sd : SubdirectAtoms P) {c : P.C} (i k : P.scope c)
    (B : (j : P.scope c) → Tree P j.val) (t : Local D (P.scope c)) (ht : t ∈ P.rel c)
    (g : Marks z (B k) → D z) (good : Profile z (B k) (t k) g) :
    ∃ f, Profile z (.atom c i B) (t i) f ∧ ∀ v, f ⟨k,v⟩ = g v := by
  let val (j : P.scope c) (h : j ∈ ({k} : Set (P.scope c))) : Marks z (B j) → D z :=
    (show j = k from h).symm ▸ g
  obtain ⟨f,yes,hit⟩ := attach sd i B t ht val (by rintro j (rfl : j = k); exact good)
  exact ⟨f,yes,hit k rfl⟩

/-- The projection of a restriction tree onto its root and one marked
leaf contains the full relation realized by a specified original path. -/
theorem pathToMark (sd : SubdirectAtoms P) (T : Tree P x) (v : Marks z T) :
    ∃ p : Pattern P x z, ∀ a b, Paths.Realizes p a b → ∃ f, Profile z T a f ∧ f v = b := by
  induction T with
  | leaf y =>
    obtain ⟨rfl⟩ := v
    exact ⟨.nil,fun a b h => ⟨fun _ => a,fun _ => rfl,h⟩⟩
  | glue L R l r =>
    cases v with
    | inl j =>
      obtain ⟨p,path⟩ := l j
      refine ⟨p,fun a b walk => ?_⟩
      obtain ⟨f,hf,hit⟩ := path a b walk
      obtain ⟨g,hg⟩ := free sd R a
      exact ⟨Sum.elim f g,⟨hf,hg⟩,hit⟩
    | inr j =>
      obtain ⟨p,path⟩ := r j
      refine ⟨p,fun a b walk => ?_⟩
      obtain ⟨g,hg,hit⟩ := path a b walk
      obtain ⟨f,hf⟩ := free sd L a
      exact ⟨Sum.elim f g,⟨hf,hg⟩,hit⟩
  | atom c i B ih =>
    obtain ⟨k,j⟩ := v
    obtain ⟨p,path⟩ := ih k j
    let edge : Pattern P i.val k.val := .snoc .nil c i.2 k.2
    refine ⟨appendPattern edge p,fun a b walk => ?_⟩
    obtain ⟨u,⟨t,ht,e,eu⟩,next⟩ := dividePattern edge p walk
    obtain ⟨g,hg,hit⟩ := path (t k) b (eu.symm ▸ next)
    obtain ⟨f,yes,atMark⟩ := one sd i k B t ht g hg
    exact ⟨f,(show a = t i from e).symm ▸ yes,(atMark j).trans hit⟩

private theorem cross (sd : SubdirectAtoms P) (cc : ClosedPaths P) {c : P.C}
    (i j k : P.scope c) (ne : j ≠ k) (B : (h : P.scope c) → Tree P h.val)
    (v : Marks z (B j)) (u : Marks z (B k)) (b : D z) :
    ∃ a f, Profile z (.atom c i B) a f ∧ f ⟨j,v⟩ = b ∧ f ⟨k,u⟩ = b := by
  classical
  obtain ⟨p,hp⟩ := pathToMark sd (B j) v
  obtain ⟨q,hq⟩ := pathToMark sd (B k) u
  let edge : Pattern P j.val k.val := .snoc .nil c j.2 k.2
  obtain ⟨r,left,right⟩ := RootBridge.commonValue cc p (appendPattern edge q) b
  obtain ⟨v₀,⟨t,ht,er,ev⟩,walk⟩ := dividePattern edge q right
  obtain ⟨f,hf,hit⟩ := hp (t j) b ((show r = t j from er) ▸ left)
  obtain ⟨g,hg,get⟩ := hq (t k) b (ev.symm ▸ walk)
  let val (h : P.scope c) (mem : h ∈ ({j,k} : Set (P.scope c))) : Marks z (B h) → D z :=
    if e : h = j then e.symm ▸ f else (mem.resolve_left e).symm ▸ g
  have good (h : P.scope c) (mem : h ∈ ({j,k} : Set (P.scope c))) : Profile z (B h) (t h) (val h mem) := by
    rcases mem with rfl | (rfl : h = k)
    · simpa [val] using hf
    · simpa [val,ne.symm] using hg
  obtain ⟨a,ha,reads⟩ := attach sd i B t ht val good
  refine ⟨t i,a,ha,?_,?_⟩
  · exact (reads j (Or.inl rfl) v).trans (by simpa [val] using hit)
  · exact (reads k (Or.inr rfl) u).trans (by simpa [val,ne.symm] using get)

theorem pairOfMarks (sd : SubdirectAtoms P) (cc : ClosedPaths P) (T : Tree P x)
    (i j : Marks z T) (b : D z) : ∃ a f, Profile z T a f ∧ f i = b ∧ f j = b := by
  induction T with
  | leaf y =>
    obtain ⟨rfl⟩ := i
    exact ⟨b,fun _ => b,fun _ => rfl,rfl,rfl⟩
  | glue L R l r =>
    have mixed (i : Marks z L) (j : Marks z R) :
        ∃ a f, Profile z (.glue L R) a f ∧ f (.inl i) = b ∧ f (.inr j) = b := by
      obtain ⟨p,hp⟩ := pathToMark sd L i
      obtain ⟨q,hq⟩ := pathToMark sd R j
      obtain ⟨a,h,k⟩ := RootBridge.commonValue cc p q b
      obtain ⟨f,hf,first⟩ := hp a b h
      obtain ⟨g,hg,second⟩ := hq a b k
      exact ⟨a,Sum.elim f g,⟨hf,hg⟩,first,second⟩
    cases i with
    | inl v =>
      cases j with
      | inl u =>
        obtain ⟨a,f,hf,first,second⟩ := l v u
        obtain ⟨g,hg⟩ := free sd R a
        exact ⟨a,Sum.elim f g,⟨hf,hg⟩,first,second⟩
      | inr u => exact mixed v u
    | inr v =>
      cases j with
      | inl u => obtain ⟨a,f,hf,first,second⟩ := mixed u v; exact ⟨a,f,hf,second,first⟩
      | inr u =>
        obtain ⟨a,g,hg,first,second⟩ := r v u
        obtain ⟨f,hf⟩ := free sd L a
        exact ⟨a,Sum.elim f g,⟨hf,hg⟩,first,second⟩
  | atom c root B ih =>
    obtain ⟨k,v⟩ := i
    obtain ⟨j,u⟩ := j
    by_cases e : k = j
    · subst j
      obtain ⟨r,g,hg,first,second⟩ := ih k v u
      obtain ⟨t,ht,eq⟩ := sd c k r
      obtain ⟨f,yes,reads⟩ := one sd root k B t ht g (eq.symm ▸ hg)
      exact ⟨t root,f,yes,(reads v).trans first,(reads u).trans second⟩
    · exact cross sd cc root k j e B v u b

end
end Question13.Geometry.TreeReduction.PairTrials
