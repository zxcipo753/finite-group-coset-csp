import SignedTables

namespace Question13.Coh
noncomputable section
variable {X : Type} {D : X → Type} {P : Instance X D} {k : ℕ}

/-- The union of stable families is itself stable on an accepted instance. -/
def Family.greatest (F : Family P k) : Family P k where
  kept := fixpoint P k
  inhabited U := by obtain ⟨s,hs⟩ := F.inhabited U; exact ⟨s,F,hs⟩
  legal := by rintro U t ⟨G,h⟩; exact G.legal U t h
  down := by rintro U V h s ⟨G,hs⟩; exact ⟨G,G.down U V h s hs⟩
  up := by
    rintro U V h s ⟨G,hs⟩
    obtain ⟨t,ht,e⟩ := G.up _ _ h _ hs
    exact ⟨t,⟨G,ht⟩,e⟩
  pinned := by
    rintro U s ⟨G,hs⟩
    obtain ⟨w,hw,e⟩ := G.pinned _ _ hs
    exact ⟨w,⟨fun V t ht => ⟨G,hw.support V t ht⟩,hw.mass_one,hw.marginal⟩,e⟩

abbrev Operation (D : X → Type) (J : Type) := (x : X) → (J → D x) → D x
def onScope {J : Type} (f : Operation D J) {U : Finset X} (a : J → Local D U) : Local D U :=
  fun i => f i.1 (fun j => a j i)

def Preserves {J : Type} (P : Instance X D) (f : Operation D J) : Prop :=
  ∀ c (a : J → Local D (P.scope c)), (∀ j, a j ∈ P.rel c) → onScope f a ∈ P.rel c

variable [∀ x, Finite (D x)] {J : Type} [Fintype J]
def operationFamily (f : Operation D J) (hf : Preserves P f) (G : J → Family P k) : Family P k := by
  classical
  letI (x : X) : Fintype (D x) := Fintype.ofFinite _
  letI (U : Finset X) : Fintype (Local D U) := (inferInstance : Fintype ((i : U) → D i.1))
  let S (U : Ctx X k) := {a : J → Local D U.1 | ∀ j, a j ∈ (G j).kept U}
  refine {kept := fun U => onScope f '' S U, inhabited := ?_, legal := ?_, down := ?_, up := ?_, pinned := ?_}
  · intro U
    let a j := ((G j).inhabited U).choose
    exact ⟨onScope f a,a,fun j => ((G j).inhabited U).choose_spec,rfl⟩
  · rintro U _ ⟨a,ha,rfl⟩ c h
    exact hf c (fun j => res h (a j)) (fun j => (G j).legal _ _ (ha j) c h)
  · rintro U V h _ ⟨a,ha,rfl⟩
    exact ⟨fun j => res h (a j),fun j => (G j).down U V h _ (ha j),rfl⟩
  · rintro U V h _ ⟨a,ha,rfl⟩
    choose t ht eq using fun j => (G j).up U V h (a j) (ha j)
    exact ⟨onScope f t,⟨t,ht,rfl⟩,funext fun i => congrArg (f i.1)
      (funext fun j => congrFun (eq j) i)⟩
  · rintro U _ ⟨a,ha,rfl⟩
    choose w hw eq using fun j => (G j).pinned _ (a j) (ha j)
    let v (V : Ctx X k) := Table.tensor (fun j => w j V)
    refine ⟨fun V => Finsupp.mapDomain (onScope f) (v V),⟨?_,?_,?_⟩,?_⟩
    · intro V t ht
      obtain ⟨b,hb,et⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
      exact ⟨b,fun j => (hw j).support _ _ (Table.tensorSupport _ hb j),et⟩
    · intro V
      unfold mass
      rw [← Finsupp.mapDomain_comp]
      exact Table.tensorMass _ (fun j => (hw j).mass_one V)
    · intro V W h
      let proj' (b : J → Local D W.1) (j : J) := res h (b j)
      have m : Finsupp.mapDomain proj' (v W) = v V := by
        rw [show Finsupp.mapDomain proj' (v W) =
            Table.tensor (fun j => Finsupp.mapDomain (res h) (w j W)) from Table.tensorMap _ _]
        simp only [fun j => (hw j).marginal V W h]
        rfl
      rw [← m,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
      rfl
    · have e : v U = Finsupp.single a 1 := by
        unfold v
        simp only [eq]
        exact Table.tensorSingle a
      exact (congrArg (Finsupp.mapDomain (onScope f)) e).trans Finsupp.mapDomain_single

theorem fixpoint_closed (f : Operation D J) (hf : Preserves P f) (U : Ctx X k)
    (a : J → Local D U.1) (ha : ∀ j, a j ∈ fixpoint P k U) : onScope f a ∈ fixpoint P k U := by
  classical
  choose G hG using ha
  exact ⟨operationFamily f hf G,a,hG,rfl⟩
end
end Question13.Coh
