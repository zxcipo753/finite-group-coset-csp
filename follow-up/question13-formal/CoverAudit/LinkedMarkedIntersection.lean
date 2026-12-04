import CoverAudit.DivisorKernelHistories

/-! Dividing cuts preserve a link between opposite coordinate blocks.
The separating congruence extends the second history and the part of
the first history that also preserves the first dividing label. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

/-- The two points are connected by the two kernel equivalences. -/
def JoinedByKernels (κ ν : Congruence w) (x y : A) : Prop :=
  ∀ θ : Congruence w, κ.toSetoid ≤ θ.toSetoid → ν.toSetoid ≤ θ.toSetoid → θ.r x y

theorem joinedDividingCut [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {κ ν δ : Congruence w} {U V : Set A} (left : KernelHistory κ U) (right : KernelHistory ν V)
    {a b : A} (ha : a ∈ U) (hb : b ∈ V) (linked : JoinedByKernels κ ν a b)
    (hit : (U ∩ V).Nonempty) (d : Divides w U δ) (refines : κ.toSetoid ≤ δ.toSetoid) :
    (cutClass U δ a ∩ V).Nonempty := by
  classical
  obtain ⟨L,p,kL⟩ := left
  obtain ⟨M,t,nM⟩ := right
  obtain ⟨z,hz⟩ := hit
  by_contra miss
  have off : ¬ δ.r a z := fun az => miss ⟨z,⟨hz.1,Quotient.sound (δ.symm az)⟩,hz.2⟩
  have splits : ¬ (classMap δ '' U).Subsingleton :=
    fun one => off (Quotient.exact (one ⟨a,ha,rfl⟩ ⟨z,hz.1,rfl⟩))
  have single := (strongQuotientShape hw U V p.strong t.strong ⟨z,hz⟩ δ d).resolve_right (by
    intro full
    obtain ⟨r,hr,label⟩ := (show classMap δ a ∈ classMap δ '' (U ∩ V) from full.symm ▸ ⟨a,ha,rfl⟩)
    exact miss ⟨r,⟨hr.1,label⟩,hr.2⟩)
  have recorded := singletonRecordsDivisors hw sp p t ⟨z,hz⟩ d splits single
  obtain ⟨θ,includesV,includesU,trace⟩ := extendDivisorTrace hw sp p d (historyCong M)
    (fun {x y} h => recorded (show (commonCong (historyCong L) (historyCong M)).r x y from ⟨h.2,h.1⟩))
    ⟨a,ha,z,hz.1,off⟩
  have path := linked θ (fun {x y} h => includesU (show (commonCong δ (historyCong L)).r x y from
    ⟨refines h,kL h⟩)) (nM.trans includesV)
  exact off ((trace a ha z hz.1).mp (θ.trans path (includesV (t.same hb hz.2))))

private theorem joinedFamilyOnLeft [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {κ ν : Congruence w} {U V : Set A} (left : KernelHistory κ U) (right : KernelHistory ν V)
    {a b : A} (ha : a ∈ U) (hb : b ∈ V) (linked : JoinedByKernels κ ν a b) (hit : (U ∩ V).Nonempty)
    (F : Set (Congruence w)) (div : ∀ δ ∈ F, Divides w U δ ∧ κ.toSetoid ≤ δ.toSetoid) :
    KernelHistory κ (markedClass U F a) ∧ (markedClass U F a ∩ V).Nonempty := by
  classical
  let B (S : Finset (Congruence w)) := {z | z ∈ U ∧ ∀ δ ∈ S, δ.r z a}
  have step (S : Finset (Congruence w)) (inF : ∀ δ ∈ S, δ ∈ F) :
      KernelHistory κ (B S) ∧ (B S ∩ V).Nonempty := by
    induction S using Finset.induction_on with
    | empty => simpa [B] using And.intro left hit
    | @insert δ S absent prev =>
      obtain ⟨prior,base⟩ := prev (fun e he => inF e (Finset.mem_insert_of_mem he))
      obtain ⟨d,ref⟩ := div δ (inF δ (Finset.mem_insert_self ..))
      have mark : a ∈ B S := ⟨ha,fun γ _ => γ.refl a⟩
      have restricted := dividesOnStrongSubset hw sp left.strong prior.strong (fun _ h => h.1) ⟨a,mark⟩ d
      have next := joinedDividingCut hw sp prior right mark hb linked base restricted ref
      have eq : B (insert δ S) = cutClass (B S) δ a := by
        ext z
        constructor
        · exact fun h => ⟨⟨h.1,fun γ m => h.2 γ (Finset.mem_insert_of_mem m)⟩,
            Quotient.sound (h.2 δ (Finset.mem_insert_self ..))⟩
        · rintro ⟨u,eq⟩
          refine ⟨u.1,fun γ m => ?_⟩
          rcases Finset.mem_insert.mp m with rfl | earlier
          · exact Quotient.exact eq
          · exact u.2 γ earlier
      exact eq ▸ And.intro (prior.cut restricted ref (next.mono Set.inter_subset_left)) next
  let S := F.toFinite.toFinset
  have eq : B S = markedClass U F a := by ext z; simp [B,S,markedClass]
  exact eq ▸ step S (by simp [S])

theorem linkedMarkedIntersection [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {κ ν : Congruence w} {U V : Set A} (left : KernelHistory κ U) (right : KernelHistory ν V)
    {a b : A} (ha : a ∈ U) (hb : b ∈ V) (linked : JoinedByKernels κ ν a b) (hit : (U ∩ V).Nonempty)
    (F G : Set (Congruence w)) (df : ∀ δ ∈ F, Divides w U δ ∧ κ.toSetoid ≤ δ.toSetoid)
    (dg : ∀ δ ∈ G, Divides w V δ ∧ ν.toSetoid ≤ δ.toSetoid) :
    (markedClass U F a ∩ markedClass V G b).Nonempty := by
  obtain ⟨cut,ne⟩ := joinedFamilyOnLeft hw sp left right ha hb linked hit F df
  have mark : a ∈ markedClass U F a := ⟨ha,fun δ _ => δ.refl a⟩
  have swap : JoinedByKernels ν κ b a := fun θ n k => θ.symm (linked θ k n)
  obtain ⟨_,done⟩ := joinedFamilyOnLeft hw sp right cut hb mark swap (Set.inter_comm .. ▸ ne) G dg
  exact Set.inter_comm .. ▸ done

end
end Question13.Geometry.LinearDescent.Fibres
