import CoverAudit.DividingFibreTest

/-! Record the dividing congruences used along a strong chain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

structure Site (w : (Fin s → A) → A) where
  domain : Set A
  γ : Congruence w
  b : A
  divides : Divides w domain γ

inductive History (w : (Fin s → A) → A) : Set A → List (Site w) → Prop
  | root : History w Set.univ []
  | unary {U V L} (prior : History w U L) (proper : V ⊂ U) (ne : V.Nonempty)
      (step : UnaryStep w U V) : History w V L
  | intermediate {U V L} (prior : History w U L) (proper : V ⊂ U) (cl : Closed w V)
      (C : Set A) (ne : C.Nonempty) (core : CommonCore w C U) (into : C ⊆ V) : History w V L
  | dividing {U L} (prior : History w U L) (γ : Congruence w) (d : Divides w U γ) (b : A)
      (proper : cutClass U γ b ⊂ U) (ne : (cutClass U γ b).Nonempty) :
      History w (cutClass U γ b) (⟨U,γ,b,d⟩ :: L)

theorem existsHistory {U : Set A} (h : Strong w U) : ∃ L, History w U L := by
  induction h with
  | refl => exact ⟨[],.root⟩
  | tail _ last ih =>
    obtain ⟨L,prior⟩ := ih
    cases last with
    | unary p ne kind => exact ⟨_,prior.unary p ne kind⟩
    | intermediate p cl C ne core into => exact ⟨_,prior.intermediate p cl C ne core into⟩
    | dividing p ne γ d b eq => subst_vars; exact ⟨_,prior.dividing γ d b p ne⟩

theorem History.strong {U L} (h : History w U L) : Strong w U := by
  induction h with
  | root => exact .refl
  | unary _ p ne t ih => exact ih.tail (.unary p ne t)
  | intermediate _ p cl C ne core into ih => exact ih.tail (.intermediate p cl C ne core into)
  | dividing _ γ d b p ne ih => exact ih.tail (.dividing p ne γ d b rfl)

theorem History.siteInfo {U L} (h : History w U L) : ∀ e ∈ L,
    Strong w e.domain ∧ U ⊆ cutClass e.domain e.γ e.b := by
  induction h with
  | root => simp
  | unary _ p _ _ ih | intermediate _ p _ _ _ _ _ ih =>
    exact fun e mem => ⟨(ih e mem).1,p.le.trans (ih e mem).2⟩
  | dividing h γ d b p _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨h.strong,Set.Subset.rfl⟩
    · exact ⟨(ih e earlier).1,p.le.trans (ih e earlier).2⟩

def historyCong (L : List (Site w)) : Congruence w where
  r a b := ∀ e ∈ L, e.γ.r a b
  iseqv := ⟨fun _ e _ => e.γ.refl _,fun h e m => e.γ.symm (h e m),
    fun h k e m => e.γ.trans (h e m) (k e m)⟩
  stable h e m := e.γ.stable (fun i => h i e m)

def commonCong (θ σ : Congruence w) : Congruence w where
  toSetoid := θ.toSetoid ⊓ σ.toSetoid
  stable h := ⟨θ.stable (fun i => (h i).1),σ.stable (fun i => (h i).2)⟩

theorem History.same {U L} (h : History w U L) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    (historyCong L).r x y := by
  intro e mem
  exact Quotient.exact (((h.siteInfo e mem).2 hx).2.trans ((h.siteInfo e mem).2 hy).2.symm)

theorem descending {U H : Set A} (p : Relation.ReflTransGen (StrongCut w) U H) : H ⊆ U := by
  induction p with
  | refl => exact Set.Subset.rfl
  | tail _ last ih => exact last.le.trans ih

/-- A common binary absorbing and central core meets every descendant
on the same chain. At division steps its image fills the free quotient. -/
theorem coreAlongChain [Finite A] (hw : WNU w) {C U H : Set A} (cu : Closed w U)
    (core : CommonCore w C U) (ne : C.Nonempty)
    (path : Relation.ReflTransGen (StrongCut w) U H) : (C ∩ H).Nonempty := by
  have walk {V : Set A} (p : Relation.ReflTransGen (StrongCut w) U V) :
      Closed w V ∧ (C ∩ V).Nonempty := by
    induction p with
    | refl => exact ⟨cu,ne.mono (fun x hx => ⟨hx,core.le hx⟩)⟩
    | @tail M N prefixPath last ih =>
      obtain ⟨cl,hit⟩ := ih
      refine ⟨last.closed hw cl,?_⟩
      have step {J : Set A} (t : UnaryStep w M J) (nj : J.Nonempty) : (C ∩ J).Nonempty :=
        commonCoreThroughChain hw.2.1 core (descending prefixPath) cl hit (.single t) nj
      cases last with
      | unary _ live t => exact step t live
      | intermediate _ _ K live inner into =>
        exact (step (coreUnary inner) live).mono (Set.inter_subset_inter_right _ into)
      | dividing _ live γ d b eq =>
        obtain ⟨a,ha⟩ := live
        rw [eq] at ha
        have t := (coreUnary (restrictCore core (descending prefixPath) cl)).image hw.2.1
          (classMap γ) (classMap_op γ) cl
        have e := d.free _ (hit.image (classMap γ)) t
        obtain ⟨z,hz,label⟩ := (show classMap γ a ∈ classMap γ '' (C ∩ M) from
          e.symm ▸ (show classMap γ a ∈ classMap γ '' M from ⟨a,ha.1,rfl⟩))
        exact ⟨z,hz.1,eq ▸ ⟨hz.2,label.trans ha.2⟩⟩
  exact (walk path).2

end
end Question13.Geometry.LinearDescent.Fibres

