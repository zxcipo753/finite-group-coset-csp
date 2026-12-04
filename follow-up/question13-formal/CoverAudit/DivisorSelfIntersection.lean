import CoverAudit.EarlierDividingSites

/-! Saturating a terminal domain by any congruence gives singleton or
full image at each of its earlier dividing sites (Zhuk, Lemma 77). -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem coverAtEnd [Finite A] (hw : WNU w) {H L} (p : History w H L) (live : H.Nonempty)
    (κ δ : Congruence w) (d : Divides w H δ) (refines : ∀ e ∈ L, κ.toSetoid ≤ e.γ.toSetoid)
    (off : ¬ κ.toSetoid ≤ δ.toSetoid) (sites : ∀ e ∈ L, siteShape δ H e) :
    SameClassCover κ δ H (classMap δ '' H) := by
  have ch := p.strong.closed hw
  have start := ambientCover hw ch live d κ off
  have shapes (e : Site w) (mem : e ∈ L) :
      Shape (activeClasses δ e.γ (Set.univ ∩ e.domain) (classMap δ '' H)) (classMap e.γ '' e.domain) := by
    rw [active_eq_reach]; exact sites e mem
  have result := coverSweep hw κ δ (imageClosed _ (classMap_op δ) ch) d.free Set.univ
    (fun _ _ => trivial) start p refines shapes
    (by obtain ⟨a,ha⟩ := live; exact ⟨a,⟨trivial,ha⟩,a,ha,rfl⟩)
    (fun M sm _ suffixPath C core ne => by
      obtain ⟨z,hc,hz⟩ := coreAlongChain hw (sm.closed hw) core ne suffixPath
      exact ⟨z,⟨trivial,hc⟩,z,hz,rfl⟩)
  simpa only [Set.univ_inter] using result

private theorem newSite [Finite A] (hw : WNU w) {U L} (p : History w U L) (θ γ : Congruence w)
    (d : Divides w U γ) (b : A) (ne : (cutClass U γ b).Nonempty)
    (sites : ∀ e ∈ L, siteShape γ U e) :
    siteShape θ (cutClass U γ b) ⟨U,γ,b,d⟩ := by
  classical
  let κ := commonCong θ (historyCong L)
  by_cases inclusion : κ.toSetoid ≤ γ.toSetoid
  · left
    have fixed (q) (h : q ∈ classMap γ '' reach θ (cutClass U γ b) U) : q = classMap γ b := by
      obtain ⟨x,⟨hx,a,ha,ax⟩,rfl⟩ := h
      have same : κ.r a x := ⟨ax,p.same ha.1 hx⟩
      exact (Quotient.sound (inclusion same)).symm.trans ha.2
    exact fun _ h _ k => (fixed _ h).trans (fixed _ k).symm
  · right
    obtain ⟨z,hz⟩ := ne
    obtain ⟨c,cover⟩ := coverAtEnd hw p ⟨z,hz.1⟩ κ γ d (fun e mem _ _ h => h.2 e mem) inclusion sites
    obtain ⟨a,ha,ca,ga⟩ := cover (classMap γ b) ⟨z,hz.1,hz.2⟩
    refine Set.Subset.antisymm (Set.image_mono (fun _ h => h.1)) (fun q hq => ?_)
    obtain ⟨x,hx,cx,gx⟩ := cover q hq
    have both : κ.r a x := Quotient.exact (ca.trans cx.symm)
    exact ⟨x,⟨hx,a,⟨ha,ga⟩,both.1⟩,gx⟩

theorem selfIntersection [Finite A] (hw : WNU w) {H L} (p : History w H L) :
    ∀ θ : Congruence w, ∀ e ∈ L, siteShape θ H e := by
  induction p with
  | root => simp
  | @unary U V L p proper ne step ih =>
    intro θ e mem
    obtain ⟨st,inc⟩ := p.siteInfo e mem
    have eq := unaryReach hw θ e (st.closed hw) (p.strong.closed hw) step
      (inc.trans Set.inter_subset_left) ne (ih θ e mem)
    change Shape _ _
    rw [eq]; exact ih θ e mem
  | @intermediate U V L p proper cl C ne core into ih =>
    intro θ e mem
    obtain ⟨st,inc⟩ := p.siteInfo e mem
    have eq := unaryReach hw θ e (st.closed hw) (p.strong.closed hw) (coreUnary core)
      (inc.trans Set.inter_subset_left) ne (ih θ e mem)
    have easy := Set.image_mono (f := classMap e.γ) (reachMono θ e.domain proper.le)
    have other := Set.image_mono (f := classMap e.γ) (reachMono θ e.domain into)
    have same := Set.Subset.antisymm easy (eq.ge.trans other)
    change Shape _ _
    rw [same]; exact ih θ e mem
  | @dividing U L p γ d b proper ne ih =>
    intro θ e mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact newSite hw p θ γ d b ne (ih γ)
    · obtain ⟨st,inc⟩ := p.siteInfo e earlier
      exact dividingReach hw θ e (st.closed hw) (p.strong.closed hw) inc γ d b ne (ih θ e earlier)

end
end Question13.Geometry.LinearDescent.Fibres

