import CoverAudit.DivisorPinBridges

/-! If a last strong cut removes an accessible class of another
divisor, the last cut must itself be dividing. The associated bridge
contains all unrestricted pairs of values of the two coordinates. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B} {op : (Fin s → E) → E}

theorem divisorAgainstCut [Finite E] (hw : WNU op) (sp : Special.IsSpecial op) (hv : WNU v)
    {H : Set E} (strong : Strong op H) {f : E → A} {g : E → B}
    (hf : OpHom f op w) (hg : OpHom g op v) (fo : Function.Surjective f) (go : Function.Surjective g)
    (δ : Congruence w) (d : Divides op H (pullCongr hf δ))
    {W C : Set B} (prev : Strong v W) (cut : StrongCut v W C) (below : H ⊆ g ⁻¹' W)
    {a : E} (ha : a ∈ H) (live : (H ∩ g ⁻¹' C).Nonempty) (miss : ∀ t ∈ H, g t ∈ C → ¬ δ.r (f t) (f a)) :
    ∃ (γ : Congruence v) (b : B), Divides v W γ ∧ C = cutClass W γ b ∧
      ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ x y, T.trace x y ↔ ∃ t, δ.r (f t) x ∧ γ.r (g t) y := by
  let θ := pullCongr hf δ
  have noUnary {K : Set B} (step : UnaryStep v W K) (small : K ⊆ C) (ne : (H ∩ g ⁻¹' K).Nonempty) : False := by
    have filtered := step.filter (strong.closed hw) g hg (fun _ h => below h)
    have mapped := filtered.image hw.2.1 (classMap θ) (classMap_op θ) (strong.closed hw)
    have eq := d.free _ (ne.image (classMap θ)) mapped
    obtain ⟨x,hx,label⟩ := (show classMap θ a ∈ classMap θ '' (H ∩ g ⁻¹' K) from eq.ge ⟨a,ha,rfl⟩)
    exact miss x hx.1 (small hx.2) (Quotient.exact label : θ.r x a)
  cases cut with
  | unary _ _ step => exact (noUnary step Set.Subset.rfl live).elim
  | intermediate _ _ K ne core inc =>
    have coreHit := (strongIntersections_of_divisor divisorIntersection).intermediate hw sp
      (prev.preimage hg go hw hv) strong below ⟨a,ha⟩ (core.preimage hg)
      (show (g ⁻¹' K).Nonempty from by obtain ⟨b,h⟩ := ne; obtain ⟨x,rfl⟩ := go b; exact ⟨x,h⟩)
    exact (noUnary (coreUnary core) inc (Set.inter_comm .. ▸ coreHit)).elim
  | dividing _ _ γ div b eq =>
    obtain ⟨u,hu,hc⟩ := live
    have ub : g u ∈ cutClass W γ b := eq.le (show g u ∈ C from hc)
    have pull := div.preimage hg go hw (prev.closed hv)
    have divH := dividesOnStrongSubset hw sp (prev.preimage hg go hw hv) strong below ⟨a,ha⟩ pull
    refine ⟨γ,b,div,eq,bridgeOfConflictingDivisors hw sp strong hf hg fo go δ γ d divH ha hu ?_⟩
    intro t ht l r
    exact miss t ht (eq ▸ (show g t ∈ cutClass W γ b from ⟨below ht,Quotient.sound (γ.trans r (Quotient.exact ub.2))⟩)) l

variable {I : Type} {D : I → Type} {ops : Operation D (Fin s)}

/-- In a minimal failed product of arbitrary strong steps, comparing
any other last step to a specified dividing coordinate classifies that
step and returns a bridge on the ambient sorts. -/
theorem mixedConflictAt [Finite I] [∀ i, Finite (D i)] (hw : ∀ i, WNU (ops i))
    (sp : ∀ i, Special.IsSpecial (ops i)) (R : Set (Assign D)) (closed : GloballyClosed ops R)
    (onto : ∀ i b, ∃ t ∈ R, t i = b) (B C : Restriction D) (strong : ∀ i, Strong (ops i) (B i))
    (steps : ∀ m, C m = B m ∨ StrongCut (ops m) (B m) (C m))
    (dead : ¬ ∃ t ∈ R, ∀ m, t m ∈ C m)
    (i j : I) (ij : i ≠ j) (stepJ : StrongCut (ops j) (B j) (C j))
    (repair : ∀ k, k = i ∨ k = j → ∃ t ∈ R, t k ∈ B k ∧ ∀ m, m ≠ k → t m ∈ C m)
     (δ : Congruence (ops i)) (d : Divides (ops i) (B i) δ)
    (a : D i) (atI : C i = cutClass (B i) δ a) :
    ∃ (γ : Congruence (ops j)) (b : D j), Divides (ops j) (B j) γ ∧ C j = cutClass (B j) γ b ∧
      ∃ T : Bridge δ γ, BridgeEndpoints T ∧ ∀ u v, T.trace u v ↔ ∃ t ∈ R, δ.r (t i) u ∧ γ.r (t j) v := by
  classical
  let E := ↥R
  let op := DivisorRows.operation closed
  let f := DivisorRows.port (R := R)
  have hom (m : I) : OpHom (f m) op (ops m) := DivisorRows.portHom closed m
  have sur (m : I) : Function.Surjective (f m) := DivisorRows.portOnto onto m
  obtain ⟨wn,spec⟩ := DivisorRows.laws closed hw sp i
  have le (m : I) : C m ⊆ B m := (steps m).elim Eq.le StrongCut.le
  let V (m : I) := if m = i ∨ m = j then B m else C m
  let H := ⋂ m, f m ⁻¹' V m
  have inH (t : E) : t ∈ H ↔ ∀ m, t.val m ∈ V m := Set.mem_iInter
  have big (k : I) (sel : k = i ∨ k = j) :
      ∃ t : E, t ∈ H ∧ ∀ m, m ≠ k → t.val m ∈ C m := by
    obtain ⟨t,ht,tk,all⟩ := repair k sel
    refine ⟨⟨t,ht⟩,(inH _).mpr (fun m => ?_),all⟩
    dsimp only [V]; split
    next h =>
      by_cases eq : m = k
      · exact eq ▸ tk
      · exact le m (all m eq)
    next h => exact all m (fun eq => h (eq ▸ sel))
  obtain ⟨x,hx,hit⟩ := big j (Or.inr rfl)
  obtain ⟨y,hy,other⟩ := big i (Or.inl rfl)
  have vs (m : I) : Strong (ops m) (V m) := by
    dsimp only [V]; split
    · exact strong m
    · exact (steps m).elim (fun eq => eq ▸ strong m) (fun step => (strong m).tail step)
  have path := Strong.finiteIntersection (strongIntersections_of_divisor divisorIntersection) wn spec
    (fun m => f m ⁻¹' V m) (fun m => (vs m).preimage (hom m) (sur m) wn (hw m)) ⟨x,hx⟩
  have inc (m : I) : H ⊆ f m ⁻¹' B m := by
    intro t ht
    change t.val m ∈ B m
    have mem := (inH t).mp ht m
    by_cases h : m = i ∨ m = j
    · simpa only [V,ite_eq_left h] using mem
    · exact le m (by simpa only [V,ite_eq_right h] using mem)
  have di := dividesOnStrongSubset wn spec ((strong i).preimage (hom i) (sur i) wn (hw i)) path (inc i)
    ⟨x,hx⟩ (d.preimage (hom i) (sur i) wn ((strong i).closed (hw i)))
  have xa : x.val i ∈ cutClass (B i) δ a := atI ▸ hit i ij
  obtain ⟨γ,b,div,cut,T,ends,trace⟩ := divisorAgainstCut wn spec (hw j) path (hom i) (hom j) (sur i) (sur j)
    δ di (strong j) stepJ (inc j) hx ⟨y,hy,other j ij.symm⟩ (by
      intro t ht cj same
      apply dead
      refine ⟨t.val,t.property,fun m => ?_⟩
      by_cases im : m = i
      · subst m
        exact atI ▸ (show f i t ∈ cutClass (B i) δ a from ⟨inc i ht,Quotient.sound (δ.trans same (Quotient.exact xa.2))⟩)
      by_cases jm : m = j
      · exact jm ▸ cj
      · simpa only [V,ite_eq_right (not_or_intro im jm)] using (inH t).mp ht m)
  exact ⟨γ,b,div,cut,T,ends,fun u v => (trace u v).trans ⟨fun ⟨t,l,r⟩ => ⟨t.val,t.property,l,r⟩,
    fun ⟨t,h,l,r⟩ => ⟨⟨t,h⟩,l,r⟩⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres
