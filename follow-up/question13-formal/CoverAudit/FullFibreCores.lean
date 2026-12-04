import CoverAudit.AbsorptionFromEssentialTests
import CoverAudit.ProjectedStrongCuts

/-! In a compatible relation over a finite unary-free set of labels,
the points seeing every label form a common binary-absorbing and central
subdomain whenever one such point exists. This also works when the
domain of points has unary reductions. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A B : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

def fullFibre (R : A → B → Prop) (U : Set A) (V : Set B) : Set A :=
  {x | x ∈ U ∧ ∀ y ∈ V, R x y}

private def endpoints (x y : B) (i : Fin 2) : B := if i = 0 then x else y

private theorem binaryCut {F V : Set B} (sub : F ⊆ V) (cl : Closed v F) (t : WTerm s (Fin 2))
    (both : ∀ x ∈ F, ∀ y ∈ V,
      t.eval v (endpoints x y) ∈ F ∧ t.eval v (endpoints y x) ∈ F) : UnaryStep v V F := by
  refine ⟨sub,cl,Or.inl ⟨t,?_⟩⟩
  intro a ha i rest
  have eq : endpoints (a 0) (a 1) = a := by funext j; fin_cases j <;> simp [endpoints]
  rw [← eq]
  by_cases h : i = 0
  · exact (both _ (rest 1 (by simp [h])) _ (ha 0)).2
  · exact (both _ (rest 0 (Ne.symm h)) _ (ha 1)).1

private theorem fullFibreCenter [Finite B] {U : Set A} {V : Set B} (hw : WNU w) (hv : WNU v)
    (cu : Closed w U) (cv : Closed v V) (fv : Free v V) (R : A → B → Prop)
    (stable : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (v b))
    (rows : ∀ x ∈ U, ∃ y ∈ V, R x y) :
    UnaryStep w U (fullFibre R U V) ∧ Separated w (fullFibre R U V) U := by
  classical
  let C := fullFibre R U V
  have closed : Closed w C := by
    intro a ha
    refine ⟨cu a (fun j => (ha j).1),fun b hb => ?_⟩
    simpa only [hv.2.1] using stable a (fun _ => b) (fun j => (ha j).2 b hb)
  obtain ⟨m,t,sections⟩ := fullSections hv cv fv
  have absorbs : UnaryAbsorbs w t C U := by
    intro a ha i rest
    refine ⟨evalClosed t cu ha,fun y hy => ?_⟩
    obtain ⟨b,hb,edge⟩ := rows _ (ha i)
    obtain ⟨r,hr,pin,value⟩ := sections i b hb y hy
    rw [← value]
    apply termRelation R stable t
    intro j
    by_cases h : j = i
    · simpa only [h,pin] using edge
    · exact (rest j h).2 _ (hr j)
  have sep : Separated w C U := by
    intro e he outside
    let F : Set B := {b | b ∈ V ∧ R e b}
    have fc : Closed v F := by
      intro b h
      refine ⟨cv _ (fun j => (h j).1),?_⟩
      simpa only [hw.2.1] using stable (fun _ => e) b (fun j => (h j).2)
    let S (x y : A) := ∃ u : WTerm s (Fin 2), ∀ b ∈ F, ∀ z ∈ V,
      R x (u.eval v (endpoints b z)) ∧ R y (u.eval v (endpoints z b))
    refine ⟨S,?_,?_,?_⟩
    · intro a b h
      choose u hu using h
      refine ⟨.node u,fun k hk l hl => ⟨stable _ _ (fun j => (hu j k hk l hl).1),
        stable _ _ (fun j => (hu j k hk l hl).2)⟩⟩
    · intro c hc
      refine ⟨⟨.var 0,fun b hb z hz => ?_⟩,⟨.var 1,fun b hb z hz => ?_⟩⟩
      · simpa [WTerm.eval,endpoints] using And.intro hb.2 (hc.2 z hz)
      · simpa [WTerm.eval,endpoints] using And.intro (hc.2 z hz) hb.2
    · rintro ⟨u,hu⟩
      have vals (b z : B) (hb : b ∈ V) (hz : z ∈ V) :
          u.eval v (endpoints b z) ∈ V := evalClosed u cv (fun j => by
            by_cases h : j = 0 <;> simp [endpoints,h,hb,hz])
      have step := binaryCut (F := F) (V := V) (fun _ h => h.1) fc u
        (fun b hb z hz => ⟨⟨vals _ _ hb.1 hz,(hu b hb z hz).1⟩,
          ⟨vals _ _ hz hb.1,(hu b hb z hz).2⟩⟩)
      obtain ⟨b,hb,edge⟩ := rows e he
      have all := fv F ⟨b,hb,edge⟩ step
      exact outside ⟨he,fun z hz => (show z ∈ F from all.symm ▸ hz).2⟩
  exact ⟨⟨fun _ h => h.1,closed,Or.inr ⟨⟨m,t,absorbs⟩,sep⟩⟩,sep⟩

theorem fullFibreCore [Finite A] [Finite B] {U : Set A} {V : Set B} (hw : WNU w) (hv : WNU v)
    (cu : Closed w U) (cv : Closed v V) (fv : Free v V) (R : A → B → Prop)
    (stable : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (v b))
    (rows : ∀ x ∈ U, ∃ y ∈ V, R x y) : CommonCore w (fullFibre R U V) U := by
  classical
  let C := fullFibre R U V
  obtain ⟨center,sep⟩ := fullFibreCenter hw hv cu cv fv R stable rows
  refine ⟨center.le,center.closed,absorbingOfNoEssential cu center.closed ?_,sep⟩
  rintro ⟨E⟩
  let K := (Fin 2 → A) × (↥V → B)
  let op (a : Fin s → K) : K :=
    (powerOp w (fun j => (a j).1),powerOp v (fun j => (a j).2))
  let H : Set K := {p | p.1 ∈ E.rows ∧ p.2 ∈ box ↥V V ∧ ∀ i, R (p.1 0) (p.2 i)}
  have ch : Closed op H := by
    intro u h
    exact ⟨E.closed _ (fun j => (h j).1),boxClosed cv _ (fun j => (h j).2.1),
      fun i => stable _ _ (fun j => (h j).2.2 i)⟩
  have sc := UnaryStep.filter ch (fun p : K => p.1 1) (fun _ => rfl)
    (fun _ h => E.bounded _ h.1 1) center
  have idem (x : K) : op (fun _ => x) = x :=
    Prod.ext (funext fun i => hw.2.1 (x.1 i)) (funext fun i => hv.2.1 (x.2 i))
  have projected := sc.image (v := powerOp (I := ↥V) v) idem Prod.snd (fun _ => rfl) ch
  obtain ⟨l,hl,full₀⟩ := E.privateRow 1
  have lc : l 0 ∈ C := full₀ 0 (by decide)
  have big : Prod.snd '' H = box ↥V V := by
    refine Set.Subset.antisymm (fun _ ⟨p,h,eq⟩ => eq ▸ h.2.1) ?_
    intro g hg
    exact ⟨(l,g),⟨hl,hg,fun i => lc.2 _ (hg i)⟩,rfl⟩
  rw [big] at projected
  obtain ⟨r,hr,full₁⟩ := E.privateRow 0
  have rc : r 1 ∈ C := full₁ 1 (by decide)
  obtain ⟨b,hb,edge⟩ := rows (r 0) (E.bounded _ hr 0)
  have ne : (Prod.snd '' {p | p ∈ H ∧ p.1 1 ∈ C}).Nonempty :=
    ⟨fun _ => b,(r,fun _ => b),⟨⟨hr,fun _ => hb,fun _ => edge⟩,rc⟩,rfl⟩
  have all := freePower (I := ↥V) hv cv fv _ ne projected
  have covers : (Subtype.val : ↥V → B) ∈ box ↥V V := fun i => i.property
  obtain ⟨p,⟨hp,h₁⟩,eq⟩ := all.ge covers
  have h₀ : p.1 0 ∈ C := ⟨E.bounded _ hp.1 0,fun b hb => by
    have read := hp.2.2 (⟨b,hb⟩ : ↥V)
    exact (congrArg (R (p.1 0)) (congrFun eq ⟨b,hb⟩)).mp read⟩
  exact E.avoids _ hp.1 (fun i => by fin_cases i <;> assumption)

end
end Question13.Geometry.LinearDescent.Fibres
