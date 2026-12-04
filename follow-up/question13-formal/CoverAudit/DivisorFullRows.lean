import CoverAudit.WNUFullSections

/-! A compatible relation with a full row on two BA- and center-free
domains is the whole rectangle (Zhuk's Lemma 69 in the WNU setting). -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A B I : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

theorem termRelation (R : A → B → Prop)
    (stable : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (v b)) (t : WTerm s I)
    {a : I → A} {b : I → B} (edge : ∀ i, R (a i) (b i)) : R (t.eval w a) (t.eval v b) := by
  induction t with
  | var i => exact edge i
  | node ts ih => exact stable _ _ ih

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

/-- The finite term with surjective one-pin sections absorbs all left rows
into the full rows. A diagonal in a separator would make the missing
right fibre binary absorbing. -/
theorem fullRectangle [Finite B] {U : Set A} {V : Set B} (hw : WNU w) (hv : WNU v)
    (cu : Closed w U) (cv : Closed v V) (fu : Free w U) (fv : Free v V)
    (R : A → B → Prop) (stable : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (v b))
    (rows : ∀ x ∈ U, ∃ y ∈ V, R x y) (full : ∃ x ∈ U, ∀ y ∈ V, R x y) :
    ∀ x ∈ U, ∀ y ∈ V, R x y := by
  classical
  let C : Set A := {x | x ∈ U ∧ ∀ y ∈ V, R x y}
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
  obtain ⟨a,ha,row⟩ := full
  have all := fu C ⟨a,ha,row⟩ ⟨fun _ h => h.1,closed,Or.inr ⟨⟨m,t,absorbs⟩,sep⟩⟩
  exact fun x hx => (show x ∈ C from all.symm ▸ hx).2

end
end Question13.Geometry.LinearDescent.Fibres

