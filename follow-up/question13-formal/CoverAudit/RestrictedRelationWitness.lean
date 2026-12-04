import CoverAudit.CommonQuotientWitness

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A B E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → B) → B}

private theorem readException {u : (Fin s → E) → E} {f : E → A} (hom : OpHom f u w) (a b : E) (j : Fin s) :
    f (u (Function.update (fun _ => a) j b)) = w (Function.update (fun _ => f a) j (f b)) := by
  rw [hom]; apply congrArg w; funext k
  by_cases eq : k = j <;> simp [eq]

private theorem readSpecial {u : (Fin s → E) → E} {f : E → A} (hom : OpHom f u w)
    (sp : Special.IsSpecial w) (a b : E) (j : Fin s) :
    f (u (Special.exceptAt a (u (Special.exceptAt a b j)) j)) = f (u (Special.exceptAt a b j)) := by
  simpa only [Special.except_eq,readException hom] using sp (f a) (f b) j

/-- The centre of a compatible relation over free labels can be chosen
in the prescribed strong right domain, as in Zhuk's Lemma 90. -/
theorem restrictRelationWitness [Finite A] [Finite B] (hw : WNU w) (hv : WNU v)
    (sw : Special.IsSpecial w) (sv : Special.IsSpecial v) (R : A → B → Prop)
    (closed : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (v b)) (left : ∀ a, ∃ b, R a b)
    (right : ∀ b, ∃ a, R a b) {U : Set A} {V : Set B} (su : Strong w U) (sv₀ : Strong v V)
    (δ : Congruence w) (fr : Free (classOperation δ) (classMap δ '' U)) (live : ∃ a ∈ U, ∃ b ∈ V, R a b)
    (row : ∃ b, ∀ q ∈ classMap δ '' U, ∃ a ∈ U, R a b ∧ classMap δ a = q) :
    ∃ b ∈ V, ∀ q ∈ classMap δ '' U, ∃ a ∈ U, R a b ∧ classMap δ a = q := by
  let T := {p : A × B // R p.1 p.2}
  let f (p : T) := p.val.1
  let g (p : T) := p.val.2
  let op (a : Fin s → T) : T := ⟨(w (fun j => f (a j)),v (fun j => g (a j))),closed _ _ (fun j => (a j).property)⟩
  have hf : OpHom f op w := fun _ => rfl
  have hg : OpHom g op v := fun _ => rfl
  have ep {a b : T} (eq : f a = f b) (eq' : g a = g b) : a = b := Subtype.ext (Prod.ext eq eq')
  have wn : WNU op := by
    refine ⟨hw.1,fun a => ep (hw.2.1 _) (hv.2.1 _),?_⟩
    intro a b i j
    exact ep ((readException hf a b i).trans ((hw.2.2 _ _ i j).trans (readException hf a b j).symm))
      ((readException hg a b i).trans ((hv.2.2 _ _ i j).trans (readException hg a b j).symm))
  have sp : Special.IsSpecial op := fun a b j => ep (readSpecial hf sw a b j) (readSpecial hg sv a b j)
  have lf : Function.Surjective f := by intro a; obtain ⟨b,h⟩ := left a; exact ⟨⟨(a,b),h⟩,rfl⟩
  have rg : Function.Surjective g := by intro b; obtain ⟨a,h⟩ := right b; exact ⟨⟨(a,b),h⟩,rfl⟩
  obtain ⟨a,ua,b,vb,edge⟩ := live
  obtain ⟨c,all⟩ := row
  obtain ⟨z,vz,hit⟩ := commonValueInStrong wn sp hw hv hf hg lf rg su sv₀ δ fr
    ⟨⟨(a,b),edge⟩,ua,vb⟩ ⟨c,fun q hq => by
      obtain ⟨r,ur,rc,eq⟩ := all q hq
      exact ⟨⟨(r,c),rc⟩,ur,rfl,eq⟩⟩
  refine ⟨z,vz,fun q hq => ?_⟩
  obtain ⟨p,up,eg,eq⟩ := hit q hq
  exact ⟨f p,up,eg ▸ (show R (f p) (g p) from p.property),eq⟩

end
end Question13.Geometry.LinearDescent.Fibres

