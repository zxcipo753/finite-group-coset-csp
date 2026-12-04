import CoverAudit.PulledStrongDomains

namespace Question13.Geometry.LinearDescent.Fibres.DivisorRows
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)} {R : Set (Assign D)}

def operation (closed : GloballyClosed w R) (z : Fin s → ↥R) : ↥R :=
  ⟨fun x => w x (fun j => (z j).val x),closed _ (fun j => (z j).property)⟩

def port (x : I) (z : ↥R) := z.val x

theorem portHom (closed : GloballyClosed w R) (x : I) : OpHom (port (R := R) x) (operation closed) (w x) :=
  fun _ => rfl

theorem portOnto (onto : ∀ i b, ∃ t ∈ R, t i = b) (x : I) : Function.Surjective (port (R := R) x) := by
  intro y
  obtain ⟨t,ht,eq⟩ := onto x y
  exact ⟨⟨t,ht⟩,eq⟩

private theorem portException (closed : GloballyClosed w R) (e k : ↥R) (j : Fin s) (x : I) :
    port x (operation closed (Function.update (fun _ => e) j k)) =
      w x (Function.update (fun _ => port x e) j (port x k)) := by
  apply congrArg (w x)
  funext l
  by_cases eq : l = j <;> simp [eq,port]

theorem laws (closed : GloballyClosed w R) (hw : ∀ i, WNU (w i)) (sp : ∀ i, Special.IsSpecial (w i)) (i : I) :
    WNU (operation closed) ∧ Special.IsSpecial (operation closed) := by
  refine ⟨⟨(hw i).1,fun e => Subtype.ext (funext fun x => (hw x).2.1 _),?_⟩,?_⟩
  · intro e k l j
    exact Subtype.ext (funext fun x => (portException closed e k l x).trans
      (((hw x).2.2 _ _ l j).trans (portException closed e k j x).symm))
  · intro e k j
    apply Subtype.ext; funext x
    have law := sp x (port x e) (port x k) j
    simp only [Special.except_eq] at law ⊢
    change port x (operation closed (Function.update (fun _ => e) j
      (operation closed (Function.update (fun _ => e) j k)))) = port x (operation closed (Function.update (fun _ => e) j k))
    simpa only [portException] using law

end
end Question13.Geometry.LinearDescent.Fibres.DivisorRows
