import CoverAudit.LinkedRelationPowers
import CoverAudit.RestrictedRelationWitness

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A E : Type} {s : ℕ} {w : (Fin s → A) → A} {v : (Fin s → E) → E}

theorem freeImage {f : E → A} (hom : OpHom f v w) {U : Set E} (cl : Closed v U) (fr : Free v U) :
    Free w (f '' U) := by
  intro C ne cut
  let S := {x | x ∈ U ∧ f x ∈ C}
  obtain ⟨c,hc⟩ := ne
  obtain ⟨e,he,eq⟩ := cut.le hc
  have step : UnaryStep v U S := UnaryStep.filter (U := f '' U) cl f hom (fun x h => ⟨x,h,rfl⟩) cut
  have all : S = U := fr S ⟨e,he,eq.symm ▸ hc⟩ step
  exact Set.Subset.antisymm cut.le (fun _ ⟨x,hx,ex⟩ => ex ▸ (show x ∈ S from all.symm ▸ hx).2)

/-- For a reflexive compatible relation on a finite algebra, if every
pair in the strong, unary-free block is linked, the original relation
contains the entire square of that block. -/
theorem linkedFreeBlock [Finite A] (hw : WNU w) (sp : Special.IsSpecial w) {U : Set A}
    (su : Strong w U) (live : U.Nonempty) (free : Free w U) (R : A → A → Prop)
    (diag : ∀ a, R a a) (mix : ∀ a b, (∀ j, R (a j) (b j)) → R (w a) (w b))
    (linked : ∀ a ∈ U, ∀ b ∈ U, (linkCongruence R diag mix).r a b) : ∀ a ∈ U, ∀ b ∈ U, R a b := by
  classical
  have cl := su.closed hw
  let δ := Congruence.equality w
  have fq := freeImage (classMap_op δ) cl free
  have down (n : ℕ) (all : ∀ a ∈ U, ∀ b ∈ U, linkPower R (n+1) a b) :
      ∀ a ∈ U, ∀ b ∈ U, linkPower R n a b := by
    let S := linkPower R n
    have sr := linkPowerRefl diag n
    have sc := linkPowerClosed mix n
    obtain ⟨c,row⟩ := uniformLabels (u := w) hw cl free live (fun c a => S a c)
      (fun a b h => sc b a h) (fun a ha b hb => all a ha b hb)
    obtain ⟨u,hu⟩ := live
    obtain ⟨e,he,full⟩ := restrictRelationWitness hw hw sp sp S sc
      (fun a => ⟨a,sr a⟩) (fun a => ⟨a,sr a⟩) su su δ fq ⟨u,hu,u,hu,sr u⟩
      ⟨c,fun _ ⟨a,ha,eq⟩ => ⟨a,ha,row a ha,eq⟩⟩
    have col (a) (ha : a ∈ U) : S a e := by
      obtain ⟨b,_,edge,eq⟩ := full (classMap δ a) ⟨a,ha,rfl⟩
      exact (show b = a from Quotient.exact eq) ▸ edge
    have square := fullRectangle hw hw cl cl free free (fun a b => S b a) (fun a b h => sc b a h)
      (fun a ha => ⟨a,ha,sr a⟩) ⟨e,he,col⟩
    exact fun a ha b hb => square b hb a ha
  obtain ⟨n,all⟩ := uniformLinkPower diag U linked
  induction n with
  | zero => exact all
  | succ n ih => exact ih (down n all)

end
end Question13.Geometry.LinearDescent.Fibres

