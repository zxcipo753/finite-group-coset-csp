import CoverAudit.EndpointQuotientIso

/-! Enlarge the trace of a reflexive self-bridge to a congruence.
Full-trace WNU cancellation is then applied separately inside each of
its classes. The resulting proper difference layer lives on the
original algebra. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A} {δ : Congruence w}

private def diagonalsOf (T : Bridge δ δ) : Set (A × A) := {p | T.trace p.1 p.2}

/-- On a finite carrier a maximal reflexive bridge trace above the given
one is closed under reversal and composition. -/
theorem congruenceTraceAbove [Finite A] (ir : IrreducibleFork δ) (S : Bridge δ δ) (idS : ∀ a, S.trace a a) :
    ∃ (T : Bridge δ δ) (ν : Congruence w), (∀ a b, ν.r a b ↔ T.trace a b) ∧
      ∀ a b, S.trace a b → ν.r a b := by
  classical
  let good (V : Set (A × A)) := ∃ T : Bridge δ δ, V = diagonalsOf T ∧ diagonalsOf S ⊆ V
  obtain ⟨B,maximal⟩ := exists_maximalFor_of_wellFoundedGT good id
    (show ∃ V, good V from ⟨_,S,rfl,le_rfl⟩)
  obtain ⟨T,rfl,ext⟩ := maximal.prop
  have diag (a) := ext (show (a,a) ∈ diagonalsOf S from idS a)
  have maxTrace (R : Bridge δ δ) (up : diagonalsOf T ⊆ diagonalsOf R) : diagonalsOf R ⊆ diagonalsOf T :=
    maximal.2 (show good (diagonalsOf R) from ⟨R,rfl,ext.trans up⟩) up
  have reverse {a b} (h : T.trace a b) : T.trace b a := by
    let R := T.comp T.flip ir
    have le : diagonalsOf T ⊆ diagonalsOf R := fun p k => T.joinTrace T.flip ir k (diag p.2)
    exact maxTrace R le (show (b,a) ∈ diagonalsOf R from T.joinTrace T.flip ir (diag b) h)
  have trans {a b c} (l : T.trace a b) (r : T.trace b c) : T.trace a c := by
    let R := T.comp T ir
    have le : diagonalsOf T ⊆ diagonalsOf R := fun p k => T.joinTrace T ir k (diag p.2)
    exact maxTrace R le (show (a,c) ∈ diagonalsOf R from T.joinTrace T ir l r)
  let ν : Congruence w := { r := T.trace
                            iseqv := ⟨diag,fun h => reverse h,fun l r => trans l r⟩
                            stable := fun h => T.op _ _ _ _ h }
  exact ⟨T,ν,fun _ _ => Iff.rfl,fun a b h => ext (show (a,b) ∈ diagonalsOf S from h)⟩

private theorem localAnchor (hw : WNU w) (sp : Special.IsSpecial w)
    (T : Bridge δ δ) (ν : Congruence w) (trace : ∀ a b, ν.r a b ↔ T.trace a b)
    (o : A) : let B := {a | ν.r o a}
    ∃ ρ : Setoid B, ∀ a b : B, ρ.r a b ↔ T.left.rel a.val b.val := by
  classical
  let B := {a | ν.r o a}
  have cl : Closed w B := by
    intro u h
    change ν.r o (w u)
    exact (hw.2.1 o) ▸ ν.stable (a := fun _ => o) h
  let op := blockOp B cl
  have hom : OpHom (fun x : B => x.val) op w := fun _ => rfl
  have wn : WNU op := by
    refine ⟨hw.1,fun x => Subtype.ext (hw.2.1 x.val),?_⟩
    have image (a b : B) (j : Fin s) :
        (op (Function.update (fun _ => a) j b)).val = w (Function.update (fun _ => a.val) j b.val) := by
      apply congrArg w
      funext k; by_cases e : k=j <;> simp [Function.update,e]
    exact fun a b i j => Subtype.ext ((image a b i).trans ((hw.2.2 a.val b.val i j).trans (image a b j).symm))
  let κ := pullCongr hom δ
  let F : FullTrace op κ := {
    rel a b c d := ∃ u v, T.rel a.val b.val u v ∧ T.rel c.val d.val u v
    closed a b c d h := by
      choose u v h₁ h₂ using h
      exact ⟨w u,w v,T.op _ _ _ _ h₁,T.op _ _ _ _ h₂⟩
    trace a b := ⟨b.val,b.val,(trace _ _).mp (ν.trans (ν.symm a.property) b.property),(trace _ _).mp (ν.refl _)⟩
    reflects := fun ⟨_,_,e,f⟩ => (T.reflects e).trans (T.reflects f).symm }
  have read (a b : B) : F.anchor a b ↔ T.left.rel a.val b.val :=
    ⟨fun ⟨_,_,u,v,h,_⟩ => ⟨u,v,h⟩,fun ⟨u,v,h⟩ => ⟨a,b,u,v,h,h⟩⟩
  let α := F.specialAnchor wn (specialSub hom Subtype.val_injective sp)
    (fun {a b c d} h ac bd => (read c d).mpr (T.left.saturated ((read a b).mp h) ac bd))
  exact ⟨α.toSetoid,read⟩

theorem differenceOfStrictSelfTrace [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    (ir : IrreducibleFork δ) (S : Bridge δ δ) (diag : ∀ a, S.trace a a)
    (strict : ∃ a b, S.trace a b ∧ ¬ δ.r a b) :
    ∃ L : DifferenceLayer w, L.lower = δ ∧ ∃ a b, L.upper.r a b ∧ ¬ δ.r a b := by
  obtain ⟨T,ν,tr,above⟩ := congruenceTraceAbove ir S diag
  let link (a b : A) := ν.r a b ∧ T.left.rel a b
  have le {a b} (h : δ.r a b) : link a b :=
    ⟨(tr _ _).mpr (T.changeR ((tr a a).mp (ν.refl _)) h h),T.left.saturated (T.left.diagonal _) (δ.refl _) h⟩
  have symm {a b} (h : link a b) : link b a := by
    let B := {x | ν.r a x}
    let x : B := ⟨a,ν.refl a⟩
    let y : B := ⟨b,h.1⟩
    obtain ⟨ρ,read⟩ := localAnchor hw sp T ν tr a
    exact ⟨ν.symm h.1,(read y x).mp (ρ.symm ((read x y).mpr h.2))⟩
  have trans {a b c} (h : link a b) (k : link b c) : link a c := by
    let B := {u | ν.r a u}
    let x : B := ⟨a,ν.refl a⟩
    let y : B := ⟨b,h.1⟩
    let z : B := ⟨c,ν.trans h.1 k.1⟩
    obtain ⟨ρ,read⟩ := localAnchor hw sp T ν tr a
    exact ⟨z.property,(read x z).mp (ρ.trans ((read x y).mpr h.2) ((read y z).mpr k.2))⟩
  let upper : Congruence w := { r := link
                                iseqv := ⟨fun a => le (δ.refl a),symm,trans⟩
                                stable := fun h => ⟨ν.stable (fun j => (h j).1),T.left.closed _ _ (fun j => (h j).2)⟩ }
  let L : DifferenceLayer w := {
    lower := δ
    upper := upper
    le := fun _ _ h => le h
    diff a b c d := ∃ u v, T.rel a b u v ∧ T.rel c d u v
    stable a b c d h := by choose u v e f using h; exact ⟨w u,w v,T.op _ _ _ _ e,T.op _ _ _ _ f⟩
    diagonals a b h := ⟨b,b,(tr _ _).mp h.1,(tr _ _).mp (ν.refl _)⟩
    identical a b h := by obtain ⟨u,v,e⟩ := h.2; exact ⟨u,v,e,e⟩
    detects := fun ⟨_,_,e,f⟩ => (T.reflects e).trans (T.reflects f).symm }
  let N : AnchorRelation δ := {
    rel := ν.r
    closed := fun _ _ h => ν.stable h
    saturated := fun h l r => ν.trans (ν.symm (le l).1) (ν.trans h (le r).1)
    diagonal := ν.refl
    off := strict.imp (fun a => Exists.imp (fun b h => ⟨above a b h.1,h.2⟩)) }
  obtain ⟨a,b,u,v,off⟩ := ir N T.left
  exact ⟨L,rfl,a,b,⟨u,v⟩,off⟩

end
end Question13.Geometry.LinearDescent.Fibres
