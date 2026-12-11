module

public import TopComb.MW.LML.BlockWallLift
public import TopComb.MW.LML.BlockPrismInduction

@[expose] public section

/-! # Extending a base-block corner concordance across its disk fibers -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def switchPrism (z : (E × ℝ) × F) : (F × ℝ) × E := ((z.2,z.1.2),z.1.1)

theorem switchPrism_pl (X : Set ((E × ℝ) × F)) : TauCeti.IsPLOn switchPrism X := by
  have h := isPLOn_prod_iff.1 (isPLOn_id X)
  have j := isPLOn_prod_iff.1 h.1
  exact (h.2.prodMk j.2).prodMk j.1

def prismSwitch (B : Set E) (S : Set F) : PLEquiv (blockPrism B S) (blockPrism S B) :=
  PLEquiv.ofInverse switchPrism switchPrism (switchPrism_pl _) (switchPrism_pl _)
    (fun _ h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩) (fun _ h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

def interchange {B : Set E} {S : Set F} (W : PLEquiv (blockPrism B S) (blockPrism B S)) :
    PLEquiv (blockPrism S B) (blockPrism S B) := (prismSwitch S B).trans (W.trans (prismSwitch B S))

private abbrev sw {B : Set E} {S : Set F} (z : blockPrism B S) : blockPrism S B :=
  ⟨switchPrism z.val,⟨z.2.2,z.2.1.2⟩,z.2.1.1⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {d : ℕ} {B : Set E} {D : Set F} {p : F} {γ : E → E × F}

/-- Fill the disk fibers while preserving the zero section at the top, all
marked base blocks throughout, and the complete corner concordance. -/
theorem SectionMotion.lift_to_disk (W : SectionMotion B (plBoundary (d+1) D) p γ)
    (hB : IsCompactPolyhedron B) (hD : IsPLBallE (d+1) D) (o : D) (ho : o.val ∉ plBoundary (d+1) D) :
    ∃ U : SectionMotion B D p γ,
      U.map.MapsPair (blockPrism B (plBoundary (d+1) D)) (blockPrism B (plBoundary (d+1) D)) ∧
      (∀ z : blockPrism B D, z.val.1.2 = 1 → z.val.2 = o.val → U.map.toHomeomorph z = z) ∧
      ∀ A : Set E, W.map.MapsPair (blockPrism A (plBoundary (d+1) D)) (blockPrism A (plBoundary (d+1) D)) →
        U.map.MapsPair (blockPrism A D) (blockPrism A D) := by
  let S := plBoundary (d+1) D
  let w := interchange W.map
  have wt (z : blockPrism S B) : (w.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1 := W.top (sw z)
  have wb (z : blockPrism S B) (h : z.val.1.2 = 0) : w.toHomeomorph z = z :=
    congrArg (fun y => sw y) (W.bottom (sw z) h)
  obtain ⟨v,vt,vb,vw,vc,vm⟩ := exists_lift_transverse_wall hD hB o ho w wt wb
  let u := interchange v
  have corner : blockPrism B S ⊆ blockPrism B D := fun _ h => ⟨h.1,plBoundary_subset _ _ h.2⟩
  have oncorner (z : blockPrism B S) : (u.toHomeomorph ⟨z.val,corner z.2⟩).val = (W.map.toHomeomorph z).val :=
    congrArg switchPrism (vw (sw z))
  have tr (x) (hx : x ∈ B) : γ x ∈ B ×ˢ D := ⟨(W.track x hx).1,plBoundary_subset _ _ (W.track x hx).2⟩
  let U : SectionMotion B D p γ := {
    map := u
    top := fun z => vt (sw z)
    bottom := fun z hz => congrArg (fun y => sw y) (vb (sw z) hz)
    track := tr
    section_top := fun x hx => (oncorner ⟨atPrismTop (γ x),atPrismTop_mem (W.track x hx)⟩).trans (W.section_top x hx) }
  refine ⟨U,TopComb.MW.LML.mapsPair_of_extends u W.map corner (fun z h => oncorner ⟨z,h⟩),fun z ht h => ?_,fun A mark => ?_⟩
  · exact congrArg (fun y => sw y) (vc (sw z) (Prod.ext h ht))
  · apply (prism_maps_iff u A).2
    intro z
    apply vm A (fun a => (prism_maps_iff W.map A).1 mark (sw a)) (sw z)

end TopComb.MW.LinearFrame.LML
