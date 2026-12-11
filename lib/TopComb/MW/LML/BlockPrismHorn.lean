module

public import TopComb.MW.LML.BlockPrism

@[expose] public section

/-! # Extending the boundary concordance of a simplex before correcting its section -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti UKCollar
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} {B : Set E} {S : Set F} {p : F} {γ : E → E × F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The standard copy of a product at the top of the corresponding prism. -/
def blockTopSlice (B : Set E) (S : Set F) : PLEquiv (B ×ˢ S) (level B 1 ×ˢ S) := by
  let f := ContinuousLinearMap.fst ℝ E F
  let g := ContinuousLinearMap.snd ℝ E F
  let a := ContinuousLinearMap.fst ℝ (E × ℝ) F
  let b := ContinuousLinearMap.snd ℝ (E × ℝ) F
  let h := (ContinuousLinearMap.fst ℝ E ℝ).comp a
  exact PLEquiv.ofInverse atPrismTop (fun z => (z.1.1,z.2))
    (((isPLOn_continuousAffineMap f.toContinuousAffineMap _).prodMk (isPLOn_const' (1:ℝ) _)).prodMk
      (isPLOn_continuousAffineMap g.toContinuousAffineMap _))
    ((isPLOn_continuousAffineMap h.toContinuousAffineMap _).prodMk (isPLOn_continuousAffineMap b.toContinuousAffineMap _))
    (fun _ q => ⟨⟨q.1,rfl⟩,q.2⟩) (fun _ q => ⟨q.1.1,q.2⟩) (fun _ _ => rfl)
    (fun z q => Prod.ext (Prod.ext rfl q.1.2.symm) rfl)

theorem blockBoundary_poly (hB : IsPLBallE d B) : IsCompactPolyhedron (plBoundary d B) := by
  cases d with
  | zero => rw [plBoundary_zero];exact isCompactPolyhedron_empty
  | succ j => exact hB.isPLSphere_plBoundary.isPLManifold.1

/-- Gluing an arbitrary wall motion to the identity on the bottom preserves
every marked subset of its parameter space. -/
theorem exists_horn_from_wall (hB : IsPLBallE d B) (hs : IsCompactPolyhedron S)
    (W : PLEquiv (blockPrism (plBoundary d B) S) (blockPrism (plBoundary d B) S))
    (top : ∀ z : blockPrism (plBoundary d B) S, (W.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1)
    (bottom : ∀ z : blockPrism (plBoundary d B) S, z.val.1.2 = 0 → W.toHomeomorph z = z) :
    ∃ U : PLEquiv (horn d B ×ˢ S) (horn d B ×ˢ S),
      U.MapsPair (rim d B ×ˢ S) (rim d B ×ˢ S) ∧
      (∀ z : horn d B ×ˢ S, z.val ∈ level B 0 ×ˢ S → U.toHomeomorph z = z) ∧
      (∀ z : horn d B ×ˢ S, ∀ h : z.val ∈ blockPrism (plBoundary d B) S,
        (U.toHomeomorph z).val = (W.toHomeomorph ⟨z.val,h⟩).val) ∧
      ∀ A : Set F, (∀ z : blockPrism (plBoundary d B) S, (W.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A) →
        ∀ z : horn d B ×ˢ S, (U.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A := by
  let X := level B 0 ×ˢ S
  let Y := blockPrism (plBoundary d B) S
  have hX := isCompactPolyhedron_prod (level_ball hB 0).isCompactPolyhedron' hs
  have hY := prism_poly (blockBoundary_poly hB) hs
  have join : X ∪ Y = horn d B ×ˢ S := by rw [horn,union_prod]
  have fix (z : (E × ℝ) × F) (hx : z ∈ X) (hy : z ∈ Y) : W.toHomeomorph ⟨z,hy⟩ = ⟨z,hy⟩ := bottom _ hx.1.2
  obtain ⟨u,ux,uy⟩ := PLEquiv.exists_union hX hY (PLEquiv.refl X) W
    (fun z hx hy => (congrArg Subtype.val (fix z hx hy)).symm)
    (fun z h => ⟨z,h.1,h.2,rfl⟩)
  let U := u.cast join join
  have bx (z : horn d B ×ˢ S) (hx : z.val ∈ X) : U.toHomeomorph z = z :=
    Subtype.ext ((PLEquiv.cast_apply ..).trans (ux _ hx))
  have sy (z : horn d B ×ˢ S) (hy : z.val ∈ Y) :
      (U.toHomeomorph z).val = (W.toHomeomorph ⟨z.val,hy⟩).val := (PLEquiv.cast_apply ..).trans (uy _ hy)
  have rimTime (z : horn d B ×ˢ S) : z.val ∈ rim d B ×ˢ S ↔ z.val.1.2 = 1 := by
    constructor
    · exact fun h => h.1.2
    · intro h
      exact ⟨horn_inter_top.le ⟨z.2.1,(horn_subset z.2.1).1,h⟩,z.2.2⟩
  have edge : U.MapsPair (rim d B ×ˢ S) (rim d B ×ˢ S) := by
    intro z
    rw [rimTime,rimTime]
    rcases join.ge z.2 with hx | hy
    · rw [bx z hx]
    · rw [sy z hy];exact top _
  refine ⟨U,edge,bx,sy,fun A h z => ?_⟩
  rcases join.ge z.2 with hx | hy
  · rw [bx z hx]
  · rw [sy z hy]
    exact h _

/-- The given motion on the wall of a block extends over the prism with the bottom
fixed and the top preserved setwise. -/
theorem exists_extend_block_wall (hB : IsPLBallE d B) (hs : IsCompactPolyhedron S)
    (W : SectionMotion (plBoundary d B) S p γ) :
    ∃ V : PLEquiv (blockPrism B S) (blockPrism B S),
      (∀ z : blockPrism B S, (V.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1) ∧
      (∀ z : blockPrism B S, z.val.1.2 = 0 → V.toHomeomorph z = z) ∧
      ∀ z : blockPrism (plBoundary d B) S,
        (V.toHomeomorph ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩).val = (W.map.toHomeomorph z).val := by
  obtain ⟨U,edge,bx,sy,_⟩ := exists_horn_from_wall hB hs W.map W.top W.bottom
  obtain ⟨V,hV,hU⟩ := TopComb.MW.LML.BlockHorn.extend hB U edge
  have vt (z : blockPrism B S) : z.val ∈ level B 1 ×ˢ S ↔ z.val.1.2 = 1 :=
    ⟨fun h => h.1.2,fun h => ⟨⟨z.2.1.1,h⟩,z.2.2⟩⟩
  refine ⟨V,fun z => (vt _).symm.trans ((hV z).trans (vt z)),fun z h => ?_,fun z => ?_⟩
  · have hx : z.val ∈ level B 0 ×ˢ S := ⟨⟨z.2.1.1,h⟩,z.2.2⟩
    let w : horn d B ×ˢ S := ⟨z.val,Or.inl hx.1,hx.2⟩
    exact Subtype.ext ((hU w).trans (congrArg Subtype.val (bx w hx)))
  · let w : horn d B ×ˢ S := ⟨z.val,Or.inr z.2.1,z.2.2⟩
    exact (hU w).trans (sy w z.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Restricting to the top gives a pointwise product-block automorphism. -/
theorem exists_block_top (V : PLEquiv (blockPrism B S) (blockPrism B S))
    (top : ∀ z : blockPrism B S, (V.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1) :
    ∃ t : PLEquiv (B ×ˢ S) (B ×ˢ S), ∀ x : B ×ˢ S,
      (V.toHomeomorph ⟨atPrismTop x.val,atPrismTop_mem x.2⟩).val = atPrismTop (t.toHomeomorph x).val := by
  let T := level B 1 ×ˢ S
  have sub : T ⊆ blockPrism B S := fun _ h => ⟨top_subset h.1,h.2⟩
  have iffT (z : blockPrism B S) : z.val ∈ T ↔ z.val.1.2 = 1 :=
    ⟨fun h => h.1.2,fun h => ⟨⟨z.2.1.1,h⟩,z.2.2⟩⟩
  have mark : V.MapsPair T T := fun z => (iffT _).trans ((top z).trans (iffT _).symm)
  let v := V.restrictPair sub sub mark
  let g := blockTopSlice B S
  let t := (g.trans v).trans g.symm
  refine ⟨t,fun x => ?_⟩
  have eq : g.toHomeomorph (t.toHomeomorph x) = v.toHomeomorph (g.toHomeomorph x) :=
    g.toHomeomorph.apply_symm_apply _
  exact (V.restrictPair_apply sub sub mark (g.toHomeomorph x)).symm.trans (congrArg Subtype.val eq.symm)

end TopComb.MW.LinearFrame.LML
