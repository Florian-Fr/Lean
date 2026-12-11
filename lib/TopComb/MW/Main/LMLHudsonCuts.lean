module

public import TopComb.MW.Main.LMLDisks
public import TopComb.MW.Main.LMLProductInduction
public import TopComb.Unknot.LMLHudsonParamCut
public import TopComb.Unknot.LMLHudsonSuccessor

@[expose] public section

/-!
# Simultaneous proper cuts of the two embedded products

Straighten the common north meridian, choose a single missing solid sector for both sheets,
and prescribe the same height on their common old boundary and in both source parametrizations.
The induced cuts consist of two proper ball pairs on each side and an identically parametrized
product on the seam.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb.MW.LML

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def imageParam {B X : Set E} {W : Set F} {S : Set G} (e : PLEquiv B W) (hX : X ⊆ B) (i : PLEquiv S X) :=
  i.trans (e.restrictPair hX (e.image_subset X) (e.mapsPair_image X))

private theorem imageParam_val {B X : Set E} {W : Set F} {S : Set G} (e : PLEquiv B W) (hX : X ⊆ B)
    (i : PLEquiv S X) (z : S) : ((imageParam e hX i).toHomeomorph z : F) =
    e.toHomeomorph ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩ :=
  PLEquiv.restrictPair_apply e hX (e.image_subset X) (e.mapsPair_image X) _

/-- Compatible cut heights in the original ball from a coordinate chart for the common meridian.
Neither ambient subdivision changes the prescribed product correspondence. -/
private theorem exists_product_heights {k m c : ℕ} (hc : k+(m+1)<c) {B X Y : Set E}
    (hB : TopComb.IsPLBallE (k+1+c+1) B) (hX : X ⊆ B) (hY : Y ⊆ B)
    (i : PLEquiv (complementaryProduct k (m+1)) X) (j : PLEquiv (complementaryProduct k (m+1)) Y)
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (k+1+c+1) B ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary (k+1+c+1) B ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z)
    (t : PLEquiv B (heightBox (k+1+c) (-1) 1))
    (mi : ∀ z, (t.toHomeomorph ⟨i.toHomeomorph z,hX (i.toHomeomorph z).2⟩).val ∈ flatDisk (k+1) c ↔
      z.val.2 = (northMeridian m).val)
    (mj : ∀ z, (t.toHomeomorph ⟨j.toHomeomorph z,hY (j.toHomeomorph z).2⟩).val ∈ flatDisk (k+1) c ↔
      z.val.2 = (northMeridian m).val) :
    ∃ (ε : ℝ) (f g : E → ℝ), 0 < ε ∧ ε < 1 ∧ LevelCutGeometry (k+1+c) B f ε ∧ LevelCutGeometry (k+1+c) B g ε ∧
      EqOn f g (plBoundary (k+1+c+1) B) ∧ (∀ z, f (i.toHomeomorph z) = productHeight k m z) ∧
        ∀ z, g (j.toHomeomorph z) = productHeight k m z := by
  let W := heightBox (k+1+c) (-1) 1
  let S := complementaryProduct k (m+1)
  let D := plBoundary (k+1+c+1) W
  have wb := heightBox_ball (k+1+c) (show -(1:ℝ)<1 by norm_num)
  have sc : IsCompactPolyhedron S := UKCollar.isCompactPolyhedron_prod
    (isCell_closedBall (k+1)).isCompactPolyhedron (isPLSphere_sphere m).isPLManifold.1
  let P := chartImage t X ∪ chartImage t Y
  have pc : IsCompactPolyhedron P := ((imageParam t hX i).isCompactPolyhedron sc).union ((imageParam t hY j).isCompactPolyhedron sc)
  have pd := (dimLE_complementaryProduct_image (imageParam t hX i)).union (dimLE_complementaryProduct_image (imageParam t hY j))
  obtain ⟨w,δ,hδ,_,_,miss⟩ := exists_meridianTongue (by exact_mod_cast hc) pc
    (union_subset (t.image_subset X) (t.image_subset Y)) pd
  let v := t.trans w
  let I := imageParam v hX i
  let J := imageParam v hY j
  let β := tongueGauge (k+1) c δ
  let H := {z ∈ W | β z ≤ 0}
  have bn (z) : 0 ≤ β z := le_max_left _ _
  have bh (z) (hz : z ∈ W) : β z = 0 ↔ z ∈ H := ⟨fun h => ⟨hz,h.le⟩, fun h => le_antisymm h.2 (bn z)⟩
  have hH := isCompactPolyhedron_sublevel wb.isCompactPolyhedron' (isPLOn_tongueGauge (k+1) c δ W) (fun z _ => bn z) 0
  have hρ : TauCeti.IsPLOn (productHeight k m) S := (isPLOn_sphereCutHeight m univ).comp
    (TauCeti.isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin (k+1) → ℝ) (Fin (m+1) → ℝ)).toContinuousAffineMap S)
    (fun _ _ => mem_univ _)
  have zi (z : S) : productHeight k m z = 0 ↔ (I.toHomeomorph z).val ∈ H := by
    let x : B := ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩
    rw [← bh _ (v.image_subset X (I.toHomeomorph z).2), imageParam_val]
    exact (sphereCutHeight_zero z.2.2).trans ((mi z).symm.trans
      (miss (t.toHomeomorph x) (Or.inl ⟨x,(i.toHomeomorph z).2,rfl⟩)).symm)
  have zj (z : S) : productHeight k m z = 0 ↔ (J.toHomeomorph z).val ∈ H := by
    let x : B := ⟨j.toHomeomorph z, hY (j.toHomeomorph z).2⟩
    rw [← bh _ (v.image_subset Y (J.toHomeomorph z).2), imageParam_val]
    exact (sphereCutHeight_zero z.2.2).trans ((mj z).symm.trans
      (miss (t.toHomeomorph x) (Or.inr ⟨x,(j.toHomeomorph z).2,rfl⟩)).symm)
  have ib (z) : (I.toHomeomorph z).val ∈ D ↔ z.val.1 ∈ sphere 0 1 := by
    rw [imageParam_val, v.image_plBoundary hB]; exact hi z
  have jb (z) : (J.toHomeomorph z).val ∈ D ↔ z.val.1 ∈ sphere 0 1 := by
    rw [imageParam_val, v.image_plBoundary hB]; exact hj z
  obtain ⟨ψ,χ,hψ,hχ,fd,si,sj⟩ := exists_parametrized_cutFunctions wb.isCompactPolyhedron' hH
    wb.isPLSphere_plBoundary.isPLManifold.1 sc (fun _ hz => hz.1) (plBoundary_subset _ _) (v.image_subset X) (v.image_subset Y)
    I J hρ (fun z _ => sphereCutHeight_nonneg m z.2) zi zj (fun z => (ib z).trans (jb z).symm) (by
      intro z h
      rw [imageParam_val, imageParam_val]
      exact congrArg (fun q : B => (v.toHomeomorph q).val) (Subtype.ext (agree z ((ib z).1 h))))
  obtain ⟨ε, gI, gJ, he, he1⟩ := ((eventually_tongueCutGeometry hδ bh hψ).and
    ((eventually_tongueCutGeometry hδ bh hχ).and ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ)<1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds)))).exists
  obtain ⟨Fv,_,_,_,ev,_⟩ := v.exists_maps
  have trans (s : ((Fin (k+1+c) → ℝ) × ℝ) → ℝ) (hs : LevelCutGeometry (k+1+c) W s ε) :
      LevelCutGeometry (k+1+c) B (s ∘ Fv) ε := by
    apply hs.of_plEquiv wb v.symm
    intro x
    have eqv : Fv (v.toHomeomorph.symm x) = x.val := (ev _).trans (congrArg Subtype.val (v.toHomeomorph.apply_symm_apply _))
    change (_ ↔ s (Fv (v.toHomeomorph.symm x)) ≤ ε) ∧ (_ ↔ s (Fv (v.toHomeomorph.symm x)) < ε)
    rw [eqv]; exact ⟨Iff.rfl,Iff.rfl⟩
  refine ⟨ε, ψ ∘ Fv, χ ∘ Fv, he, he1, trans ψ gI, trans χ gJ, fun x hx => ?_, fun z => ?_, fun z => ?_⟩
  · let p : B := ⟨x, plBoundary_subset _ _ hx⟩
    have h := fd ((v.image_plBoundary hB p).2 hx)
    change ψ (Fv p) = χ (Fv p)
    rwa [ev]
  · have eqv := (ev ⟨i.toHomeomorph z,hX (i.toHomeomorph z).2⟩).trans (imageParam_val v hX i z).symm
    exact (congrArg ψ eqv).trans (si z)
  · have eqv := (ev ⟨j.toHomeomorph z,hY (j.toHomeomorph z).2⟩).trans (imageParam_val v hY j z).symm
    exact (congrArg χ eqv).trans (sj z)

private theorem mem_markedMeridian_iff {k p : ℕ} {X K : Set E} (i : PLEquiv (complementaryProduct k p) X)
    (θ : sphere (0 : Fin p → ℝ) 1) (u : PLEquiv (closedBall (0 : Fin (k+1) → ℝ) 1) K)
    (hu : ∀ x, (u.toHomeomorph x : E) = i.toHomeomorph (meridianPoint θ x)) (z : complementaryProduct k p) :
    (i.toHomeomorph z : E) ∈ K ↔ z.val.2 = θ.val := by
  constructor
  · intro hz
    obtain ⟨x, eq⟩ := u.toHomeomorph.surjective ⟨i.toHomeomorph z, hz⟩
    have xy : (i.toHomeomorph z : E) = i.toHomeomorph (meridianPoint θ x) :=
      (congrArg Subtype.val eq).symm.trans (hu x)
    exact congrArg (fun w : complementaryProduct k p => w.val.2) (i.toHomeomorph.injective (Subtype.ext xy))
  · intro hz
    let x : closedBall (0 : Fin (k+1) → ℝ) 1 := ⟨z.val.1, z.2.1⟩
    have ez : meridianPoint θ x = z := Subtype.ext (Prod.ext rfl hz.symm)
    exact ((hu x).trans (congrArg (fun w => (i.toHomeomorph w : E)) ez)) ▸ (u.toHomeomorph x).2

/-- The successor cut needed for relative product unknotting exists in the full Hudson range.
The ambient boundary, original parametrizations and entire overlap are prescribed pointwise. -/
theorem productCutConstruction (k m a : ℕ) (range : 2*k+(m+2)+3 ≤ a+2) : ProductCutConstruction k m a := by
  intro E _ _ _ B X Y hB hX hY i j hi hj agree north
  let θ := northMeridian (m+1)
  obtain ⟨K, u, hK, hu⟩ := exists_meridianBall hB hX i hi θ
  let c := a-k
  have dim : k+1+c+1 = a+2 := by dsimp [c]; omega
  have dim' : k+1+c = a+1 := by omega
  have sd := unknotBallStmt_all' (k+1) (a+2) (by omega) E B K hK
  let W := heightBox (k+1+c) (-1) 1
  have sw : IsStdBallPair (a+2) (k+1) W (W ∩ flatDisk (k+1) c) := dim ▸ isStdBallPair_flatDisk (k+1) c
  obtain ⟨t, ht⟩ := sd.2.2.symm.trans sw.2.2
  have flat (x : B) : (t.toHomeomorph x).val ∈ flatDisk (k+1) c ↔ x.val ∈ K :=
    (and_iff_right (t.toHomeomorph x).2).symm.trans (ht x)
  have ik z := (flat ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩).trans (mem_markedMeridian_iff i θ u hu z)
  have jk z := (flat ⟨j.toHomeomorph z, hY (j.toHomeomorph z).2⟩).trans
    (mem_markedMeridian_iff j θ u (fun x => (hu x).trans (north x)) z)
  obtain ⟨ε, f, g, he, he1, cf, cg, fg, fi, gj⟩ := exists_product_heights (by dsimp [c]; omega)
    (dim.symm ▸ hB) hX hY i j (dim.symm ▸ hi) (dim.symm ▸ hj) agree t ik jk
  rw [dim'] at cf cg
  rw [dim] at fg
  obtain ⟨v, hv⟩ := (sourceProductCut k (m+1) he he1).2
  obtain ⟨C, capsC, _, _, vi, viEq, viP⟩ := exists_parametrized_ballPairCut hB hX cf he he1 i hi fi v hv
  obtain ⟨D, capsD, _, _, vj, vjEq, vjP⟩ := exists_parametrized_ballPairCut hB hY cg he he1 j hj gj v hv
  have ij (z) : (i.symm.trans j).toHomeomorph (i.toHomeomorph z) = j.toHomeomorph z :=
    congrArg j.toHomeomorph (i.toHomeomorph.symm_apply_apply z)
  refine ⟨⟨C, D, fun s x => ?_, fun s => ?_, vi, vj, viP, vjP, fun z => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := i.toHomeomorph.surjective x
    rw [capsC, capsD, ij]
    change (_ ∧ _) ↔ _ ∧ _
    rw [and_iff_right (hX (i.toHomeomorph z).2), and_iff_right (hY (j.toHomeomorph z).2), fi, gj]
  · rw [C.outside, D.outside, capsC, capsD]
    ext x
    by_cases hx : x ∈ plBoundary (a+2) B
    · change ((_ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
      rw [fg hx]
    · exact iff_of_false (fun h => hx h.2) (fun h => hx h.2)
  · let q := (⟨(v.toHomeomorph z).val,(v.toHomeomorph z).2.1⟩ : complementaryProduct k (m+2))
    have e : (⟨(vi.toHomeomorph z).val,(vi.toHomeomorph z).2.1⟩ : X) = i.toHomeomorph q :=
      Subtype.ext (viEq z)
    rw [e, ij]
    exact (vjEq z).symm

/-- Fixed-boundary unknotting of the complementary product in the full LML dimension range. -/
theorem fixedBoundaryProduct : FixedBoundaryProductStmt :=
  fixedBoundaryProductStmt_of_productCuts productCutConstruction

/-- Ball-pair recognition with the codimension bound `d − l ≥ k + 3` from the local-model proof.
The ambient equivalence realizes both prescribed maps pointwise. -/
theorem BallWithFace.extend_complementaryProduct [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {a l k p : ℕ} (D : BallWithFace a l E) (D' : BallWithFace a l F)
    (hp : 2 ≤ p) (hl : l = k+1+p) (codim : l+k+3 ≤ a+2)
    (f : PLEquiv D.face D'.face) (g : PLEquiv D.sheet D'.sheet) (trace : g.MapsPair D.face D'.face)
    (agree : ∀ x (hf : x ∈ D.face) (hs : x ∈ D.sheet), (f.toHomeomorph ⟨x,hf⟩ : F) = g.toHomeomorph ⟨x,hs⟩)
    (i : PLEquiv (complementaryProduct k p) (D.sheet ∩ D.outside))
    (proper : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+1) D.outside ↔ z.val.1 ∈ sphere 0 1) :
    ∃ Φ : PLEquiv D.ambient D'.ambient, Φ.MapsPair D.sheet D'.sheet ∧
      (∀ x (hx : x ∈ D.face), (Φ.toHomeomorph ⟨x,plBoundary_subset _ _ (D.face_sub hx)⟩ : F) = f.toHomeomorph ⟨x,hx⟩) ∧
      ∀ x (hx : x ∈ D.sheet), (Φ.toHomeomorph ⟨x,D.proper.1.2.2 hx⟩ : F) = g.toHomeomorph ⟨x,hx⟩ := by
  obtain ⟨Φ, hf, hg⟩ := D.extend_of_fixedBoundaryProduct D' hp hl (by omega) (by omega) (unknotBallStmt_all' _)
    fixedBoundaryProduct f g trace agree i proper
  exact ⟨Φ, mapsPair_of_extends Φ g D.proper.1.2.2 hg, hf, hg⟩

end TopComb.MW.LML
