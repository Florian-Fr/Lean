module

public import TopComb.Homotopy.GrassmannHomotopy
public import TauCeti.Topology.Grassmannian.Map
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Powers
public import TopComb.Homotopy.GrassmannFrames

public section

/-!
# Stability of complex Grassmannians

Stability under complex linear isometric embeddings of the ambient space.
The map on each unitary frame fiber is a homeomorphism.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannStability.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti TauCeti.finiteGrassmannian ContinuousMap
open scoped InnerProductSpace

variable {r n N : ℕ}
variable (L : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))

private def coordMap : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  (EuclideanSpace.equiv _ ℂ).toLinearMap.comp
    (L.toLinearMap.comp (EuclideanSpace.equiv _ ℂ).symm.toLinearMap)

private theorem coordMap_injective : Function.Injective (coordMap L) :=
  (EuclideanSpace.equiv _ ℂ).injective.comp (L.injective.comp (EuclideanSpace.equiv _ ℂ).symm.injective)

/-- Send a plane to its image under an ambient linear isometry. -/
def grassmannIsometricMap (r : ℕ) : C(CGr r n, CGr r N) :=
  ⟨finiteGrassmannian.map (coordMap L) (coordMap_injective L),
    finiteGrassmannian.continuous_map _ _ (coordMap L).continuous_of_finiteDimensional⟩

/-- The image plane, read in Euclidean coordinates, is the linear image of the original plane. -/
theorem grassmannIsometricMap_toEuclidean (V : CGr r n) :
    (grassmannIsometricMap L r V).toEuclidean = V.toEuclidean.map L.toLinearMap := by
  ext x
  rw [mem_toEuclidean]
  change WithLp.ofLp x ∈ (finiteGrassmannian.map (coordMap L) _ V).val ↔ _
  rw [finiteGrassmannian.coe_map]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨WithLp.toLp 2 v, mem_toEuclidean.mpr hv, (WithLp.equiv 2 _).injective he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨WithLp.ofLp v, mem_toEuclidean.mp hv, rfl⟩

private def frameImage (f : finiteOrthonormalFrame ℂ r n) : finiteOrthonormalFrame ℂ r N :=
  ⟨fun i => coordMap L (f.val i), by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (L (WithLp.toLp 2 (f.val i))) (L (WithLp.toLp 2 (f.val j))) = _
    rw [L.inner_map_map]
    exact orthonormal_iff_ite.mp f.property i j⟩

private theorem frameImage_injective : Function.Injective (frameImage (r := r) L) := by
  intro f g h
  exact Subtype.ext (funext fun i => coordMap_injective L (congrFun (congrArg Subtype.val h) i))

private theorem frameImage_smul (A : Unitary r) (f : finiteOrthonormalFrame ℂ r n) :
    frameImage L (A • f) = A • frameImage L f := by
  apply Subtype.ext
  funext j
  simp only [frameImage, finiteOrthonormalFrame.coe_smul, map_sum, map_smul]

private theorem span_frameImage (f : finiteOrthonormalFrame ℂ r n) :
    frameSpan (frameImage L f).toFullRankFrame = grassmannIsometricMap L r (frameSpan f.toFullRankFrame) := by
  have hf : (frameImage L f).toFullRankFrame =
      finiteFullRankFrame.map (coordMap L) (coordMap_injective L) f.toFullRankFrame := by
    apply Subtype.ext
    simp only [finiteOrthonormalFrame.coe_toFullRankFrame, finiteFullRankFrame.coe_map, frameImage]
    rfl
  rw [hf, frameSpan_map]
  rfl

private def frameBundleMap : C(GrassFrameBundle r n, GrassFrameBundle r N) :=
  (⟨(grassmannFrameHomeomorph r N).symm, (grassmannFrameHomeomorph r N).symm.continuous⟩ : C(_, _)).comp <|
    (⟨frameImage L, (continuous_pi fun i => (coordMap L).continuous_of_finiteDimensional.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _⟩ :
        C(finiteOrthonormalFrame ℂ r n, finiteOrthonormalFrame ℂ r N)).comp
      ⟨grassmannFrameHomeomorph r n, (grassmannFrameHomeomorph r n).continuous⟩

private theorem frameBundle_square :
    CommSq (_root_.TopCat.ofHom (frameBundleMap (r := r) L)) (grassmannFrameProjection r n)
      (grassmannFrameProjection r N) (_root_.TopCat.ofHom (grassmannIsometricMap L r)) := by
  constructor
  ext p : 1
  change ((grassmannFrameHomeomorph r N).symm (frameImage L ((grassmannFrameHomeomorph r n) p))).proj = _
  rw [← grassmannFrameHomeomorph_span, Homeomorph.apply_symm_apply, span_frameImage, grassmannFrameHomeomorph_span]
  rfl

private theorem frameFiber_bijective (b : CGr r n) :
    Function.Bijective ((frameBundle_square L).fiberMap b) := by
  let φ := grassmannFrameHomeomorph r n
  let ψ := grassmannFrameHomeomorph r N
  constructor
  · intro x y h
    apply Subtype.ext
    apply φ.injective
    apply frameImage_injective L
    apply ψ.symm.injective
    exact ((frameBundle_square L).fiberMap_apply_coe b x).symm.trans
      ((congrArg Subtype.val h).trans ((frameBundle_square L).fiberMap_apply_coe b y))
  · intro y
    let x := (grassmannFrameFiber b).symm 1
    have hx : frameSpan (φ x.val).toFullRankFrame = b := (grassmannFrameHomeomorph_span _).trans x.property
    have hy : frameSpan (ψ y.val).toFullRankFrame = grassmannIsometricMap L r b :=
      (grassmannFrameHomeomorph_span _).trans y.property
    obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp ((span_frameImage L _).trans
      ((congrArg (grassmannIsometricMap L r) hx).trans hy.symm))
    change A • frameImage L (φ x.val) = ψ y.val at hA
    let q := φ.symm (A • φ x.val)
    have hq : (grassmannFrameProjection r n) q = b := by
      change q.proj = b
      rw [← grassmannFrameHomeomorph_span]
      change frameSpan (φ (φ.symm _)).toFullRankFrame = b
      rw [φ.apply_symm_apply, frameSpan_toFullRankFrame_smul, hx]
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    rw [CommSq.fiberMap_apply_coe]
    change ψ.symm (frameImage L (φ (φ.symm _))) = y.val
    rw [φ.apply_symm_apply, frameImage_smul, hA, ψ.symm_apply_apply]

/-- The map between corresponding unitary frame fibers is a homeomorphism. -/
private def frameFiberHomeomorph (b : CGr r n) :
    (grassmannFrameProjection r n).fiber b ≃ₜ (grassmannFrameProjection r N).fiber (grassmannIsometricMap L r b) := by
  have : CompactSpace ((grassmannFrameProjection r n).fiber b) := (grassmannFrameFiber b).symm.compactSpace
  have : T2Space ((grassmannFrameProjection r N).fiber (grassmannIsometricMap L r b)) :=
    (grassmannFrameFiber _).symm.t2Space
  exact ((frameBundle_square L).fiberMap b).hom.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (frameFiber_bijective L b))

private theorem grassBoundary_injective {d : ℕ} {b : CGr r n} (e : (grassmannFrameProjection r n).fiber b)
    (hr : r ≤ n) (hd : d+1 ≤ 2*(n-r)) [Nonempty (Fin d)] :
    Function.Injective (TauCeti.TopCat.fibrationBoundary (N := Fin d) (grassmann_frame_serre r n) e) := by
  let hp := grassmann_frame_serre r n
  let δ := TauCeti.TopCat.fibrationBoundaryHom (N := Fin d) hp e
  have ht := grassmannFrame_groups_vanish hr e.val (M := Option (Fin d)) (by simpa using hd)
  rw [← TauCeti.TopCat.coe_fibrationBoundaryHom]
  apply (injective_iff_map_eq_one δ).2
  intro a ha
  rw [TauCeti.TopCat.coe_fibrationBoundaryHom, HomotopyGroup.one_def] at ha
  obtain ⟨c, rfl⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 ha
  rw [Subsingleton.elim c 1, HomotopyGroup.map_one]

private theorem grassBoundary_surjective {d : ℕ} {b : CGr r n} (e : (grassmannFrameProjection r n).fiber b)
    (hr : r ≤ n) (hd : d ≤ 2*(n-r)) :
    Function.Surjective (TauCeti.TopCat.fibrationBoundary (N := Fin d) (grassmann_frame_serre r n) e) := by
  have := grassmannFrame_groups_vanish hr e.val (M := Fin d) (by simpa using hd)
  exact TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton (grassmann_frame_serre r n)

private theorem frameFiber_pi_bijective (d : ℕ) {b : CGr r n} (e : (grassmannFrameProjection r n).fiber b) :
    Function.Bijective (HomotopyGroup.map (N := Fin d) ((frameBundle_square L).fiberMap b).hom
      (rfl : (frameBundle_square L).fiberMap b e = _)) := by
  let f := frameFiberHomeomorph L b
  exact (f.toHomotopyEquiv.isWeakHomotopyEquivalence.bijective d e)

/-- Enlarging the ambient space induces a `2(n−r)+1`-connected inclusion of rank-`r` Grassmannians. -/
theorem complex_grassmannian_inclusion_connected (hr : r < n) (hn : n < N) :
    (grassmannIsometricMap L r).IsNConnected (2*(n-r)+1) := by
  let g := grassmannIsometricMap L r
  have hs := complex_grassmannian_simply_connected hr
  have ht := complex_grassmannian_simply_connected (hr.trans hn)
  have low {s t : ℕ} (h : s < t) (k : ℕ) (hk : k < 2) (b : CGr s t) :
      Subsingleton (HomotopyGroup (Fin k) (CGr s t) b) := by
    have := complex_grassmannian_simply_connected h
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).1 inferInstance
    · exact (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton
  constructor
  · intro y
    exact ⟨Classical.arbitrary _, PathConnectedSpace.joined _ _⟩
  · intro k hk b
    by_cases h : k < 2
    · have := low hr _ h b
      exact Function.injective_of_subsingleton _
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    let e := (grassmannFrameFiber b).symm 1
    rw [HomotopyGroup.map_eq_congrEquiv_symm_comp g rfl (finSuccEquiv d)]
    apply (Equiv.injective _).comp
    refine Function.Injective.comp ?_ (Equiv.injective _)
    intro a a' he
    apply grassBoundary_injective e hr.le (by omega : d+1 ≤ 2*(n-r))
    apply (frameFiber_pi_bijective L d e).injective
    rw [← TauCeti.TopCat.fibrationBoundary_map (frameBundle_square L) (grassmann_frame_serre r n)
      (grassmann_frame_serre r N), ← TauCeti.TopCat.fibrationBoundary_map (frameBundle_square L)
      (grassmann_frame_serre r n) (grassmann_frame_serre r N)]
    exact congrArg _ he
  · intro k hk b
    by_cases h : k < 2
    · have := low (hr.trans hn) _ h (g b)
      exact Function.surjective_to_subsingleton _
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    let e := (grassmannFrameFiber b).symm 1
    let e' := (frameBundle_square L).fiberMap b e
    rw [HomotopyGroup.map_eq_congrEquiv_symm_comp g rfl (finSuccEquiv d)]
    apply (Equiv.surjective _).comp
    refine Function.Surjective.comp ?_ (Equiv.surjective _)
    intro a'
    let v := TauCeti.TopCat.fibrationBoundary (N := Fin d) (grassmann_frame_serre r N) e' a'
    obtain ⟨w, hw⟩ := (frameFiber_pi_bijective L d e).surjective v
    obtain ⟨a, ha⟩ := grassBoundary_surjective e hr.le (by omega : d ≤ 2*(n-r)) w
    refine ⟨a, grassBoundary_injective e' (hr.trans hn).le (by omega : d+1 ≤ 2*(N-r)) ?_⟩
    exact (TauCeti.TopCat.fibrationBoundary_map (e := e) (frameBundle_square L)
      (grassmann_frame_serre r n) (grassmann_frame_serre r N) a).trans
      ((congrArg _ ha).trans hw)

end TopComb.Geometry
