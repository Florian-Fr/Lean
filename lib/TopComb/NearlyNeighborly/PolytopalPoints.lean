module

public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.BierSpheres.PolytopalSpheres
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.NearlyNeighborly.Goodman
public import TopComb.NearlyNeighborly.SupportingFaces
public import TopComb.Polytope.BoundarySphere
public import TopComb.Polytopes.GenericPolytopes

/-!
# Polytopal complexes and points in general position

* `TopComb.NearlyNeighborly.supportComplex`: the complex of the nonempty supported sets of a finite
  family of points.
* `TopComb.NearlyNeighborly.IsSupportedOn.isExactOn`: for points in general position such that all
  points are vertices, supported sets are exact.
* `TopComb.NearlyNeighborly.hNumber_supportComplex_sub`: the equations of Dehn and Sommerville for
  the complex of supported sets.
* `TopComb.NearlyNeighborly.eventually_isExactOn`: a set whose subsets are exact stays exact if the
  points move slightly.
* `TopComb.NearlyNeighborly.exists_isGenericOn_of_isPolytopal`: **the vertices of a polytopal
  complex whose faces have at most `d` vertices correspond to points in general position in a space
  of dimension `d` such that all faces are exact**.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 4.
-/

@[expose] public section

open Finset Topology PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.NearlyNeighborly

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E} {S σ τ : Finset ι}

/-- The complex of the nonempty supported sets. -/
def supportComplex (p : ι → E) (S : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ IsSupportedOn p S σ}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ h1 h2 => ⟨h2, h.2.mono h1⟩⟩

theorem mem_supportComplex : σ ∈ supportComplex p S ↔ σ.Nonempty ∧ IsSupportedOn p S σ := Iff.rfl

/-- If all points are vertices, then they are distinct. -/
theorem injOn_of_forall_isExactOn (hv : ∀ i ∈ S, IsExactOn p S {i}) :
    Set.InjOn p (S : Set ι) := by
  intro i hi j hj hij
  by_contra hne
  obtain ⟨-, l, c, h1, h2⟩ := hv i hi
  have h3 := h2 j hj fun h => hne (mem_singleton.1 h).symm
  rw [← hij, h1 i (mem_singleton_self i)] at h3
  exact lt_irrefl _ h3

theorem le_of_mem_convexHull {l : StrongDual ℝ E} {c : ℝ} (hl : ∀ i ∈ S, l (p i) ≤ c) {x : E}
    (hx : x ∈ convexHull ℝ (p '' (S : Set ι))) : l x ≤ c :=
  convexHull_min (t := {y | l y ≤ c}) (by rintro _ ⟨i, hi, rfl⟩; exact hl i hi)
    ((convex_Iic c).linear_preimage l.toLinearMap) hx

/-- If `{i}` is exact, then `p i` is a vertex of the hull. -/
theorem IsExactOn.mem_extremePoints [DecidableEq ι] {i : ι} (h : IsExactOn p S {i}) :
    p i ∈ (convexHull ℝ (p '' (S : Set ι))).extremePoints ℝ := by
  obtain ⟨h1, l, c, h2, h3⟩ := h
  have hi : i ∈ S := h1 (mem_singleton_self i)
  have hc : l (p i) = c := h2 i (mem_singleton_self i)
  have hle : ∀ j ∈ S, l (p j) ≤ c := fun j hj => by
    by_cases hji : j = i
    · exact (hji ▸ hc).le
    · exact (h3 j hj fun h => hji (mem_singleton.1 h)).le
  have key : ∀ x ∈ convexHull ℝ (p '' (S : Set ι)), l x = c → x = p i := fun x hx hlx => by
    obtain ⟨a, ha0, ha1, rfl⟩ := exists_weights hx
    have h4 : ∑ j ∈ S, a j * (c - l (p j)) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, ha1, one_mul, ← hlx, map_sum]
      simp
    have h5 : ∀ j ∈ S, j ≠ i → a j = 0 := fun j hj hji => by
      have h6 := (sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (ha0 j hj) (sub_nonneg.2 (hle j hj))).1 h4 j hj
      exact (mul_eq_zero.1 h6).resolve_right
        (sub_pos.2 (h3 j hj fun h => hji (mem_singleton.1 h))).ne'
    rw [sum_eq_single_of_mem i hi h5] at ha1
    rw [sum_eq_single_of_mem i hi fun j hj hji => by rw [h5 j hj hji, zero_smul], ha1, one_smul]
  refine mem_extremePoints_iff_left.2 ⟨subset_convexHull ℝ _ ⟨i, hi, rfl⟩, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h4⟩ := hxy
  refine key x hx (le_antisymm (le_of_mem_convexHull hle hx) ?_)
  have h5 := congrArg l h4
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc] at h5
  have h6 := mul_le_mul_of_nonneg_left (le_of_mem_convexHull hle hy) hb.le
  by_contra! h7
  have h8 := mul_lt_mul_of_pos_left h7 ha
  have h9 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

section Generic

variable [FiniteDimensional ℝ E]

/-- More than `dim E` points in general position span the space. -/
theorem IsGenericOn.vectorSpan_eq_top (hg : IsGenericOn p S) (hS : Module.finrank ℝ E < #S) :
    vectorSpan ℝ (p '' (S : Set ι)) = ⊤ := by
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hS)
  have h1 := (hg s hs hc.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
    (by rw [Fintype.card_coe, hc])
  rw [eq_top_iff, ← AffineSubspace.direction_top ℝ E E, ← h1, direction_affineSpan]
  refine vectorSpan_mono ℝ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hs i.2, rfl⟩

/-- A hyperplane contains at most `dim E` of the points in general position. -/
theorem IsGenericOn.card_filter_le (hg : IsGenericOn p S) {l : StrongDual ℝ E} (hl : l ≠ 0)
    (c : ℝ) : #{i ∈ S | l (p i) = c} ≤ Module.finrank ℝ E := by
  by_contra! h
  have h1 := IsGenericOn.vectorSpan_eq_top
    (fun s hs => hg s (hs.trans (filter_subset _ _)) : IsGenericOn p {i ∈ S | l (p i) = c}) h
  refine hl (ContinuousLinearMap.ext fun x => ?_)
  have h2 : vectorSpan ℝ (p '' (({i ∈ S | l (p i) = c} : Finset ι) : Set ι)) ≤
      LinearMap.ker l.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have h3 := (mem_filter.1 (mem_coe.1 hi)).2
    have h4 := (mem_filter.1 (mem_coe.1 hj)).2
    change l (p i - p j) = 0
    rw [map_sub, h3, h4, sub_self]
  rw [h1] at h2
  exact h2 (Submodule.mem_top (x := x))

theorem IsGenericOn.nonempty_interior (hg : IsGenericOn p S) (hS : Module.finrank ℝ E < #S) :
    (interior (convexHull ℝ (p '' (S : Set ι)))).Nonempty := by
  have hne : (p '' (S : Set ι)).Nonempty :=
    (coe_nonempty.2 (card_pos.1 (by omega))).image p
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty (hne.affineSpan ℝ), direction_affineSpan]
  exact hg.vectorSpan_eq_top hS

variable [DecidableEq ι] [DecidableEq E]

omit [DecidableEq ι] in
/-- The hull of points in general position is a simplicial polytope. -/
theorem IsGenericOn.isSimplicial (hg : IsGenericOn p S) (hS : Module.finrank ℝ E < #S)
    (hv : ∀ i ∈ S, IsExactOn p S {i}) :
    Convex.IsPolytope (convexHull ℝ (p '' (S : Set ι))) ∧
      IsSimplicial (convexHull ℝ (p '' (S : Set ι))) ∧
      Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (p '' (S : Set ι)))) = Module.finrank ℝ E := by
  have hinj := injOn_of_forall_isExactOn hv
  refine ⟨⟨S.image p, by rw [coe_image]⟩, ?_, ?_⟩
  · rw [← coe_image]
    refine Polytopes.isSimplicial_convexHull_of_generic (by rwa [card_image_of_injOn hinj])
      fun l c hl => ?_
    refine le_trans ?_ (hg.card_filter_le hl c)
    have h1 : {x | x ∈ S.image p ∧ l x = c} =
        p '' (({i ∈ S | l (p i) = c} : Finset ι) : Set ι) := by
      ext x
      simp only [mem_image, Set.mem_ofPred_eq, coe_filter, Set.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, h⟩
        exact ⟨i, ⟨hi, h⟩, rfl⟩
      · rintro ⟨i, ⟨hi, h⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, h⟩
    rw [h1]
    exact (Set.ncard_image_le (finite_toSet _)).trans (Set.ncard_coe_finset _).le
  · rw [vectorSpan_convexHull, hg.vectorSpan_eq_top hS, finrank_top]

omit [FiniteDimensional ℝ E] in
/-- The faces of the boundary complex of the hull are the images of the supported sets. -/
theorem image_mem_boundaryComplex_iff (hσS : σ ⊆ S) (hv : ∀ i ∈ S, IsExactOn p S {i}) :
    σ.image p ∈ boundaryComplex (convexHull ℝ (p '' (S : Set ι))) ↔ σ ∈ supportComplex p S := by
  have hmem : ∀ i ∈ S, p i ∈ convexHull ℝ (p '' (S : Set ι)) := fun i hi =>
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  rw [mem_boundaryComplex, mem_supportComplex, image_nonempty]
  refine and_congr_right fun hne => ?_
  obtain ⟨i₀, hi₀⟩ := hne
  constructor
  · rintro ⟨-, G, hG, hGP, hσG⟩
    have hσG' : ∀ i ∈ σ, p i ∈ G := fun i hi => hσG (mem_coe.2 (mem_image_of_mem p hi))
    obtain ⟨l, rfl⟩ := hG ⟨p i₀, hσG' i₀ hi₀⟩
    refine ⟨hσS, l, l (p i₀), fun i hi => (hσG' i₀ hi₀).2 _ (hmem i hi), fun i hi =>
      le_antisymm ((hσG' i₀ hi₀).2 _ (hmem i (hσS hi))) ((hσG' i hi).2 _ (hmem i₀ (hσS hi₀))), ?_⟩
    by_contra! h
    refine hGP (Set.Subset.antisymm (Set.sep_subset _ _) fun x hx => ⟨hx, fun y hy => ?_⟩)
    have h1 : ∀ y ∈ convexHull ℝ (p '' (S : Set ι)), l y ≤ l (p i₀) := (hσG' i₀ hi₀).2
    refine (h1 y hy).trans ?_
    exact convexHull_min (t := {y | l (p i₀) ≤ l y}) (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
      ((convex_Ici _).linear_preimage l.toLinearMap) hx
  · rintro ⟨-, l, c, h1, h2, j, hj, h3⟩
    refine ⟨?_, {x | x ∈ convexHull ℝ (p '' (S : Set ι)) ∧
      ∀ y ∈ convexHull ℝ (p '' (S : Set ι)), l y ≤ l x}, fun _ => ⟨l, rfl⟩, fun h => ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact (hv i (hσS hi)).mem_extremePoints
    · have h4 := hmem j hj
      rw [← h] at h4
      have h5 := h4.2 _ (hmem i₀ (hσS hi₀))
      rw [h2 i₀ hi₀] at h5
      exact h5.not_gt h3
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact ⟨hmem i (hσS hi), fun y hy => (le_of_mem_convexHull h1 hy).trans_eq (h2 i hi).symm⟩

/-- For points in general position supported sets are exact. -/
theorem IsSupportedOn.isExactOn (h : IsSupportedOn p S σ) (hg : IsGenericOn p S)
    (hS : Module.finrank ℝ E < #S) (hv : ∀ i ∈ S, IsExactOn p S {i}) : IsExactOn p S σ := by
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact isExactOn_empty p S
  obtain ⟨hP, hsimp, -⟩ := hg.isSimplicial hS hv
  have hσS := h.1
  have hmem := (image_mem_boundaryComplex_iff hσS hv).2 ⟨hne, h⟩
  obtain ⟨hF, -, -⟩ := isFace_convexHull hP hsimp hmem
  obtain ⟨i₀, hi₀⟩ := hne
  have hin : ∀ i ∈ σ, p i ∈ convexHull ℝ ((σ.image p : Finset E) : Set E) := fun i hi =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem p hi))
  obtain ⟨l, hl⟩ := hF ⟨p i₀, hin i₀ hi₀⟩
  have hmax : ∀ i ∈ σ, ∀ y ∈ convexHull ℝ (p '' (S : Set ι)), l y ≤ l (p i) := fun i hi => by
    have h1 := hin i hi
    rw [hl] at h1
    exact h1.2
  have hmemS : ∀ i ∈ S, p i ∈ convexHull ℝ (p '' (S : Set ι)) := fun i hi =>
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  refine ⟨hσS, l, l (p i₀), fun i hi => le_antisymm (hmax i₀ hi₀ _ (hmemS i (hσS hi)))
    (hmax i hi _ (hmemS i₀ (hσS hi₀))), fun j hj hjσ => ?_⟩
  refine lt_of_le_of_ne (hmax i₀ hi₀ _ (hmemS j hj)) fun he => hjσ ?_
  have h2 : p j ∈ convexHull ℝ ((σ.image p : Finset E) : Set E) := by
    rw [hl]
    exact ⟨hmemS j hj, fun y hy => he ▸ hmax i₀ hi₀ y hy⟩
  have h3 : p j ∈ ((σ.image p : Finset E) : Set E) := by
    rw [← extremePoints_inter_convexHull hP hmem]
    exact ⟨(hv j hj).mem_extremePoints, h2⟩
  obtain ⟨i, hi, hij⟩ := mem_image.1 (mem_coe.1 h3)
  exact injOn_of_forall_isExactOn hv (hσS hi) hj hij ▸ hi

omit [FiniteDimensional ℝ E] in
theorem faceCount_supportComplex (hv : ∀ i ∈ S, IsExactOn p S {i}) (j : ℕ) :
    (supportComplex p S).faceCount j =
      (boundaryComplex (convexHull ℝ (p '' (S : Set ι)))).faceCount j := by
  have hinj := injOn_of_forall_isExactOn hv
  have hcard : ∀ s ⊆ S, #(s.image p) = #s := fun s hs => card_image_of_injOn (hinj.mono hs)
  rw [faceCount_def, faceCount_def]
  refine Set.ncard_congr (fun s _ => s.image p) ?_ ?_ ?_
  · rintro s ⟨hs, hc⟩
    exact ⟨(image_mem_boundaryComplex_iff hs.2.1 hv).2 hs, by rw [hcard s hs.2.1, hc]⟩
  · rintro s t ⟨hs, -⟩ ⟨ht, -⟩ h
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, hij⟩ := mem_image.1 (h ▸ mem_image_of_mem p hi : p i ∈ t.image p)
      exact hinj (ht.2.1 hj) (hs.2.1 hi) hij ▸ hj
    · intro hi
      obtain ⟨j, hj, hij⟩ := mem_image.1 (h ▸ mem_image_of_mem p hi : p i ∈ s.image p)
      exact hinj (hs.2.1 hj) (ht.2.1 hi) hij ▸ hj
  · rintro t ⟨ht, hc⟩
    have h1 : ∀ x ∈ t, ∃ i ∈ S, p i = x := fun x hx =>
      extremePoints_convexHull_subset (ht.2.1 (mem_coe.2 hx))
    have h2 : ({i ∈ S | p i ∈ t} : Finset ι).image p = t := by
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (mem_filter.1 hi).2
      · intro hx
        obtain ⟨i, hi, rfl⟩ := h1 x hx
        exact ⟨i, mem_filter.2 ⟨hi, hx⟩, rfl⟩
    refine ⟨{i ∈ S | p i ∈ t}, ⟨?_, ?_⟩, h2⟩
    · rw [← h2] at ht
      exact (image_mem_boundaryComplex_iff (filter_subset _ _) hv).1 ht
    · rw [← hcard _ (filter_subset _ _), h2, hc]

/-- **The equations of Dehn and Sommerville** for the complex of supported sets. -/
theorem hNumber_supportComplex_sub (hg : IsGenericOn p S) (hd : 1 ≤ Module.finrank ℝ E)
    (hS : Module.finrank ℝ E < #S) (hv : ∀ i ∈ S, IsExactOn p S {i}) {i : ℕ}
    (hi : i ≤ Module.finrank ℝ E) :
    (supportComplex p S).hNumber (Module.finrank ℝ E) (Module.finrank ℝ E - i) =
      (supportComplex p S).hNumber (Module.finrank ℝ E) i := by
  obtain ⟨hP, hsimp, hdim⟩ := hg.isSimplicial hS hv
  have h1 := FaceNumbers.isEulerianSphere_of_isCombinatorialSphere
    (isCombinatorialSphere_boundaryComplex hP hsimp hd hdim)
  rw [Nat.sub_add_cancel hd] at h1
  have h2 : ∀ j, (supportComplex p S).augFaceCount j =
      (boundaryComplex (convexHull ℝ (p '' (S : Set ι)))).augFaceCount j := fun j => by
    cases j with
    | zero => rw [augFaceCount_zero, augFaceCount_zero]
    | succ j => rw [augFaceCount_succ, augFaceCount_succ, faceCount_supportComplex hv]
  have h3 : ∀ j, (supportComplex p S).hNumber (Module.finrank ℝ E) j =
      (boundaryComplex (convexHull ℝ (p '' (S : Set ι)))).hNumber (Module.finrank ℝ E) j :=
    fun j => by
      rw [hNumber_def, hNumber_def, hPolynomial_def, hPolynomial_def]
      simp_rw [h2]
  rw [h3, h3]
  exact h1.hNumber_sub_eq hi

end Generic

/-! ### Moving the points -/

/-- **Stability.** If all subsets of `σ` are exact, then `σ` stays exact if the points move
slightly. -/
theorem eventually_isExactOn [DecidableEq ι] (h : ∀ τ ⊆ σ, IsExactOn p S τ) :
    ∀ᶠ q in 𝓝 p, IsExactOn q S σ := by
  obtain ⟨hσS, l₀, c₀, h1, h2⟩ := h σ Subset.rfl
  choose l c h3 h4 using fun i : σ => (h (σ.erase i) (erase_subset _ _)).2
  let M : (ι → E) → Matrix σ σ ℝ := fun q => Matrix.of fun i j => l i (q j) - c i
  let b : (ι → E) → σ → ℝ := fun q j => l₀ (q j) - c₀
  let x : (ι → E) → σ → ℝ := fun q => Matrix.vecMul (b q) (M q).adjugate
  let f : ι → (ι → E) → ℝ := fun j q =>
    (M q).det ^ 2 * (l₀ (q j) - c₀) - ∑ i, (M q).det * x q i * (l i (q j) - c i)
  have hM : Continuous M := by
    refine continuous_matrix fun i j => ?_
    exact ((l i).continuous.comp (continuous_apply (j : ι))).sub continuous_const
  have hb : Continuous b := continuous_pi fun j =>
    (l₀.continuous.comp (continuous_apply (j : ι))).sub continuous_const
  have hx : Continuous x := hb.matrix_vecMul hM.matrix_adjugate
  have hf : ∀ j, Continuous (f j) := fun j =>
    ((hM.matrix_det.pow 2).mul ((l₀.continuous.comp (continuous_apply j)).sub continuous_const)).sub
      (continuous_finsetSum _ fun i _ => (hM.matrix_det.mul ((continuous_apply i).comp hx)).mul
        (((l i).continuous.comp (continuous_apply j)).sub continuous_const))
  -- the matrix at `p` is diagonal
  have hdet : (M p).det ≠ 0 := by
    have hdiag : M p = Matrix.diagonal fun i : σ => l i (p i) - c i := by
      ext i j
      by_cases hij : i = j
      · rw [hij, Matrix.diagonal_apply_eq]
        rfl
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact sub_eq_zero.2 (h3 i j (mem_erase.2 ⟨fun h5 => hij (Subtype.ext h5.symm), j.2⟩))
    rw [hdiag, Matrix.det_diagonal]
    exact prod_ne_zero_iff.2 fun i _ => (sub_neg.2 (h4 i i (hσS i.2) (notMem_erase _ _))).ne
  have hxp : x p = 0 := by
    have hbp : b p = 0 := funext fun j => sub_eq_zero.2 (h1 j j.2)
    change Matrix.vecMul (b p) _ = 0
    rw [hbp, Matrix.zero_vecMul]
  have hneg : ∀ j ∈ S \ σ, ∀ᶠ q in 𝓝 p, f j q < 0 := fun j hj => by
    refine (hf j).continuousAt.eventually_lt continuousAt_const ?_
    obtain ⟨hjS, hjσ⟩ := mem_sdiff.1 hj
    change (M p).det ^ 2 * (l₀ (p j) - c₀) - ∑ i, (M p).det * x p i * (l i (p j) - c i) < 0
    rw [hxp]
    simp only [Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 (h2 j hjS hjσ))
  filter_upwards [(Filter.eventually_all_finset (S \ σ)).2 hneg] with q hq
  have hval : ∀ j, ((M q).det ^ 2 • l₀ - ∑ i, ((M q).det * x q i) • l i) (q j) =
      f j q + ((M q).det ^ 2 * c₀ - ∑ i, (M q).det * x q i * c i) := fun j => by
    simp only [f, sub_apply, smul_apply, _root_.sum_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    ring
  refine ⟨hσS, (M q).det ^ 2 • l₀ - ∑ i, ((M q).det * x q i) • l i,
    (M q).det ^ 2 * c₀ - ∑ i, (M q).det * x q i * c i, fun j hj => ?_, fun j hj hjσ => ?_⟩
  · rw [hval, add_eq_right]
    have h5 : ∑ i, x q i * (l i (q j) - c i) = (M q).det * b q ⟨j, hj⟩ := by
      have h6 : Matrix.vecMul (x q) (M q) = (M q).det • b q := by
        rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
      exact congrFun h6 ⟨j, hj⟩
    change (M q).det ^ 2 * (l₀ (q j) - c₀) - ∑ i, (M q).det * x q i * (l i (q j) - c i) = 0
    simp_rw [mul_assoc]
    rw [← mul_sum, h5]
    change (M q).det ^ 2 * (l₀ (q j) - c₀) - (M q).det * ((M q).det * (l₀ (q j) - c₀)) = 0
    ring
  · rw [hval, add_lt_iff_neg_right]
    exact hq j (mem_sdiff.2 ⟨hj, hjσ⟩)

/-- Finitely many points can be moved into general position by an arbitrarily small amount. -/
theorem exists_isGenericOn {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : (ι → EuclideanSpace ℝ (Fin d)) → Prop} (hA : ∀ᶠ q in 𝓝 p, A q) (S : Finset ι) :
    ∃ q, A q ∧ IsGenericOn q S := by
  classical
  choose q hq hdist using fun n : ℕ =>
    EuclideanSpace.exists_inGeneralPosition_dist_lt (fun i : S => p i)
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let q' : ℕ → ι → EuclideanSpace ℝ (Fin d) := fun n i => if h : i ∈ S then q n ⟨i, h⟩ else p i
  have hq' : ∀ n (i : S), q' n i = q n i := fun n i => dite_eq_left i.2
  have hlim : Filter.Tendsto q' Filter.atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    by_cases hi : i ∈ S
    · rw [hq' n ⟨i, hi⟩]
      exact (hdist n ⟨i, hi⟩).le
    · have h1 : q' n i = p i := dite_eq_right hi
      rw [h1, dist_self]
      positivity
  obtain ⟨n, hn⟩ := (hlim.eventually hA).exists
  refine ⟨q' n, hn, fun s hs hc => ?_⟩
  rw [finrank_euclideanSpace_fin] at hc
  let e : s ↪ S := ⟨fun i => ⟨i, hs i.2⟩, fun i j h =>
    Subtype.ext (congrArg (fun x : S => (x : ι)) h)⟩
  have h1 := (hq n).affineIndependent (s := univ.map e) (by rwa [card_map, card_univ,
    Fintype.card_coe])
  let e' : s ↪ (univ.map e : Finset S) :=
    ⟨fun i => ⟨e i, mem_map_of_mem e (mem_univ i)⟩, fun i j h =>
      e.injective (congrArg Subtype.val h)⟩
  have h2 := h1.comp_embedding e'
  convert h2 using 1
  exact funext fun i => hq' n (e i)

/-- Vectors with supporting functionals in a space of dimension `d + 1` give points in a space of
dimension `d` such that all faces are exact. -/
theorem exists_points_of_isConicSupport [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hne : (vertexFinset K hK).Nonempty) {d : ℕ}
    (h : HasConicSupport K (d + 1)) : ∃ p : ι → EuclideanSpace ℝ (Fin d),
      ∀ σ, σ = ∅ ∨ σ ∈ K → IsExactOn p (vertexFinset K hK) σ := by
  obtain ⟨v, hv⟩ := h
  have hS : ∀ i ∈ vertexFinset K hK, i ∈ K.vertices := fun i hi => (mem_vertexFinset hK).1 hi
  obtain ⟨g₀, -, hg₀⟩ := hv ∅ (Or.inl rfl)
  replace hg₀ : ∀ i ∈ vertexFinset K hK, g₀ (v i) < 0 := fun i hi =>
    hg₀ i (hS i hi) (notMem_empty i)
  obtain ⟨o, ho⟩ := hne
  have hg : g₀ ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ (hg₀ o ho)
  have hdim : Module.finrank ℝ (LinearMap.ker g₀) = d := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hg
    rw [Module.finrank_fin_fun] at h1
    omega
  let φ : LinearMap.ker g₀ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim, finrank_euclideanSpace_fin])
  let u : ι → Fin (d + 1) → ℝ := fun i => (-g₀ (v i))⁻¹ • v i
  have hu : ∀ i ∈ vertexFinset K hK, g₀ (u i) = -1 := fun i hi => by
    have := (hg₀ i hi).ne
    simp only [u, map_smul, smul_eq_mul]
    field_simp
  let p : ι → EuclideanSpace ℝ (Fin d) := fun i =>
    if hi : i ∈ vertexFinset K hK then
      φ ⟨u i - u o, by rw [LinearMap.mem_ker, map_sub, hu i hi, hu o ho, sub_self]⟩ else 0
  refine ⟨p, fun σ hσ => ?_⟩
  have hσS : σ ⊆ vertexFinset K hK := by
    rcases hσ with rfl | hσ
    · exact empty_subset _
    · exact subset_vertexFinset hK hσ
  obtain ⟨g, h1, h2⟩ := hv σ hσ
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.toContinuousLinearMap
    (g ∘ₗ (LinearMap.ker g₀).subtype ∘ₗ φ.symm.toLinearMap)
  have hl : ∀ i ∈ vertexFinset K hK, l (p i) = (-g₀ (v i))⁻¹ * g (v i) - g (u o) := fun i hi => by
    have h3 : p i = φ ⟨u i - u o, by
      rw [LinearMap.mem_ker, map_sub, hu i hi, hu o ho, sub_self]⟩ := dite_eq_left hi
    rw [h3]
    simp [l, u]
  refine ⟨hσS, l, -g (u o), fun i hi => ?_, fun i hi hiσ => ?_⟩
  · rw [hl i (hσS hi), h1 i hi, mul_zero, zero_sub]
  · rw [hl i hi, sub_eq_add_neg, add_lt_iff_neg_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (neg_pos.2 (hg₀ i hi))) (h2 i (hS i hi) hiσ)

/-- **Points in general position for a polytopal complex.** Let `K` be a polytopal complex whose
faces have at most `d` vertices. Then there are points in general position in a space of dimension
`d`, one for each vertex of `K`, such that the vertex set of each face of `K` is exact. -/
theorem exists_isGenericOn_of_isPolytopal [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (h : IsPolytopal K) (hK : K.faces.Finite) (hne : (vertexFinset K hK).Nonempty) {d : ℕ}
    (hd : ∀ σ ∈ K, #σ ≤ d) : ∃ p : ι → EuclideanSpace ℝ (Fin d),
      IsGenericOn p (vertexFinset K hK) ∧ ∀ σ ∈ K, IsExactOn p (vertexFinset K hK) σ := by
  obtain ⟨p, hp⟩ := exists_points_of_isConicSupport hK hne (h.hasConicSupport hd)
  have h1 : ∀ σ ∈ hK.toFinset, ∀ᶠ q in 𝓝 p, IsExactOn q (vertexFinset K hK) σ := fun σ hσ =>
    eventually_isExactOn fun τ hτ =>
      hp τ (mem_or_eq_empty_of_subset (Or.inr (hK.mem_toFinset.1 hσ)) hτ)
  obtain ⟨q, hq, hg⟩ := exists_isGenericOn ((Filter.eventually_all_finset hK.toFinset).2 h1)
    (vertexFinset K hK)
  exact ⟨q, hg, fun σ hσ => hq σ (hK.mem_toFinset.2 hσ)⟩

end TopComb.NearlyNeighborly
