module

public import TopComb.FaceNumbers.UpperBound
public import TopComb.Polytope.BoundaryBridge
public import TopComb.Polytope.Cyclic

/-!
# Face numbers of cyclic polytopes, and the upper bound theorem

The cyclic polytope `C_D(N + 1)` is the convex hull of `N + 1` points `(t, t², …, t^D)` of the
moment curve (`TopComb.Polytope.cyclicPts D t`).

* `TopComb.FaceNumbers.isNeighborly_cyclicPts_of_two_mul_le`: every set of at most `D / 2` vertices
  is the vertex set of a face, in even and odd dimension.
* `TopComb.FaceNumbers.hNumber_cyclic`, `TopComb.FaceNumbers.faceCount_cyclic`: the `h`-numbers and
  the face numbers of the boundary complex of `C_D(N + 1)`, `2 ≤ D ≤ N`.
* `TopComb.FaceNumbers.faceCount_boundaryComplex_le_cyclic`: **the upper bound theorem** of
  P. McMullen for simplicial polytopes: a simplicial polytope of dimension `D ≥ 2` with `N + 1`
  vertices has at most as many faces of each dimension as `C_D(N + 1)`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.FaceNumbers

/-! ### Polytopes given by points -/

section Hull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin (N + 1) → E}

theorem isPolytope_hull (p : Fin (N + 1) → E) : Convex.IsPolytope (hull p) := by
  classical
  exact ⟨Finset.univ.image p, by simp [hull]⟩

/-- The polytope spanned by points in simplicial position is a simplicial polytope. -/
theorem isSimplicial_hull (h : IsSimplicialConfig p) :
    IsSimplicial (hull p) := by
  classical
  intro G hG hGP
  have hmem : ∀ v, p v ∈ hull p := fun v => subset_convexHull ℝ _ ⟨v, rfl⟩
  set σ : Finset (Fin (N + 1)) := Finset.univ.filter fun v => p v ∈ G with hσ
  have hind : AffineIndependent ℝ fun v : σ => p v := by
    rcases σ.eq_empty_or_nonempty with h0 | hne
    · have : IsEmpty σ := by rw [h0]; infer_instance
      exact affineIndependent_of_subsingleton ℝ _
    obtain ⟨w₀, hw₀⟩ := hne
    have hw₀G : p w₀ ∈ G := (Finset.mem_filter.mp hw₀).2
    obtain ⟨l, hl⟩ := hG ⟨p w₀, hw₀G⟩
    have hσK : σ ∈ (boundaryCx p).faces := by
      refine ⟨⟨w₀, hw₀⟩, l, ?_, fun v w hw => ?_⟩
      · rintro rfl
        exact hGP (by rw [hl]; ext x; simp)
      · have := (Finset.mem_filter.mp hw).2
        rw [hl] at this
        exact this.2 _ (hmem v)
    rw [affineIndependent_iff]
    intro s w hw0 hwp i hi
    have := h σ hσK (fun v => if hv : v ∈ σ then (if ⟨v, hv⟩ ∈ s then w ⟨v, hv⟩ else 0) else 0)
      (fun v hv => by simp [hv]) ?_ ?_
    · have := congrFun this i
      simpa [hi] using this
    · rw [← Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => by simp [hv],
        ← Finset.sum_coe_sort σ]
      refine Eq.trans ?_ hw0
      rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by simp [hv]]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    · rw [← Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => by simp [hv],
        ← Finset.sum_coe_sort σ]
      refine Eq.trans ?_ hwp
      rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by simp [hv]]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
  refine hind.range.mono ?_
  rintro x ⟨hx, hxG⟩
  obtain ⟨v, rfl⟩ := extremePoints_convexHull_subset hx
  exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxG⟩⟩, rfl⟩

/-- A point that determines a face by itself is a vertex. -/
theorem mem_extremePoints_of_isExactFace {v : Fin (N + 1)} (h : IsExactFace p {v}) :
    p v ∈ (hull p).extremePoints ℝ := by
  obtain ⟨l, -, c, hc⟩ := h
  have hv : l (p v) = c := (hc v).2.mpr (Finset.mem_singleton_self v)
  refine exposedPoints_subset_extremePoints
    ⟨subset_convexHull ℝ _ ⟨v, rfl⟩, l, fun y hy => ⟨?_, fun hle => ?_⟩⟩
  · rw [hv]; exact map_le_of_mem_hull (fun w => (hc w).1) hy
  · have hyc : l y = c := le_antisymm (map_le_of_mem_hull (fun w => (hc w).1) hy) (hv ▸ hle)
    obtain ⟨x, hx, rfl⟩ := exists_bary_eq p hy
    have hsupp : ∀ w, w ≠ v → x w = 0 := by
      intro w hw
      by_contra hxw
      have := eq_of_mem_supp_of_map_bary_eq (fun w => (hc w).1) hx hyc (v := w)
        (by simpa [supp] using hxw)
      exact hw (Finset.mem_singleton.mp ((hc w).2.mp this))
    have hsum : ∑ w, x w = 1 := hx.2
    rw [Finset.sum_eq_single v (fun w _ hw => hsupp w hw) (by simp)] at hsum
    rw [bary, Finset.sum_eq_single v (fun w _ hw => by rw [hsupp w hw, zero_smul]) (by simp), hsum,
      one_smul]

/-- The dimension of a polytope with interior points. -/
theorem finrank_vectorSpan_hull (hint : (interior (hull p)).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (hull p)) = Module.finrank ℝ E := by
  have : affineSpan ℝ (hull p) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (by
      rwa [Convex.convexHull_eq (s := hull p) (convex_convexHull ℝ _)])
  rw [← direction_affineSpan, this, AffineSubspace.direction_top, finrank_top]

end Hull

/-! ### Cyclic polytopes -/

variable {N D : ℕ} {t : Fin (N + 1) → ℝ}

/-- **Cyclic polytopes are neighborly**, in even and odd dimension: every nonempty set of at most
`D / 2` vertices of `C_D(N + 1)`, `D ≤ N`, is the vertex set of a face. -/
theorem isNeighborly_cyclicPts_of_two_mul_le (ht : StrictMono t) (hD : D ≤ N) {m : ℕ}
    (hm : 2 * m ≤ D) : IsNeighborly (cyclicPts D t) m := by
  intro σ hne hσ
  refine isExactFace_cyclicPts_of_poly
    (q := (∏ v ∈ σ, (Polynomial.X - Polynomial.C (t v))) ^ 2) ?_ ?_ ?_ hne ?_
  · refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    omega
  · intro v
    rw [Polynomial.eval_pow]
    exact sq_nonneg _
  · intro v
    rw [Polynomial.eval_pow, sq_eq_zero_iff, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨w, hw, h0⟩
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      exact ht.injective h0 ▸ hw
    · exact fun hv => ⟨v, hv, by simp⟩
  · by_contra hcon
    push Not at hcon
    have : σ = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
    rw [this, Finset.card_univ, Fintype.card_fin] at hσ
    omega

theorem injective_cyclicPts (ht : StrictMono t) (hD : 1 ≤ D) :
    Function.Injective (cyclicPts D t) := by
  intro v w h
  have := congrFun (congrArg WithLp.ofLp h) ⟨0, hD⟩
  exact ht.injective (by simpa [cyclicPts, momentPt, MomentCurve.point] using this)

section

variable (ht : StrictMono t) (h2 : 2 ≤ D) (hD : D ≤ N)
include ht h2 hD

/-- Every point `cyclicPts D t v` is a vertex of the cyclic polytope, for `D ≥ 2`. -/
theorem extremePoints_hull_cyclicPts :
    (hull (cyclicPts D t)).extremePoints ℝ = Set.range (cyclicPts D t) :=
  Set.Subset.antisymm extremePoints_convexHull_subset (by
    rintro _ ⟨v, rfl⟩
    exact mem_extremePoints_of_isExactFace (isNeighborly_cyclicPts_of_two_mul_le ht hD
      (m := 1) (by omega) {v} (Finset.singleton_nonempty v) (Finset.card_singleton v).le))

/-- The cyclic polytope `C_D(N + 1)` has `N + 1` vertices. -/
theorem ncard_extremePoints_hull_cyclicPts :
    ((hull (cyclicPts D t)).extremePoints ℝ).ncard = N + 1 := by
  rw [extremePoints_hull_cyclicPts ht h2 hD, ← Set.image_univ,
    Set.ncard_image_of_injective _ (injective_cyclicPts ht (by omega)), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The number of faces with `j` vertices of `C_D(N + 1)` is `binom (N + 1) j` for `2 j ≤ D`. -/
theorem augFaceCount_cyclic_eq_choose {j : ℕ} (hj : 2 * j ≤ D) :
    (boundaryComplex (hull (cyclicPts D t))).augFaceCount j = (N + 1).choose j := by
  classical
  rcases j with _ | j
  · simp
  have hinj := injective_cyclicPts ht (by omega : 1 ≤ D)
  have hbij := bijOn_image_boundaryCx hinj
    (fun v => (extremePoints_hull_cyclicPts ht h2 hD).ge ⟨v, rfl⟩)
    (interior_hull_cyclicPts_nonempty ht.injective hD)
  rw [augFaceCount_succ, faceCount_def]
  have : {σ | σ ∈ boundaryComplex (hull (cyclicPts D t)) ∧ σ.card = j + 1} =
      Finset.image (cyclicPts D t) ''
        ((Finset.univ : Finset (Fin (N + 1))).powersetCard (j + 1) : Set (Finset (Fin (N + 1)))) := by
    ext τ
    constructor
    · rintro ⟨hτ, hc⟩
      obtain ⟨σ, -, rfl⟩ := hbij.surjOn hτ
      rw [Finset.card_image_of_injective _ hinj] at hc
      exact ⟨σ, by simpa using hc, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hc : σ.card = j + 1 := by simpa using hσ
      refine ⟨hbij.mapsTo ((isNeighborly_cyclicPts_of_two_mul_le ht hD hj σ
        (Finset.card_pos.mp (by omega)) hc.le).mem_boundaryCx (Finset.card_pos.mp (by omega))), ?_⟩
      rw [Finset.card_image_of_injective _ hinj, hc]
  rw [this, Set.ncard_image_of_injective _ (Finset.image_injective hinj), Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

omit h2 hD in
theorem isSimplicial_hull_cyclicPts : IsSimplicial (hull (cyclicPts D t)) :=
  isSimplicial_hull (isSimplicialConfig_cyclicPts ht.injective)

omit h2 in
theorem finrank_vectorSpan_hull_cyclicPts :
    Module.finrank ℝ (vectorSpan ℝ (hull (cyclicPts D t))) = D := by
  rw [finrank_vectorSpan_hull (interior_hull_cyclicPts_nonempty ht.injective hD),
    finrank_euclideanSpace_fin]

/-- **The h-numbers of the cyclic polytopes**: `h_i(C_D(N + 1)) = binom (N + 1 - D + l - 1) l` with
`l = min i (D - i)`, for `2 ≤ D ≤ N` and `i ≤ D`. -/
theorem hNumber_cyclic {i : ℕ} (hi : i ≤ D) :
    (boundaryComplex (hull (cyclicPts D t))).hNumber D i = cyclicHNumber (N + 1) D i := by
  have key : ∀ l, 2 * l ≤ D → (boundaryComplex (hull (cyclicPts D t))).hNumber D l =
      (N + 1 - D + l - 1).choose l := fun l hl =>
    hNumber_eq_of_augFaceCount_eq (by omega) (by omega) fun j hj =>
      augFaceCount_cyclic_eq_choose ht h2 hD (by omega)
  rcases le_total i (D - i) with h | h
  · rw [cyclicHNumber, min_eq_left h, key i (by omega)]
  · rw [cyclicHNumber, min_eq_right h, ← key (D - i) (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    exact (hNumber_sub_eq_boundaryComplex (isPolytope_hull _) (isSimplicial_hull_cyclicPts ht)
      (finrank_vectorSpan_hull_cyclicPts ht hD) hi).symm

/-- **The face numbers of the cyclic polytopes** `C_D(N + 1)`, `2 ≤ D ≤ N`: the number of
`j`-dimensional proper faces is `cyclicFaceNumber (N + 1) D (j + 1)`, for `j < D`. -/
theorem faceCount_cyclic {j : ℕ} (hj : j < D) :
    (boundaryComplex (hull (cyclicPts D t))).faceCount j = cyclicFaceNumber (N + 1) D (j + 1) := by
  rw [← augFaceCount_succ, ← Nat.cast_inj (R := ℤ), augFaceCount_eq_sum_hNumber (d := D) (by omega),
    cyclicFaceNumber, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hNumber_cyclic ht h2 hD (by have := Finset.mem_range.mp hk; omega), Nat.cast_mul]

/-- **The upper bound theorem for simplicial polytopes** (P. McMullen, *The maximum numbers of faces
of a convex polytope*, 1970). Let `P` be a simplicial polytope of dimension `D ≥ 2` with `N + 1`
vertices. For every `j`, the number of `j`-dimensional proper faces of `P` is at most that of the
cyclic polytope `C_D(N + 1)`, the convex hull of any `N + 1` points on the moment curve in `ℝ^D`. -/
theorem faceCount_boundaryComplex_le_cyclic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hdim : Module.finrank ℝ (vectorSpan ℝ P) = D) (hn : (P.extremePoints ℝ).ncard = N + 1)
    (j : ℕ) :
    (boundaryComplex P).faceCount j ≤ (boundaryComplex (hull (cyclicPts D t))).faceCount j := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  rcases Nat.lt_or_ge j (d + 1) with hj | hj
  · rw [faceCount_cyclic ht h2 hD hj, ← hn]
    exact faceCount_boundaryComplex_le hP hsimp hdim j
  · rw [(boundaryComplex P).faceCount_eq_zero_of_bound
      (fun σ hσ => (isShellable_boundaryComplex hP hsimp hdim).isPure.card_le hσ) hj]
    exact Nat.zero_le _

end

end TopComb.FaceNumbers
