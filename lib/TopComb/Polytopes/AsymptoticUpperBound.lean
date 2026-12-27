module

public import TopComb.FaceNumbers.CyclicFacetFormula
public import TopComb.Polytopes.CyclicFaceVectors
public import TopComb.Polytopes.NeighborlyFaceNumbers
public import TopComb.Polytopes.SimpleForms

/-!
# Bounds for the total number of faces of a polytope

Let `P` be a polytope of dimension `d ≥ 1` with `n` vertices. All faces are counted, also `∅` and
`P`.

* `TopComb.Polytopes.ncard_isFace_eq_sum_fVector`: the number of all faces is the sum of the
  f-vector.
* `TopComb.Polytopes.fVector_le_choose_mul_fVector`,
  `TopComb.Polytopes.ncard_isFace_le_of_isSimplicial`: a simplicial polytope with `m` facets has at
  most `binom d k * m` faces with `k` vertices, and **at most `2^d m` faces**.
* `TopComb.Polytopes.fVector_affineDim_le_two_mul`: **a simplicial polytope has at most twice as
  many facets as faces of dimension `⌊d/2⌋ - 1`.**
* `TopComb.Polytopes.ncard_isFace_le_of_isSimple`: **a simple polytope with `n` vertices has at most
  `2^d n` faces**.
* `TopComb.Polytopes.ncard_isFacet_le_two_mul_choose`,
  `TopComb.Polytopes.ncard_isFace_le_choose`: **every polytope with `n` vertices has at most
  `2 binom n ⌊d/2⌋` facets and at most `2^(d+1) binom n ⌊d/2⌋` faces**.
* `TopComb.Polytopes.ncard_isFace_le_choose_facets`: the same bound for polytopes with `n` facets.
* `TopComb.Polytopes.ncard_edges_le_and_eq_iff`, `TopComb.Polytopes.ncard_facets_le_and_eq_iff`: a
  polytope of dimension three with `n` vertices has at most `3 n - 6` edges and at most `2 n - 4`
  facets, with equality if and only if it is simplicial.

## References

* R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Comput. Geom. 5 (1995), 115-116.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.5.
-/

@[expose] public section

open Set Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k : ℕ}

/-! ### Counting all faces -/

omit [FiniteDimensional ℝ E] in
/-- The facets of a polytope of dimension `d ≥ 1` are its faces of dimension `d - 1`. -/
theorem setOf_isFacet_eq (hd : affineDim P = d + 1) : {H | IsFacet P H} = {H | IsKFace P d H} := by
  ext H
  constructor
  · exact fun hH => ⟨hH.1, hH.2.1, by have := hH.2.2.2; omega⟩
  · refine fun hH => ⟨hH.1, hH.2.1, ?_, by rw [hH.2.2, hd]⟩
    rintro rfl
    have := hH.2.2
    omega

omit [FiniteDimensional ℝ E] in
/-- The number of facets of a polytope of dimension `d ≥ 1` is the entry `f_(d-1)` of the
f-vector. -/
theorem ncard_isFacet_eq_fVector (hd : 1 ≤ affineDim P) :
    {H | IsFacet P H}.ncard = fVector P (affineDim P) := by
  obtain ⟨e, he⟩ : ∃ e, affineDim P = e + 1 := ⟨affineDim P - 1, by omega⟩
  rw [setOf_isFacet_eq he, he, fVector_succ]

/-- **The number of all faces of a polytope**, `∅` and `P` included, is the sum of the entries of
its f-vector. -/
theorem ncard_isFace_eq_sum_fVector (hP : IsPolytope P) :
    {F | IsFace P F}.ncard = ∑ k ∈ Finset.range (affineDim P + 2), fVector P k := by
  classical
  have : Finite (FaceLattice P) := hP.finite_faces.to_subtype
  have := Fintype.ofFinite (FaceLattice P)
  have h1 : {F | IsFace P F}.ncard = (Finset.univ : Finset (FaceLattice P)).card := by
    rw [← Nat.card_coe_set_eq, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun F : FaceLattice P => faceRank F.1)
    (t := Finset.range (affineDim P + 2)) fun F _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [fVector, ← ncard_coe_finset]
    congr 1
    ext F
    simp
  · rw [Finset.mem_coe, Finset.mem_range]
    change faceRank F.1 < _
    rcases F.1.eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [faceRank_of_nonempty h]
      have := affineDim_mono (IsExposed.subset F.2)
      omega

/-! ### Simplicial polytopes: all faces against facets -/

/-- **The numbers of faces of a simplicial polytope in terms of the number of facets**: for `k ≤ d`,
`f_(k-1) ≤ binom d k * f_(d-1)`. -/
theorem fVector_le_choose_mul_fVector (hP : IsPolytope P) (hs : IsSimplicial P)
    (hk : k ≤ affineDim P) :
    fVector P k ≤ (affineDim P).choose k * fVector P (affineDim P) := by
  obtain ⟨d, hd⟩ : ∃ d, affineDim P = d := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · obtain rfl : k = 0 := by omega
    simp [hd]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ i, 0 ≤ (boundaryComplex P).hNumber (e + 1) i := fun i =>
    (isShellable_boundaryComplex hP hs hd).hNumber_nonneg (boundaryComplex_ne_bot hP hs hd) i
  rw [fVector_eq_augFaceCount hP hs hk, fVector_eq_augFaceCount hP hs le_rfl, hd]
  rw [hd] at hk
  zify
  rw [augFaceCount_eq_sum_hNumber hk, augFaceCount_eq_sum_hNumber le_rfl, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hk)) fun i _ _ => ?_)
  · rw [Nat.choose_self, Nat.cast_one, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 i)
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← Nat.choose_symm_of_eq_add (by omega : e + 1 - i = (e + 1 - k) + (k - i)),
      ← Nat.choose_symm hk]
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (h0 i))

private theorem two_le_fVector_affineDim (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : 1 ≤ affineDim P) : 2 ≤ fVector P (affineDim P) := by
  obtain ⟨e, he⟩ : ∃ e, affineDim P = e + 1 := ⟨affineDim P - 1, by omega⟩
  have h0 : ∀ i, 0 ≤ (boundaryComplex P).hNumber (e + 1) i := fun i =>
    (isShellable_boundaryComplex hP hs he).hNumber_nonneg (boundaryComplex_ne_bot hP hs he) i
  have h1 := hNumber_sub_boundaryComplex hP hs he (by omega) 0 (by omega)
  rw [Nat.sub_zero, hNumber_zero] at h1
  rw [fVector_eq_augFaceCount hP hs le_rfl, he]
  zify
  rw [augFaceCount_eq_sum_hNumber le_rfl, Finset.sum_range_succ, Finset.sum_range_succ', h1]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, hNumber_zero]
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range e) => h0 (i + 1)
  linarith

/-- **A simplicial polytope of dimension `d ≥ 1` has at most `2^d` times as many faces as
facets.** The faces `∅` and `P` are counted. -/
theorem ncard_isFace_le_of_isSimplicial (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : 1 ≤ affineDim P) :
    {F | IsFace P F}.ncard ≤ 2 ^ affineDim P * {H | IsFacet P H}.ncard := by
  have hne := nonempty_of_affineDim_pos hd
  obtain ⟨d, hd'⟩ : ∃ d, affineDim P = d := ⟨_, rfl⟩
  have h2 := two_le_fVector_affineDim hP hs hd
  have h4 := fVector_affineDim hP hne
  have h3 : ∀ k ∈ Finset.range d,
      fVector P (k + 1) ≤ d.choose (k + 1) * fVector P d := fun k hk => by
    have := fVector_le_choose_mul_fVector hP hs
      (by rw [hd']; exact Finset.mem_range.1 hk : k + 1 ≤ affineDim P)
    rwa [hd'] at this
  rw [ncard_isFacet_eq_fVector hd, ncard_isFace_eq_sum_fVector hP, ← Nat.sum_range_choose,
    Finset.sum_mul]
  rw [hd'] at h2 h4 ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ' _ d, h4, fVector_zero,
    Nat.choose_zero_right, one_mul]
  have := Finset.sum_le_sum h3
  omega

/-- **A simplicial polytope of dimension `d ≥ 1` has at most twice as many facets as faces of
dimension `⌊d/2⌋ - 1`**: `f_(d-1) ≤ 2 f_(⌊d/2⌋-1)`. For `d = 1` the right-hand side is
`2 f_(-1) = 2`. -/
theorem fVector_affineDim_le_two_mul (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : 1 ≤ affineDim P) :
    fVector P (affineDim P) ≤ 2 * fVector P (affineDim P / 2) := by
  obtain ⟨d, hd'⟩ : ∃ d, affineDim P = d := ⟨_, rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ i, 0 ≤ (boundaryComplex P).hNumber (e + 1) i := fun i =>
    (isShellable_boundaryComplex hP hs hd').hNumber_nonneg (boundaryComplex_ne_bot hP hs hd') i
  rw [fVector_eq_augFaceCount hP hs le_rfl,
    fVector_eq_augFaceCount hP hs (Nat.div_le_self _ _), hd']
  have h1 : ((boundaryComplex P).augFaceCount (e + 1) : ℚ) =
      halfSum (e + 1) fun i => 2 * ((boundaryComplex P).hNumber (e + 1) i : ℚ) := by
    rw [augFaceCount_eq_halfSum (hNumber_sub_boundaryComplex hP hs hd' (by omega)) le_rfl]
    refine halfSum_congr fun i _ => ?_
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
    norm_num
  have h2 : ((boundaryComplex P).augFaceCount ((e + 1) / 2) : ℤ) ≥
      ∑ i ∈ Finset.range ((e + 1) / 2 + 1), (boundaryComplex P).hNumber (e + 1) i := by
    rw [augFaceCount_eq_sum_hNumber (Nat.div_le_self _ _)]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine le_mul_of_one_le_left (h0 i) ?_
    exact_mod_cast Nat.choose_pos (by omega)
  have h3 := halfSum_le_sum (d := e + 1)
    (T := fun i => 2 * ((boundaryComplex P).hNumber (e + 1) i : ℚ))
    fun i => mul_nonneg two_pos.le (by exact_mod_cast h0 i)
  rw [← h1, ← Finset.mul_sum] at h3
  have h4 : (∑ i ∈ Finset.range ((e + 1) / 2 + 1), ((boundaryComplex P).hNumber (e + 1) i : ℚ)) ≤
      (boundaryComplex P).augFaceCount ((e + 1) / 2) := by exact_mod_cast h2
  have h5 : ((boundaryComplex P).augFaceCount (e + 1) : ℚ) ≤
      2 * (boundaryComplex P).augFaceCount ((e + 1) / 2) := by linarith
  exact_mod_cast h5

/-! ### Simple polytopes -/

/-- In a simple polytope of dimension `d` there are at most `binom d k * f_0` faces of dimension
`k`. -/
theorem ncard_isKFace_le_of_isSimple (hP : IsPolytope P) (hs : IsSimple P) (k : ℕ) :
    {F | IsKFace P k F}.ncard ≤ (affineDim P).choose k * (P.extremePoints ℝ).ncard := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := by
    obtain ⟨S, rfl⟩ := hP
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  have hsub : {F | IsKFace P k F} ⊆
      ⋃ v ∈ hfin.toFinset, {F | IsKFace P k F ∧ v ∈ F} := fun F hF => by
    obtain ⟨v, hv⟩ := (hP.of_isFace hF.1).isCompact.extremePoints_nonempty hF.2.1
    exact mem_iUnion₂.2 ⟨v, hfin.mem_toFinset.2 (hF.1.isExtreme.extremePoints_subset_extremePoints
      hv), hF, hv.1⟩
  have hfinF : ∀ v, {F | IsKFace P k F ∧ v ∈ F}.Finite := fun v =>
    hP.finite_faces.subset fun F hF => hF.1.1
  refine (ncard_le_ncard hsub ((Finset.finite_toSet _).biUnion fun v _ => hfinF v)).trans ?_
  refine (Finset.set_ncard_biUnion_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun v hv =>
    (hs.isSimpleVertex (hfin.mem_toFinset.1 hv)).ncard_faces hP k, Finset.sum_const, smul_eq_mul,
    mul_comm, ncard_eq_toFinset_card _ hfin]

/-- **A simple polytope of dimension `d` with `n` vertices has at most `2^d n` nonempty faces.** -/
theorem sum_ncard_isKFace_le_of_isSimple (hP : IsPolytope P) (hs : IsSimple P) :
    ∑ k ∈ Finset.range (affineDim P + 1), {F | IsKFace P k F}.ncard ≤
      2 ^ affineDim P * (P.extremePoints ℝ).ncard := by
  rw [← Nat.sum_range_choose, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => ncard_isKFace_le_of_isSimple hP hs k

/-- **A simple polytope of dimension `d ≥ 1` with `n` vertices has at most `2^d n` faces**, `∅` and
`P` included. -/
theorem ncard_isFace_le_of_isSimple (hP : IsPolytope P) (hs : IsSimple P)
    (hd : 1 ≤ affineDim P) :
    {F | IsFace P F}.ncard ≤ 2 ^ affineDim P * (P.extremePoints ℝ).ncard := by
  have hne := nonempty_of_affineDim_pos hd
  have hn := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP hne
  have h1 := fVector_affineDim hP hne
  have h2 : ∑ k ∈ Finset.range (affineDim P), fVector P (k + 1) ≤
      ∑ k ∈ Finset.range (affineDim P), (affineDim P).choose k * (P.extremePoints ℝ).ncard :=
    Finset.sum_le_sum fun k _ => by
      rw [fVector_succ]
      exact ncard_isKFace_le_of_isSimple hP hs k
  rw [ncard_isFace_eq_sum_fVector hP, ← Nat.sum_range_choose, Finset.sum_mul,
    Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ _ (affineDim P), h1,
    fVector_zero, Nat.choose_self, one_mul]
  omega

/-! ### The asymptotic upper bound theorem -/

/-- For every polytope there is a simplicial polytope of the same dimension with the same number of
vertices whose f-vector is at least as large in every entry. -/
theorem exists_isSimplicial_fVector_ge (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ P' : Set E, IsPolytope P' ∧ P'.Nonempty ∧ IsSimplicial P' ∧ affineDim P' = affineDim P ∧
      (P'.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard ∧
      ∀ k, fVector P k ≤ fVector P' k := by
  obtain ⟨g, P', -, hg, -, hext, hP', hs', hspan, hf⟩ :=
    exists_simplicial_perturbation hP hne one_pos
  have hdim : affineDim P' = affineDim P := by
    rw [affineDim_eq_finrank_direction_affineSpan, hspan,
      ← affineDim_eq_finrank_direction_affineSpan]
  have hne' : P'.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan]
    exact (affineSpan_nonempty ℝ).2 hne
  refine ⟨P', hP', hne', hs', hdim, by rw [hext, hg.ncard_image], fun k => ?_⟩
  rcases k with - | k
  · rw [fVector_zero, fVector_zero]
  rcases lt_trichotomy k (affineDim P) with h | rfl | h
  · rw [fVector_succ, fVector_succ]
    exact (hf k h).1
  · rw [fVector_affineDim hP hne, ← hdim, fVector_affineDim hP' hne']
  · rw [fVector_eq_zero (by omega)]
    exact Nat.zero_le _

omit [FiniteDimensional ℝ E] in
private theorem fVector_le_choose (hP : IsPolytope P) (k : ℕ) :
    fVector P k ≤ (P.extremePoints ℝ).ncard.choose k := by
  rcases k with - | k
  · simp
  · rw [fVector_succ]
    exact ncard_isKFace_le_choose hP k

/-- **Asymptotic upper bound theorem, facets**: a polytope of dimension `d ≥ 1` with `n` vertices
has at most `2 binom n ⌊d/2⌋` facets. -/
theorem ncard_isFacet_le_two_mul_choose (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    {H | IsFacet P H}.ncard ≤ 2 * (P.extremePoints ℝ).ncard.choose (affineDim P / 2) := by
  obtain ⟨P', hP', -, hs, hdim, hn, hf⟩ :=
    exists_isSimplicial_fVector_ge hP (nonempty_of_affineDim_pos hd)
  rw [ncard_isFacet_eq_fVector hd, ← hn, ← hdim]
  refine (hf _).trans ((fVector_affineDim_le_two_mul hP' hs (by omega)).trans ?_)
  exact Nat.mul_le_mul_left _ (fVector_le_choose hP' _)

/-- **Asymptotic upper bound theorem, all faces** (Seidel): a polytope of dimension `d ≥ 1` with `n`
vertices has at most `2^(d+1) binom n ⌊d/2⌋` faces, `∅` and `P` included. -/
theorem ncard_isFace_le_choose (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    {F | IsFace P F}.ncard ≤
      2 ^ (affineDim P + 1) * (P.extremePoints ℝ).ncard.choose (affineDim P / 2) := by
  obtain ⟨P', hP', -, hs, hdim, hn, hf⟩ :=
    exists_isSimplicial_fVector_ge hP (nonempty_of_affineDim_pos hd)
  have h1 : {F | IsFace P F}.ncard ≤ {F | IsFace P' F}.ncard := by
    rw [ncard_isFace_eq_sum_fVector hP, ncard_isFace_eq_sum_fVector hP', hdim]
    exact Finset.sum_le_sum fun k _ => hf k
  refine h1.trans ((ncard_isFace_le_of_isSimplicial hP' hs (by omega)).trans ?_)
  rw [← hn, ← hdim, pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (ncard_isFacet_le_two_mul_choose hP' (by omega))

/-- **The bound in terms of the number of facets**: a polytope of dimension `d ≥ 1` with `n` facets
has at most `2 binom n ⌊d/2⌋` vertices and at most `2^(d+1) binom n ⌊d/2⌋` faces. -/
theorem ncard_isFace_le_choose_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    (P.extremePoints ℝ).ncard ≤ 2 * {H | IsFacet P H}.ncard.choose (affineDim P / 2) ∧
      {F | IsFace P F}.ncard ≤
        2 ^ (affineDim P + 1) * {H | IsFacet P H}.ncard.choose (affineDim P / 2) := by
  have hne := nonempty_of_affineDim_pos hd
  obtain ⟨Q, hQ, hQne, hdim, h⟩ := exists_isCombinatoriallyPolar hP hne
  have h1 : (Q.extremePoints ℝ).ncard = {H | IsFacet P H}.ncard := by
    rw [← fVector_one hQ, ncard_isFacet_eq_fVector hd]
    exact h.fVector_eq hP hQ (by rw [faceRank_of_nonempty hQne, hdim])
  have h2 : {H | IsFacet Q H}.ncard = (P.extremePoints ℝ).ncard := by
    rw [← fVector_one hP, ncard_isFacet_eq_fVector (by omega)]
    exact h.fVector_eq hP hQ (by rw [faceRank_of_nonempty hQne, hdim]; omega)
  have h3 : {F | IsFace Q F}.ncard = {F | IsFace P F}.ncard := by
    obtain ⟨e⟩ := h
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (e.toEquiv.trans OrderDual.ofDual)).symm
  have h4 := ncard_isFacet_le_two_mul_choose hQ (by omega)
  have h5 := ncard_isFace_le_choose hQ (by omega)
  rw [h1, h2, hdim] at h4
  rw [h1, h3, hdim] at h5
  exact ⟨h4, h5⟩

/-! ### Dimension three -/

private theorem cyclicFaceNumber_three (n : ℕ) (hn : 3 < n) :
    cyclicFaceNumber n 3 2 + 6 = 3 * n ∧ cyclicFaceNumber n 3 3 + 4 = 2 * n := by
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [cyclicFaceNumber, cyclicHNumber, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    omega
  · have h := cyclicFaceNumber_self_odd (n := n) (k := 1) (by omega)
    rw [Nat.choose_one_right] at h
    norm_num at h
    omega

private theorem isNeighborly_one (hP : IsPolytope P) : PolytopeTverberg.IsNeighborly P 1 := by
  intro S hS hcard
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h | h
  · rw [Finset.card_eq_zero.1 h, Finset.coe_empty, convexHull_empty]
    exact isFace_empty P
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.coe_singleton, convexHull_singleton]
    exact (isFace_singleton_iff hP).2 (hS (by simp))

/-- **Edges of polytopes of dimension three**: a polytope of dimension three with `n` vertices has
at most `3 n - 6` edges, with equality if and only if it is simplicial. -/
theorem ncard_edges_le_and_eq_iff (hP : IsPolytope P) (hd : affineDim P = 3) :
    {F | IsKFace P 1 F}.ncard + 6 ≤ 3 * (P.extremePoints ℝ).ncard ∧
      ({F | IsKFace P 1 F}.ncard + 6 = 3 * (P.extremePoints ℝ).ncard ↔ IsSimplicial P) := by
  have hn := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (P := P) (by omega))
  have h1 := (cyclicFaceNumber_three (P.extremePoints ℝ).ncard (by omega)).1
  have h2 : {F | IsKFace P 1 F}.ncard ≤ cyclicFaceNumber (P.extremePoints ℝ).ncard 3 2 :=
    SimplicialPolytopes.ncard_isKFace_le hP hd (by omega)
  refine ⟨by omega, fun h => ?_, fun hs => ?_⟩
  · exact (isNeighborly_of_ncard_isKFace_eq (k := 1) hP hd (by omega) (by omega)
      (show _ = cyclicFaceNumber _ 3 2 by omega)).2
      (by omega)
  · rw [ncard_isKFace_eq_cyclicFaceNumber hP hs hd (isNeighborly_one hP) (by omega)]
    exact h1

/-- **Facets of polytopes of dimension three**: a polytope of dimension three with `n` vertices has
at most `2 n - 4` facets, with equality if and only if it is simplicial. -/
theorem ncard_facets_le_and_eq_iff (hP : IsPolytope P) (hd : affineDim P = 3) :
    {H | IsFacet P H}.ncard + 4 ≤ 2 * (P.extremePoints ℝ).ncard ∧
      ({H | IsFacet P H}.ncard + 4 = 2 * (P.extremePoints ℝ).ncard ↔ IsSimplicial P) := by
  have hn := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (P := P) (by omega))
  have h1 := (cyclicFaceNumber_three (P.extremePoints ℝ).ncard (by omega)).2
  rw [setOf_isFacet_eq hd]
  have h2 : {F | IsKFace P 2 F}.ncard ≤ cyclicFaceNumber (P.extremePoints ℝ).ncard 3 3 :=
    SimplicialPolytopes.ncard_isKFace_le hP hd (by omega)
  refine ⟨by omega, fun h => ?_, fun hs => ?_⟩
  · exact (isNeighborly_of_ncard_isKFace_eq (k := 2) hP hd (by omega) (by omega)
      (show _ = cyclicFaceNumber _ 3 3 by omega)).2
      (by omega)
  · rw [ncard_isKFace_eq_cyclicFaceNumber hP hs hd (isNeighborly_one hP) (by omega)]
    exact h1

end TopComb.Polytopes
