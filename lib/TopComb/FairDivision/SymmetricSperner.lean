module

public import TopComb.FairDivision.FineTriangulation
public import TopComb.FairDivision.SymmetricBoundary
public import Mathlib.Algebra.Field.ZMod

/-!
# A theorem of Sperner type for symmetric triangulations and labelings

F. Meunier and S. Zerbib, *Envy-free cake division without assuming the players prefer nonempty
pieces*, arXiv:1804.00449. Let `T` be a triangulation of the simplex with `n` vertices and let `Λ`
assign to every vertex of `T` a nonempty set of indices. For an index `j` let `ρʲ` be the injection
that maps the first index to `j` and maps the other indices increasingly to the indices different
from `j`, and let `rʲ` be the corresponding linear map. The triangulation and the labeling are
*nice* if the images under `rʲ` of the simplices of `T` in the first facet are simplices of `T`, and
`Λ(rʲ(v)) = ρʲ(Λ(v))` for the vertices `v` in this facet.

* `exists_distinct_labels_of_prime` (Theorem 2): if `n` is a prime number and the sets `Λ(v)` are
  proper subsets, there is a simplex of `T` with `n` vertices `u` such that distinct labels can be
  picked in the sets `Λ(u)`.
* `exists_distinct_labels_of_four` (Proposition 1): the same for `n = 4`, if the supporting faces of
  adjacent vertices are comparable and `Λ(v)` is the set `J_v` of the zero coordinates of `v` or a
  singleton outside of `J_v`.

For vectors `g(v)` with coordinate sum `1` let `D(g)` be the signed sum of the determinants of `g`
over the facets of `T` (`labelDet`). If `g(v)` is the basis vector of the first nonzero coordinate
of `v`, then `D(g) = 1` (`labelDet_firstVector`), by the oriented Sperner lemma. For two maps with
the symmetry of nice labelings the values of `D` differ by a multiple of `n`
(`labelDet_sub_labelDet`). For the barycenters `g(v)` of the faces `Λ(v)` this gives `D(g) ≠ 0`,
computed in `ℤ/n` if `n` is prime and in `ℚ` if `n = 4`; a facet with nonzero determinant has
distinct labels.
-/

@[expose] public section

noncomputable section

open Set Finset Matrix Geometry

namespace TopComb.FairDivision.SymmetricSperner

/-! ### Vector labels -/

section VectorLabels

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The signed sum of the determinants of the vectors `g(v)` over the facets of `T`. -/
def labelDet (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) (hfin : T.faces.Finite)
    (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → R) : R :=
  ∑ w ∈ increasingFacets T hfin, (tupleSign w : R) * (Matrix.of fun k => g (w k)).det

/-- The first index of a nonzero coordinate. -/
def firstIndex (v : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  if h : (Finset.univ.filter (v · ≠ 0)).Nonempty then (Finset.univ.filter (v · ≠ 0)).min' h else 0

theorem firstIndex_eq {v : Fin (n + 1) → ℝ} {i : Fin (n + 1)} (hi : v i ≠ 0)
    (h : ∀ j < i, v j = 0) : firstIndex v = i := by
  have hne : (Finset.univ.filter (v · ≠ 0)).Nonempty := ⟨i, by simp [hi]⟩
  rw [firstIndex, dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ _ (by simp [hi])) (Finset.le_min' _ _ _ fun j hj => ?_)
  by_contra! hlt
  exact (Finset.mem_filter.1 hj).2 (h j hlt)

theorem firstIndex_spec {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    v (firstIndex v) ≠ 0 ∧ ∀ j < firstIndex v, v j = 0 := by
  have hne : (Finset.univ.filter (v · ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact ⟨i, by simpa using hi⟩
  rw [firstIndex, dite_eq_left hne]
  refine ⟨(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra h
  exact hj.not_ge (Finset.min'_le _ _ (by simp [h]))

theorem ne_zero_of_mem_simplex {v : Fin (n + 1) → ℝ} (hv : v ∈ simplex (Fin (n + 1))) : v ≠ 0 := by
  rintro rfl
  simpa using hv.2

theorem firstIndex_facetMove {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) (h0 : v 0 = 0)
    (j : Fin (n + 1)) : firstIndex (facetMove j v) = j.cycleRange.symm (firstIndex v) := by
  obtain ⟨h1, h2⟩ := firstIndex_spec hv
  generalize firstIndex v = i at h1 h2 ⊢
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 => h1 (h ▸ h0)
  rw [Fin.cycleRange_symm_succ]
  refine firstIndex_eq (by rwa [facetMove_succAbove]) fun k hk => ?_
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · rw [facetMove_self, h0]
  · rw [facetMove_succAbove]
    exact h2 _ (Fin.succ_lt_succ_iff.2 ((Fin.strictMono_succAbove j).lt_iff_lt.1 hk))

variable (R) in
/-- The basis vector of the first nonzero coordinate. -/
def firstVector (v : Fin (n + 1) → ℝ) : Fin (n + 1) → R := Pi.single (firstIndex v) 1

theorem single_comp_cycleRange (i j : Fin (n + 1)) :
    (Pi.single (j.cycleRange.symm i) 1 : Fin (n + 1) → R) = Pi.single i 1 ∘ j.cycleRange := by
  ext k
  simp [Pi.single_apply, Equiv.eq_symm_apply]

theorem intCast_labelDet_firstVector {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) :
    ((labelDet T hfin (firstVector ℤ) : ℤ) : R) = labelDet T hfin (firstVector R) := by
  simp only [labelDet, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h6 := (Int.castRingHom R).map_det (Matrix.of fun k => firstVector ℤ (w k))
  rw [eq_intCast] at h6
  rw [h6]
  congr 2
  ext k i
  by_cases h : i = firstIndex (w k) <;> simp [firstVector, h]

/-- For the basis vectors of the first nonzero coordinates the signed sum of the determinants is
`1`. -/
theorem labelDet_firstVector {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 1))) : labelDet T hfin (firstVector R) = 1 := by
  have hvert : ∀ v ∈ T.vertices, v ≠ 0 := fun v hv => ne_zero_of_mem_simplex
    (mem_stdSimplex_of_mem_face hspace (SimplicialComplex.mem_vertices.1 hv)
      (Finset.mem_singleton_self v))
  have h1 := sum_sign_mul_det n T hfin hspace (firstVector ℝ) 1 (fun v hv a ha => by
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact (firstIndex_spec (hvert v hv)).1 ha) fun v _ => by simp [firstVector]
  rw [sum_facetOrderings_eq hfin _ fun w σ => ?_, one_pow, mul_one] at h1
  swap
  · have h2 := det_comp_perm (fun k => firstVector ℝ (w k)) σ
    have h3 : (Matrix.of fun k => firstVector ℝ ((w ∘ σ) k)).det =
      (Equiv.Perm.sign σ : ℝ) * (Matrix.of fun k => firstVector ℝ (w k)).det := h2
    rw [h3, orientation_comp_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h4 : labelDet T hfin (firstVector ℝ) = 1 := by
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
    refine mul_left_cancel₀ hf ?_
    simp only [labelDet, tupleSign_cast]
    rw [mul_one, h1]
  have h6 : labelDet T hfin (firstVector ℤ) = 1 := by
    have := intCast_labelDet_firstVector (R := ℝ) hfin
    rw [h4] at this
    exact_mod_cast this
  rw [← intCast_labelDet_firstVector, h6, Int.cast_one]

/-- The vector labels are compatible with the maps `rʲ`. -/
def IsNiceVectorLabeling (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → R) : Prop :=
  ∀ v ∈ T.vertices, v 0 = 0 → ∀ j : Fin (n + 1), g (facetMove j v) = g v ∘ j.cycleRange

theorem isNiceVectorLabeling_firstVector {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = simplex (Fin (n + 1))) : IsNiceVectorLabeling T (firstVector R) := by
  intro v hv h0 j
  have hv0 : v ≠ 0 := ne_zero_of_mem_simplex
    (mem_stdSimplex_of_mem_face hspace (SimplicialComplex.mem_vertices.1 hv)
      (Finset.mem_singleton_self v))
  rw [firstVector, firstIndex_facetMove hv0 h0, single_comp_cycleRange, firstVector]

/-- An example: the triangulation of the simplex by the simplex itself is nice. -/
theorem isNiceTriangulation_simplexComplex (n : ℕ) : IsNiceTriangulation (simplexComplex n) := by
  rintro σ ⟨hne, hσ⟩ - j
  refine ⟨hne.image _, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hσ hu)
  exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, (facetMove_single j i).symm⟩

/-- An example: the labels `{i}`, where `i` is the first index of a nonzero coordinate, form a nice
labeling. -/
theorem isNiceLabeling_firstIndex {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = simplex (Fin (n + 1))) : IsNiceLabeling T fun v => {firstIndex v} := by
  intro v hv h0 j
  have hv0 : v ≠ 0 := ne_zero_of_mem_simplex
    (mem_stdSimplex_of_mem_face hspace (SimplicialComplex.mem_vertices.1 hv)
      (Finset.mem_singleton_self v))
  simp only [firstIndex_facetMove hv0 h0, Finset.image_singleton]

end VectorLabels

/-- **Comparison of two nice labelings with vectors.** For vectors with coordinate sum `1` the
signed sums of the determinants of two nice labelings differ by a multiple of the number of
coordinates. -/
theorem labelDet_sub_labelDet {n : ℕ} {R : Type*} [CommRing R]
    {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 2))) (hT : IsNiceTriangulation T)
    {g h : (Fin (n + 2) → ℝ) → Fin (n + 2) → R} (hg : IsNiceVectorLabeling T g)
    (hh : IsNiceVectorLabeling T h) (hg1 : ∀ v ∈ T.vertices, ∑ i, g v i = 1)
    (hh1 : ∀ v ∈ T.vertices, ∑ i, h v i = 1) :
    labelDet T hfin h - labelDet T hfin g =
      (n + 2 : ℕ) * ∑ r ∈ boundaryRidges T hfin 0,
        (tupleSign (Fin.cons (Pi.single 0 1) r) : R) * listPrism g h listDet (List.ofFn r) := by
  rw [← sum_increasingFacets_eq_mul hfin hspace hT (fun r => listPrism g h listDet (List.ofFn r)),
    labelDet, labelDet, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hv : ∀ k, w k ∈ T.vertices := fun k => mem_vertices_of_mem_face
      (mem_increasingFacets.1 hw).1.2 (Finset.mem_image_of_mem w (Finset.mem_univ k))
    rw [← mul_sub, det_sub_det_eq_sum g h w (fun k => hg1 _ (hv k)) fun k => hh1 _ (hv k)]
  · intro r hr a
    obtain ⟨-, h2, h3⟩ := (mem_boundaryRidges hspace).1 hr
    have hv : ∀ v ∈ List.ofFn r, v ∈ T.vertices ∧ v 0 = 0 := fun v hv => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      exact ⟨mem_vertices_of_mem_face h2 (Finset.mem_image_of_mem r (Finset.mem_univ k)), h3 k⟩
    have h4 : List.ofFn (fun k => facetMove a (r k)) = (List.ofFn r).map (facetMove a) := by
      rw [List.map_ofFn]
      rfl
    rw [h4, listPrism_map g h (facetMove a) (· ∘ a.cycleRange) _ _
      (fun v h => hg v (hv v h).1 (hv v h).2 a) fun v h => hh v (hv v h).1 (hv v h).2 a]
    simp only [listDet_map_comp, Fin.sign_cycleRange]
    push_cast
    have h5 : ∀ (l : List (Fin (n + 2) → ℝ)) (t : R) (c : List (Fin (n + 2) → R) → R),
        listPrism g h (fun l' => t * c l') l = t * listPrism g h c l := by
      intro l t c
      induction l generalizing c with
      | nil => simp [listPrism]
      | cons v l ih => simp only [listPrism, ih, mul_sub]
    exact h5 _ _ _

/-! ### Labels with sets of indices -/

section SetLabels

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The barycenter of the face of the simplex with vertex set `S`. -/
def baryVector (S : Finset (Fin (n + 1))) : Fin (n + 1) → K :=
  fun i => if i ∈ S then (S.card : K)⁻¹ else 0

theorem sum_baryVector {S : Finset (Fin (n + 1))} (hS : (S.card : K) ≠ 0) :
    ∑ i, baryVector K S i = 1 := by
  simp [baryVector, hS]

theorem isNiceVectorLabeling_baryVector {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    {Λ : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))} (hΛ : IsNiceLabeling T Λ) :
    IsNiceVectorLabeling T fun v => baryVector K (Λ v) := by
  intro v hv h0 j
  ext i
  have h : i ∈ (Λ v).image j.cycleRange.symm ↔ j.cycleRange i ∈ Λ v := by
    simp [Equiv.symm_apply_eq]
  simp only [baryVector, hΛ v hv h0 j, h, Function.comp_apply,
    Finset.card_image_of_injective _ j.cycleRange.symm.injective]

/-- If the signed sum of the determinants of the barycenters is not zero, there is a facet with
distinct labels. -/
theorem exists_distinct_labels_of_labelDet_ne_zero {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) {Λ : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))}
    (h : labelDet T hfin (fun v => baryVector K (Λ v)) ≠ 0) :
    ∃ τ ∈ T.faces, τ.card = n + 1 ∧
      ∃ f : (Fin (n + 1) → ℝ) → Fin (n + 1), InjOn f τ ∧ ∀ u ∈ τ, f u ∈ Λ u := by
  classical
  obtain ⟨w, hw, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hdet := right_ne_zero_of_mul h1
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have h3 : ∀ i, i ∈ Λ (w (σ i)) := fun i => by
    by_contra hi
    refine h2 ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [baryVector, hi]), smul_zero]
  have hw' := (mem_increasingFacets.1 hw).1
  have hw1 : ∀ i, Function.invFun w (w i) = i := Function.leftInverse_invFun hw'.1
  refine ⟨Finset.univ.image w, hw'.2, ?_, fun u => σ.symm (Function.invFun w u), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hw'.1, Finset.card_univ, Fintype.card_fin]
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have h4 := σ.symm.injective huv
    rw [hw1, hw1] at h4
    rw [h4]
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have := h3 (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    simpa only [hw1] using this

end SetLabels

/-- **A theorem of Sperner type for prime numbers** (Theorem 2 of F. Meunier and S. Zerbib,
arXiv:1804.00449). Let `T` be a nice triangulation of the simplex with `p` vertices, where `p = n +
1` is a prime number, and let `Λ` be a nice labeling of the vertices of `T` with nonempty proper
subsets of the index set. Then there is a simplex `τ` of `T` with `p` vertices such that distinct
labels can be picked in the sets `Λ(u)`, where `u` runs over the vertices of `τ`. -/
theorem exists_distinct_labels_of_prime {n : ℕ} (hn : (n + 1).Prime)
    {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 1))) (hT : IsNiceTriangulation T)
    {Λ : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))} (hΛ : IsNiceLabeling T Λ)
    (hne : ∀ v ∈ T.vertices, (Λ v).Nonempty) (hproper : ∀ v ∈ T.vertices, Λ v ≠ Finset.univ) :
    ∃ τ ∈ T.faces, τ.card = n + 1 ∧
      ∃ f : (Fin (n + 1) → ℝ) → Fin (n + 1), InjOn f τ ∧ ∀ u ∈ τ, f u ∈ Λ u := by
  obtain _ | n := n
  · exact absurd hn (by norm_num)
  have : Fact (n + 1 + 1).Prime := ⟨hn⟩
  refine exists_distinct_labels_of_labelDet_ne_zero (K := ZMod (n + 1 + 1)) hfin ?_
  have h := labelDet_sub_labelDet hfin hspace hT
    (isNiceVectorLabeling_firstVector (R := ZMod (n + 1 + 1)) hspace)
    (isNiceVectorLabeling_baryVector (K := ZMod (n + 1 + 1)) hΛ)
    (fun v _ => by simp [firstVector]) fun v hv => sum_baryVector fun h0 => by
      rw [ZMod.natCast_eq_zero_iff] at h0
      have h1 := Nat.le_of_dvd (hne v hv).card_pos h0
      have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hproper v hv))
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
  rw [ZMod.natCast_self, zero_mul, labelDet_firstVector hfin hspace, sub_eq_zero] at h
  rw [h]
  exact one_ne_zero

/-! ### The case `n = 4` -/

/-- The determinant of a `4 × 4` matrix whose rows are integral up to denominators `1`, `2`, `3`,
where the rows with the same denominator `2` or `3` are equal, is integral up to the denominator
`6`. -/
theorem exists_six_mul_det_eq {M : Matrix (Fin 4) (Fin 4) ℚ} (d : Fin 4 → ℕ)
    (hd : ∀ i, d i = 1 ∨ d i = 2 ∨ d i = 3)
    (heq : ∀ i j, d i = d j → d i ≠ 1 → M i = M j)
    (hM : ∀ i j, ∃ z : ℤ, (z : ℚ) = d i * M i j) : ∃ z : ℤ, (z : ℚ) = 6 * M.det := by
  by_cases h : ∃ i j, i ≠ j ∧ d i = d j ∧ d i ≠ 1
  · obtain ⟨i, j, hij, h1, h2⟩ := h
    exact ⟨0, by rw [Matrix.det_zero_of_row_eq hij (heq i j h1 h2)]; simp⟩
  · push Not at h
    choose N hN using hM
    have h1 : (Matrix.diagonal fun i => (d i : ℚ)) * M = (Matrix.of N).map (Int.castRingHom ℚ) := by
      ext i j
      simp [Matrix.diagonal_mul, hN]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
    have h3 : ∏ i, d i ∣ 6 := by
      have h01 := h 0 1 (by decide)
      have h02 := h 0 2 (by decide)
      have h03 := h 0 3 (by decide)
      have h12 := h 1 2 (by decide)
      have h13 := h 1 3 (by decide)
      have h23 := h 2 3 (by decide)
      rw [Fin.prod_univ_four]
      rcases hd 0 with a | a | a <;> rcases hd 1 with b | b | b <;> rcases hd 2 with c | c | c <;>
        rcases hd 3 with e | e | e <;> simp only [a, b, c, e] at h01 h02 h03 h12 h13 h23 ⊢ <;>
        first
        | (norm_num; done)
        | (exfalso; revert h01 h02 h03 h12 h13 h23; decide)
    obtain ⟨k, hk⟩ := h3
    refine ⟨(Matrix.of N).det * k, ?_⟩
    have h4 : (6 : ℚ) = (∏ i, (d i : ℚ)) * k := by exact_mod_cast hk
    have h5 : (((Matrix.of N).det : ℤ) : ℚ) = (∏ i, (d i : ℚ)) * M.det := h2.symm
    rw [h4, Int.cast_mul, h5, Int.cast_natCast]
    ring

/-- The set `J_v` of the zero coordinates of `v`. -/
def zeroCoords {n : ℕ} (v : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter (v · = 0)

theorem mem_zeroCoords {n : ℕ} {v : Fin n → ℝ} {i : Fin n} : i ∈ zeroCoords v ↔ v i = 0 := by
  simp [zeroCoords]

/-- **A theorem of Sperner type for `n = 4`** (Proposition 1 of F. Meunier and S. Zerbib,
arXiv:1804.00449). Let `T` be a nice triangulation of the `3`-dimensional simplex such that the
supporting faces of the vertices of every simplex of `T` are comparable by inclusion, and let `Λ` be
a nice labeling of the vertices of `T` with nonempty sets such that `Λ(v)` is the set `J_v` of the
zero coordinates of `v` or a singleton that is not contained in `J_v`. Then there is a simplex `τ`
of `T` with four vertices such that distinct labels can be picked in the sets `Λ(u)`, where `u` runs
over the vertices of `τ`. -/
theorem exists_distinct_labels_of_four {T : SimplicialComplex ℝ (Fin 4 → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin 4)) (hT : IsNiceTriangulation T)
    (hcomp : ∀ σ ∈ T.faces, ∀ v ∈ σ, ∀ w ∈ σ,
      zeroCoords v ⊆ zeroCoords w ∨ zeroCoords w ⊆ zeroCoords v)
    {Λ : (Fin 4 → ℝ) → Finset (Fin 4)} (hΛ : IsNiceLabeling T Λ)
    (hne : ∀ v ∈ T.vertices, (Λ v).Nonempty)
    (hJ : ∀ v ∈ T.vertices, Λ v = zeroCoords v ∨ ∃ i ∉ zeroCoords v, Λ v = {i}) :
    ∃ τ ∈ T.faces, τ.card = 4 ∧
      ∃ f : (Fin 4 → ℝ) → Fin 4, InjOn f τ ∧ ∀ u ∈ τ, f u ∈ Λ u := by
  refine exists_distinct_labels_of_labelDet_ne_zero (n := 3) (K := ℚ) hfin ?_
  have h := labelDet_sub_labelDet (n := 2) hfin hspace hT
    (isNiceVectorLabeling_firstVector (R := ℚ) hspace)
    (isNiceVectorLabeling_baryVector (K := ℚ) hΛ)
    (fun v _ => by simp [firstVector]) fun v hv => sum_baryVector
      (by exact_mod_cast (hne v hv).card_pos.ne')
  -- the sum over the boundary ridges is integral up to the denominator `6`
  let G : AddSubgroup ℚ :=
    { carrier := {q | ∃ z : ℤ, (z : ℚ) = 6 * q}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by push_cast; rw [hx, hy]; ring⟩
      neg_mem' := by
        rintro a ⟨x, hx⟩
        exact ⟨-x, by push_cast; rw [hx]; ring⟩ }
  have hG : ∑ r ∈ boundaryRidges T hfin 0,
      (tupleSign (Fin.cons (Pi.single 0 1) r) : ℚ) *
        listPrism (firstVector ℚ) (fun v => baryVector ℚ (Λ v)) listDet (List.ofFn r) ∈ G := by
    refine G.sum_mem fun r hr => ?_
    rw [← zsmul_eq_mul]
    refine G.zsmul_mem (listPrism_mem _ _ G _ _ fun l₁ v l₂ hl => ?_) _
    obtain ⟨-, hr2, -⟩ := (mem_boundaryRidges hspace).1 hr
    have hmem : ∀ u ∈ l₁ ++ v :: l₂, u ∈ Finset.univ.image r := fun u hu => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (hl ▸ hu)
      exact Finset.mem_image_of_mem r (Finset.mem_univ k)
    have hlen := congrArg List.length hl
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
    set l := l₁.map (firstVector ℚ) ++ firstVector ℚ v :: baryVector ℚ (Λ v) ::
      l₂.map (fun v => baryVector ℚ (Λ v)) with hldef
    have hl4 : l.length = 4 := by
      simp only [hldef, List.length_append, List.length_cons, List.length_map]
      omega
    -- the denominators of the entries
    have hrow : ∀ z ∈ l, ∃ d : ℕ, (d = 1 ∧ ∃ i, z = Pi.single i 1) ∨ ((d = 2 ∨ d = 3) ∧
        ∃ u ∈ Finset.univ.image r, (zeroCoords u).card = d ∧ z = baryVector ℚ (zeroCoords u)) := by
      have key : ∀ u ∈ Finset.univ.image r, ∃ d : ℕ,
          (d = 1 ∧ ∃ i, baryVector ℚ (Λ u) = Pi.single i 1) ∨ ((d = 2 ∨ d = 3) ∧
          ∃ u' ∈ Finset.univ.image r, (zeroCoords u').card = d ∧
            baryVector ℚ (Λ u) = baryVector ℚ (zeroCoords u')) := by
        intro u hu
        have huV := mem_vertices_of_mem_face hr2 hu
        have hsing : ∀ i : Fin 4, baryVector ℚ {i} = Pi.single i 1 := fun i => by
          ext j
          simp [baryVector, Pi.single_apply]
        rcases hJ u huV with h1 | ⟨i, -, h1⟩
        · have h2 : (zeroCoords u).card ≠ 0 := (h1 ▸ (hne u huV).card_pos).ne'
          have h3 : (zeroCoords u).card < 4 := by
            obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_of_mem_simplex
              (mem_stdSimplex_of_mem_face hspace hr2 hu))
            exact Finset.card_lt_univ_of_notMem (x := i) (mt mem_zeroCoords.1 hi)
          by_cases h4 : (zeroCoords u).card = 1
          · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h4
            exact ⟨1, .inl ⟨rfl, i, by rw [h1, hi, hsing]⟩⟩
          · exact ⟨_, .inr ⟨by omega, u, hu, rfl, by rw [h1]⟩⟩
        · exact ⟨1, .inl ⟨rfl, i, by rw [h1, hsing]⟩⟩
      intro z hz
      simp only [hldef, List.mem_append, List.mem_cons, List.mem_map] at hz hmem
      rcases hz with ⟨u, hu, rfl⟩ | rfl | rfl | ⟨u, hu, rfl⟩
      · exact ⟨1, .inl ⟨rfl, _, rfl⟩⟩
      · exact ⟨1, .inl ⟨rfl, _, rfl⟩⟩
      · exact key v (hmem v (.inr (.inl rfl)))
      · exact key u (hmem u (.inr (.inr hu)))
    have hget : ∀ i : Fin 4, l.getD i 0 ∈ l := fun i => by
      have hi : (i : ℕ) < l.length := by
        rw [hl4]
        exact i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem _
    choose d hd using fun i : Fin 4 => hrow _ (hget i)
    refine exists_six_mul_det_eq d (fun i => ?_) (fun i j hij hi1 => ?_) fun i j => ?_
    · rcases hd i with h | h
      · exact .inl h.1
      · exact .inr h.1
    · change l.getD i 0 = l.getD j 0
      rcases hd i with h | ⟨-, u, hu, hu1, hu2⟩
      · exact absurd h.1 hi1
      rcases hd j with h | ⟨-, u', hu', hu1', hu2'⟩
      · exact absurd (hij.trans h.1) hi1
      have h1 : zeroCoords u = zeroCoords u' := by
        rcases hcomp _ hr2 u hu u' hu' with h | h
        · exact Finset.eq_of_subset_of_card_le h (by omega)
        · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
      exact hu2.trans ((congrArg _ h1).trans hu2'.symm)
    · change ∃ z : ℤ, (z : ℚ) = d i * l.getD i 0 j
      rcases hd i with ⟨h1, k, hk⟩ | ⟨h1, u, hu, hu1, hu2⟩
      · rw [h1, hk]
        by_cases hjk : j = k
        · exact ⟨1, by simp [hjk]⟩
        · exact ⟨0, by simp [hjk]⟩
      · rw [hu2]
        have h2 : (d i : ℚ) ≠ 0 := by
          rcases h1 with h1 | h1 <;> simp [h1]
        by_cases hjk : j ∈ zeroCoords u
        · exact ⟨1, by simp [baryVector, hjk, hu1, h2]⟩
        · exact ⟨0, by simp [baryVector, hjk]⟩
  obtain ⟨z, hz⟩ := hG
  rw [labelDet_firstVector (n := 3) hfin hspace] at h
  intro h0
  rw [h0] at h
  have h1 : (4 * z : ℚ) = -6 := by
    rw [hz]
    push_cast at h
    linarith
  have h2 : 4 * z = -6 := by exact_mod_cast h1
  omega

end TopComb.FairDivision.SymmetricSperner
