module

public import TopComb.Polytopes.IntegralFacetLists
public import TopComb.Polytopes.SimplicialZeroOnePolytopes
public import TopComb.Polytopes.UpperBoundEquality
public import TopComb.Polytopes.ZeroOneEquivalence

/-!
# 0/1-polytopes with vertices given by integers

For a family `p` of `n` different vectors with the entries `0` and `1`, written as integers, the
properties of the 0/1-polytope with the vertices `p i` are reduced to finite conditions on integers.

* `TopComb.Polytopes.extremePoints_integral`: the vertices.
* `TopComb.Polytopes.antipode_mem_range_iff`: opposite vertices.
* `TopComb.Polytopes.hammingPairs_integral`: pairs of vertices with a given Hamming distance.
* `TopComb.Polytopes.affineDim_integral`: a certificate for full dimension.
* `TopComb.Polytopes.affinelyIsomorphic_crosspolytope_integral`: **a certificate for a
  crosspolytope**.
* `TopComb.Polytopes.swapCoordinate`: the exchange of a coordinate between two points.
* `TopComb.Polytopes.hVector_of_affineDim_eq_seven`,
  `TopComb.Polytopes.fVector_of_affineDim_eq_seven`: the face numbers of a simplicial polytope of
  dimension seven with 14 vertices and 86 edges in terms of the number of facets.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {n d : ℕ} {p : Fin n → Fin d → ℤ}

theorem integralPoint_injective (hp : Function.Injective p) :
    Function.Injective (integralPoint p) := fun i j h => hp (by
  ext k
  exact Int.cast_injective (α := ℝ) (congrFun h k))

theorem integralPoint_zeroOne (h01 : ∀ i k, p i k = 0 ∨ p i k = 1) :
    ∀ v ∈ range (integralPoint p), ∀ k, v k = 0 ∨ v k = 1 := by
  rintro _ ⟨i, rfl⟩ k
  exact (h01 i k).imp (fun h => by simp [integralPoint, h]) fun h => by simp [integralPoint, h]

theorem isZeroOnePolytope_integral (h01 : ∀ i k, p i k = 0 ∨ p i k = 1) :
    IsZeroOnePolytope (convexHull ℝ (range (integralPoint p))) :=
  ⟨_, integralPoint_zeroOne h01, rfl⟩

theorem extremePoints_integral (h01 : ∀ i k, p i k = 0 ∨ p i k = 1) :
    (convexHull ℝ (range (integralPoint p))).extremePoints ℝ = range (integralPoint p) :=
  extremePoints_convexHull_of_zeroOne (integralPoint_zeroOne h01)

theorem ncard_extremePoints_integral (h01 : ∀ i k, p i k = 0 ∨ p i k = 1)
    (hp : Function.Injective p) :
    ((convexHull ℝ (range (integralPoint p))).extremePoints ℝ).ncard = n := by
  rw [extremePoints_integral h01, ← image_univ,
    ncard_image_of_injective _ (integralPoint_injective hp), ncard_univ, Nat.card_fin]

theorem integralPoint_eq_antipode_iff {i j : Fin n} :
    integralPoint p j = 1 - integralPoint p i ↔ ∀ k, p j k = 1 - p i k := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  simp only [integralPoint, Pi.sub_apply, Pi.one_apply]
  exact_mod_cast Iff.rfl

/-- The opposite point `1 - p i` belongs to the family. -/
theorem antipode_mem_range_iff {i : Fin n} :
    1 - integralPoint p i ∈ range (integralPoint p) ↔ ∃ j, ∀ k, p j k = 1 - p i k := by
  simp only [mem_range, integralPoint_eq_antipode_iff]

/-- The number of pairs of vertices with a given Hamming distance. -/
theorem hammingPairs_integral (h01 : ∀ i k, p i k = 0 ∨ p i k = 1) (hp : Function.Injective p)
    (k : ℕ) : hammingPairs (convexHull ℝ (range (integralPoint p))) k =
      (Finset.univ.filter fun q : Fin n × Fin n => hammingDist (p q.1) (p q.2) = k).card := by
  have hi := integralPoint_injective hp
  have h1 (i j : Fin n) : hammingDist (integralPoint p i) (integralPoint p j) =
      hammingDist (p i) (p j) := by
    simp only [hammingDist, integralPoint, Ne, Int.cast_inj]
  rw [hammingPairs, extremePoints_integral h01, ← ncard_coe_finset,
    ← ncard_image_of_injective _ (hi.prodMap hi)]
  congr 1
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩
    exact ⟨(i, j), by simpa [h1] using hij, rfl⟩
  · rintro ⟨⟨i, j⟩, hij, h⟩
    rw [Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, by simpa [h1] using hij⟩

/-- **A certificate for full dimension**: a nonzero multiple of every unit vector is an integral
combination of the differences `p i - p i₀`. -/
theorem affineDim_integral (i₀ : Fin n) (c : Fin d → Fin n → ℤ) {D : ℤ} (hD : D ≠ 0)
    (h : ∀ j k, ∑ i, c j i * (p i k - p i₀ k) = if j = k then D else 0) :
    affineDim (convexHull ℝ (range (integralPoint p))) = d := by
  have h1 : vectorSpan ℝ (range (integralPoint p)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h2 : (Pi.basisFun ℝ (Fin d)) j = (D : ℝ)⁻¹ • ∑ i, (c j i : ℝ) •
        (integralPoint p i -ᵥ integralPoint p i₀) := by
      ext k
      have h3 : ∑ i, (c j i : ℝ) * ((p i k : ℝ) - p i₀ k) = if j = k then (D : ℝ) else 0 := by
        exact_mod_cast h j k
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
      simp only [Pi.basisFun_apply, vsub_eq_sub, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply,
        smul_eq_mul, integralPoint, h3, Pi.single_apply, eq_comm (a := k)]
      split_ifs
      · rw [inv_mul_cancel₀ hD']
      · rw [mul_zero]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨i₀, rfl⟩))
  rw [affineDim, vectorSpan_convexHull, h1, finrank_top, Module.finrank_fin_fun]

/-- **A certificate for a crosspolytope**: `2 d` different 0/1-vectors that span the space affinely
and come in pairs `v`, `1 - v`. -/
theorem affinelyIsomorphic_crosspolytope_integral (h01 : ∀ i k, p i k = 0 ∨ p i k = 1)
    (hp : Function.Injective p) (hn : n = 2 * d)
    (hd : affineDim (convexHull ℝ (range (integralPoint p))) = d)
    (hs : ∀ i, ∃ j, ∀ k, p j k = 1 - p i k) (hd1 : 1 ≤ d) :
    AffinelyIsomorphic (crosspolytope d) (convexHull ℝ (range (integralPoint p))) := by
  have hP := isZeroOnePolytope_integral h01
  have h1 : IsCentrallySymmetric (convexHull ℝ (range (integralPoint p))) := by
    refine ⟨_, hP.isCenter_half_iff.2 ?_⟩
    rw [extremePoints_integral h01]
    rintro _ ⟨i, rfl⟩
    exact antipode_mem_range_iff.2 (hs i)
  have h2 := affinelyIsomorphic_crosspolytope_iff hP.isPolytope (by omega)
  rw [hd] at h2
  exact h2.2 ⟨h1, by rw [ncard_extremePoints_integral h01 hp, hn]⟩

/-- **The exchange of the `k`-th coordinate** between the points with the indices `i` and `j`. -/
def swapCoordinate (p : Fin n → Fin d → ℤ) (i j : Fin n) (k : Fin d) : Fin n → Fin d → ℤ :=
  fun a b => if b = k then p (Equiv.swap i j a) b else p a b

/-! ### Face numbers in dimension seven -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {t : ℕ}

/-- **The h-vector** of a simplicial polytope of dimension seven with 14 vertices, 86 edges and
`2 (31 + t)` facets. -/
theorem hVector_of_affineDim_eq_seven (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : affineDim P = 7) (h0 : (P.extremePoints ℝ).ncard = 14)
    (h1 : (boundaryComplex P).augFaceCount 2 = 86)
    (h6 : {F | IsFacet P F}.ncard = 2 * (31 + t)) :
    (fun k : Fin 8 => (boundaryComplex P).hNumber 7 k) =
      ![1, 7, 23, (t : ℤ), t, 23, 7, 1] := by
  have hsymm := hNumber_sub_boundaryComplex hP hs hd (by norm_num)
  have a1 : (boundaryComplex P).augFaceCount 1 = 14 := by
    rw [← fVector_eq_augFaceCount hP hs (by omega), fVector_one hP, h0]
  have a7 : (boundaryComplex P).augFaceCount 7 = 2 * (31 + t) := by
    rw [← fVector_eq_augFaceCount hP hs (by omega), fVector_succ, ← h6]
    simp only [isKFace_iff_isFacet hd]
  have b0 : (boundaryComplex P).hNumber 7 0 = 1 := by
    rw [PreAbstractSimplicialComplex.hNumber_eq_sum (by norm_num)]
    simp
  have b1 : (boundaryComplex P).hNumber 7 1 = 7 := by
    rw [PreAbstractSimplicialComplex.hNumber_eq_sum (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one, a1]
    simp
  have b2 : (boundaryComplex P).hNumber 7 2 = 23 := by
    rw [PreAbstractSimplicialComplex.hNumber_eq_sum (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, a1, h1]
    norm_num [Nat.choose]
  have b7 := hsymm 0 (by norm_num)
  have b6 := hsymm 1 (by norm_num)
  have b5 := hsymm 2 (by norm_num)
  have b4 := hsymm 3 (by norm_num)
  norm_num at b7 b6 b5 b4
  have b3 : (boundaryComplex P).hNumber 7 3 = t := by
    have h2 := PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber (K := boundaryComplex P)
      (d := 7) le_rfl
    rw [a7] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, b4, b5, b6, b7] at h2
    norm_num at h2
    omega
  ext k
  fin_cases k
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4.trans b3
  · exact b5.trans b2
  · exact b6.trans b1
  · exact b7

/-- **The f-vector** `(f_0, …, f_6)` of a simplicial polytope of dimension seven with 14 vertices,
86 edges and `2 (31 + t)` facets. -/
theorem fVector_of_affineDim_eq_seven (hP : IsPolytope P) (hs : IsSimplicial P)
    (hd : affineDim P = 7) (h0 : (P.extremePoints ℝ).ncard = 14)
    (h1 : (boundaryComplex P).augFaceCount 2 = 86)
    (h6 : {F | IsFacet P F}.ncard = 2 * (31 + t)) :
    (fun k : Fin 7 => fVector P (k + 1)) =
      ![14, 86, 255 + t, 405 + 5 * t, 379 + 9 * t, 217 + 7 * t, 2 * (31 + t)] := by
  have h := hVector_of_affineDim_eq_seven hP hs hd h0 h1 h6
  have b (k : Fin 8) : (boundaryComplex P).hNumber 7 k =
      (![1, 7, 23, (t : ℤ), t, 23, 7, 1] : Fin 8 → ℤ) k := congrFun h k
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  have b5 := b 5
  have b6 := b 6
  have b7 := b 7
  simp only [Fin.isValue, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at b0 b1 b2 b3 b4
  simp only [Fin.isValue, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at b5 b6 b7
  ext k
  have hk := k.2
  have key := PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber (K := boundaryComplex P)
    (d := 7) (j := k + 1) (by omega)
  rw [← fVector_eq_augFaceCount hP hs (by omega)] at key
  rw [← Nat.cast_inj (R := ℤ), key]
  fin_cases k <;>
    simp [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, Nat.choose] <;> ring

end TopComb.Polytopes
