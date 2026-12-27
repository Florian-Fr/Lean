module

public import TopComb.MatroidGeometry.UniformMatroid
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.FacetInequalities

/-!
# Hypersimplices

The hypersimplex `hypersimplex ι k` consists of the vectors in `[0, 1]^ι` with coordinate sum `k`.
It is the convex hull of the `0/1`-vectors with `k` ones.

* `TopComb.Polytopes.hypersimplex_eq_familyPolytope`: the description as a convex hull.
* `TopComb.Polytopes.ncard_extremePoints_hypersimplex`: **there are `binom |ι| k` vertices**.
* `TopComb.Polytopes.affineDim_hypersimplex`: the dimension is `|ι| - 1` for `0 < k < |ι|`.
* `TopComb.Polytopes.facets_hypersimplex`, `ncard_facets_hypersimplex`: **for `2 ≤ k ≤ |ι| - 2` the
  facets are given by the `2 |ι|` equations `x i = 0` and `x i = 1`**.
* `TopComb.Polytopes.ncard_facets_hypersimplex_one`, `ncard_facets_hypersimplex_sub_one`: for
  `k = 1` and for `k = |ι| - 1` there are `|ι|` facets.
* `TopComb.Polytopes.affinelyIsomorphic_octahedron`: **the hypersimplex of the vectors in `ℝ^4` with
  sum `2` is affinely isomorphic to the octahedron**.

## References

* A. M. Gabriélov, I. M. Gel'fand, M. V. Losik, *Combinatorial computation of characteristic
  classes*, 1975.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.11.
-/

@[expose] public section

open Set Convex TopComb.MatroidGeometry

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- **The hypersimplex**: the vectors with coordinates between `0` and `1` and with coordinate sum
`k`. -/
def hypersimplex (ι : Type*) [Fintype ι] (k : ℕ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k}

/-! ### Vertices -/

/-- The hypersimplex is the convex hull of the `0/1`-vectors with `k` ones. -/
theorem hypersimplex_eq_familyPolytope (hk : k ≤ Fintype.card ι) :
    hypersimplex ι k = familyPolytope {B : Set ι | B.ncard = k} := by
  have hr : k ≤ Nat.card ι := by rwa [Nat.card_eq_fintype_card]
  have h := matroidPolytope_uniformMatroid (α := ι) (r := k) (hr := hr)
  have h1 : {B : Set ι | (uniformMatroid ι k hr).IsBase B} = {B | B.ncard = k} :=
    Set.ext fun B => isBase_uniformMatroid (hr := hr)
  rw [matroidPolytope, h1] at h
  rw [h]
  ext x
  simp [hypersimplex, Pi.le_def, forall_and]

theorem isPolytope_hypersimplex (hk : k ≤ Fintype.card ι) : IsPolytope (hypersimplex ι k) := by
  rw [hypersimplex_eq_familyPolytope hk]
  exact isPolytope_familyPolytope _

/-- The vertices of the hypersimplex are the `0/1`-vectors with `k` ones. -/
theorem extremePoints_hypersimplex (hk : k ≤ Fintype.card ι) :
    (hypersimplex ι k).extremePoints ℝ = setVec '' {B : Set ι | B.ncard = k} := by
  rw [hypersimplex_eq_familyPolytope hk, extremePoints_familyPolytope]

/-- The `0/1`-vectors with `k` ones as vectors. -/
theorem mem_image_setVec_iff {v : ι → ℝ} : v ∈ setVec '' {B : Set ι | B.ncard = k} ↔
    (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k := by
  classical
  have hsum : ∀ B : Set ι, ∑ i, setVec B i = B.ncard := fun B => by
    rw [ncard_eq_toFinset_card']
    simp [setVec, indicator]
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨fun i => ?_, by rw [hsum, hB]⟩
    by_cases hi : i ∈ B <;> simp [setVec, hi]
  · rintro ⟨hv, h⟩
    have hv' : setVec {i | v i = 1} = v := by
      funext i
      rcases hv i with h | h <;> simp [setVec, indicator, h]
    refine ⟨{i | v i = 1}, ?_, hv'⟩
    have h3 := hsum {i | v i = 1}
    rw [hv', h] at h3
    exact_mod_cast h3.symm

/-- **The hypersimplex has `binom |ι| k` vertices.** -/
theorem ncard_extremePoints_hypersimplex (hk : k ≤ Fintype.card ι) :
    ((hypersimplex ι k).extremePoints ℝ).ncard = (Fintype.card ι).choose k := by
  classical
  rw [extremePoints_hypersimplex hk, ncard_image_of_injective _ setVec_injective]
  have h : {B : Set ι | B.ncard = k} =
      (fun S : Finset ι => (S : Set ι)) '' (Finset.univ.powersetCard k : Finset (Finset ι)) := by
    ext B
    constructor
    · intro hB
      obtain ⟨S, rfl⟩ := B.toFinite.exists_finset_coe
      refine ⟨S, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ S, (ncard_coe_finset S).symm.trans hB⟩
    · rintro ⟨S, hS, rfl⟩
      exact (ncard_coe_finset S).trans (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hS)).2
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ]

/-! ### The affine hull and the facets -/

/-- The sum of the coordinates. -/
def coordinateSumForm (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

@[simp] theorem coordinateSumForm_apply (x : ι → ℝ) : coordinateSumForm ι x = ∑ i, x i := by
  simp [coordinateSumForm]

/-- The hyperplane of the vectors with the coordinate sum `k`. -/
def sumHyperplane (ι : Type*) [Fintype ι] (k : ℕ) : AffineSubspace ℝ (ι → ℝ) where
  carrier := {x | ∑ i, x i = k}
  smul_vsub_vadd_mem' := fun c x y z hx hy hz => by
    simp only [mem_ofPred_eq] at hx hy hz ⊢
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hz]

@[simp] theorem mem_sumHyperplane {x : ι → ℝ} : x ∈ sumHyperplane ι k ↔ ∑ i, x i = k := Iff.rfl

/-- The coordinate `x i` as a continuous affine function, with the sign changed: `-x i`. -/
noncomputable def negCoord (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
  functionalSub (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) 0

/-- The continuous affine function `x i - 1`. -/
noncomputable def coordSubOne (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
  functionalSub (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) 1

@[simp] theorem negCoord_apply (i : ι) (x : ι → ℝ) : negCoord i x = -x i := by simp [negCoord]

@[simp] theorem coordSubOne_apply (i : ι) (x : ι → ℝ) : coordSubOne i x = x i - 1 := by
  simp [coordSubOne]

/-- There is a vector with the coordinate `a` at `i`, equal other coordinates, and the sum `k`. -/
theorem exists_mem_sumHyperplane_apply [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι) (i : ι) (a : ℝ) :
    ∃ y ∈ sumHyperplane ι k, y i = a ∧ ∀ j, j ≠ i → y j = (k - a) / (Fintype.card ι - 1) := by
  refine ⟨Function.update (fun _ => (k - a) / (Fintype.card ι - 1)) i a, ?_, by simp,
    fun j hj => by simp [hj]⟩
  have h : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
    linarith
  rw [mem_sumHyperplane, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_const,
    ← Finset.erase_eq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (by omega)]
  field_simp
  push_cast
  ring

theorem exists_mem_sumHyperplane_strict (h0 : 0 < k) (hk : k < Fintype.card ι) :
    ∃ p ∈ sumHyperplane ι k, ∀ i, 0 < p i ∧ p i < 1 := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast h0
  have h2 : (k : ℝ) < Fintype.card ι := by exact_mod_cast hk
  have h3 : (0 : ℝ) < Fintype.card ι := h1.trans h2
  refine ⟨fun _ => k / Fintype.card ι, ?_, fun i => ⟨by positivity, (div_lt_one h3).2 h2⟩⟩
  rw [mem_sumHyperplane, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem hypersimplex_eq_setOf (k : ℕ) :
    hypersimplex ι k = {x | x ∈ sumHyperplane ι k ∧
      ∀ s : ι ⊕ ι, Sum.elim negCoord coordSubOne s x ≤ 0} := by
  ext x
  simp only [hypersimplex, mem_ofPred_eq, mem_sumHyperplane, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    negCoord_apply, coordSubOne_apply, neg_nonpos, sub_nonpos, forall_and]
  tauto

theorem affineSpan_hypersimplex (h0 : 0 < k) (hk : k < Fintype.card ι) :
    affineSpan ℝ (hypersimplex ι k) = sumHyperplane ι k := by
  refine affineSpan_eq_of_strict (hypersimplex_eq_setOf k) ?_
  obtain ⟨p, hp, h⟩ := exists_mem_sumHyperplane_strict h0 hk
  refine ⟨p, hp, ?_⟩
  rintro (i | i)
  · simpa using (h i).1
  · simpa using (h i).2

/-- **The dimension of the hypersimplex** is `|ι| - 1` for `0 < k < |ι|`. -/
theorem affineDim_hypersimplex (h0 : 0 < k) (hk : k < Fintype.card ι) :
    affineDim (hypersimplex ι k) = Fintype.card ι - 1 := by
  classical
  obtain ⟨p, hp, -⟩ := exists_mem_sumHyperplane_strict h0 hk
  have h1 : (sumHyperplane ι k).direction = LinearMap.ker (coordinateSumForm ι) := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, LinearMap.mem_ker,
      coordinateSumForm_apply, mem_sumHyperplane]
    rw [mem_sumHyperplane] at hp
    simp [Finset.sum_add_distrib, hp]
  rw [affineDim, ← direction_affineSpan, affineSpan_hypersimplex h0 hk, h1]
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h2 : LinearMap.range (coordinateSumForm ι) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨Pi.single hne.some r, ?_⟩
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (coordinateSumForm ι)
  rw [h2, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- The conditions of the facet criterion for `2 ≤ k ≤ |ι| - 2`. -/
theorem exists_strict_hypersimplex (h2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card ι) (s : ι ⊕ ι) :
    ∃ y ∈ sumHyperplane ι k, Sum.elim negCoord coordSubOne s y = 0 ∧
      ∀ r, r ≠ s → Sum.elim negCoord coordSubOne r y < 0 := by
  classical
  have h3 : (2 : ℝ) ≤ k := by exact_mod_cast h2
  have h4 : (k : ℝ) + 2 ≤ Fintype.card ι := by exact_mod_cast hk
  have h5 : (0 : ℝ) < Fintype.card ι - 1 := by linarith
  -- a coordinate with the value `a` and other coordinates between `0` and `1`
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ i, ∃ y ∈ sumHyperplane ι k, y i = a ∧
      ∀ j, j ≠ i → 0 < y j ∧ y j < 1 := by
    intro a ha0 ha1 i
    obtain ⟨y, hy, hyi, hyj⟩ := exists_mem_sumHyperplane_apply (k := k) (by omega) i a
    refine ⟨y, hy, hyi, fun j hj => ?_⟩
    rw [hyj j hj]
    exact ⟨div_pos (by linarith) h5, (div_lt_one h5).2 (by linarith)⟩
  rcases s with i | i
  · obtain ⟨y, hy, hyi, hyj⟩ := key 0 le_rfl zero_le_one i
    refine ⟨y, hy, by simp [hyi], ?_⟩
    rintro (j | j) hj
    · simpa using (hyj j fun h => hj (h ▸ rfl)).1
    · rcases eq_or_ne j i with rfl | h
      · simp [hyi]
      · simpa using (hyj j h).2
  · obtain ⟨y, hy, hyi, hyj⟩ := key 1 zero_le_one le_rfl i
    refine ⟨y, hy, by simp [hyi], ?_⟩
    rintro (j | j) hj
    · rcases eq_or_ne j i with rfl | h
      · simp [hyi]
      · simpa using (hyj j h).1
    · simpa using (hyj j fun h => hj (h ▸ rfl)).2

/-- **The facets of the hypersimplex** for `2 ≤ k ≤ |ι| - 2` are the sets given by the equations
`x i = 0` and `x i = 1`. -/
theorem facets_hypersimplex (h2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card ι) :
    {H | IsFacet (hypersimplex ι k) H} = range (fun i => {x ∈ hypersimplex ι k | x i = 0}) ∪
      range fun i => {x ∈ hypersimplex ι k | x i = 1} := by
  obtain ⟨p, hp, h⟩ := exists_mem_sumHyperplane_strict (ι := ι) (k := k) (by omega) (by omega)
  have h1 := (facets_eq_of_strict (hypersimplex_eq_setOf k) ⟨p, hp, by
    rintro (i | i)
    · simpa using (h i).1
    · simpa using (h i).2⟩ (exists_strict_hypersimplex h2 hk)).2
  rw [h1, Sum.range_eq]
  congr 1 <;> refine congrArg range (funext fun i => ?_)
  · simp
  · simp [sub_eq_zero]

/-- **The hypersimplex has `2 |ι|` facets** for `2 ≤ k ≤ |ι| - 2`. -/
theorem ncard_facets_hypersimplex (h2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card ι) :
    {H | IsFacet (hypersimplex ι k) H}.ncard = 2 * Fintype.card ι := by
  obtain ⟨p, hp, h⟩ := exists_mem_sumHyperplane_strict (ι := ι) (k := k) (by omega) (by omega)
  rw [ncard_facets_of_strict (hypersimplex_eq_setOf k) ⟨p, hp, by
    rintro (i | i)
    · simpa using (h i).1
    · simpa using (h i).2⟩ (exists_strict_hypersimplex h2 hk), Nat.card_eq_fintype_card,
    Fintype.card_sum, two_mul]

/-- **For `k = 1` the hypersimplex has `|ι|` facets**; it is the standard simplex. -/
theorem ncard_facets_hypersimplex_one (h2 : 2 ≤ Fintype.card ι) :
    {H | IsFacet (hypersimplex ι 1) H}.ncard = Fintype.card ι := by
  classical
  have hP : hypersimplex ι 1 = {x | x ∈ sumHyperplane ι 1 ∧ ∀ i, negCoord i x ≤ 0} := by
    ext x
    simp only [hypersimplex, mem_ofPred_eq, mem_sumHyperplane, negCoord_apply, neg_nonpos]
    refine ⟨fun h => ⟨h.2, fun i => (h.1 i).1⟩, fun h => ⟨fun i => ⟨h.2 i, ?_⟩, h.1⟩⟩
    have := Finset.single_le_sum (fun j _ => h.2 j) (Finset.mem_univ i)
    rwa [h.1, Nat.cast_one] at this
  obtain ⟨p, hp, h⟩ := exists_mem_sumHyperplane_strict (ι := ι) (k := 1) one_pos (by omega)
  rw [ncard_facets_of_strict hP ⟨p, hp, fun i => by simpa using (h i).1⟩ fun i => ?_,
    Nat.card_eq_fintype_card]
  obtain ⟨y, hy, hyi, hyj⟩ := exists_mem_sumHyperplane_apply (k := 1) h2 i 0
  refine ⟨y, hy, by simp [hyi], fun j hj => ?_⟩
  have h3 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  rw [negCoord_apply, neg_lt_zero, hyj j hj]
  exact div_pos (by norm_num) (by linarith)

/-- **For `k = |ι| - 1` the hypersimplex has `|ι|` facets.** -/
theorem ncard_facets_hypersimplex_sub_one (h2 : 2 ≤ Fintype.card ι) :
    {H | IsFacet (hypersimplex ι (Fintype.card ι - 1)) H}.ncard = Fintype.card ι := by
  classical
  have hc : ((Fintype.card ι - 1 : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hP : hypersimplex ι (Fintype.card ι - 1) =
      {x | x ∈ sumHyperplane ι (Fintype.card ι - 1) ∧ ∀ i, coordSubOne i x ≤ 0} := by
    ext x
    simp only [hypersimplex, mem_ofPred_eq, mem_sumHyperplane, coordSubOne_apply, sub_nonpos]
    refine ⟨fun h => ⟨h.2, fun i => (h.1 i).2⟩, fun h => ⟨fun i => ⟨?_, h.2 i⟩, h.1⟩⟩
    have h3 := Finset.sum_le_card_nsmul (Finset.univ.erase i) x 1 fun j _ => h.2 j
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul, mul_one] at h3
    have h4 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    linarith [h.1]
  obtain ⟨p, hp, h⟩ := exists_mem_sumHyperplane_strict (ι := ι)
    (k := Fintype.card ι - 1) (by omega) (by omega)
  rw [ncard_facets_of_strict hP ⟨p, hp, fun i => by simpa using (h i).2⟩ fun i => ?_,
    Nat.card_eq_fintype_card]
  obtain ⟨y, hy, hyi, hyj⟩ := exists_mem_sumHyperplane_apply (k := Fintype.card ι - 1) h2 i 1
  refine ⟨y, hy, by simp [hyi], fun j hj => ?_⟩
  have h3 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  rw [coordSubOne_apply, sub_neg, hyj j hj, hc, div_lt_one (by linarith)]
  linarith

/-! ### The octahedron -/

/-- The affine map `ℝ^3 → ℝ^4` that sends the octahedron to the hypersimplex. -/
noncomputable def octahedronMap : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (!![1/2, 1/2, 1/2; 1/2, -1/2, -1/2; -1/2, 1/2, -1/2; -1/2, -1/2, 1/2] :
    Matrix (Fin 4) (Fin 3) ℝ)).toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ)
      (fun _ => 1 / 2 : Fin 4 → ℝ)

theorem octahedronMap_apply (x : Fin 3 → ℝ) : octahedronMap x =
    ![(1 + x 0 + x 1 + x 2) / 2, (1 + x 0 - x 1 - x 2) / 2, (1 - x 0 + x 1 - x 2) / 2,
      (1 - x 0 - x 1 + x 2) / 2] := by
  funext i
  fin_cases i <;>
    simp [octahedronMap, dotProduct, Fin.sum_univ_three] <;> ring

theorem octahedronMap_injective : Function.Injective octahedronMap := by
  intro x y h
  rw [octahedronMap_apply, octahedronMap_apply] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> linarith

/-- **The hypersimplex in `ℝ^4` with the coordinate sum `2` is affinely isomorphic to the
octahedron**, the convex hull of the points `±e_i` in `ℝ^3`. -/
theorem affinelyIsomorphic_octahedron :
    AffinelyIsomorphic (convexHull ℝ (range (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) ∪
      range fun i => -Pi.single i 1)) (hypersimplex (Fin 4) 2) := by
  have h : octahedronMap '' (range (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) ∪
      range fun i => -Pi.single i 1) = setVec '' {B : Set (Fin 4) | B.ncard = 2} := by
    ext v
    rw [mem_image_setVec_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩ <;> rw [octahedronMap_apply] <;>
        fin_cases i <;> simp [Fin.forall_fin_succ, Fin.sum_univ_four] <;> norm_num
    · rintro ⟨hv, hsum⟩
      rw [Fin.sum_univ_four] at hsum
      -- the six vectors with two ones
      have key : ∃ (i : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ v = octahedronMap (Pi.single i ε) := by
        have hfun : ∀ i ε, (v 0 = octahedronMap (Pi.single i ε) 0) →
            v 1 = octahedronMap (Pi.single i ε) 1 → v 2 = octahedronMap (Pi.single i ε) 2 →
            v 3 = octahedronMap (Pi.single i ε) 3 → v = octahedronMap (Pi.single i ε) :=
          fun i ε h0 h1 h2 h3 => funext fun j => by fin_cases j <;> assumption
        rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;>
          rcases hv 3 with h3 | h3 <;> rw [h0, h1, h2, h3] at hsum <;> norm_num at hsum
        · refine ⟨0, -1, Or.inr rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
        · refine ⟨1, -1, Or.inr rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
        · refine ⟨2, -1, Or.inr rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
        · refine ⟨2, 1, Or.inl rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
        · refine ⟨1, 1, Or.inl rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
        · refine ⟨0, 1, Or.inl rfl, hfun _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp [octahedronMap_apply, h0, h1, h2, h3]
      obtain ⟨i, ε, rfl | rfl, rfl⟩ := key
      · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, by rw [Pi.single_neg]⟩
  have h1 : octahedronMap '' (convexHull ℝ (range (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) ∪
      range fun i => -Pi.single i 1)) = hypersimplex (Fin 4) 2 := by
    rw [AffineMap.image_convexHull, h, hypersimplex_eq_familyPolytope (by simp), familyPolytope]
  rw [← h1]
  exact affinelyIsomorphic_image octahedronMap_injective.injOn

end TopComb.Polytopes
