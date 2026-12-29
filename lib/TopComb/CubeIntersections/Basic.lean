module

public import TopComb.Combinatorics.AlonFuredi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Intersections of subspaces with the vertices of the cube

For natural numbers `n` and `k` the set `subspaceSizes n k` consists of the positive numbers of
vertices of the cube `{0, 1}^n` that lie in a `k`-dimensional affine subspace of `ℝ^n`. The same
numbers are obtained from linear subspaces, because a vertex in the subspace can be moved to the
origin by a symmetry of the cube, and from linear maps `L : ℝ^k → ℝ^(n - k)`, by counting the
vertices of `{0, 1}^k` that `L` maps to vertices of `{0, 1}^(n - k)`: some `k` coordinates restrict
to a basis of the dual of the subspace, which is then the graph of a linear map in these
coordinates. If `L` is required to be an isometry or a contraction, subsets of them are obtained.

## Main definitions

* `TopComb.CubeIntersections.subspaceSizes`, `isometrySizes`, `contractionSizes`: the sets
  `H(n, k)`, `Ĥ(n, k)` and `H̃(n, k)` of the paper.
* `TopComb.CubeIntersections.cubeCount`: the number of vertices of a cube mapped to vertices.

## Main results

* `TopComb.CubeIntersections.mem_subspaceSizes_iff_submodule`,
  `TopComb.CubeIntersections.mem_subspaceSizes_iff_linearMap`: the descriptions by linear subspaces
  and by linear maps.
* `TopComb.CubeIntersections.isometrySizes_subset_contractionSizes`,
  `TopComb.CubeIntersections.contractionSizes_subset_subspaceSizes`: the inclusions.

## References

* N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
  J. Combin. Theory Ser. A 164 (2019), 60–71, arXiv:1712.01763
-/

@[expose] public section

open Finset Module

namespace TopComb.CubeIntersections

variable {ι κ ι' κ' : Type*}

/-- The set `H(n, k)`: the positive numbers of vertices of the cube `{0, 1}^n` in affine subspaces
of `ℝ^n` of dimension `k`. -/
def subspaceSizes (n k : ℕ) : Set ℕ :=
  {t | 0 < t ∧ ∃ S : AffineSubspace ℝ (Fin n → ℝ), finrank ℝ S.direction = k ∧
    ((S : Set (Fin n → ℝ)) ∩ cubeVertices (Fin n) ℝ).ncard = t}

/-- The vertices of the cube `{0, 1}^ι` as points of Euclidean space. -/
def euclideanCubeVertices (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- The set `Ĥ(n, k)`: the numbers of vertices of `{0, 1}^k` that a linear isometry
`L : ℝ^k → ℝ^m`, `m = n - k`, maps to vertices of `{0, 1}^m`. As in the paper, this number is also
required to be the number of vertices of `{0, 1}^m` that are images of vertices of `{0, 1}^k`. -/
def isometrySizes (n k : ℕ) : Set ℕ :=
  {t | ∃ m, k + m = n ∧ ∃ L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
    (euclideanCubeVertices (Fin k) ∩ L ⁻¹' euclideanCubeVertices (Fin m)).ncard = t ∧
    (euclideanCubeVertices (Fin m) ∩ L '' euclideanCubeVertices (Fin k)).ncard = t}

/-- The set `H̃(n, k)`: the numbers of vertices of `{0, 1}^k` that a linear contraction
`L : ℝ^k → ℝ^m`, `m = n - k`, maps to vertices of `{0, 1}^m`. -/
def contractionSizes (n k : ℕ) : Set ℕ :=
  {t | ∃ m, k + m = n ∧ ∃ L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
    (∀ v, ‖L v‖ ≤ ‖v‖) ∧
    (euclideanCubeVertices (Fin k) ∩ L ⁻¹' euclideanCubeVertices (Fin m)).ncard = t}

/-- The number of vertices of the cube `{0, 1}^ι` that the linear map `L` maps to vertices of the
cube `{0, 1}^κ`. -/
noncomputable def cubeCount (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : ℕ :=
  (cubeVertices ι ℝ ∩ L ⁻¹' cubeVertices κ ℝ).ncard

/-- The linear map `L` does not increase the sum of the squares of the coordinates. -/
def IsContracting [Fintype ι] [Fintype κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ v, ∑ j, L v j ^ 2 ≤ ∑ i, v i ^ 2

/-- The linear map `L` preserves the sum of the squares of the coordinates. -/
def IsIsometric [Fintype ι] [Fintype κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ v, ∑ j, L v j ^ 2 = ∑ i, v i ^ 2

theorem IsIsometric.isContracting [Fintype ι] [Fintype κ] {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)}
    (h : IsIsometric L) : IsContracting L :=
  fun v ↦ (h v).le

/-! ### Counting by sets of coordinates -/

theorem cubeVertices_eq_range :
    cubeVertices ι ℝ = Set.range fun (s : Set ι) ↦ s.indicator (1 : ι → ℝ) := by
  classical
  ext v
  refine ⟨fun h ↦ ⟨{i | v i = 1}, funext fun i ↦ ?_⟩, ?_⟩
  · rcases h i with h | h <;> simp [Set.indicator, h]
  · rintro ⟨s, rfl⟩ i
    by_cases h : i ∈ s <;> simp [h]

theorem finite_cubeVertices [Finite ι] : (cubeVertices ι ℝ).Finite := by
  classical
  rw [cubeVertices_eq_range]
  exact Set.finite_range _

/-- The vertices counted by `cubeCount` are described by their sets of coordinates equal to `1`. -/
theorem cubeCount_eq_card [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    [DecidablePred fun s : Finset ι ↦ ∀ j, ∑ i ∈ s, L (Pi.single i 1) j = 0 ∨
      ∑ i ∈ s, L (Pi.single i 1) j = 1] :
    cubeCount L = #{s : Finset ι | ∀ j, ∑ i ∈ s, L (Pi.single i 1) j = 0 ∨
      ∑ i ∈ s, L (Pi.single i 1) j = 1} := by
  have hL (s : Finset ι) (j : κ) :
      L (∑ i ∈ s, Pi.single i 1) j = ∑ i ∈ s, L (Pi.single i 1) j := by
    rw [map_sum, Finset.sum_apply]
  have hs (s : Finset ι) (i : ι) :
      (∑ i ∈ s, Pi.single i (1 : ℝ) : ι → ℝ) i = if i ∈ s then 1 else 0 := by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [cubeCount, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (f := fun s : Finset ι ↦ ∑ i ∈ s, Pi.single i (1 : ℝ))]
  · congr 1
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have hv : ∑ i ∈ ({i | v i = 1} : Finset ι), Pi.single i (1 : ℝ) = v := by
        ext i
        rw [hs]
        rcases h1 i with h | h <;> simp [h]
      refine ⟨_, ?_, hv⟩
      simp only [mem_coe, mem_filter_univ, ← hL, hv]
      exact h2
    · rintro ⟨s, h, rfl⟩
      simp only [mem_coe, mem_filter_univ, ← hL] at h
      refine ⟨fun i ↦ ?_, h⟩
      simp only [hs]
      split_ifs <;> simp
  · intro s t h
    ext i
    have := congr_fun h i
    simp only [hs] at this
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp_all

/-- The count is positive, because linear maps preserve the origin. -/
theorem cubeCount_pos [Finite ι] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : 0 < cubeCount L :=
  (Set.ncard_pos (finite_cubeVertices.inter_of_left _)).2
    ⟨0, fun _ ↦ .inl rfl, by simp [cubeVertices]⟩

/-! ### Change of coordinates -/

/-- The linear map `L` after renaming the coordinates. -/
def reindexMap (e : ι ≃ ι') (f : κ ≃ κ') (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ) :=
  (LinearMap.funLeft ℝ ℝ f.symm).comp (L.comp (LinearMap.funLeft ℝ ℝ e))

theorem cubeCount_reindexMap (e : ι ≃ ι') (f : κ ≃ κ') (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    cubeCount (reindexMap e f L) = cubeCount L := by
  rw [cubeCount, cubeCount, ← Set.ncard_image_of_injective (cubeVertices ι' ℝ ∩ _)
    (LinearMap.funLeft_injective_of_surjective ℝ ℝ e e.surjective)]
  congr 1
  ext v
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun i ↦ h1 _, fun j ↦ ?_⟩
    simpa [reindexMap, LinearMap.funLeft_apply] using h2 (f j)
  · rintro ⟨h1, h2⟩
    have hv : LinearMap.funLeft ℝ ℝ e (v ∘ e.symm) = v := by ext; simp [LinearMap.funLeft_apply]
    refine ⟨v ∘ e.symm, ⟨fun i ↦ h1 _, fun j ↦ ?_⟩, hv⟩
    simpa [reindexMap, hv, LinearMap.funLeft_apply] using h2 (f.symm j)

theorem sum_reindexMap [Fintype κ] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (v : ι' → ℝ) :
    ∑ j, reindexMap e f L v j ^ 2 = ∑ j, L (v ∘ e) j ^ 2 :=
  Fintype.sum_equiv f.symm _ _ fun _ ↦ rfl

section
variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem IsContracting.reindexMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (h : IsContracting L) (e : ι ≃ ι')
    (f : κ ≃ κ') : IsContracting (reindexMap e f L) := fun v ↦ by
  rw [sum_reindexMap, ← Equiv.sum_comp e fun i ↦ v i ^ 2]
  exact h _

theorem IsIsometric.reindexMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (h : IsIsometric L) (e : ι ≃ ι')
    (f : κ ≃ κ') : IsIsometric (reindexMap e f L) := fun v ↦ by
  rw [sum_reindexMap, ← Equiv.sum_comp e fun i ↦ v i ^ 2]
  exact h _

end

/-! ### Affine subspaces, linear subspaces and linear maps -/

/-- An affine subspace that contains a vertex of the cube has as many vertices as a linear subspace
of the same dimension: a symmetry of the cube moves the vertex to the origin. -/
theorem exists_submodule_ncard_eq (S : AffineSubspace ℝ (ι → ℝ)) {p : ι → ℝ} (hp : p ∈ S)
    (hp' : p ∈ cubeVertices ι ℝ) :
    ∃ T : Submodule ℝ (ι → ℝ), finrank ℝ T = finrank ℝ S.direction ∧
      ((T : Set (ι → ℝ)) ∩ cubeVertices ι ℝ).ncard =
        ((S : Set (ι → ℝ)) ∩ cubeVertices ι ℝ).ncard := by
  have hu (i : ι) : (1 - 2 * p i) * (1 - 2 * p i) = 1 := by
    rcases hp' i with h | h <;> norm_num [h]
  let D : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfNeZero ℝ ℝ (1 - 2 * p i) fun h ↦ by simpa [h] using hu i
  have hD (x : ι → ℝ) (i : ι) : D x i = (1 - 2 * p i) * x i := rfl
  refine ⟨S.direction.map D.toLinearMap, LinearEquiv.finrank_map_eq D _, ?_⟩
  rw [← Set.ncard_image_of_injective ((S : Set (ι → ℝ)) ∩ cubeVertices ι ℝ)
    (f := fun x ↦ D (x - p)) (D.injective.comp sub_left_injective)]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    refine ⟨w + p, ⟨AffineSubspace.vadd_mem_of_mem_direction hw hp, fun i ↦ ?_⟩, by simp⟩
    have := h i
    simp only [LinearEquiv.coe_coe, hD, Pi.add_apply] at this ⊢
    rcases hp' i with h | h <;> norm_num [h] at this ⊢
    · exact this
    · grind
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨x - p, AffineSubspace.vsub_mem_direction hx hp, rfl⟩, fun i ↦ ?_⟩
    have := h i
    simp only [hD, Pi.sub_apply]
    rcases hp' i with h | h <;> rcases this with h' | h' <;> norm_num [h, h']

/-- A linear subspace of `ℝ^ι` is the graph of a linear map over some of the coordinates. -/
theorem exists_linearMap_mem_iff [Fintype ι] [DecidableEq ι] (S : Submodule ℝ (ι → ℝ)) :
    ∃ (J : Finset ι) (L : (J → ℝ) →ₗ[ℝ] ({i // i ∉ J} → ℝ)), #J = finrank ℝ S ∧
      ∀ x, x ∈ S ↔ (fun i : {i // i ∉ J} ↦ x i) = L fun i ↦ x i := by
  classical
  let φ (i : ι) : Dual ℝ S := (LinearMap.proj i).comp S.subtype
  have h0 : LinearIndepOn ℝ φ ∅ := linearIndepOn_empty ℝ φ
  let J : Finset ι := (h0.extend (Set.subset_univ _)).toFinset
  have hJ : (J : Set ι) = h0.extend (Set.subset_univ _) := by simp [J]
  have h1 : LinearIndepOn ℝ φ (J : Set ι) := hJ ▸ h0.linearIndepOn_extend _
  have h2 (i : ι) : φ i ∈ Submodule.span ℝ (φ '' J) := by
    rw [hJ, h0.span_image_extend_eq_span_image]
    exact Submodule.subset_span ⟨i, trivial, rfl⟩
  let r : S →ₗ[ℝ] (J → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : J → ι)).comp S.subtype
  have h3 : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    ext i
    have : φ i ∈ LinearMap.ker (Dual.eval ℝ S x) := by
      refine Submodule.span_le.2 ?_ (h2 i)
      rintro _ ⟨j, hj, rfl⟩
      exact congr_fun hx ⟨j, hj⟩
    exact this
  have h4 : finrank ℝ S = finrank ℝ (J → ℝ) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective h3) ?_
    have := LinearIndependent.fintype_card_le_finrank h1
    rw [Subspace.dual_finrank_eq] at this
    simpa using this
  let e := LinearEquiv.ofInjectiveOfFinrankEq r h3 h4
  have he (x : S) : e x = fun i : J ↦ (x : ι → ℝ) i := rfl
  refine ⟨J, (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // i ∉ J} → ι)).comp
    (S.subtype.comp e.symm.toLinearMap), by simp [h4], fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [← he ⟨x, hx⟩]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  · convert (e.symm fun i ↦ x i).2 using 1
    ext i
    by_cases hi : i ∈ J
    · have := congr_fun (he (e.symm fun i ↦ x i)) ⟨i, hi⟩
      rwa [LinearEquiv.apply_symm_apply] at this
    · exact congr_fun hx ⟨i, hi⟩

/-- The count of the linear map whose graph is the subspace `S`. -/
theorem ncard_inter_eq_cubeCount [DecidableEq ι] {S : Submodule ℝ (ι → ℝ)}
    {J : Finset ι} {L : (J → ℝ) →ₗ[ℝ] ({i // i ∉ J} → ℝ)}
    (h : ∀ x, x ∈ S ↔ (fun i : {i // i ∉ J} ↦ x i) = L fun i ↦ x i) :
    ((S : Set (ι → ℝ)) ∩ cubeVertices ι ℝ).ncard = cubeCount L := by
  have hinj : Set.InjOn (fun (x : ι → ℝ) (i : J) ↦ x i) ((S : Set (ι → ℝ)) ∩ cubeVertices ι ℝ) := by
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    ext i
    by_cases hi : i ∈ J
    · exact congr_fun hxy ⟨i, hi⟩
    · refine congr_fun (((h x).1 hx).trans (Eq.trans ?_ ((h y).1 hy).symm)) ⟨i, hi⟩
      exact congr_arg L hxy
  rw [cubeCount, ← hinj.ncard_image]
  · congr 1
    ext v
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨fun i ↦ h2 _, by rw [Set.mem_preimage, ← (h x).1 h1]; exact fun i ↦ h2 _⟩
    · rintro ⟨h1, h2⟩
      let x (i : ι) : ℝ := if hi : i ∈ J then v ⟨i, hi⟩ else L v ⟨i, hi⟩
      have hx : (fun i : J ↦ x i) = v := by ext i; simp [x]
      refine ⟨x, ⟨(h x).2 ?_, fun i ↦ ?_⟩, hx⟩
      · rw [hx]
        ext i
        simp [x, i.2]
      · by_cases hi : i ∈ J
        · simpa [x, hi] using h1 ⟨i, hi⟩
        · simpa [x, hi] using h2 ⟨i, hi⟩

/-- Every linear map gives an element of `H(n, k)`: the graph of the map is a linear subspace. -/
theorem exists_submodule_ncard_eq_cubeCount {n k m : ℕ} (h : k + m = n)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ S : Submodule ℝ (Fin n → ℝ), finrank ℝ S = k ∧
      ((S : Set (Fin n → ℝ)) ∩ cubeVertices (Fin n) ℝ).ncard = cubeCount L := by
  let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let g : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (LinearMap.funLeft ℝ ℝ e.symm).comp
    ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap.comp (LinearMap.id.prod L))
  have hg (v : Fin k → ℝ) (i : Fin k ⊕ Fin m) : g v (e i) = Sum.elim v (L v) i := by
    cases i <;> simp [g, LinearMap.funLeft_apply]
  have hinj : Function.Injective g := fun v w hvw ↦ funext fun i ↦ by
    simpa [hg] using congr_fun hvw (e (.inl i))
  refine ⟨LinearMap.range g, by simp [LinearMap.finrank_range_of_inj hinj], ?_⟩
  rw [cubeCount, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    exact ⟨v, ⟨fun i ↦ by simpa [hg] using h (e (.inl i)),
      fun i ↦ by simpa [hg] using h (e (.inr i))⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨v, rfl⟩, fun i ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [hg]
    cases i
    · exact h1 _
    · exact h2 _

private theorem tfae_mem_subspaceSizes (n k t : ℕ) :
    List.TFAE [t ∈ subspaceSizes n k,
      ∃ S : Submodule ℝ (Fin n → ℝ), finrank ℝ S = k ∧
        ((S : Set (Fin n → ℝ)) ∩ cubeVertices (Fin n) ℝ).ncard = t,
      ∃ m, k + m = n ∧ ∃ L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ), cubeCount L = t] := by
  tfae_have 1 → 2 := by
    rintro ⟨h0, S, hS, rfl⟩
    obtain ⟨p, hp, hp'⟩ := (Set.ncard_pos (finite_cubeVertices.inter_of_right _)).1 h0
    obtain ⟨T, hT, h⟩ := exists_submodule_ncard_eq S hp hp'
    exact ⟨T, hT.trans hS, h⟩
  tfae_have 2 → 3 := by
    rintro ⟨S, hS, rfl⟩
    obtain ⟨J, L, hJ, h⟩ := exists_linearMap_mem_iff S
    have hn := card_add_card_compl J
    rw [Fintype.card_fin, hJ, hS] at hn
    refine ⟨#Jᶜ, hn, reindexMap (Fintype.equivFinOfCardEq (by simp [hJ, hS]))
      (Fintype.equivFinOfCardEq (Fintype.card_of_subtype _ fun _ ↦ mem_compl)) L, ?_⟩
    rw [cubeCount_reindexMap, ncard_inter_eq_cubeCount h]
  tfae_have 3 → 1 := by
    rintro ⟨m, h, L, rfl⟩
    obtain ⟨S, hS, h'⟩ := exists_submodule_ncard_eq_cubeCount h L
    exact ⟨cubeCount_pos L, S.toAffineSubspace, by rwa [S.toAffineSubspace_direction], h'⟩
  tfae_finish

/-- **Linear subspaces.** The numbers in `H(n, k)` are the numbers of vertices of the cube
`{0, 1}^n` in linear subspaces of dimension `k`. Section 1 of arXiv:1712.01763. -/
theorem mem_subspaceSizes_iff_submodule {n k t : ℕ} :
    t ∈ subspaceSizes n k ↔ ∃ S : Submodule ℝ (Fin n → ℝ), finrank ℝ S = k ∧
      ((S : Set (Fin n → ℝ)) ∩ cubeVertices (Fin n) ℝ).ncard = t :=
  (tfae_mem_subspaceSizes n k t).out 1 2

/-- **Linear maps.** The numbers in `H(n, k)` are the numbers of vertices of `{0, 1}^k` mapped to
vertices of `{0, 1}^m` by linear maps `L : ℝ^k → ℝ^m`, where `m = n - k`. Section 1 of
arXiv:1712.01763. -/
theorem mem_subspaceSizes_iff_linearMap {n k t : ℕ} :
    t ∈ subspaceSizes n k ↔ ∃ m, k + m = n ∧ ∃ L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (cubeVertices (Fin k) ℝ ∩ L ⁻¹' cubeVertices (Fin m) ℝ).ncard = t :=
  (tfae_mem_subspaceSizes n k t).out 1 3

/-! ### Isometries and contractions in coordinates -/

theorem ncard_euclideanCubeVertices_inter (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    (euclideanCubeVertices ι ∩ L ⁻¹' euclideanCubeVertices κ).ncard =
      cubeCount ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap.comp
        (L.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)) := by
  rw [cubeCount, ← Set.ncard_image_of_injective _ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective]
  congr 1
  ext v
  constructor
  · rintro ⟨x, h, rfl⟩
    exact h
  · intro h
    exact ⟨(WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm v, h, rfl⟩

theorem mem_contractionSizes_iff {n k t : ℕ} :
    t ∈ contractionSizes n k ↔ ∃ m, k + m = n ∧ ∃ L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      IsContracting L ∧ cubeCount L = t := by
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨L, hL, rfl⟩
    refine ⟨_, fun v ↦ ?_, (ncard_euclideanCubeVertices_inter L).symm⟩
    simpa [EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      using hL (WithLp.toLp 2 v)
  · rintro ⟨L, hL, rfl⟩
    refine ⟨(WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (L.comp (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap), fun v ↦ ?_, ?_⟩
    · simpa [EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff (sum_nonneg fun _ _ ↦ sq_nonneg _)]
        using hL v.ofLp
    · rw [ncard_euclideanCubeVertices_inter]
      rfl

theorem mem_isometrySizes_iff {n k t : ℕ} :
    t ∈ isometrySizes n k ↔ ∃ m, k + m = n ∧ ∃ L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      IsIsometric L ∧ cubeCount L = t := by
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨L, rfl, -⟩
    refine ⟨_, fun v ↦ ?_, (ncard_euclideanCubeVertices_inter L.toLinearMap).symm⟩
    have h := congr_arg (· ^ 2) (L.norm_map (WithLp.toLp 2 v))
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h
    exact h
  · rintro ⟨L, hL, rfl⟩
    let L' : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      ⟨(WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
        (L.comp (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap), fun v ↦ by
        simpa [EuclideanSpace.norm_eq] using congr_arg Real.sqrt (hL v.ofLp)⟩
    have h : (euclideanCubeVertices (Fin k) ∩ L' ⁻¹' euclideanCubeVertices (Fin m)).ncard =
        cubeCount L := ncard_euclideanCubeVertices_inter L'.toLinearMap
    refine ⟨L', h, ?_⟩
    rw [← h, ← Set.ncard_image_of_injective _ L'.injective, Set.image_inter_preimage,
      Set.inter_comm]

/-- `Ĥ(n, k) ⊆ H̃(n, k)`. Section 1 of arXiv:1712.01763. -/
theorem isometrySizes_subset_contractionSizes (n k : ℕ) :
    isometrySizes n k ⊆ contractionSizes n k := fun _ h ↦
  let ⟨m, h, L, hL, h'⟩ := mem_isometrySizes_iff.1 h
  mem_contractionSizes_iff.2 ⟨m, h, L, hL.isContracting, h'⟩

/-- `H̃(n, k) ⊆ H(n, k)`. Section 1 of arXiv:1712.01763. -/
theorem contractionSizes_subset_subspaceSizes (n k : ℕ) :
    contractionSizes n k ⊆ subspaceSizes n k := fun _ h ↦
  let ⟨m, h, L, _, h'⟩ := mem_contractionSizes_iff.1 h
  mem_subspaceSizes_iff_linearMap.2 ⟨m, h, L, h'⟩

/-! ### Maps between coordinate spaces with arbitrary index types -/

section
variable [Fintype ι] [Fintype κ] {n k : ℕ}

theorem cubeCount_mem_subspaceSizes (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (hι : Fintype.card ι = k)
    (h : k + Fintype.card κ = n) : cubeCount L ∈ subspaceSizes n k :=
  mem_subspaceSizes_iff_linearMap.2 ⟨_, h, reindexMap (Fintype.equivFinOfCardEq hι)
    (Fintype.equivFin κ) L, cubeCount_reindexMap ..⟩

theorem IsContracting.cubeCount_mem {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (hL : IsContracting L)
    (hι : Fintype.card ι = k) (h : k + Fintype.card κ = n) :
    cubeCount L ∈ contractionSizes n k :=
  mem_contractionSizes_iff.2 ⟨_, h, _, hL.reindexMap (Fintype.equivFinOfCardEq hι)
    (Fintype.equivFin κ), cubeCount_reindexMap ..⟩

theorem IsIsometric.cubeCount_mem {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (hL : IsIsometric L)
    (hι : Fintype.card ι = k) (h : k + Fintype.card κ = n) :
    cubeCount L ∈ isometrySizes n k :=
  mem_isometrySizes_iff.2 ⟨_, h, _, hL.reindexMap (Fintype.equivFinOfCardEq hι)
    (Fintype.equivFin κ), cubeCount_reindexMap ..⟩

end

end TopComb.CubeIntersections
