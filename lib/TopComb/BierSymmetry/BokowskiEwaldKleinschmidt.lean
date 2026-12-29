module

public import TopComb.BierSymmetry.RealizationSpaces

/-!
# The Bokowski–Ewald–Kleinschmidt sphere

The Bokowski–Ewald–Kleinschmidt sphere is a simplicial sphere of dimension `3` with ten vertices
and `28` facets. It has a central symmetry, it is polytopal, and it is not the boundary of a
centrally symmetric polytope. The vertices `1, …, 10` of the table in the paper are `0, …, 9` here.

That the sphere is polytopal is shown with integral points. For every facet there is an integral
linear form that has its maximum on the ten points exactly on the facet. For every minimal nonface
an integral linear relation between the points excludes that a linear form has its maximum there.

If the sphere is the boundary of a centrally symmetric polytope, then five vertices, one of each
antipodal pair, satisfy a linear relation that is unique up to scaling. Its coefficients are the
centrally symmetric transform of McMullen and Shephard. Two facets and three nonfaces give
contradictory inequalities for the coefficients, as in the paper.

## Main results

* `TopComb.BierSymmetry.not_isCsPolytopal_bekSphere`: **Proposition 3.8**.
* `TopComb.BierSymmetry.isPolytopal_bekSphere`: the sphere is polytopal, with explicit points.
* `TopComb.BierSymmetry.isCombinatorialSphere_bekSphere`: it is a combinatorial `3`-sphere.
* `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace_bekSphere`: its realization space is
  not contractible.

## References

* J. Bokowski, G. Ewald, P. Kleinschmidt, *On combinatorial and affine automorphisms of polytopes*.
* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233, Section 3.3.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open TopComb.Polytope

namespace TopComb.BierSymmetry

/-! ### Two general lemmas -/

section General

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The values of a functional on the vertices of a face can be prescribed. -/
theorem IsPolarSupport.exists_dual_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {p : V → E}
    (h : IsPolarSupport K p) {σ : Finset V} (hσ : σ ∈ K) (s : V → ℝ) :
    ∃ g : Dual ℝ E, ∀ v ∈ σ, g (p v) = s v := by
  have hli := h.linearIndependent hσ
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span hli).constr ℝ fun v : σ => s v)
  refine ⟨g, fun v hv => ?_⟩
  have h₁ := LinearMap.congr_fun hg (Basis.span hli ⟨v, hv⟩)
  rw [Basis.constr_basis] at h₁
  rw [← h₁, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply]

/-- A complex that is realized by a simplicial polytope is a combinatorial sphere. -/
theorem IsRealization.isCombinatorialSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} {f : V → E} (h : IsRealization K P f)
    (hf : Function.Injective f) (hpos : 1 ≤ finrank ℝ (vectorSpan ℝ P)) :
    K.IsCombinatorialSphere (finrank ℝ (vectorSpan ℝ P) - 1) := by
  refine IsCombinatorialSphere.of_map hf ?_
  rw [h.map_eq]
  exact isCombinatorialSphere_boundaryComplex h.isPolytope h.isSimplicial hpos rfl

end General

/-! ### The sphere -/

/-- The facets of the Bokowski–Ewald–Kleinschmidt sphere. -/
def bekFacet : Fin 28 → Finset (Fin 10) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 3, 7}, {0, 1, 5, 6}, {0, 1, 5, 7}, {0, 2, 3, 6},
    {0, 3, 4, 5}, {0, 3, 4, 7}, {0, 3, 5, 6}, {0, 4, 5, 7}, {1, 2, 3, 7}, {1, 2, 6, 9},
    {1, 2, 7, 8}, {1, 2, 8, 9}, {1, 5, 6, 8}, {1, 5, 7, 8}, {1, 6, 8, 9}, {2, 3, 4, 6},
    {2, 3, 4, 7}, {2, 4, 6, 9}, {2, 4, 7, 9}, {2, 7, 8, 9}, {3, 4, 5, 6}, {4, 5, 6, 8},
    {4, 5, 7, 9}, {4, 5, 8, 9}, {4, 6, 8, 9}, {5, 7, 8, 9}]

/-- **The Bokowski–Ewald–Kleinschmidt sphere.** -/
def bekSphere : PreAbstractSimplicialComplex (Fin 10) where
  faces := {σ | σ.Nonempty ∧ ∃ i, σ ⊆ bekFacet i}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, hσ.2.imp fun _ hi => Finset.Subset.trans hτσ hi⟩⟩

theorem mem_bekSphere {σ : Finset (Fin 10)} :
    σ ∈ bekSphere ↔ σ.Nonempty ∧ ∃ i, σ ⊆ bekFacet i := Iff.rfl

instance : DecidablePred (· ∈ bekSphere) := fun _ => decidable_of_iff _ mem_bekSphere.symm

theorem vertices_bekSphere : bekSphere.vertices = Set.univ :=
  Set.eq_univ_of_forall (show ∀ v, {v} ∈ bekSphere by decide)

/-- The central symmetry of the sphere. -/
def bekSymmetry : Fin 10 → Fin 10 := ![9, 4, 5, 8, 1, 2, 7, 6, 3, 0]

/-- The sphere is centrally symmetric. -/
theorem isCentralSymmetry_bekSphere : IsCentralSymmetry bekSphere bekSymmetry := by
  have h₁ : ∀ i, ∃ j, (bekFacet i).image bekSymmetry ⊆ bekFacet j := by decide
  have h₂ : ∀ v, ({v, bekSymmetry v} : Finset (Fin 10)) ∉ bekSphere := by decide
  refine ⟨fun v _ => (by decide : ∀ v, bekSymmetry (bekSymmetry v) = v) v, fun σ hσ => ?_,
    fun σ hσ he => ?_⟩
  · obtain ⟨hne, i, hi⟩ := hσ
    obtain ⟨j, hj⟩ := h₁ i
    exact ⟨hne.image _, j, (image_subset_image hi).trans hj⟩
  · obtain ⟨v, hv⟩ := hσ.1
    have hv' : bekSymmetry v ∈ σ := he ▸ mem_image_of_mem _ hv
    exact h₂ v ((bekSphere.isRelLowerSet_faces hσ).2
      (insert_subset hv (singleton_subset_iff.mpr hv')) (insert_nonempty _ _))

/-! ### A realization -/

/-- Ten points in space of dimension four, with sum zero. -/
def bekPoint : Fin 10 → Fin 4 → ℤ :=
  ![![0, -2, 5, -1], ![3, 6, -3, 1], ![-1, 4, -3, -3], ![-2, 0, 2, -3], ![-3, -3, -2, 0],
    ![4, -8, 7, 5], ![6, -1, -5, 2], ![-3, 2, 2, -2], ![-1, 2, -1, 1], ![-3, 0, -2, 0]]

/-- The outer normal vectors of the facets. -/
def bekNormal : Fin 28 → Fin 4 → ℤ :=
  ![![2, 2, 2, -3], ![148, 28, 43, -162], ![36, 47, 46, -58], ![226, 49, 100, -135],
    ![-2, 74, 85, 47], ![76, 1, 16, -99], ![0, -1, 0, -1], ![-51, -22, 24, -7], ![14, -25, -4, -33],
    ![-6, -2, 3, 1], ![15, 20, 19, -25], ![-37, 16, -97, 29], ![-15, 14, -2, 8], ![-7, 6, -2, 4],
    ![-2, 1, -2, 9], ![-42, 79, 74, 102], ![-3, 1, -4, 8], ![7, -18, -13, -33],
    ![-61, -6, -17, -49], ![-11, 0, -31, 3], ![-7, 0, -2, -4], ![-6, 5, -1, 3],
    ![188, -463, -104, -539], ![-182, -5, -174, 563], ![-19, 0, 7, 14], ![-4, 0, -3, 11],
    ![-1, 0, -1, 3], ![-66, 17, 27, 71]]

/-- The values of the linear forms on the facets. -/
def bekHeight : Fin 28 → ℤ :=
  ![9, 321, 194, 537, 230, 177, 3, 171, 63, 18, 83, 305, 53, 25, 15, 228, 17, 59, 235, 95, 25, 20,
    1033, 909, 43, 18, 5, 144]

/-- The minimal nonfaces of the sphere. -/
def bekNonface : Fin 19 → Finset (Fin 10) :=
  ![{0, 8}, {0, 9}, {1, 4}, {2, 5}, {3, 8}, {3, 9}, {6, 7}, {0, 2, 4}, {0, 2, 7}, {0, 4, 6},
    {1, 3, 5}, {1, 3, 6}, {1, 5, 9}, {1, 7, 9}, {2, 4, 8}, {2, 6, 8}, {3, 5, 7}, {4, 7, 8},
    {5, 6, 9}]

/-- For every minimal nonface a linear relation between the points. The coefficients of the points
outside the nonface are not positive, and the sum of the coefficients is positive. -/
def bekRelation : Fin 19 → Fin 10 → ℤ :=
  ![![19, -5, 0, -1, -1, -8, -1, -21, 21, -2], ![7, 0, 0, 0, -10, -1, 0, -8, -4, 18],
    ![0, 15, -1, 0, 30, 0, -8, 0, -2, -30], ![-3, -2, 11, -3, -1, 5, -3, -2, 0, 0],
    ![-2, -3, 0, 8, -2, 0, 0, -7, 11, -3], ![-2, 0, -15, 44, -48, 0, 0, -43, -1, 67],
    ![-3, -2, -3, -3, -1, 0, 5, 13, -3, 0], ![5, -1, 5, -7, 1, 0, -1, -1, 0, 0],
    ![83, -46, 97, -158, 0, 0, 0, 27, 0, 0], ![51, 0, 0, -45, 13, -18, 3, 0, 0, -1],
    ![-3, 1, -1, 4, 0, 1, 0, 0, 0, 0], ![-16, 8, -19, 28, 0, 0, 2, 0, -1, 0],
    ![0, 11, -1, 0, -2, 3, -4, -1, -23, 18], ![-1, 29, -23, 0, 0, 0, 0, 19, -61, 38],
    ![0, -5, 5, 0, 6, 0, 0, -2, 16, -16], ![-1, -11, 4, 0, -8, 0, 4, 0, 14, -1],
    ![-47, 0, 0, 36, -10, 17, 0, 10, -4, 0], ![-2, 0, 0, -2, 14, -1, 0, 6, 9, -23],
    ![0, -1, 0, 0, -162, 22, 16, -1, -143, 271]]

/-- The points as real vectors. -/
def bekVector (v : Fin 10) : Fin 4 → ℝ := fun j => bekPoint v j

/-- An integral relation between the integral points gives a relation between the values of every
functional. -/
theorem sum_mul_bekVector {c : Fin 10 → ℤ} (hc : ∀ j, ∑ v, c v * bekPoint v j = 0)
    (g : Dual ℝ (Fin 4 → ℝ)) : ∑ v, (c v : ℝ) * g (bekVector v) = 0 := by
  have h : ∑ v, (c v : ℝ) • bekVector v = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, bekVector]
    exact_mod_cast hc j
  simpa using congrArg g h

/-- A nonempty set that contains no minimal nonface is a face. -/
theorem mem_bekSphere_of_nonface {σ : Finset (Fin 10)} (hσ : σ.Nonempty)
    (h : ∀ i, ¬ bekNonface i ⊆ σ) : σ ∈ bekSphere :=
  (by decide +kernel : ∀ σ : Finset (Fin 10), σ.Nonempty → (∀ i, ¬ bekNonface i ⊆ σ) →
    σ ∈ bekSphere) σ hσ h

/-- A face is the intersection of the facets that contain it. -/
theorem exists_bekFacet {σ : Finset (Fin 10)} (hσ : σ ∈ bekSphere) {v : Fin 10} (hv : v ∉ σ) :
    ∃ i, σ ⊆ bekFacet i ∧ v ∉ bekFacet i :=
  (by decide +kernel : ∀ σ ∈ (univ : Finset (Finset (Fin 10))), σ ∈ bekSphere → ∀ v, v ∉ σ →
    ∃ i, σ ⊆ bekFacet i ∧ v ∉ bekFacet i) σ (mem_univ _) hσ v hv

/-- The points support the sphere. -/
theorem isPolarSupport_bekVector : IsPolarSupport bekSphere bekVector := by
  refine ⟨fun g hg => ?_, fun g hg σ hσ hσg => ?_, fun σ hσ => ?_⟩
  · have h₁ := sum_mul_bekVector (c := fun _ => 1) (by decide) g
    simp only [Int.cast_one, one_mul] at h₁
    exact fun v hv => (sum_eq_zero_iff_of_nonpos fun v _ =>
      hg v (vertices_bekSphere ▸ Set.mem_univ v)).mp h₁ v (mem_univ v)
  · refine mem_bekSphere_of_nonface hσ fun i hi => ?_
    have h₁ := sum_mul_bekVector (c := bekRelation i) ((by decide : ∀ i j,
      ∑ v, bekRelation i v * bekPoint v j = 0) i) g
    have h₂ : ∀ v, (bekRelation i v : ℝ) ≤ bekRelation i v * g (bekVector v) := fun v => by
      by_cases hv : v ∈ bekNonface i
      · rw [(hσg v (hi hv)).2, mul_one]
      · have h₃ : bekRelation i v ≤ 0 :=
          (by decide : ∀ i v, v ∉ bekNonface i → bekRelation i v ≤ 0) i v hv
        have h₄ : (bekRelation i v : ℝ) ≤ 0 := by exact_mod_cast h₃
        nlinarith [hg v (vertices_bekSphere ▸ Set.mem_univ v)]
    have h₅ : (0 : ℝ) < ∑ v, (bekRelation i v : ℝ) := by
      exact_mod_cast (by decide : ∀ i, 0 < ∑ v, bekRelation i v) i
    exact absurd (sum_le_sum fun v (_ : v ∈ univ) => h₂ v) (by rw [h₁]; exact not_le.mpr h₅)
  · -- the mean of the linear forms of the facets that contain `σ`
    let G : Fin 28 → Dual ℝ (Fin 4 → ℝ) := fun i =>
      (bekHeight i : ℝ)⁻¹ • ∑ j, (bekNormal i j : ℝ) • LinearMap.proj j
    have hpos : ∀ i, (0 : ℝ) < bekHeight i := fun i => by
      exact_mod_cast (by decide : ∀ i, 0 < bekHeight i) i
    have hG : ∀ i v, G i (bekVector v) =
        (bekHeight i : ℝ)⁻¹ * ((∑ j, bekNormal i j * bekPoint v j : ℤ) : ℝ) := fun i v => by
      simp [G, bekVector]
    have hG₁ : ∀ i, ∀ v ∈ bekFacet i, G i (bekVector v) = 1 := fun i v hv => by
      rw [hG, (by decide : ∀ i, ∀ v ∈ bekFacet i, ∑ j, bekNormal i j * bekPoint v j =
        bekHeight i) i v hv, inv_mul_cancel₀ (hpos i).ne']
    have hG₂ : ∀ i, ∀ v, v ∉ bekFacet i → G i (bekVector v) < 1 := fun i v hv => by
      rw [hG, inv_mul_lt_one₀ (hpos i)]
      exact_mod_cast (by decide : ∀ i, ∀ v, v ∉ bekFacet i → ∑ j, bekNormal i j * bekPoint v j <
        bekHeight i) i v hv
    let S : Finset (Fin 28) := {i | σ ⊆ bekFacet i}
    obtain ⟨i₀, hi₀⟩ := hσ.2
    have hS : (0 : ℝ) < S.card := by
      exact_mod_cast card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
    have hval : ∀ v, ((S.card : ℝ)⁻¹ • ∑ i ∈ S, G i) (bekVector v) =
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, G i (bekVector v) := fun v => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    refine ⟨(S.card : ℝ)⁻¹ • ∑ i ∈ S, G i, fun v hv => ?_, fun v _ hv => ?_⟩
    · have h₁ : ∀ i ∈ S, G i (bekVector v) = 1 := fun i hi =>
        hG₁ i v ((mem_filter.mp hi).2 hv)
      rw [hval, sum_congr rfl h₁, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hS.ne']
    · obtain ⟨i₁, hi₁, hvi₁⟩ := exists_bekFacet hσ hv
      rw [hval, inv_mul_lt_one₀ hS]
      calc ∑ i ∈ S, G i (bekVector v) < ∑ _i ∈ S, (1 : ℝ) := by
            refine sum_lt_sum (fun i _ => ?_)
              ⟨i₁, mem_filter.mpr ⟨mem_univ _, hi₁⟩, hG₂ i₁ v hvi₁⟩
            by_cases hvi : v ∈ bekFacet i
            · exact (hG₁ i v hvi).le
            · exact (hG₂ i v hvi).le
        _ = S.card := by simp

/-- **The Bokowski–Ewald–Kleinschmidt sphere is polytopal.** -/
theorem isPolytopal_bekSphere : IsPolytopal bekSphere := isPolarSupport_bekVector.isPolytopal

/-- The Bokowski–Ewald–Kleinschmidt sphere is a combinatorial sphere of dimension three. -/
theorem isCombinatorialSphere_bekSphere : bekSphere.IsCombinatorialSphere 3 := by
  classical
  have hr := isPolarSupport_bekVector.isRealization
  have hinj : Function.Injective bekVector := fun v w hvw =>
    isPolarSupport_bekVector.injOn (vertices_bekSphere ▸ Set.mem_univ v)
      (vertices_bekSphere ▸ Set.mem_univ w) hvw
  rw [vertices_bekSphere, Set.image_univ] at hr
  have hle : finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range bekVector))) ≤ 4 :=
    (Submodule.finrank_le _).trans (by simp)
  have hpos : 1 ≤ finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range bekVector))) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h₀
    have h₁ : bekVector 0 - bekVector 1 ∈ vectorSpan ℝ (convexHull ℝ (Set.range bekVector)) :=
      vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩)
    rw [h₀, Submodule.mem_bot, sub_eq_zero] at h₁
    exact absurd (hinj h₁) (by decide)
  have hs := hr.isCombinatorialSphere hinj hpos
  have hcard := (isClosedWeakPseudomanifold_iff.mp hs.isClosedWeakPseudomanifold).1.isPure.card_le
    (show ({0, 1, 2, 3} : Finset (Fin 10)) ∈ bekSphere by decide)
  have h₄ : ({0, 1, 2, 3} : Finset (Fin 10)).card = 4 := by decide
  rwa [show finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range bekVector))) - 1 = 3 by omega] at hs

/-! ### The sphere is not cs-polytopal -/

/-- **Proposition 3.8 of arXiv:2608.07233.** The Bokowski–Ewald–Kleinschmidt sphere is not the
boundary complex of a centrally symmetric polytope. -/
theorem not_isCsPolytopal_bekSphere : ¬ IsCsPolytopal bekSphere := by
  intro hcs
  obtain ⟨n, p, hp, hneg⟩ := isCsPolytopal_iff.mp hcs
  have hv : ∀ v, v ∈ bekSphere.vertices := fun v => vertices_bekSphere ▸ Set.mem_univ v
  have hinj : ∀ v w, p v = p w → v = w := fun v w h => hp.injOn (hv v) (hv w) h
  -- antipodal vertices are not joined by an edge
  have hedge : ∀ v, ∃ w, ({v, w} : Finset (Fin 10)) ∉ bekSphere ∧ p w = -p v := fun v => by
    obtain ⟨w, -, hw⟩ := hneg v (hv v)
    refine ⟨w, fun hvw => ?_, hw⟩
    obtain ⟨g, hg, -⟩ := hp.exists_dual _ hvw
    have h₁ := hg v (by simp)
    have h₂ := hg w (by simp)
    rw [hw, map_neg, h₁] at h₂
    norm_num at h₂
  have h₁₄ : p 4 = -p 1 := by
    obtain ⟨w, hw, he⟩ := hedge 1
    rwa [(by decide : ∀ w, ({1, w} : Finset (Fin 10)) ∉ bekSphere → w = 4) w hw] at he
  have h₂₅ : p 5 = -p 2 := by
    obtain ⟨w, hw, he⟩ := hedge 2
    rwa [(by decide : ∀ w, ({2, w} : Finset (Fin 10)) ∉ bekSphere → w = 5) w hw] at he
  have h₆₇ : p 7 = -p 6 := by
    obtain ⟨w, hw, he⟩ := hedge 6
    rwa [(by decide : ∀ w, ({6, w} : Finset (Fin 10)) ∉ bekSphere → w = 7) w hw] at he
  have hcases : (p 9 = -p 0 ∧ p 8 = -p 3) ∨ (p 8 = -p 0 ∧ p 9 = -p 3) := by
    obtain ⟨w, hw, he⟩ := hedge 0
    obtain ⟨u, hu, he'⟩ := hedge 3
    have h03 : p 0 ≠ p 3 := fun h => absurd (hinj _ _ h) (by decide)
    rcases (by decide : ∀ w, ({0, w} : Finset (Fin 10)) ∉ bekSphere → w = 8 ∨ w = 9) w hw with
      rfl | rfl <;>
    rcases (by decide : ∀ w, ({3, w} : Finset (Fin 10)) ∉ bekSphere → w = 8 ∨ w = 9) u hu with
      rfl | rfl
    · exact (h03 (neg_injective (he.symm.trans he'))).elim
    · exact .inr ⟨he, he'⟩
    · exact .inl ⟨he, he'⟩
    · exact (h03 (neg_injective (he.symm.trans he'))).elim
  rcases hcases with ⟨h₀₉, h₃₈⟩ | ⟨h₀₈, h₃₉⟩
  swap
  · -- this pairing does not preserve the facets
    obtain ⟨g, hg, hg'⟩ := hp.exists_dual {0, 1, 2, 6} (by decide)
    have hle : ∀ v, g (p v) ≤ 1 := fun v => by
      by_cases h : v ∈ ({0, 1, 2, 6} : Finset (Fin 10))
      · exact (hg v h).le
      · exact (hg' v (hv v) h).le
    have hle' : ∀ v, (-g) (p v) ≤ 1 := fun v => by
      obtain ⟨w, -, hw⟩ := hneg v (hv v)
      have := hle w
      rwa [hw, map_neg] at this
    refine absurd (hp.mem (-g) (fun v _ => hle' v) {8, 4, 5, 7} (by simp) fun v hvσ =>
      ⟨hv v, ?_⟩) (by decide)
    have g₀ := hg 0 (by simp)
    have g₁ := hg 1 (by simp)
    have g₂ := hg 2 (by simp)
    have g₆ := hg 6 (by simp)
    simp only [mem_insert, mem_singleton] at hvσ
    rcases hvσ with rfl | rfl | rfl | rfl
    · rw [h₀₈]; simpa using g₀
    · rw [h₁₄]; simpa using g₁
    · rw [h₂₅]; simpa using g₂
    · rw [h₆₇]; simpa using g₆
  -- a functional with small values at the five vertices supports a face
  have hmem : ∀ (g : Dual ℝ (EuclideanSpace ℝ (Fin n))) (σ : Finset (Fin 10)), σ.Nonempty →
      |g (p 0)| ≤ 1 → |g (p 1)| ≤ 1 → |g (p 2)| ≤ 1 → |g (p 3)| ≤ 1 → |g (p 6)| ≤ 1 →
      (∀ v ∈ σ, g (p v) = 1) → σ ∈ bekSphere := by
    intro g σ hσ a₀ a₁ a₂ a₃ a₆ h
    rw [abs_le] at a₀ a₁ a₂ a₃ a₆
    refine hp.mem g (fun v _ => ?_) σ hσ fun v hvσ => ⟨hv v, h v hvσ⟩
    fin_cases v
    · exact a₀.2
    · exact a₁.2
    · exact a₂.2
    · exact a₃.2
    · change g (p 4) ≤ 1
      rw [h₁₄, map_neg]; linarith
    · change g (p 5) ≤ 1
      rw [h₂₅, map_neg]; linarith
    · exact a₆.2
    · change g (p 7) ≤ 1
      rw [h₆₇, map_neg]; linarith
    · change g (p 8) ≤ 1
      rw [h₃₈, map_neg]; linarith
    · change g (p 9) ≤ 1
      rw [h₀₉, map_neg]; linarith
  -- the linear relation between the five vertices
  obtain ⟨c, hc, hc₀⟩ : ∃ c : Fin 5 → ℝ,
      (∀ g : Dual ℝ (EuclideanSpace ℝ (Fin n)), c 0 * g (p 0) + c 1 * g (p 1) + c 2 * g (p 2) +
        c 3 * g (p 3) + c 4 * g (p 6) = 0) ∧ ∃ i, c i ≠ 0 := by
    have hdep : ¬ LinearIndependent ℝ ![p 0, p 1, p 2, p 3, p 6] := fun hli => by
      obtain ⟨g, hg⟩ := exists_dual_forall_apply_eq_one (s := Set.univ)
        (linearIndepOn_univ_iff.mpr hli)
      have g₀ : g (p 0) = 1 := hg 0 trivial
      have g₁ : g (p 1) = 1 := hg 1 trivial
      have g₂ : g (p 2) = 1 := hg 2 trivial
      have g₃ : g (p 3) = 1 := hg 3 trivial
      have g₆ : g (p 6) = 1 := hg 4 trivial
      refine absurd (hmem g {0, 1, 2, 3, 6} (by simp) (by simp [g₀]) (by simp [g₁]) (by simp [g₂])
        (by simp [g₃]) (by simp [g₆]) fun v hvσ => ?_) (by decide)
      simp only [mem_insert, mem_singleton] at hvσ
      rcases hvσ with rfl | rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨c, hc, hc₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    refine ⟨c, fun g => ?_, hc₀⟩
    rw [Fin.sum_univ_five] at hc
    simpa using congrArg g hc
  -- if a facet misses the pair of index `j`, then the coefficient of this pair is not zero
  have hzero : ∀ {x y z w : ℝ}, x * x + y * y + z * z + w * w = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := fun {x y z w} h => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine mul_self_eq_zero.mp (le_antisymm ?_ (mul_self_nonneg _)) <;>
      nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z, mul_self_nonneg w]
  have hne : ∀ {P : Prop}, (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0) → P :=
    fun ⟨h₀, h₁, h₂, h₃, h₄⟩ => by
      obtain ⟨i, hi⟩ := hc₀
      refine (hi ?_).elim
      fin_cases i <;> assumption
  have q₁ : ∀ a b d e : ℝ, ∃ g : Dual ℝ (EuclideanSpace ℝ (Fin n)),
      g (p 0) = a ∧ g (p 2) = b ∧ g (p 3) = d ∧ g (p 6) = e := fun a b d e => by
    obtain ⟨g, hg⟩ := hp.exists_dual_eq (by decide : ({0, 2, 3, 6} : Finset (Fin 10)) ∈ bekSphere)
      ![a, 0, b, d, 0, 0, e, 0, 0, 0]
    exact ⟨g, hg 0 (by simp), hg 2 (by simp), hg 3 (by simp), hg 6 (by simp)⟩
  have q₂ : ∀ a b d e : ℝ, ∃ g : Dual ℝ (EuclideanSpace ℝ (Fin n)),
      g (p 0) = a ∧ g (p 1) = b ∧ g (p 3) = d ∧ g (p 6) = e := fun a b d e => by
    obtain ⟨g, hg⟩ := hp.exists_dual_eq (by decide : ({0, 1, 3, 7} : Finset (Fin 10)) ∈ bekSphere)
      ![a, b, 0, d, 0, 0, 0, -e, 0, 0]
    have h := hg 7 (by simp)
    rw [h₆₇, map_neg] at h
    exact ⟨g, hg 0 (by simp), hg 1 (by simp), hg 3 (by simp), neg_injective h⟩
  have q₄ : ∀ a b d e : ℝ, ∃ g : Dual ℝ (EuclideanSpace ℝ (Fin n)),
      g (p 0) = a ∧ g (p 1) = b ∧ g (p 2) = d ∧ g (p 3) = e := fun a b d e => by
    obtain ⟨g, hg⟩ := hp.exists_dual_eq (by decide : ({0, 1, 2, 3} : Finset (Fin 10)) ∈ bekSphere)
      ![a, b, d, e, 0, 0, 0, 0, 0, 0]
    exact ⟨g, hg 0 (by simp), hg 1 (by simp), hg 2 (by simp), hg 3 (by simp)⟩
  have c₁ : c 1 ≠ 0 := fun h => by
    obtain ⟨g, g₀, g₂, g₃, g₆⟩ := q₁ (c 0) (c 2) (c 3) (c 4)
    have hg := hc g
    rw [g₀, g₂, g₃, g₆, h] at hg
    simp only [zero_mul, add_zero] at hg
    obtain ⟨e₀, e₂, e₃, e₄⟩ := hzero hg
    exact hne ⟨e₀, h, e₂, e₃, e₄⟩
  have c₂ : c 2 ≠ 0 := fun h => by
    obtain ⟨g, g₀, g₁, g₃, g₆⟩ := q₂ (c 0) (c 1) (c 3) (c 4)
    have hg := hc g
    rw [g₀, g₁, g₃, g₆, h] at hg
    simp only [zero_mul, add_zero] at hg
    obtain ⟨e₀, e₁, e₃, e₄⟩ := hzero hg
    exact hne ⟨e₀, e₁, h, e₃, e₄⟩
  have c₄ : c 4 ≠ 0 := fun h => by
    obtain ⟨g, g₀, g₁, g₂, g₃⟩ := q₄ (c 0) (c 1) (c 2) (c 3)
    have hg := hc g
    rw [g₀, g₁, g₂, g₃, h] at hg
    simp only [zero_mul, add_zero] at hg
    obtain ⟨e₀, e₁, e₂, e₃⟩ := hzero hg
    exact hne ⟨e₀, e₁, e₂, e₃, h⟩
  -- the inequalities of the two facets
  have hfacet : ∀ t s : ℝ, t < 1 → -t < 1 → s = c 4 * t → |s| < |c 4| := fun t s h₁ h₂ hs => by
    rw [hs, abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.mpr c₄) (abs_lt.mpr ⟨by linarith, h₁⟩)
  have f₁ : |c 0 + c 1 + c 2 + c 3| < |c 4| := by
    obtain ⟨g, hg, hg'⟩ := hp.exists_dual {9, 4, 5, 8} (by decide)
    have g₀ := hg 9 (by simp)
    have g₁ := hg 4 (by simp)
    have g₂ := hg 5 (by simp)
    have g₃ := hg 8 (by simp)
    have g₆ := hg' 6 (hv 6) (by decide)
    have g₇ := hg' 7 (hv 7) (by decide)
    rw [h₀₉, map_neg, neg_eq_iff_eq_neg] at g₀
    rw [h₁₄, map_neg, neg_eq_iff_eq_neg] at g₁
    rw [h₂₅, map_neg, neg_eq_iff_eq_neg] at g₂
    rw [h₃₈, map_neg, neg_eq_iff_eq_neg] at g₃
    rw [h₆₇, map_neg] at g₇
    have h := hc g
    rw [g₀, g₁, g₂, g₃] at h
    exact hfacet _ _ g₆ g₇ (by linarith)
  have f₂ : |c 1 + c 2 - c 0 - c 3| < |c 4| := by
    obtain ⟨g, hg, hg'⟩ := hp.exists_dual {9, 1, 2, 8} (by decide)
    have g₀ := hg 9 (by simp)
    have g₁ := hg 1 (by simp)
    have g₂ := hg 2 (by simp)
    have g₃ := hg 8 (by simp)
    have g₆ := hg' 6 (hv 6) (by decide)
    have g₇ := hg' 7 (hv 7) (by decide)
    rw [h₀₉, map_neg, neg_eq_iff_eq_neg] at g₀
    rw [h₃₈, map_neg, neg_eq_iff_eq_neg] at g₃
    rw [h₆₇, map_neg] at g₇
    have h := hc g
    rw [g₀, g₁, g₂, g₃] at h
    rw [← abs_neg]
    exact hfacet _ _ g₆ g₇ (by linarith)
  -- the inequalities of the three nonfaces
  have hnonface : ∀ {d t s : ℝ}, d ≠ 0 → d * t = s → |s| ≤ |d| → |t| ≤ 1 := by
    intro d t s hd h hs
    rw [← h, abs_mul] at hs
    exact (mul_le_iff_le_one_right (abs_pos.mpr hd)).mp hs
  have h₁ : |(1 : ℝ)| ≤ 1 := by simp
  have h₁' : |(-1 : ℝ)| ≤ 1 := by simp
  have n₁ : |c 2| < |c 0 + c 1 + c 3 + c 4| := by
    by_contra hcon
    obtain ⟨g, g₀, g₁, g₃, g₆⟩ := q₂ (-1) (-1) (-1) (-1)
    have h := hc g
    rw [g₀, g₁, g₃, g₆] at h
    have g₂ := hnonface c₂ (t := g (p 2)) (by linarith) (not_lt.mp hcon)
    refine absurd (hmem g {9, 4, 8, 7} (by simp) (g₀ ▸ h₁') (g₁ ▸ h₁') g₂ (g₃ ▸ h₁') (g₆ ▸ h₁')
      fun v hvσ => ?_) (by decide)
    simp only [mem_insert, mem_singleton] at hvσ
    rcases hvσ with rfl | rfl | rfl | rfl
    · rw [h₀₉, map_neg, g₀, neg_neg]
    · rw [h₁₄, map_neg, g₁, neg_neg]
    · rw [h₃₈, map_neg, g₃, neg_neg]
    · rw [h₆₇, map_neg, g₆, neg_neg]
  have n₂ : |c 4| < |c 0 + c 1 - c 2 + c 3| := by
    by_contra hcon
    obtain ⟨g, g₀, g₁, g₂, g₃⟩ := q₄ (-1) (-1) 1 (-1)
    have h := hc g
    rw [g₀, g₁, g₂, g₃] at h
    have g₆ := hnonface c₄ (t := g (p 6)) (by linarith) (not_lt.mp hcon)
    refine absurd (hmem g {9, 4, 2, 8} (by simp) (g₀ ▸ h₁') (g₁ ▸ h₁') (g₂ ▸ h₁) (g₃ ▸ h₁') g₆
      fun v hvσ => ?_) (by decide)
    simp only [mem_insert, mem_singleton] at hvσ
    rcases hvσ with rfl | rfl | rfl | rfl
    · rw [h₀₉, map_neg, g₀, neg_neg]
    · rw [h₁₄, map_neg, g₁, neg_neg]
    · exact g₂
    · rw [h₃₈, map_neg, g₃, neg_neg]
  have n₃ : |c 1| < |c 0 - c 2 + c 3 - c 4| := by
    by_contra hcon
    obtain ⟨g, g₀, g₂, g₃, g₆⟩ := q₁ (-1) 1 (-1) 1
    have h := hc g
    rw [g₀, g₂, g₃, g₆] at h
    have g₁ := hnonface c₁ (t := g (p 1)) (by linarith) (not_lt.mp hcon)
    refine absurd (hmem g {9, 2, 8, 6} (by simp) (g₀ ▸ h₁') g₁ (g₂ ▸ h₁) (g₃ ▸ h₁') (g₆ ▸ h₁)
      fun v hvσ => ?_) (by decide)
    simp only [mem_insert, mem_singleton] at hvσ
    rcases hvσ with rfl | rfl | rfl | rfl
    · rw [h₀₉, map_neg, g₀, neg_neg]
    · exact g₂
    · rw [h₃₈, map_neg, g₃, neg_neg]
    · exact g₆
  rw [abs_lt] at f₁ f₂
  have b₁ := le_abs_self (c 1)
  have b₁' := neg_abs_le (c 1)
  have b₂ := le_abs_self (c 2)
  have b₂' := neg_abs_le (c 2)
  rcases abs_cases (c 4) with ⟨h₄, -⟩ | ⟨h₄, -⟩ <;> rw [h₄] at f₁ f₂ n₂ <;>
    rcases lt_abs.mp n₁ with n₁ | n₁ <;> rcases lt_abs.mp n₂ with n₂ | n₂ <;>
    rcases lt_abs.mp n₃ with n₃ | n₃ <;> linarith [f₁.1, f₁.2, f₂.1, f₂.2]

/-- **Proposition 3.14 for the Bokowski–Ewald–Kleinschmidt sphere.** Its realization space is not
empty and not contractible. -/
theorem not_contractibleSpace_realizationSpace_bekSphere :
    Nonempty (RealizationSpace bekSphere 4) ∧ ¬ ContractibleSpace (RealizationSpace bekSphere 4) :=
  ⟨nonempty_realizationSpace isCombinatorialSphere_bekSphere vertices_bekSphere
      isPolytopal_bekSphere,
    not_contractibleSpace_realizationSpace isCombinatorialSphere_bekSphere vertices_bekSphere
      isCentralSymmetry_bekSphere not_isCsPolytopal_bekSphere⟩

end TopComb.BierSymmetry
