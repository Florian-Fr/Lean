module

public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.GenericPolytopes

/-!
# Lecture 0: cubes, crosspolytopes and generic polytopes

G. M. Ziegler, *Lectures on Polytopes*, Example 0.4, pp. 7–8.

`TopComb.Polytope.cube d` is the cube `[-1, 1]ᵈ`, and `crosspolytope d` is the set of the points `x`
with `∑ |x i| ≤ 1`. A polytope is simplicial if all its proper faces are simplices, and simple if
every vertex has exactly `dim P` neighbors; for a polytope this holds if and only if every vertex
lies in exactly `dim P` facets (`TopComb.Polytopes.isSimple_iff_ncard_facets_vertex`), as in the
book. -/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

/-- **The cube** (Example 0.4, p. 7): the set of the points with `-1 ≤ x i ≤ 1` is the convex hull
of the vectors with all entries `±1`. It is a polytope of dimension `d`. -/
theorem example_0_4_cube (d : ℕ) :
    {x : Fin d → ℝ | ∀ i, -1 ≤ x i ∧ x i ≤ 1} = convexHull ℝ {x | ∀ i, x i = 1 ∨ x i = -1} ∧
      cube d = {x | ∀ i, -1 ≤ x i ∧ x i ≤ 1} ∧ IsPolytope (cube d) ∧ affineDim (cube d) = d := by
  have h : cube d = {x | ∀ i, -1 ≤ x i ∧ x i ≤ 1} := by
    ext x
    simp only [mem_cube, abs_le, mem_ofPred_eq]
  exact ⟨h ▸ cube_eq_convexHull d, h, isPolytope_cube d, affineDim_cube d⟩

/-- **The crosspolytope** (Example 0.4, p. 8): for `d ≥ 1` the set of the points with `∑ |x i| ≤ 1`
is the convex hull of the points `±e_i`. For `d = 0` the first set is a point and the second set is
empty. -/
theorem example_0_4_crosspolytope {d : ℕ} (hd : 1 ≤ d) :
    {x : Fin d → ℝ | ∑ i, |x i| ≤ 1} = convexHull ℝ
      (range (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) ∪ range fun i => -Pi.single i 1) :=
  crosspolytope_eq_convexHull hd

/-- The crosspolytope is a polytope of dimension `d` (Example 0.4, p. 8). -/
theorem example_0_4_crosspolytope_dim (d : ℕ) :
    IsPolytope (crosspolytope d) ∧ affineDim (crosspolytope d) = d :=
  ⟨isPolytope_crosspolytope d, affineDim_crosspolytope d⟩

/-- **The cube and the crosspolytope are polar to each other** (Example 0.4, p. 8). A row vector is
identified with the column vector of its entries. -/
theorem example_0_4_polar (d : ℕ) :
    crosspolytope d = {a | ∀ x ∈ cube d, a ⬝ᵥ x ≤ 1} ∧
      cube d = {a | ∀ x ∈ crosspolytope d, a ⬝ᵥ x ≤ 1} := by
  constructor
  · conv_lhs => rw [← polar_cube, LinearMap.oneSidedPolar_def]
    ext a
    exact forall₂_congr fun x _ => by rw [dotProduct_comm]; rfl
  · conv_lhs => rw [← polar_crosspolytope, LinearMap.oneSidedPolar_def]
    ext a
    exact forall₂_congr fun x _ => by rw [dotProduct_comm]; rfl

/-- **The crosspolytope is simplicial** (Example 0.4, p. 8): its proper faces are simplices, and
every facet has `d` vertices. -/
theorem example_0_4_simplicial (d : ℕ) :
    IsSimplicial (crosspolytope d) ∧
      (∀ G, IsFace (crosspolytope d) G → G ≠ crosspolytope d → IsSimplex G) ∧
        ∀ H, IsFacet (crosspolytope d) H → (H.extremePoints ℝ).ncard = d := by
  have hP := isPolytope_crosspolytope d
  have hs := isSimplicial_crosspolytope d
  have h1 := (isSimplicial_iff_isSimplex hP).1 hs
  refine ⟨hs, h1, fun H hH => ?_⟩
  rw [(isSimplex_iff_ncard_extremePoints (hP.of_isFace hH.1)).1 (h1 H hH.1 hH.2.2.1),
    faceRank_of_nonempty hH.2.1, hH.2.2.2, affineDim_crosspolytope]

/-- **The cube is simple** (Example 0.4, p. 8): every vertex lies in exactly `d` facets. -/
theorem example_0_4_simple (d : ℕ) :
    IsSimple (cube d) ∧
      ∀ v ∈ (cube d).extremePoints ℝ, {H | IsFacet (cube d) H ∧ v ∈ H}.ncard = d := by
  refine ⟨isSimple_cube d, fun v hv => ?_⟩
  rw [(isSimple_iff_ncard_facets_vertex (isPolytope_cube d)).1 (isSimple_cube d) v hv,
    affineDim_cube]

/-- **Points in general position** (Example 0.4, p. 8). If `S` is a set of `n > d` points in `ℝᵈ`
and no hyperplane contains `d + 1` of them, then the convex hull of `S` is a simplicial polytope of
dimension `d`. -/
theorem page_8_general_position {d : ℕ} {S : Finset (Fin d → ℝ)} (hS : d < S.card)
    (h : ∀ a : Fin d → ℝ, a ≠ 0 → ∀ c : ℝ, ¬∃ T ⊆ S, T.card = d + 1 ∧ ∀ x ∈ T, a ⬝ᵥ x = c) :
    IsSimplicial (convexHull ℝ (S : Set (Fin d → ℝ))) ∧
      affineDim (convexHull ℝ (S : Set (Fin d → ℝ))) = d := by
  classical
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have key : ∀ (l : StrongDual ℝ (Fin d → ℝ)) (c : ℝ), l ≠ 0 →
      {x | x ∈ S ∧ l x = c}.ncard ≤ Module.finrank ℝ (Fin d → ℝ) := by
    intro l c hl
    obtain ⟨a, ha⟩ := exists_pairing_eq
      (dotProductBilin ℝ ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) l
    have ha' : ∀ x, l x = a ⬝ᵥ x := fun x => by
      rw [← ha, dotProduct_comm]
      rfl
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hl (ContinuousLinearMap.ext fun x => by simp [ha'])
    rw [hd]
    by_contra hlt
    have h1 : {x | x ∈ S ∧ l x = c} = (S.filter fun x => l x = c : Finset _) := by
      ext x
      simp
    rw [h1, ncard_coe_finset, not_le] at hlt
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    exact h a ha0 c ⟨T, hT.trans (Finset.filter_subset _ _), hTc, fun x hx => by
      rw [← ha']
      exact (Finset.mem_filter.1 (hT hx)).2⟩
  exact ⟨isSimplicial_convexHull_of_generic (hd.trans_lt hS) key,
    (affineDim_convexHull_of_generic (hd.trans_lt hS) key).trans hd⟩

/-- **Generic inequalities** (Example 0.4, p. 8). If the set of the solutions of the inequalities
`a i x ≤ c i` is bounded and no point of `ℝᵈ` satisfies more than `d` of them with equality, then
this set is a simple polytope, and it has dimension `d` if it is not empty. -/
theorem page_8_generic_inequalities {d n : ℕ} {a : Fin n → StrongDual ℝ (Fin d → ℝ)} {c : Fin n → ℝ}
    (hb : Bornology.IsBounded {x | ∀ i, a i x ≤ c i})
    (h : ∀ x, {i | a i x = c i}.ncard ≤ d) :
    IsPolytope {x | ∀ i, a i x ≤ c i} ∧ IsSimple {x | ∀ i, a i x ≤ c i} ∧
      ({x | ∀ i, a i x ≤ c i}.Nonempty → affineDim {x | ∀ i, a i x ≤ c i} = d) := by
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have h' : ∀ x, {i | a i x = c i}.ncard ≤ Module.finrank ℝ (Fin d → ℝ) := fun x =>
    (h x).trans hd.ge
  exact ⟨isPolytope_setOf_forall_le a c hb, isSimple_of_generic hb h',
    fun hne => (affineDim_of_generic hb hne h').trans hd⟩

end LecturesOnPolytopes
