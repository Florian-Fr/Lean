module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TopComb.BorsukUlam
public import TopComb.EquivariantTriangulation.CWStructure

/-!
# The topological Radon theorem for simplicial spheres

* `TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere`: let `S` be a finite geometric
  simplicial complex whose space is homeomorphic to the sphere of dimension `d`, and let `φ` be a
  continuous map from this space to a normed space of dimension at most `d`. Then there are two
  disjoint faces of `S` whose images under `φ` intersect.

Let `x` and `y` be the points of `S` that correspond to two antipodal points `u` and `-u` of the
sphere. The positive parts of the differences `x - y` and `y - x` of their barycentric coordinates
have disjoint supports, one in the support of `x` and one in the support of `y`. After a
normalization they are the coordinates of a point `ξ(u)` of a face of `S` and of the point `ξ(-u)`
of a face disjoint from it. The map `ξ` is continuous, and by the Borsuk–Ulam theorem there is a `u`
with `φ(ξ(u)) = φ(ξ(-u))`.

This is the case `r = 2` of the Tverberg theorem for simplicial spheres and of Theorem 1.1 of
arXiv:2609.12483 for simplicial balls.

## References

* E. G. Bajmóczy, I. Bárány, *On a common generalization of Borsuk's and Radon's theorem*, Acta
  Math. Acad. Sci. Hungar. 34 (1979), 347–350.
* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483.
-/

@[expose] public section

open Set Convex Module TauCeti AbstractSimplicialComplex

namespace TopComb.PolytopeTverberg

section Coordinates

variable {n : ℕ}

/-- The sum of the positive parts of the differences of two vectors. -/
def posPartSum (a b : Fin n → ℝ) : ℝ := ∑ v, max (a v - b v) 0

/-- The normalized positive part of the difference of two vectors. -/
noncomputable def normalizedPosPart (a b : Fin n → ℝ) (v : Fin n) : ℝ :=
  (posPartSum a b)⁻¹ * max (a v - b v) 0

/-- The positive part of the difference of two different vectors with the same sum is not zero. -/
theorem posPartSum_pos {a b : Fin n → ℝ} (h : ∑ v, a v = ∑ v, b v) (hab : a ≠ b) :
    0 < posPartSum a b := by
  refine (Finset.sum_nonneg fun v _ => le_max_right _ _).lt_of_ne fun h0 => hab ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right (a v - b v) 0).1 h0.symm
  have h2 : ∀ v ∈ Finset.univ, a v ≤ b v := fun v hv => by
    have := (le_max_left (a v - b v) 0).trans (h1 v hv).le
    linarith
  exact funext fun v => (Finset.sum_eq_sum_iff_of_le h2).1 h v (Finset.mem_univ v)

theorem normalizedPosPart_nonneg (a b : Fin n → ℝ) (v : Fin n) : 0 ≤ normalizedPosPart a b v :=
  mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => le_max_right _ _)) (le_max_right _ _)

theorem sum_normalizedPosPart {a b : Fin n → ℝ} (h : 0 < posPartSum a b) :
    ∑ v, normalizedPosPart a b v = 1 := by
  simp only [normalizedPosPart, ← Finset.mul_sum]
  exact inv_mul_cancel₀ h.ne'

theorem lt_of_normalizedPosPart_ne_zero {a b : Fin n → ℝ} {v : Fin n}
    (h : normalizedPosPart a b v ≠ 0) : b v < a v := by
  by_contra h1
  exact h (by rw [normalizedPosPart, max_eq_right (by linarith), mul_zero])

end Coordinates

/-- **The topological Radon theorem for simplicial spheres.** Let `S` be a finite geometric
simplicial complex whose space is homeomorphic to the sphere of dimension `d`, and let `φ` be a map
to a normed space of dimension at most `d` that is continuous on the space of `S`. Then there are
two disjoint faces of `S` whose images under `φ` intersect. -/
theorem exists_two_disjoint_faces_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Geometry.SimplicialComplex ℝ E} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} (hW : finrank ℝ W ≤ d) (hS : S.faces.Finite)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {φ : E → W}
    (hφ : ContinuousOn φ S.space) :
    ∃ s ∈ S.faces, ∃ t ∈ S.faces, Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∧
      (φ '' convexHull ℝ (s : Set E) ∩ φ '' convexHull ℝ (t : Set E)).Nonempty := by
  classical
  have : Finite {v : E // {v} ∈ S.faces} :=
    (hS.preimage Finset.singleton_injective.injOn).to_subtype
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin {v : E // {v} ∈ S.faces}
  let p : Fin n ↪ E := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let A := EquivariantTriangulation.vertexScheme S p fun v => (q.symm v).2
  obtain ⟨e', -⟩ : ∃ e : A.Realization ≃ₜ S.space,
      ∀ x, (e x : E) = Finsupp.linearCombination ℝ p x.1 :=
    EquivariantTriangulation.exists_realization_homeomorph S p
      (fun v => (q.symm v).2) fun x hx => ⟨q ⟨x, hx⟩, by simp [p]⟩
  -- the barycentric coordinates of the points of the sphere
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → A.Realization :=
    fun u => e'.symm (e.symm u)
  let X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → Fin n → ℝ := fun u => (c u).1
  have hX : Continuous X :=
    (continuous_realization_coe A).comp (e'.symm.continuous.comp e.symm.continuous)
  have hsum : ∀ u, ∑ v, X u v = 1 := fun u => by
    exact (Finsupp.sum_fintype (c u).1 (fun _ r => r) fun _ => rfl).symm.trans
      (Realization.sum_eq_one A (c u))
  have hpos : ∀ u, 0 < posPartSum (X u) (X (-u)) := fun u => by
    refine posPartSum_pos ((hsum u).trans (hsum (-u)).symm) fun h => ?_
    have h1 : c u = c (-u) := Subtype.ext (DFunLike.coe_injective h)
    have h2 : u = -u := e.symm.injective (e'.symm.injective h1)
    have h3 : u.1 = -u.1 := congrArg Subtype.val h2
    have h4 := mem_sphere_zero_iff_norm.1 u.2
    have h5 : (2 : ℝ) • u.1 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h3
    rw [(smul_eq_zero.1 h5).resolve_left two_ne_zero, norm_zero] at h4
    exact zero_ne_one h4
  -- the face and the point for the positive part of the difference
  let σ := fun u => Finset.univ.filter fun v => X (-u) v < X u v
  let ξ := fun u => ∑ v, normalizedPosPart (X u) (X (-u)) v • p v
  have hσ : ∀ u, (σ u).map p ∈ S.faces := fun u => by
    have h1 : σ u ⊆ (c u).1.support := fun v hv => by
      have h2 : X (-u) v < X u v := (Finset.mem_filter.1 hv).2
      exact Finsupp.mem_support_iff.2 ((Realization.nonneg A (c (-u)) v).trans_lt h2).ne'
    refine (A.isRelLowerSet_faces (support_mem A (c u))).2 h1 ?_
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine zero_ne_one ((Finset.sum_eq_zero fun v _ => ?_).symm.trans
      (sum_normalizedPosPart (hpos u)))
    by_contra h1
    exact Finset.notMem_empty v
      (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, lt_of_normalizedPosPart_ne_zero h1⟩)
  have hξ : ∀ u, ξ u ∈ convexHull ℝ ((σ u).map p : Set E) := fun u => by
    have h1 : ∀ v ∉ σ u, normalizedPosPart (X u) (X (-u)) v = 0 := fun v hv => by
      by_contra h
      exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, lt_of_normalizedPosPart_ne_zero h⟩)
    have h2 : ξ u = ∑ v ∈ σ u, normalizedPosPart (X u) (X (-u)) v • p v :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by rw [h1 v hv, zero_smul]).symm
    rw [h2]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => normalizedPosPart_nonneg _ _ v) ?_
      fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem p hv))
    exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h1 v hv).trans
      (sum_normalizedPosPart (hpos u))
  have hd : ∀ u, Disjoint (σ u) (σ (-u)) := fun u => Finset.disjoint_left.2 fun v h1 h2 => by
    have h3 := (Finset.mem_filter.1 h1).2
    have h4 := (Finset.mem_filter.1 h2).2
    rw [neg_neg] at h4
    exact lt_asymm h3 h4
  have hξc : Continuous ξ := by
    have h1 : Continuous fun u => X (-u) := hX.comp continuous_neg
    have h2 : ∀ v, Continuous fun u => max (X u v - X (-u) v) 0 := fun v =>
      (((continuous_apply v).comp hX).sub ((continuous_apply v).comp h1)).max continuous_const
    have h3 : Continuous fun u => posPartSum (X u) (X (-u)) :=
      continuous_finsetSum _ fun v _ => h2 v
    exact continuous_finsetSum _ fun v _ =>
      ((h3.inv₀ fun u => (hpos u).ne').mul (h2 v)).smul continuous_const
  obtain ⟨u, hu⟩ := BorsukUlam.exists_antipodal_eq_finrank (n := d) hW (f := fun u => φ (ξ u))
    (hφ.comp_continuous hξc fun u => S.convexHull_subset_space (hσ u) (hξ u))
  refine ⟨_, hσ u, _, hσ (-u), ?_, φ (ξ u), mem_image_of_mem φ (hξ u), ?_⟩
  · rw [disjoint_iff_inter_eq_empty, S.convexHull_inter_convexHull (hσ u) (hσ (-u)),
      ← Finset.coe_inter, ← Finset.map_inter, Finset.disjoint_iff_inter_eq_empty.1 (hd u),
      Finset.map_empty, Finset.coe_empty, convexHull_empty]
  · exact ⟨ξ (-u), hξ (-u), hu.symm⟩

end TopComb.PolytopeTverberg
