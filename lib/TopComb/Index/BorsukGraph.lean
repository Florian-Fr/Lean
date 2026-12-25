module

public import TopComb.Index.PrescribedBipartition
public import TopComb.Index.Use

@[expose] public section

/-!
# Borsuk graphs

The Borsuk graph on the unit sphere `Sᵈ ⊆ ℝᵈ⁺¹` with parameter `α` joins points at distance at least
`α` (`TopComb.borsukGraph`). For `α < 2` it has a finite induced subgraph with an odd map from
`Sᵈ⁺¹` to its box complex `B₀` (`TopComb.BoxComplex.exists_coindexGE_borsukGraph`), and for `α < 2`
close to `2` it has a proper coloring with `d + 2` colors (`TopComb.exists_colorable_borsukGraph`),
so its chromatic number is `d + 2` (`TopComb.exists_chromaticNumber_borsukGraph_eq`; P. Erdős and
A. Hajnal, L. Lovász). In every proper coloring with `d + 2` colors every bipartition of the colors
occurs on a complete bipartite subgraph (`TopComb.hasPrescribedBipartitions_borsukGraph`).

For the odd map take a finite `δ`-dense set `X` of points of `Sᵈ`, and write a point of `Sᵈ⁺¹` as
`(y, s)` with `y ∈ ℝᵈ⁺¹`. The weight of `v ∈ X` on the positive side is the positive part of
`δ‖y‖ + s - ‖y - ‖y‖v‖`, and the weight on the negative side is the same expression at `(-y, -s)`:
the vertices on the two sides lie in balls around `±y/‖y‖` whose radii have the sum `2δ`.

## References

* G. Simonyi, G. Tardos, *Colorful subgraphs in Kneser-like graphs*, European J. Combin. 28 (2007),
  2188–2200, arXiv:math/0512019, Corollary 5(iii).
-/

open Finset

namespace TopComb

open Examples

/-- The Borsuk graph on `Sᵈ`: different points are adjacent if their distance is at least `α`. -/
def borsukGraph (d : ℕ) (α : ℝ) : SimpleGraph (Sphere d) where
  Adj x y := x ≠ y ∧ α ≤ dist x y
  symm := ⟨fun x y h => ⟨h.1.symm, dist_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For `α < 2` the Borsuk graph on `Sᵈ` has a finite induced subgraph `H` with
`coind B₀(H) ≥ d + 1`. -/
theorem BoxComplex.exists_coindexGE_borsukGraph (d : ℕ) {α : ℝ} (hα : α < 2) :
    ∃ X : Finset (Sphere d),
      CoindexGE (involution ((borsukGraph d α).induce (X : Set (Sphere d)))) (d + 1) := by
  set δ : ℝ := min 1 ((2 - α) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδα : α ≤ 2 - 2 * δ := by linarith [min_le_right 1 ((2 - α) / 2)]
  obtain ⟨X', -, hX'f, hX'⟩ := (isCompact_univ (X := Sphere d)).finite_cover_balls hδ0
  lift X' to Finset (Sphere d) using hX'f
  have hX (x : Sphere d) : ∃ v ∈ X', dist x v < δ := by
    obtain ⟨v, hv, h⟩ := Set.mem_iUnion₂.1 (hX' (Set.mem_univ x))
    exact ⟨v, hv, h⟩
  refine ⟨X', ?_⟩
  let y (x : Sphere (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 fun k => x.val k.castSucc
  let s (x : Sphere (d + 1)) : ℝ := x.val (Fin.last (d + 1))
  have hy : Continuous y := by unfold y; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hyn (x) : y (-x) = -y x := by ext k; simp [y]
  have hsn (x) : s (-x) = -s x := by simp [s]
  have hne {x} {v : Sphere d} (h : max 0 (δ * ‖y x‖ + s x - ‖y x - ‖y x‖ • v.val‖) ≠ 0) :
      ‖y x - ‖y x‖ • v.val‖ < δ * ‖y x‖ + s x := by
    by_contra! hle
    exact h (max_eq_left (by linarith))
  have hne' {x} {v : Sphere d} (h : ‖y x - ‖y x‖ • v.val‖ < δ * ‖y x‖ + s x) :
      max 0 (δ * ‖y x‖ + s x - ‖y x - ‖y x‖ • v.val‖) ≠ 0 :=
    ne_of_gt (lt_max_of_lt_right (by linarith))
  refine coindexGE_of_weights
    (fun v x => max 0 (δ * ‖y x‖ + s x - ‖y x - ‖y x‖ • v.val.val‖))
    (fun v => by fun_prop) (fun v x => le_max_left _ _) (fun u v x hu hv => ?_) fun x => ?_
  · have h1 := hne hu
    have h2 := hne hv
    rw [hyn, hsn, norm_neg] at h2
    have hu1 : ‖u.val.val‖ = 1 := mem_sphere_zero_iff_norm.1 u.val.property
    have h3 : ‖y x‖ * ‖u.val.val + v.val.val‖ < ‖y x‖ * (2 * δ) := by
      calc ‖y x‖ * ‖u.val.val + v.val.val‖ = ‖‖y x‖ • (u.val.val + v.val.val)‖ := by
            rw [norm_smul, norm_norm]
        _ = ‖(y x - ‖y x‖ • u.val.val) + (-y x - ‖y x‖ • v.val.val)‖ := by
            rw [← norm_neg]
            congr 1
            module
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have h4 : ‖u.val.val + v.val.val‖ < 2 * δ := lt_of_mul_lt_mul_left h3 (norm_nonneg _)
    have h5 : ‖(2 : ℝ) • u.val.val‖ = 2 := by rw [norm_smul, hu1]; norm_num
    have h6 : 2 - 2 * δ < dist u.val v.val := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have h7 := norm_sub_norm_le ((2 : ℝ) • u.val.val) (u.val.val + v.val.val)
      rw [h5, show (2 : ℝ) • u.val.val - (u.val.val + v.val.val) = u.val.val - v.val.val by
        module] at h7
      linarith
    refine ⟨fun h => ?_, hδα.trans h6.le⟩
    rw [show u.val = v.val from h, dist_self] at h6
    linarith
  · by_cases h0 : y x = 0
    · have h1 : s x ^ 2 = 1 := by
        have h2 := EuclideanSpace.norm_sq_eq x.val
        rw [mem_sphere_zero_iff_norm.1 x.property, Fin.sum_univ_castSucc] at h2
        have h3 (k : Fin (d + 1)) : x.val k.castSucc = 0 := congrArg (fun z => z.ofLp k) h0
        simpa [h3] using h2.symm
      obtain ⟨v, hv, -⟩ := hX ⟨EuclideanSpace.single 0 1, by simp⟩
      have h0' : y (-x) = 0 := by rw [hyn, h0, neg_zero]
      refine ⟨⟨v, hv⟩, ?_⟩
      rcases sq_eq_one_iff.1 h1 with h2 | h2
      · exact Or.inl (hne' (by rw [h0, h2]; simp))
      · exact Or.inr (hne' (by rw [h0', hsn, h2]; simp))
    · have side (x) (hx : y x ≠ 0) (hs : 0 ≤ s x) : ∃ v : (X' : Set (Sphere d)),
          max 0 (δ * ‖y x‖ + s x - ‖y x - ‖y x‖ • v.val.val‖) ≠ 0 := by
        have hn := norm_pos_iff.2 hx
        obtain ⟨v, hv, h1⟩ := hX ⟨NormedSpace.normalize (y x), by
          simpa using NormedSpace.norm_normalize hx⟩
        rw [Subtype.dist_eq, dist_eq_norm] at h1
        refine ⟨⟨v, hv⟩, hne' ?_⟩
        have h2 : y x - ‖y x‖ • v.val = ‖y x‖ • (NormedSpace.normalize (y x) - v.val) := by
          rw [smul_sub, NormedSpace.normalize, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        rw [h2, norm_smul, norm_norm]
        nlinarith
      rcases le_total 0 (s x) with h1 | h1
      · exact (side x h0 h1).imp fun v hv => Or.inl hv
      · exact (side (-x) (by rw [hyn]; exact neg_ne_zero.2 h0) (by rw [hsn]; linarith)).imp
          fun v hv => Or.inr hv

/-- Corollary 5(iii) of arXiv:math/0512019: for `α < 2`, every proper coloring of the Borsuk graph
on `Sᵈ` with `d + 2` colors has colorful complete bipartite subgraphs for every bipartition of the
colors. -/
theorem hasPrescribedBipartitions_borsukGraph (d : ℕ) {α : ℝ} (hα : α < 2) :
    HasPrescribedBipartitions (borsukGraph d α) (d + 2) := by
  obtain ⟨X, hX⟩ := BoxComplex.exists_coindexGE_borsukGraph d hα
  exact (hasPrescribedBipartitions_of_coindexGE hX).of_hom (SimpleGraph.Embedding.induce _).toHom

/-- For `α < 2` close to `2` the Borsuk graph on `Sᵈ` has a proper coloring with `d + 2` colors: a
point with a coordinate at least `δ` gets the place of such a coordinate, and the points with all
coordinates less than `δ` get one further color. -/
theorem exists_colorable_borsukGraph (d : ℕ) :
    ∃ α₀ < 2, ∀ α, α₀ ≤ α → (borsukGraph d α).Colorable (d + 2) := by
  classical
  set δ : ℝ := (2 * √(d + 1))⁻¹ with hδ
  have hsq : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hδ0 : 0 < δ := by positivity
  have hδ2 : (2 * δ) ^ 2 * (d + 1) = 1 := by
    have h1 : 2 * δ = (√((d : ℝ) + 1))⁻¹ := by rw [hδ]; field_simp
    rw [h1, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hδ1 : δ ^ 2 < 4 := by nlinarith [sq_nonneg δ, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ⟨√(4 - δ ^ 2 / 2), ?_, fun α hα => ?_⟩
  · rw [Real.sqrt_lt' two_pos]
    nlinarith [pow_pos hδ0 2]
  -- points with a coordinate of the sum at least `δ` are not adjacent
  have key {x y : Sphere d} (h : ∃ i, δ ≤ |x.val i + y.val i|) : ¬ (borsukGraph d α).Adj x y := by
    rintro ⟨-, hxy⟩
    obtain ⟨i, hi⟩ := h
    have h1 : δ ≤ ‖x.val + y.val‖ := hi.trans (by
      simpa using PiLp.norm_apply_le (x.val + y.val) i)
    have h2 := parallelogram_law_with_norm ℝ x.val y.val
    rw [mem_sphere_zero_iff_norm.1 x.property, mem_sphere_zero_iff_norm.1 y.property] at h2
    have h3 := hα.trans hxy
    rw [Subtype.dist_eq, dist_eq_norm, Real.sqrt_le_left (norm_nonneg _)] at h3
    nlinarith [pow_pos hδ0 2, mul_self_le_mul_self hδ0.le h1]
  refine ⟨SimpleGraph.Coloring.mk (fun x => if h : ∃ i, δ ≤ x.val i then h.choose.succ else 0)
    fun {x y} hxy heq => key ?_ hxy⟩
  split_ifs at heq with h1 h2 h2
  · have h3 : h1.choose = h2.choose := Fin.succ_injective _ heq
    have h4 := h1.choose_spec
    have h5 := h2.choose_spec
    rw [← h3] at h5
    exact ⟨h1.choose, le_abs.2 (Or.inl (by linarith))⟩
  · exact (Fin.succ_ne_zero _ heq).elim
  · exact (Fin.succ_ne_zero _ heq.symm).elim
  · push Not at h1 h2
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≤ -(2 * δ) := by
      by_contra! h3
      have h4 := EuclideanSpace.norm_sq_eq x.val
      rw [mem_sphere_zero_iff_norm.1 x.property] at h4
      have h5 : ∑ i, ‖x.val i‖ ^ 2 < ∑ _i : Fin (d + 1), (2 * δ) ^ 2 :=
        sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
          rw [Real.norm_eq_abs, sq_lt_sq₀ (abs_nonneg _) (by positivity), abs_lt]
          exact ⟨h3 i, by linarith [h1 i]⟩
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      push_cast at h5
      linarith
    exact ⟨i, le_abs.2 (Or.inr (by linarith [h2 i]))⟩

/-- **The chromatic number of Borsuk graphs**: for `α < 2` close to `2`, the Borsuk graph on `Sᵈ`
has chromatic number `d + 2`. -/
theorem exists_chromaticNumber_borsukGraph_eq (d : ℕ) :
    ∃ α₀ < 2, ∀ α, α₀ ≤ α → α < 2 → (borsukGraph d α).chromaticNumber = (d + 2 : ℕ) := by
  obtain ⟨α₀, h0, h⟩ := exists_colorable_borsukGraph d
  refine ⟨α₀, h0, fun α h1 h2 => le_antisymm (h α h1).chromaticNumber_le ?_⟩
  obtain ⟨X, hX⟩ := BoxComplex.exists_coindexGE_borsukGraph d h2
  exact (BoxComplex.coindexGE_succ_le_chromaticNumber _ hX).trans
    (SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.induce _).toHom)

end TopComb
