module

public import TopComb.PowerDiagrams.PrescribedMeasures
public import TopComb.PowerDiagrams.ConvexConvergence

/-!
# Power diagrams for measures with convex support: uniqueness and continuity of the weights

Let `μ` be a finite measure with a density on a finite-dimensional Euclidean space whose support is
convex. Then the measures of the cells determine not only the cells of a power diagram up to null
sets but also the weights, up to a common summand.

* `PowerDiagrams.weight_sub_eq_weight_sub`: **if two weight vectors give cells of the same positive
  measures, then they differ by a constant**;
* `PowerDiagrams.tendsto_weight_sub`: the differences of the weights depend continuously on the
  sites and the measures of the cells;
* `PowerDiagrams.existsUnique_weights`: **for different sites there is exactly one weight vector
  with sum zero for which all cells have the same measure**;
* `PowerDiagrams.exists_continuous_weights`: **it depends continuously on the sites**.

For a support that is not connected the weights need not be unique: for the uniform measure on
`[0, 1] ∪ [2, 3]` and two sites, every partition of the line at a point of `[1, 2]` has parts of
equal measure. The cells are unique up to null sets for every measure with a density
(`PowerDiagrams.measure_symmDiff_powerCell_eq_zero`).

## References

* F. Aurenhammer, F. Hoffmann, B. Aronov, *Minkowski-type theorems and least-squares clustering*,
  Algorithmica 20 (1998), 61–76.
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77, Theorem 2.1 (arXiv:1202.5504).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology symmDiff ENNReal

namespace TopComb.PowerDiagrams

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {x : ι → E} {w w' : ι → ℝ} {μ : Measure E} [IsFiniteMeasure μ]

/-- **Uniqueness of the weights for a measure with convex support.** If two weight vectors give
cells of the same positive measures, then they differ by a constant. This is the uniqueness in
Theorem 2.1 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014). -/
theorem weight_sub_eq_weight_sub [Finite ι] (hμ : μ ≪ volume) (hS : Convex ℝ μ.support)
    (hx : Function.Injective x) (h₀ : ∀ i, μ (powerCell x w i) ≠ 0)
    (h : ∀ i, μ (powerCell x w i) = μ (powerCell x w' i)) (i j : ι) :
    w' i - w i = w' j - w j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun k => w' k - w k
  suffices H : ∀ k, w' k - w k = w' m - w m from (H i).trans (H j).symm
  clear i j
  by_contra! ⟨n, hn⟩
  -- every cell contains an open part of the support
  have hint (k : ι) : (interior (powerCell x w k ∩ μ.support)).Nonempty :=
    ConvexConvergence.interior_nonempty_of_measure_ne_zero hμ ((convex_powerCell k).inter hS) (by
      rw [measure_inter_conull Measure.measure_compl_support]
      exact h₀ k)
  let A (p : ι → Prop) : Set E := ⋃ k ∈ {k | p k}, powerCell x w k
  have hA (p : ι → Prop) : IsClosed (A p) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => isClosed_powerCell k
  have hmeet {p : ι → Prop} {k : ι} (hk : p k) : (interior μ.support ∩ A p).Nonempty := by
    obtain ⟨y, hy⟩ := hint k
    rw [interior_inter] at hy
    exact ⟨y, hy.2, mem_iUnion₂.2 ⟨k, hk, interior_subset hy.1⟩⟩
  obtain ⟨y, hyS, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hS.interior.isPreconnected
    (A fun k => w' k - w k = w' m - w m) (A fun k => w' k - w k ≠ w' m - w m) (hA _) (hA _)
    (fun y _ => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_powerCell (x := x) (w := w)).symm ▸ mem_univ y)
      by_cases hkm : w' k - w k = w' m - w m
      · exact .inl (mem_iUnion₂.2 ⟨k, hkm, hk⟩)
      · exact .inr (mem_iUnion₂.2 ⟨k, hkm, hk⟩))
    (hmeet (k := m) rfl) (hmeet hn)
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy₁
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy₂
  have hji : w' j - w j < w' i - w i := by
    rw [show w' i - w i = w' m - w m from hi]
    exact lt_of_le_of_ne (hm j) hj
  -- close to `y` the `i`-th site is better than the `j`-th one for the weights `w'`
  let O : Set E := {z | dist z (x i) ^ 2 - w' i < dist z (x j) ^ 2 - w' j}
  have hO : IsOpen O := isOpen_lt (by fun_prop) (by fun_prop)
  have hyO : y ∈ O := by
    have := hyi j
    simp only [squaredDist] at this
    change dist y (x i) ^ 2 - w' i < dist y (x j) ^ 2 - w' j
    linarith
  have hcl : y ∈ closure (interior (powerCell x w j ∩ μ.support)) := by
    rw [((convex_powerCell j).inter hS).closure_interior_eq_closure_of_nonempty_interior (hint j)]
    exact subset_closure ⟨hyj, interior_subset hyS⟩
  obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hcl O hO hyO
  have hpos : 0 < μ (O ∩ interior (powerCell x w j ∩ μ.support)) :=
    (Measure.mem_support_iff_forall z).1 (interior_subset hz).2 _
      ((hO.inter isOpen_interior).mem_nhds ⟨hzO, hz⟩)
  refine hpos.ne' (measure_mono_null (fun p hp => ?_)
    (measure_symmDiff_powerCell_eq_zero hμ hx h j))
  exact .inl ⟨(interior_subset hp.2).1, fun hp' => (hp' i).not_gt hp.1⟩

/-- **Continuity of the weights for a measure with convex support.** If the sites converge to
different points and the measures of the cells to the measures of the cells of a diagram for the
limit sites, all positive, then the differences of the weights converge. -/
theorem tendsto_weight_sub [Finite ι] {κ : Type*} {l : Filter κ} {x' : κ → ι → E}
    {w' : κ → ι → ℝ} (hμ : μ ≪ volume) (hS : Convex ℝ μ.support) (hx : Function.Injective x)
    (hx' : Tendsto x' l (𝓝 x)) (h₀ : ∀ i, μ (powerCell x w i) ≠ 0)
    (h : ∀ i, Tendsto (fun k => μ (powerCell (x' k) (w' k) i)) l (𝓝 (μ (powerCell x w i))))
    (i j : ι) : Tendsto (fun k => w' k j - w' k i) l (𝓝 (w j - w i)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨u, hu, h₁⟩ := exists_tendsto_weights_ultrafilter hμ hx (hx'.mono_left hU) h₀
    (fun j => (h j).mono_left hU) i
  have h₂ := weight_sub_eq_weight_sub hμ hS hx h₀ (fun k => (h₁ k).symm) j i
  have h₃ : u i = 0 := by
    refine tendsto_nhds_unique (tendsto_pi_nhds.1 hu i) ?_
    simp only [sub_self]
    exact tendsto_const_nhds
  rw [show w j - w i = u j by linarith]
  exact tendsto_pi_nhds.1 hu j

variable [Fintype ι] [Nonempty ι]

/-- **For a finite measure with a density and convex support and for different sites there is
exactly one weight vector with sum zero such that all cells of the power diagram have the same
measure.** See Theorem 2.1 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via
equivariant obstruction theory*, Israel J. Math. 200 (2014). -/
theorem existsUnique_weights (hμ : μ ≪ volume) (hS : Convex ℝ μ.support) (hμ₀ : μ ≠ 0)
    (hx : Function.Injective x) :
    ∃! w : ι → ℝ, ∑ i, w i = 0 ∧ ∀ i, μ (powerCell x w i) = μ univ / Fintype.card ι := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by simp
  obtain ⟨w, hw⟩ := exists_measure_powerCell_eq_div hμ hx
  refine ⟨fun i => w i + -((∑ j, w j) / Fintype.card ι), ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rw [powerCell_add_const]
    exact hw i
  · rintro w' ⟨h₁, h₂⟩
    have h₃ (i j : ι) := weight_sub_eq_weight_sub (w := w) (w' := w') hμ hS hx (fun i => by
      rw [hw]
      exact ENNReal.div_ne_zero.2 ⟨by simpa using hμ₀, ENNReal.natCast_ne_top _⟩)
      (fun i => (hw i).trans (h₂ i).symm) i j
    ext i
    have h₄ : ∑ j, (w' j - w j) = Fintype.card ι * (w' i - w i) := by
      rw [Finset.sum_congr rfl fun j _ => h₃ j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, h₁] at h₄
    field_simp
    linarith

/-- **The weights with sum zero for which all cells have the same measure depend continuously on
the sites**, for a finite measure with a density and convex support. This is the continuity in
Theorem 2.1 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014). -/
theorem exists_continuous_weights (hμ : μ ≪ volume) (hS : Convex ℝ μ.support) (hμ₀ : μ ≠ 0) :
    ∃ W : {x : ι → E // Function.Injective x} → ι → ℝ, Continuous W ∧
      ∀ x, ∑ i, W x i = 0 ∧ ∀ i, μ (powerCell x.1 (W x) i) = μ univ / Fintype.card ι := by
  choose W hW using fun x : {x : ι → E // Function.Injective x} =>
    (existsUnique_weights hμ hS hμ₀ x.2).exists
  refine ⟨W, continuous_pi fun j => continuous_iff_continuousAt.2 fun x => ?_, hW⟩
  have h (i : ι) : Tendsto (fun y => W y j - W y i) (𝓝 x) (𝓝 (W x j - W x i)) := by
    refine tendsto_weight_sub hμ hS x.2 continuous_subtype_val.continuousAt (fun k => ?_)
      (fun k => ?_) i j
    · rw [(hW x).2]
      exact ENNReal.div_ne_zero.2 ⟨by simpa using hμ₀, ENNReal.natCast_ne_top _⟩
    · simp only [fun y => (hW y).2 k]
      exact tendsto_const_nhds
  have hmean (y : {x : ι → E // Function.Injective x}) :
      W y j = (∑ i, (W y j - W y i)) / Fintype.card ι := by
    rw [Finset.sum_sub_distrib, (hW y).1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [ContinuousAt, hmean x]
  have := (tendsto_finsetSum Finset.univ fun i _ => h i).div_const (Fintype.card ι : ℝ)
  exact this.congr fun y => (hmean y).symm

end TopComb.PowerDiagrams
