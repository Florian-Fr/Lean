module

public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Convergence of lattices and Mahler's compactness theorem

A lattice in a finite-dimensional real normed space `E` is a discrete subgroup that spans `E`
(`IsZLattice`). A family of lattices converges to a lattice `Λ` if there are bases of the members
that converge to a basis of `Λ`.

## Main results

* `GeometryOfNumbers.LatticeTendsto`: convergence of lattices.
* `GeometryOfNumbers.LatticeTendsto.tendsto_covolume`: the determinant is continuous.
* `GeometryOfNumbers.LatticeTendsto.mem_iff`: the points of the limit are the limits of the points
  of the members. In particular the limit is unique, `GeometryOfNumbers.LatticeTendsto.unique`.
* `GeometryOfNumbers.exists_latticeTendsto_subseq`: **Mahler's compactness theorem**. A sequence of
  lattices with bounded determinants whose nonzero vectors have norm at least `r > 0` has a
  convergent subsequence.

By Minkowski's second theorem the successive minima of the lattices with respect to the unit ball
are bounded, and a lattice has a basis whose norms are bounded in terms of the successive minima.
So there is a convergent subsequence of bases. The determinants are bounded away from zero, again by
Minkowski's theorem, and therefore the limit is a basis.

## References

* K. Mahler, *On lattice points in n-dimensional star bodies I. Existence theorems*, Proc. Roy. Soc.
  London Ser. A 187 (1946), 151–187.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Submodule
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lattices `Λ i` converge to the lattice `Λ'` along the filter `l`: there are bases of the
`Λ i` that converge to a basis of `Λ'`. -/
def LatticeTendsto {ι : Type*} (Λ : ι → Submodule ℤ E) (l : Filter ι) (Λ' : Submodule ℤ E) : Prop :=
  ∃ (b : ι → Basis (Fin (finrank ℝ E)) ℝ E) (b' : Basis (Fin (finrank ℝ E)) ℝ E),
    (∀ i, span ℤ (range (b i)) = Λ i) ∧ span ℤ (range b') = Λ' ∧
      ∀ j, Tendsto (fun i => b i j) l (𝓝 (b' j))

variable {ι : Type*} {Λ : ι → Submodule ℤ E} {l : Filter ι} {Λ' : Submodule ℤ E}

/-- Convergence passes to subsequences. -/
theorem LatticeTendsto.comp {κ : Type*} {l' : Filter κ} {f : κ → ι} (h : LatticeTendsto Λ l Λ')
    (hf : Tendsto f l' l) : LatticeTendsto (Λ ∘ f) l' Λ' := by
  obtain ⟨b, b', hb, hb', ht⟩ := h
  exact ⟨b ∘ f, b', fun i => hb (f i), hb', fun j => (ht j).comp hf⟩

variable [FiniteDimensional ℝ E]

/-- The determinant with respect to a fixed basis is continuous. -/
theorem continuous_basis_det {κ : Type*} [Fintype κ] [DecidableEq κ] (b₀ : Basis κ ℝ E) :
    Continuous fun v : κ → E => b₀.det v := by
  simp only [Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (LinearMap.continuous_of_finiteDimensional (b₀.coord i)).comp (continuous_apply j)

section Covolume

variable [MeasurableSpace E] [BorelSpace E]

/-- The determinant of the lattice with the basis `b`, by means of a fixed basis. -/
theorem covolume_span_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    (b b₀ : Basis (Fin (finrank ℝ E)) ℝ E) :
    ZLattice.covolume (span ℤ (range b)) μ = |b₀.det b| * μ.real (ZSpan.fundamentalDomain b₀) := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ),
    ZSpan.measureReal_fundamentalDomain b μ b₀]

/-- The determinant of a lattice is continuous. -/
theorem LatticeTendsto.tendsto_covolume (h : LatticeTendsto Λ l Λ') (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    Tendsto (fun i => ZLattice.covolume (Λ i) μ) l (𝓝 (ZLattice.covolume Λ' μ)) := by
  obtain ⟨b, b', hb, rfl, ht⟩ := h
  simp only [← hb, covolume_span_eq μ _ b']
  refine Tendsto.mul_const _ ?_
  exact ((continuous_basis_det b').abs.tendsto _).comp (tendsto_pi_nhds.2 ht)

end Covolume

/-- Coordinates converge: if the bases `b i` converge to the basis `b'` and the points `x i` to
`x'`, then the coordinates of `x i` converge to those of `x'`. -/
theorem tendsto_repr {κ : Type*} [Fintype κ] {b : ι → Basis κ ℝ E} {b' : Basis κ ℝ E}
    (hb : ∀ j, Tendsto (fun i => b i j) l (𝓝 (b' j))) {x : ι → E} {x' : E}
    (hx : Tendsto x l (𝓝 x')) (j : κ) :
    Tendsto (fun i => (b i).repr (x i) j) l (𝓝 (b'.repr x' j)) := by
  classical
  have hM : ∀ i, (b i).repr (x i) = ((b'.toMatrix (b i))⁻¹).mulVec (b'.repr (x i)) := fun i => by
    have h : (b i).toMatrix b' * b'.toMatrix (b i) = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
    rw [Matrix.inv_eq_left_inv h, Basis.toMatrix_mulVec_repr]
  have hc : ∀ k, Tendsto (fun i => b'.repr (x i) k) l (𝓝 (b'.repr x' k)) := fun k =>
    ((LinearMap.continuous_of_finiteDimensional (b'.coord k)).tendsto _).comp hx
  have hT : Tendsto (fun i => b'.toMatrix (b i)) l (𝓝 (b'.toMatrix b')) := by
    refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => ?_
    exact ((LinearMap.continuous_of_finiteDimensional (b'.coord r)).tendsto _).comp (hb s)
  have hdet : (b'.toMatrix b').det ≠ 0 := by simp
  have hI : Tendsto (fun i => (b'.toMatrix (b i))⁻¹) l (𝓝 1) := by
    have h : Tendsto (fun i => ((b'.toMatrix (b i)).det)⁻¹ • (b'.toMatrix (b i)).adjugate) l
        (𝓝 (((b'.toMatrix b').det)⁻¹ • (b'.toMatrix b').adjugate)) :=
      (((Continuous.matrix_det continuous_id).tendsto _).comp hT |>.inv₀ hdet).smul
        (((Continuous.matrix_adjugate continuous_id).tendsto _).comp hT)
    simpa [Matrix.inv_def, Ring.inverse_eq_inv'] using h
  have h := tendsto_pi_nhds.1 (((Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto
    ((1 : Matrix κ κ ℝ), (b'.repr x' : κ → ℝ))).comp (hI.prodMk_nhds (tendsto_pi_nhds.2 hc))) j
  simpa [Function.comp_def, ← hM] using h

/-- The points of the limit of lattices are the limits of points of the lattices. -/
theorem LatticeTendsto.mem_iff [l.NeBot] (h : LatticeTendsto Λ l Λ') {x : E} :
    x ∈ Λ' ↔ ∃ y : ι → E, (∀ i, y i ∈ Λ i) ∧ Tendsto y l (𝓝 x) := by
  obtain ⟨b, b', hb, rfl, ht⟩ := h
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
    refine ⟨fun i => ∑ j, m j • b i j, fun i => ?_, tendsto_finsetSum _ fun j _ =>
      (ht j).const_smul (m j)⟩
    rw [← hb i]
    exact (mem_span_range_iff_exists_fun ℤ).2 ⟨m, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [Basis.mem_span_iff_repr_mem]
    intro j
    have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    have h := hcl.mem_of_tendsto (tendsto_repr ht hyx j) (Eventually.of_forall fun i => by
      have h1 := hy i
      rw [← hb i, Basis.mem_span_iff_repr_mem] at h1
      simpa using h1 j)
    simpa using h

/-- A family of lattices has at most one limit. -/
theorem LatticeTendsto.unique [l.NeBot] {Λ'' : Submodule ℤ E} (h : LatticeTendsto Λ l Λ')
    (h' : LatticeTendsto Λ l Λ'') : Λ' = Λ'' :=
  Submodule.ext fun _ => h.mem_iff.trans h'.mem_iff.symm

omit [FiniteDimensional ℝ E] in
/-- The limit of lattices is a lattice. -/
theorem LatticeTendsto.isZLattice (h : LatticeTendsto Λ l Λ') :
    ∃ _ : DiscreteTopology Λ', IsZLattice ℝ Λ' := by
  obtain ⟨-, b', -, rfl, -⟩ := h
  exact ⟨inferInstance, inferInstance⟩

/-- The closed unit ball as a convex body. -/
def unitBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ConvexBody E where
  carrier := closedBall 0 1
  convex' := convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _
  nonempty' := ⟨0, by simp⟩

@[simp]
theorem coe_unitBody : (unitBody E : Set E) = closedBall 0 1 := rfl

theorem zero_mem_interior_unitBody : (0 : E) ∈ interior (unitBody E : Set E) := by
  rw [coe_unitBody, mem_interior_iff_mem_nhds]
  exact closedBall_mem_nhds _ one_pos

theorem neg_mem_unitBody : ∀ x ∈ unitBody E, -x ∈ unitBody E := by
  intro x hx
  change -x ∈ closedBall (0 : E) 1
  simpa [mem_closedBall_zero_iff] using (show x ∈ closedBall (0 : E) 1 from hx)

section Minkowski

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ}

/-- If all nonzero vectors of a lattice have norm at least `r`, the successive minima with respect
to the unit ball are at least `r`. -/
theorem le_successiveMin_unitBody (h : ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖) (i : Fin (finrank ℝ E)) :
    r ≤ ZLattice.successiveMin L (unitBody E) i := by
  obtain ⟨a, ha, haL⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin L (zero_mem_interior_unitBody (E := E))
  rw [← (haL i).2, coe_unitBody, gauge_closedBall zero_le_one, div_one]
  exact h _ (haL i).1 (ha.ne_zero i)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A lattice whose nonzero vectors have norm at least `r` has determinant at least
`r ^ n μ(B) / 2 ^ n`. -/
theorem pow_mul_measureReal_le_covolume (hr : 0 ≤ r) (h : ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖) :
    r ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) ≤
      2 ^ finrank ℝ E * ZLattice.covolume L μ := by
  refine le_trans ?_ (ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L μ
    (K := unitBody E) neg_mem_unitBody)
  rw [coe_unitBody]
  gcongr
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hr) fun i _ => le_successiveMin_unitBody L h i

/-- A lattice whose nonzero vectors have norm at least `r` has a basis whose norms are bounded in
terms of `r` and the determinant. -/
theorem exists_basis_norm_le (hr : 0 < r) (h : ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, span ℤ (range b) = L ∧
      ∀ i, r ^ (finrank ℝ E - 1) * μ.real (closedBall (0 : E) 1) * ‖b i‖ ≤
        finrank ℝ E * 2 ^ finrank ℝ E * ZLattice.covolume L μ := by
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin L
    (zero_mem_interior_unitBody (E := E)) neg_mem_unitBody
  refine ⟨b.ofZLatticeBasis ℝ L, b.ofZLatticeBasis_span ℝ L, fun i => ?_⟩
  set s := ZLattice.successiveMin L (unitBody E)
  have hs0 : ∀ i, 0 ≤ s i := ZLattice.successiveMin_nonneg _ _
  have hn : ((i : ℕ) : ℝ) + 1 ≤ finrank ℝ E := by exact_mod_cast i.2
  have hm : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ finrank ℝ E := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact max_le (by linarith) (by linarith)
  have h1 : ‖b.ofZLatticeBasis ℝ L i‖ ≤ finrank ℝ E * s i := by
    rw [Basis.ofZLatticeBasis_apply]
    obtain ⟨y, hy, hyb⟩ := hb i
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    rw [← hyb]
    change ‖(max 1 ((((i : ℕ) : ℝ) + 1) / 2) * s i) • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (hs0 i))]
    calc _ ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) * s i * 1 := by
          have := hs0 i
          gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hm (hs0 i)
  have h2 : r ^ (finrank ℝ E - 1) * s i ≤ ∏ j, s j := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hs0 i)
    have hc : (Finset.univ.erase i).card = finrank ℝ E - 1 := by simp
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hr.le) fun j _ => le_successiveMin_unitBody L h j
  have h3 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L μ
    (K := unitBody E) neg_mem_unitBody
  rw [coe_unitBody] at h3
  have hB : 0 ≤ μ.real (closedBall (0 : E) 1) := measureReal_nonneg
  calc _ ≤ r ^ (finrank ℝ E - 1) * μ.real (closedBall (0 : E) 1) * (finrank ℝ E * s i) := by
        gcongr
    _ = finrank ℝ E * ((r ^ (finrank ℝ E - 1) * s i) * μ.real (closedBall (0 : E) 1)) := by ring
    _ ≤ finrank ℝ E * ((∏ j, s j) * μ.real (closedBall (0 : E) 1)) := by gcongr
    _ ≤ finrank ℝ E * (2 ^ finrank ℝ E * ZLattice.covolume L μ) := by gcongr
    _ = _ := by ring

end Minkowski

/-- **Mahler's compactness theorem.** Let `Λ 0, Λ 1, …` be lattices with determinants at most `M`
such that every nonzero vector of each of them has norm at least `r > 0`. Then a subsequence
converges to a lattice. -/
theorem exists_latticeTendsto_subseq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (Λ : ℕ → Submodule ℤ E) [∀ n, DiscreteTopology (Λ n)]
    [∀ n, IsZLattice ℝ (Λ n)] {r M : ℝ} (hr : 0 < r) (hΛ : ∀ n, ∀ x ∈ Λ n, x ≠ 0 → r ≤ ‖x‖)
    (hM : ∀ n, ZLattice.covolume (Λ n) μ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Λ' : Submodule ℤ E, LatticeTendsto (Λ ∘ φ) atTop Λ' := by
  choose b hb hbn using fun n => exists_basis_norm_le (Λ n) μ hr (hΛ n)
  have hB : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  set A := r ^ (finrank ℝ E - 1) * μ.real (closedBall (0 : E) 1) with hA
  have hA0 : 0 < A := by positivity
  set R := finrank ℝ E * 2 ^ finrank ℝ E * M / A
  have hR : ∀ n i, ‖b n i‖ ≤ R := fun n i => by
    rw [le_div_iff₀ hA0, mul_comm]
    exact (hbn n i).trans (by gcongr; exact hM n)
  obtain ⟨v, -, φ, hφ, hv⟩ := tendsto_subseq_of_bounded
    (s := pi univ fun _ : Fin (finrank ℝ E) => closedBall (0 : E) R)
    (Bornology.IsBounded.pi fun _ => isBounded_closedBall) (x := fun n => (b n : _ → E))
    fun n i _ => mem_closedBall_zero_iff.2 (hR n i)
  let b₀ := finBasis ℝ E
  have hd : Tendsto (fun n => |b₀.det (b (φ n))| * μ.real (ZSpan.fundamentalDomain b₀)) atTop
      (𝓝 (|b₀.det v| * μ.real (ZSpan.fundamentalDomain b₀))) :=
    (((continuous_basis_det b₀).abs.tendsto _).comp hv).mul_const _
  have hlow : r ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) ≤
      2 ^ finrank ℝ E * (|b₀.det v| * μ.real (ZSpan.fundamentalDomain b₀)) :=
    ge_of_tendsto' (hd.const_mul _) fun n => by
      rw [← covolume_span_eq μ (b (φ n)) b₀, hb]
      exact pow_mul_measureReal_le_covolume (Λ (φ n)) μ hr.le (hΛ _)
  have hdet : b₀.det v ≠ 0 := fun h0 => by
    rw [h0] at hlow
    have : 0 < r ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) := by positivity
    simp only [abs_zero, zero_mul, mul_zero] at hlow
    linarith
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b₀).2 (isUnit_iff_ne_zero.2 hdet)
  refine ⟨φ, hφ, _, b ∘ φ, Basis.mk hli hsp.ge, fun n => hb _, rfl, fun j => ?_⟩
  simpa using (tendsto_pi_nhds.1 hv j)

end TopComb.GeometryOfNumbers
