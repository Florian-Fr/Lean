module

public import TopComb.DenseRips.Signs
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Rectangular coordinate lattices

Rounding after a diagonal coordinate change shows that every point has distance
at most half the norm of the mesh vector from the lattice. In the sup norm a coordinate with largest
mesh separates path components below the sharp threshold.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve TopComb.VertexComponents Set
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {h : Fin n → ℝ}

/-- A translate of the product of the one-dimensional lattices of mesh hᵢ. -/
def rectangle (a : Space p n) (h : Fin n → ℝ) : Set (Space p n) :=
  {x | ∀ i, ∃ z : ℤ, x i = a i + h i * z}

theorem rectangle_locallyFinite (a : Space p n) (hh : ∀ i, 0 < h i) :
    LocallyFiniteSites (rectangle a h) := by
  let f : Space p n → Space p n :=
    fun x => WithLp.toLp p fun i => (x i - a i) / h i
  have hf : Continuous f := (PiLp.continuous_toLp p _).comp (continuous_pi fun _ => by fun_prop)
  have hi : Function.Injective f := by
    intro x y he
    apply PiLp.ext
    intro i
    have hh' := (hh i).ne'
    exact sub_left_injective ((div_left_inj₀ hh').mp (congrArg (fun z : Space p n => z i) he))
  intro C hc
  refine (((grid_locallyFinite p n) _ (hc.image hf)).preimage hi.injOn).subset ?_
  rintro x ⟨hx, hxa⟩
  refine ⟨mem_image_of_mem _ hx, fun i => ?_⟩
  obtain ⟨k, hk⟩ := hxa i
  refine ⟨k, ?_⟩
  change (x i - a i) / h i = _
  rw [hk, div_eq_iff (hh i).ne']
  ring

omit [Fact (1 ≤ p)] in
theorem rectangle_round (a x : Space p n) (hh : ∀ i, 0 < h i) :
    ∃ y ∈ rectangle a h, ∀ i, |x i - y i| ≤ h i / 2 := by
  let z := fun i => round ((x i - a i) / h i)
  let y := WithLp.toLp p (fun i => a i + h i * z i)
  refine ⟨y, fun i => ⟨z i, rfl⟩, fun i => ?_⟩
  have he : x i - y i = h i * ((x i - a i) / h i - z i) := by
    have hi := hh i
    change x i - (a i + h i * z i) = _
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (hh i)]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (hh i).le).trans_eq (by ring)

/-- **Lemma 24 of arXiv:2406.08664**, finite exponents. -/
theorem covers_rectangle (hp : p ≠ ∞) (a : Space p n) (hh : ∀ i, 0 < h i) :
    Covers (rectangle a h) ((∑ i, h i ^ p.toReal) ^ p.toReal⁻¹ / 2) := by
  intro x
  obtain ⟨y, hy, hd⟩ := rectangle_round a x hh
  have hq := zero_lt_one.trans_le (real_one_le hp)
  refine ⟨y, hy, ?_⟩
  have hs : 0 ≤ ∑ i, h i ^ p.toReal :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hh i).le _
  rw [← Real.rpow_le_rpow_iff dist_nonneg (by positivity) hq, dist_power hp,
    Real.div_rpow (by positivity) (by norm_num), Real.rpow_inv_rpow hs hq.ne',
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.div_rpow (hh i).le (by norm_num)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hd i) hq.le

/-- **Corollary 25 of arXiv:2406.08664**, finite exponents. -/
theorem rectangle_finite_p (hp : p ≠ ∞) (a : Space p n) (hh : ∀ i, 0 < h i) (r : ℝ) :
    ((∑ i, h i ^ p.toReal) ^ p.toReal⁻¹ / (2 * (1 - lpBound p.toReal n)) < r →
      ContractibleSpace (Poly (vietorisRipsLt (rectangle a h) r))) ∧
    ((∑ i, h i ^ p.toReal) ^ p.toReal⁻¹ / (2 * (1 - lpBound p.toReal n)) ≤ r →
      ContractibleSpace (Poly (vietorisRipsLe (rectangle a h) r))) := by
  have hd := covers_rectangle hp a hh
  rw [← div_div]
  exact ⟨fun hr => open_lp hp hd hr, fun hr =>
    closed_contractible hd (rectangle_locallyFinite a hh) ((div_le_div_of_nonneg_left
      hd.nonneg (sub_pos.mpr (lpBound_lt_one hp n)) (sub_le_sub_left (jung_lp hp n) _)).trans hr)⟩

variable [NeZero n]

/-- **Lemma 24 of arXiv:2406.08664**, sup norm. -/
theorem covers_rectangle_top (a : Space ∞ n) (hh : ∀ i, 0 < h i) :
    Covers (rectangle a h) ((⨆ i, h i) / 2) := by
  intro x
  obtain ⟨y, hy, hd⟩ := rectangle_round a x hh
  refine ⟨y, hy, ?_⟩
  rw [PiLp.dist_eq_iSup]
  exact ciSup_le fun i => (Real.dist_eq _ _).trans_le ((hd i).trans
    (div_le_div_of_nonneg_right (le_ciSup (finite_range h).bddAbove i) (by norm_num)))

private theorem coordinate_obstruction (a : Space ∞ n) (hh : ∀ i, 0 < h i)
    (K : AbstractSimplicialComplex (rectangle a h))
    (he : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, dist x y < ⨆ i, h i) :
    ¬ ContractibleSpace (Poly K.toPreAbstractSimplicialComplex) := by
  classical
  intro hc
  have := (realizationHomeomorph K).contractibleSpace
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := h)
  have hstep (x y : rectangle a h) (hxy : ({x,y} : Finset _) ∈ K) : x.val j = y.val j := by
    have ht := (PiLp.dist_apply_le x.val y.val j).trans_lt (he _ hxy x (by simp) y (by simp))
    obtain ⟨k, hk⟩ := x.property j
    obtain ⟨l, hl⟩ := y.property j
    rw [Real.dist_eq, ← hj, hk, hl,
      show a j + h j * (k:ℝ) - (a j + h j * (l:ℝ)) = h j * (k-l) by ring,
      abs_mul, abs_of_pos (hh j)] at ht
    have hz : |(k:ℝ) - l| < 1 := (mul_lt_mul_iff_right₀ (hh j)).mp (by simpa using ht)
    rw [← Int.cast_sub, ← Int.cast_abs] at hz
    have hkl : |k-l| < 1 := by exact_mod_cast hz
    rw [hk, hl, sub_eq_zero.mp (Int.abs_lt_one_iff.mp hkl)]
  let g : Components K → ℝ := Quot.lift (fun x => x.val j) hstep
  let x : rectangle a h := ⟨a, fun i => ⟨0, by simp⟩⟩
  let y : rectangle a h := ⟨WithLp.toLp ∞ (fun i => a i + h i), fun i => ⟨1, by simp⟩⟩
  have eq := component_of_joined K (PathConnectedSpace.joined (K.vertex x) (K.vertex y))
  rw [component_on_star K (vertex_mem_star K x), component_on_star K (vertex_mem_star K y)] at eq
  exact (lt_add_of_pos_right (a j) (hh j)).ne (congrArg g eq)

/-- **Corollary 25 of arXiv:2406.08664**, exact sup-norm thresholds. -/
theorem rectangle_top (a : Space ∞ n) (hh : ∀ i, 0 < h i) (r : ℝ) :
    (ContractibleSpace (Poly (vietorisRipsLt (rectangle a h) r)) ↔ (⨆ i, h i) < r) ∧
    (ContractibleSpace (Poly (vietorisRipsLe (rectangle a h) r)) ↔ (⨆ i, h i) ≤ r) := by
  have hd := covers_rectangle_top a hh
  have he : (⨆ i, h i) / 2 / (1 - jung (Space ∞ n)) = ⨆ i, h i := by
    rw [jung_top]
    ring
  constructor
  · refine ⟨fun hc => ?_, fun hr => open_contractible hd (he.trans_lt hr)⟩
    obtain ⟨z⟩ := (inferInstance : Nonempty (Poly (vietorisRipsLt (rectangle a h) r)))
    obtain ⟨x, hx⟩ := z.2.1
    have hr : 0 < r := by simpa using z.2.2 x hx x hx
    by_contra! hm
    exact coordinate_obstruction a hh (vietorisRipsLtComplex _ hr)
      (fun _ hs u hu v hv => (hs.2 u hu v hv).trans_le hm) hc
  · refine ⟨fun hc => ?_, fun hr => closed_contractible hd
      (rectangle_locallyFinite a hh) (he.trans_le hr)⟩
    obtain ⟨z⟩ := (inferInstance : Nonempty (Poly (vietorisRipsLe (rectangle a h) r)))
    obtain ⟨x, hx⟩ := z.2.1
    have hr : 0 ≤ r := by simpa using z.2.2 x hx x hx
    by_contra! hm
    exact coordinate_obstruction a hh (vietorisRipsLeComplex _ hr)
      (fun _ hs u hu v hv => (hs.2 u hu v hv).trans_lt hm) hc

end TopComb.DenseRips
