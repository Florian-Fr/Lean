module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Contracting
public import TopComb.Pseudolines.Faces
public import TopComb.Pseudolines.VerticalHomeomorphisms
public import TopComb.Pseudolines.WiringDiagrams

/-!
# Affine isomorphisms and homeomorphisms of the plane

Two arrangements of pseudolines are affinely isomorphic if and only if there is a homeomorphism of
the plane that maps the points above, on and below each pseudoline to the points above, on and below
the corresponding pseudoline.

If the crossings of the two arrangements have the same abscissas, there is a homeomorphism that
preserves all vertical lines. In general the abscissas `X i j` and `Y i j` of the crossings are
joined by the numbers `(1 - s) X i j + s Y i j`, `0 ≤ s ≤ 1`. They have the same order on every
triple, so they belong to wiring diagrams. For a small change of `s` the crossings are first moved
to their next positions by a homeomorphism `(x, y) ↦ (x + D (x, y), y)`, where `D` has a small
Lipschitz constant. It carries graphs to graphs. Then a homeomorphism that preserves vertical lines
is applied. As the interval is connected, all these wiring diagrams are equivalent.

## Main definitions

* `Pseudolines.TopologicallyEquivalent f g`: there is a homeomorphism of the plane that preserves
  the sign vectors of all points.

## Main results

* `Pseudolines.affinelyIsomorphic_iff_topologicallyEquivalent`: **affine isomorphism is topological
  equivalence**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology

namespace TopComb.Pseudolines

variable {ι : Type*} {f g : ι → ℝ → ℝ} {i j k : ι}

/-- **Topological equivalence**: there is a homeomorphism of the plane that maps the points above,
on and below the pseudoline `f i` to the points above, on and below `g i`, for every `i`. -/
def TopologicallyEquivalent (f g : ι → ℝ → ℝ) : Prop :=
  ∃ φ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ p, signVector g (φ p) = signVector f p

namespace TopologicallyEquivalent

theorem symm (h : TopologicallyEquivalent f g) : TopologicallyEquivalent g f := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, fun p => by rw [← hφ, φ.apply_symm_apply]⟩

theorem trans {l : ι → ℝ → ℝ} (h : TopologicallyEquivalent f g) (h' : TopologicallyEquivalent g l) :
    TopologicallyEquivalent f l := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun p => (hψ _).trans (hφ p)⟩

/-- The homeomorphism maps each pseudoline onto the corresponding one. -/
theorem exists_image_eq (h : TopologicallyEquivalent f g) :
    ∃ φ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ i, φ '' {p | p.2 = f i p.1} = {p | p.2 = g i p.1} := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun i => ?_⟩
  have h1 : ∀ p : ℝ × ℝ, (φ p).2 = g i (φ p).1 ↔ p.2 = f i p.1 := fun p => by
    rw [← signVector_eq_zero_iff, ← signVector_eq_zero_iff, hφ]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h1 p).2 hp
  · intro hq
    exact ⟨φ.symm q, (h1 _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply q⟩

end TopologicallyEquivalent

section LinearOrder

variable [LinearOrder ι]

/-- The sign of a triple `i < j < k` is, up to the sign, the side of the pseudoline `k` on which the
crossing of `i` and `j` lies. -/
theorem tripleSign_eq_neg_signVector (hf : IsPseudolineArrangement f) (hik : i < k) :
    tripleSign f i j k = -signVector f (crossing f i j, f i (crossing f i j)) k := by
  rcases lt_trichotomy (crossing f i j) (crossing f i k) with h | h | h
  · rw [tripleSign, sign_pos (sub_pos.2 h), signVector_eq_neg_one_iff.2 ((hf.lt_iff hik).2 h),
      neg_neg]
  · rw [tripleSign, h, sub_self, sign_zero, signVector_eq_zero_iff.2 (hf.apply_crossing hik),
      neg_zero]
  · rw [tripleSign, sign_neg (sub_neg.2 h), signVector_eq_one_iff.2 ((hf.gt_iff hik).2 h)]

/-- Topologically equivalent arrangements are affinely isomorphic. -/
theorem TopologicallyEquivalent.affinelyIsomorphic (h : TopologicallyEquivalent f g)
    (hf : IsPseudolineArrangement f) (hg : IsPseudolineArrangement g) : AffinelyIsomorphic f g := by
  obtain ⟨φ, hφ⟩ := h
  refine (affinelyIsomorphic_iff_tripleSign hf hg).2 fun i j k hij hjk => ?_
  rw [tripleSign_eq_neg_signVector hf (hij.trans hjk),
    tripleSign_eq_neg_signVector hg (hij.trans hjk), ← hφ]
  set q := φ (crossing f i j, f i (crossing f i j))
  have h1 : q.2 = g i q.1 := by
    rw [← signVector_eq_zero_iff, hφ, signVector_eq_zero_iff]
  have h2 : q.2 = g j q.1 := by
    rw [← signVector_eq_zero_iff, hφ, signVector_eq_zero_iff]
    exact hf.apply_crossing hij
  have h3 : q.1 = crossing g i j := (hg.eq_iff_of_lt hij).1 (h1.symm.trans h2)
  rw [← h3, ← h1]

/-- If the crossings have the same abscissas, there is a homeomorphism that preserves the vertical
lines. -/
theorem topologicallyEquivalent_of_crossing_eq [Finite ι] (hf : IsPseudolineArrangement f)
    (hg : IsPseudolineArrangement g) (h : ∀ i j, i < j → crossing f i j = crossing g i j) :
    TopologicallyEquivalent f g := by
  obtain ⟨φ, -, h2⟩ := exists_homeomorph_over_of_lt_iff hf.continuous hg.continuous
    fun x i j => by
      rcases lt_trichotomy i j with h1 | rfl | h1
      · rw [hf.lt_iff h1, hg.lt_iff h1, h i j h1]
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · rw [hf.gt_iff h1, hg.gt_iff h1, h j i h1]
  exact ⟨φ, fun p => funext fun i => h2 p i⟩

/-! ### Small horizontal displacements -/

/-- The sum of the identity and a function with Lipschitz constant `1 / 2` is an increasing
bijection of the real line. -/
private theorem strictMono_and_surjective {h : ℝ → ℝ} (hh : ∀ x y, |h x - h y| ≤ 1 / 2 * |x - y|) :
    (StrictMono fun x => x + h x) ∧ Surjective fun x => x + h x := by
  constructor
  · intro x y hxy
    have h1 := (abs_le.1 (hh x y)).2
    rw [abs_of_neg (sub_neg.2 hxy)] at h1
    dsimp only
    linarith
  · intro z
    have h1 : ContractingWith (1 / 2) fun x => z - h x := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
      exact_mod_cast hh x y
    obtain ⟨x, hx⟩ : ∃ x, z - h x = x := ⟨_, h1.fixedPoint_isFixedPt.eq⟩
    exact ⟨x, by dsimp only; linarith⟩

/-- **Moving the crossings.** Let `D` have a small Lipschitz constant. The homeomorphism
`(x, y) ↦ (x + D (x, y), y)` maps the arrangement `f` to an arrangement whose crossings have the
abscissas `X i j + D v`, where `v` is the crossing of `i` and `j`. -/
private theorem exists_displaced {L : ℝ} (hL : 1 ≤ L) (hf : IsPseudolineArrangement f)
    (hfL : ∀ i x y, |f i x - f i y| ≤ L * |x - y|) {D : ℝ × ℝ → ℝ}
    (hD : ∀ p q, |D p - D q| ≤ 1 / (2 * L) * max |p.1 - q.1| |p.2 - q.2|) :
    ∃ g : ι → ℝ → ℝ, IsPseudolineArrangement g ∧ TopologicallyEquivalent f g ∧ ∀ i j, i < j →
      crossing g i j = crossing f i j + D (crossing f i j, f i (crossing f i j)) := by
  have hL0 : 0 < 2 * L := by linarith
  have hL1 : 1 / (2 * L) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hL2 : 1 / (2 * L) * L = 1 / 2 := by field_simp
  have hDc : Continuous D := by
    refine (LipschitzWith.of_dist_le_mul (K := (1 / (2 * L)).toNNReal) fun p q => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
    exact hD p q
  -- the homeomorphism
  have h1 := fun y => strictMono_and_surjective (h := fun x => D (x, y)) fun x x' => by
    refine (hD _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_strictMono (s := fun y x => x + D (x, y))
    (by fun_prop) (fun y => (h1 y).1) fun y => (h1 y).2
  let T : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    ((Homeomorph.prodComm ℝ ℝ).trans ψ).trans (Homeomorph.prodComm ℝ ℝ)
  have hT : ∀ p, T p = (p.1 + D p, p.2) := fun p => by
    change (ψ (p.2, p.1)).swap = _
    rw [hψ]
    rfl
  -- the reparametrization of the graphs
  have h2 := fun i => strictMono_and_surjective (h := fun x => D (x, f i x)) fun x x' => by
    refine (hD _ _).trans ?_
    rw [← hL2, mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (hfL i x x')) (by positivity)
    exact le_mul_of_one_le_left (abs_nonneg _) hL
  let u : ι → ℝ ≃o ℝ := fun i => (h2 i).1.orderIsoOfSurjective _ (h2 i).2
  have hu : ∀ i x, u i x = x + D (x, f i x) := fun _ _ => rfl
  let g : ι → ℝ → ℝ := fun i z => f i ((u i).symm z)
  have hgu : ∀ i x, g i (u i x) = f i x := fun i x => by
    simp only [g, OrderIso.symm_apply_apply]
  have hgT : ∀ i x, T (x, f i x) = (u i x, g i (u i x)) := fun i x => by rw [hT, hgu, hu]
  have hsign : ∀ p, signVector g (T p) = signVector f p := by
    intro p
    funext i
    -- the point `x` of the graph `f i` that is mapped to the vertical line of `T p`
    obtain ⟨x, hx⟩ := (u i).surjective (T p).1
    have h3 : g i (T p).1 = f i x := by rw [← hx, hgu]
    have h4 : x - p.1 = D p - D (x, f i x) := by
      rw [hu, hT] at hx
      dsimp only at hx
      linarith
    have h5 : |x - p.1| ≤ 1 / (2 * L) * max |x - p.1| |f i x - p.2| := by
      have h6 := hD p (x, f i x)
      rw [← h4, abs_sub_comm p.1, abs_sub_comm p.2] at h6
      exact h6
    have h6 : (T p).2 = p.2 := by rw [hT]
    have key : ∀ y, |f i x - y| ≤ L * |x - p.1| → y = p.2 → x = p.1 := by
      rintro y hy rfl
      have h7 : 1 / (2 * L) * max |x - p.1| |f i x - p.2| ≤ 1 / 2 * |x - p.1| := by
        rw [← hL2, mul_assoc]
        refine mul_le_mul_of_nonneg_left (max_le ?_ hy) (by positivity)
        exact le_mul_of_one_le_left (abs_nonneg _) hL
      have h8 : |x - p.1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 h8)
    have h9 := abs_le.1 (hfL i x p.1)
    rcases lt_trichotomy p.2 (f i p.1) with h | h | h
    · rw [signVector_eq_neg_one_iff.2 h, signVector_eq_neg_one_iff, h3, h6]
      by_contra h7
      have h8 := key p.2 (abs_le.2 ⟨by linarith, by linarith [abs_nonneg (x - p.1)]⟩) rfl
      exact h7 (h8 ▸ h)
    · rw [signVector_eq_zero_iff.2 h, signVector_eq_zero_iff, h3, h6]
      have h8 := key p.2 (h ▸ hfL i x p.1) rfl
      rw [h8, h]
    · rw [signVector_eq_one_iff.2 h, signVector_eq_one_iff, h3, h6]
      by_contra h7
      have h8 := key p.2 (abs_le.2 ⟨by linarith [abs_nonneg (x - p.1)], by linarith⟩) rfl
      exact h7 (h8 ▸ h)
  -- comparison of two pseudolines
  have hcmp : ∀ i j x, SignType.sign (g i (u i x) - g j (u i x)) =
      SignType.sign (f i x - f j x) := fun i j x => by
    have h3 := congrFun (hsign (x, f i x)) j
    rw [hgT] at h3
    exact h3
  have hcross : ∀ i j, i < j →
      g i (u i (crossing f i j)) = g j (u i (crossing f i j)) ∧
        (∀ z < u i (crossing f i j), g i z < g j z) ∧
        ∀ z, u i (crossing f i j) < z → g j z < g i z := by
    intro i j hij
    refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := hcmp i j (crossing f i j)
      rw [sub_eq_zero.2 (hf.apply_crossing hij), sign_zero, sign_eq_zero_iff] at h3
      exact sub_eq_zero.1 h3
    · obtain ⟨x, rfl⟩ := (u i).surjective z
      have h3 := hcmp i j x
      rw [sign_neg (sub_neg.2 (hf.lt_of_lt hij ((u i).lt_iff_lt.1 hz))), sign_eq_neg_one_iff] at h3
      exact sub_neg.1 h3
    · obtain ⟨x, rfl⟩ := (u i).surjective z
      have h3 := hcmp i j x
      rw [sign_pos (sub_pos.2 (hf.lt_of_gt hij ((u i).lt_iff_lt.1 hz))), sign_eq_one_iff] at h3
      exact sub_pos.1 h3
  refine ⟨g, ⟨fun i => (hf.continuous i).comp (u i).symm.continuous, fun i j hij =>
    ⟨_, hcross i j hij⟩⟩, ⟨T, hsign⟩, fun i j hij => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hcross i j hij
  exact (crossing_eq h3 h4 h5).trans (hu i _)

variable [Fintype ι]

/-- For an arrangement with Lipschitz functions all small changes of the abscissas that keep common
points of several pseudolines together give a topologically equivalent arrangement. -/
private theorem exists_equivalent_of_near {L : ℝ} (hL : 1 ≤ L) (hf : IsPseudolineArrangement f)
    (hfL : ∀ i x y, |f i x - f i y| ≤ L * |x - y|) :
    ∃ δ > 0, ∀ Z : ι → ι → ℝ, (∀ i j, i < j → |Z i j - crossing f i j| ≤ δ) →
      (∀ i j k l, i < j → k < l → crossing f i j = crossing f k l →
        f i (crossing f i j) = f k (crossing f k l) → Z i j = Z k l) →
      ∃ g : ι → ℝ → ℝ, IsPseudolineArrangement g ∧ TopologicallyEquivalent f g ∧
        ∀ i j, i < j → crossing g i j = Z i j := by
  let v : {p : ι × ι // p.1 < p.2} → ℝ × ℝ := fun p =>
    (crossing f p.1.1 p.1.2, f p.1.1 (crossing f p.1.1 p.1.2))
  obtain ⟨d, hd, hdv⟩ := exists_pos_forall_le
    fun p : {p : ι × ι // p.1 < p.2} × {p : ι × ι // p.1 < p.2} => dist (v p.1) (v p.2)
  have hL0 : 0 < 2 * L := by linarith
  refine ⟨1 / (2 * L) * d / 2, by positivity, fun Z hZ hZ' => ?_⟩
  -- the displacement, first at the crossings
  let D₀ : ℝ × ℝ → ℝ := fun q =>
    if h : ∃ p, v p = q then Z h.choose.1.1 h.choose.1.2 - q.1 else 0
  have hD₀ : ∀ p, D₀ (v p) = Z p.1.1 p.1.2 - (v p).1 := fun p => by
    have h : ∃ p', v p' = v p := ⟨p, rfl⟩
    have h1 := Prod.ext_iff.1 h.choose_spec
    simp only [D₀, dite_eq_left h]
    rw [hZ' _ _ _ _ h.choose.2 p.2 h1.1 h1.2]
  have hlip : LipschitzOnWith (1 / (2 * L)).toNNReal D₀ (range v) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    rcases eq_or_ne (v p) (v q) with h | h
    · rw [h, dist_self, dist_self, mul_zero]
    · have h1 : d ≤ dist (v p) (v q) := hdv (p, q) (dist_pos.2 h)
      have h2 : 1 / (2 * L) * d ≤ 1 / (2 * L) * dist (v p) (v q) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 := abs_le.1 (hZ _ _ p.2)
      have h4 := abs_le.1 (hZ _ _ q.2)
      refine le_trans ?_ h2
      rw [Real.dist_eq, hD₀, hD₀, abs_le]
      constructor <;> simp only [v] <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨D, hD, hDD⟩ := hlip.extend_real
  obtain ⟨g, hg, hfg, hc⟩ := exists_displaced hL hf hfL (D := D) fun p q => by
    have h := hD.dist_le_mul p q
    rwa [Real.coe_toNNReal _ (by positivity), Prod.dist_eq] at h
  refine ⟨g, hg, hfg, fun i j hij => ?_⟩
  have h1 : D (crossing f i j, f i (crossing f i j)) = Z i j - crossing f i j :=
    (hDD ⟨⟨(i, j), hij⟩, rfl⟩).symm.trans (hD₀ ⟨(i, j), hij⟩)
  rw [hc i j hij, h1]
  ring

/-! ### Lipschitz constants of wiring diagrams -/

private theorem abs_ramp_sub_le {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    |ramp ε s - ramp ε t| ≤ 1 / (2 * ε) * |s - t| := by
  unfold ramp
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), add_sub_add_right_eq_sub, ← sub_div, abs_div,
    abs_of_pos (show 0 < 2 * ε by linarith), div_eq_inv_mul, one_div]

private theorem abs_wiringDiagram_sub_le (X : ι → ι → ℝ) {ε : ℝ} (hε : 0 < ε) (i : ι) (x y : ℝ) :
    |wiringDiagram X ε i x - wiringDiagram X ε i y| ≤
      (1 + Fintype.card ι * (1 / (2 * ε))) * |x - y| := by
  have h1 : ∀ j, |wiringTerm X ε i j x - wiringTerm X ε i j y| ≤ 1 / (2 * ε) * |x - y| := by
    intro j
    have h2 := abs_ramp_sub_le hε (x - X i j) (y - X i j)
    rw [sub_sub_sub_cancel_right] at h2
    rcases lt_trichotomy j i with h | rfl | h
    · rw [wiringTerm_of_lt h, wiringTerm_of_lt h, sub_sub_sub_cancel_left, abs_sub_comm]
      exact h2
    · rw [wiringTerm_self, wiringTerm_self, sub_self, abs_zero]
      positivity
    · rwa [wiringTerm_of_gt h, wiringTerm_of_gt h]
  rw [wiringDiagram, wiringDiagram, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    h1 j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul, add_mul, one_mul, mul_assoc]
  exact le_add_of_nonneg_left (abs_nonneg _)

/-! ### The theorem -/

private theorem convex_gap {u v u' v' ε s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : u + ε ≤ v)
    (h' : u' + ε ≤ v') : (1 - s) * u + s * u' + ε ≤ (1 - s) * v + s * v' := by
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs.2)
  have h2 := mul_le_mul_of_nonneg_left h' hs.1
  linarith

/-- **Affinely isomorphic arrangements are topologically equivalent**: there is a homeomorphism of
the plane that maps every pseudoline onto the corresponding one and preserves its two sides. -/
theorem AffinelyIsomorphic.topologicallyEquivalent (h : AffinelyIsomorphic f g)
    (hf : IsPseudolineArrangement f) (hg : IsPseudolineArrangement g) :
    TopologicallyEquivalent f g := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_forall_le fun p : ((ι × ι) × ι × ι) ⊕ ((ι × ι) × ι × ι) =>
    p.elim (fun p => crossing f p.1.1 p.1.2 - crossing f p.2.1 p.2.2)
      fun p => crossing g p.1.1 p.1.2 - crossing g p.2.1 p.2.2
  have hgf : ∀ a b c d, crossing f a b < crossing f c d → crossing f a b + δ ≤ crossing f c d :=
    fun a b c d h1 => by
      have := hgap (.inl ((c, d), a, b)) (sub_pos.2 h1)
      simp only [Sum.elim_inl] at this
      linarith
  have hgg : ∀ a b c d, crossing g a b < crossing g c d → crossing g a b + δ ≤ crossing g c d :=
    fun a b c d h1 => by
      have := hgap (.inr ((c, d), a, b)) (sub_pos.2 h1)
      simp only [Sum.elim_inr] at this
      linarith
  -- the interpolated abscissas
  let X : ℝ → ι → ι → ℝ := fun s i j => (1 - s) * crossing f i j + s * crossing g i j
  have hsymm : ∀ s i j, X s i j = X s j i := fun s i j => by
    simp only [X, crossing_comm f i j, crossing_comm g i j]
  have hpat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j k, i < j → j < k →
      (crossing f i j < crossing f i k ∧ X s i j + δ ≤ X s i k ∧ X s i k + δ ≤ X s j k) ∨
        (crossing f i j = crossing f i k ∧ crossing g i j = crossing g i k ∧
          X s i j = X s i k ∧ X s i k = X s j k) ∨
        (crossing f i k < crossing f i j ∧ X s i k + δ ≤ X s i j ∧ X s j k + δ ≤ X s i k) := by
    intro s hs i j k hij hjk
    have h1 := (affinelyIsomorphic_iff_tripleSign hf hg).1 h i j k hij hjk
    rw [tripleSign, tripleSign] at h1
    rcases hf.isCrossingPattern i j k hij hjk with h2 | h2 | h2 <;>
      rcases hg.isCrossingPattern i j k hij hjk with h3 | h3 | h3
    · exact .inl ⟨h2.1, convex_gap hs (hgf _ _ _ _ h2.1) (hgg _ _ _ _ h3.1),
        convex_gap hs (hgf _ _ _ _ h2.2) (hgg _ _ _ _ h3.2)⟩
    · rw [sign_pos (sub_pos.2 h2.1), sub_eq_zero.2 h3.1.symm, sign_zero] at h1
      exact absurd h1 (by decide)
    · rw [sign_pos (sub_pos.2 h2.1), sign_neg (sub_neg.2 h3.1)] at h1
      exact absurd h1 (by decide)
    · rw [sub_eq_zero.2 h2.1.symm, sign_zero, sign_pos (sub_pos.2 h3.1)] at h1
      exact absurd h1 (by decide)
    · exact .inr (.inl ⟨h2.1, h3.1, by simp only [X, h2.1, h3.1], by simp only [X, h2.2, h3.2]⟩)
    · rw [sub_eq_zero.2 h2.1.symm, sign_zero, sign_neg (sub_neg.2 h3.1)] at h1
      exact absurd h1 (by decide)
    · rw [sign_neg (sub_neg.2 h2.1), sign_pos (sub_pos.2 h3.1)] at h1
      exact absurd h1 (by decide)
    · rw [sign_neg (sub_neg.2 h2.1), sub_eq_zero.2 h3.1.symm, sign_zero] at h1
      exact absurd h1 (by decide)
    · exact .inr (.inr ⟨h2.1, convex_gap hs (hgf _ _ _ _ h2.1) (hgg _ _ _ _ h3.1),
        convex_gap hs (hgf _ _ _ _ h2.2) (hgg _ _ _ _ h3.2)⟩)
  have hX : ∀ s ∈ Icc (0 : ℝ) 1, IsCrossingPattern (X s) := fun s hs i j k hij hjk => by
    rcases hpat s hs i j k hij hjk with h1 | h1 | h1
    · exact .inl ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩
    · exact .inr (.inl h1.2.2)
    · exact .inr (.inr ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩)
  have hXgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j k, i < j → j < k →
      (X s i j ≠ X s i k → 2 * (δ / 2) ≤ |X s i k - X s i j|) ∧
        (X s i k ≠ X s j k → 2 * (δ / 2) ≤ |X s j k - X s i k|) := by
    intro s hs i j k hij hjk
    rw [mul_div_cancel₀ _ two_ne_zero]
    rcases hpat s hs i j k hij hjk with h1 | h1 | h1
    · exact ⟨fun _ => le_abs.2 (.inl (by linarith [h1.2.1])),
        fun _ => le_abs.2 (.inl (by linarith [h1.2.2]))⟩
    · exact ⟨fun h2 => absurd h1.2.2.1 h2, fun h2 => absurd h1.2.2.2 h2⟩
    · exact ⟨fun _ => le_abs.2 (.inr (by linarith [h1.2.1])),
        fun _ => le_abs.2 (.inr (by linarith [h1.2.2]))⟩
  have hε := half_pos hδ
  let W : ℝ → ι → ℝ → ℝ := fun s => wiringDiagram (X s) (δ / 2)
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, IsPseudolineArrangement (W s) := fun s hs =>
    isPseudolineArrangement_wiringDiagram hε (hsymm s) (hX s hs) (hXgap s hs)
  have hWc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → crossing (W s) i j = X s i j :=
    fun s hs i j hij => crossing_wiringDiagram hε (hsymm s) (hX s hs) (hXgap s hs) hij
  have hWf : ∀ s ∈ Icc (0 : ℝ) 1, AffinelyIsomorphic (W s) f := by
    intro s hs
    refine (affinelyIsomorphic_iff_tripleSign (hW s hs) hf).2 fun i j k hij hjk => ?_
    rw [tripleSign, tripleSign, hWc s hs i j hij.ne, hWc s hs i k (hij.trans hjk).ne]
    rcases hpat s hs i j k hij hjk with h1 | h1 | h1
    · rw [sign_pos (sub_pos.2 h1.1), sign_pos (by linarith [h1.2.1])]
    · rw [sub_eq_zero.2 h1.1.symm, sub_eq_zero.2 h1.2.2.1.symm]
    · rw [sign_neg (sub_neg.2 h1.1), sign_neg (by linarith [h1.2.1])]
  -- common points stay common points
  have hcommon : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j k, j ≠ i → k ≠ i →
      crossing (W s) i j = crossing (W s) i k → ∀ t, X t i j = X t i k := by
    intro s hs i j k hj hk h1 t
    have h2 : ∀ l : ι → ℝ → ℝ, AffinelyIsomorphic (W s) l → crossing l i j = crossing l i k :=
      fun l hl => le_antisymm ((affinelyIsomorphic_iff.1 hl i j k hj hk).1 h1.le)
        ((affinelyIsomorphic_iff.1 hl i k j hk hj).1 h1.ge)
    simp only [X, h2 f (hWf s hs), h2 g ((hWf s hs).trans h)]
  have hcommon' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j k l, i < j → k < l →
      crossing (W s) i j = crossing (W s) k l →
      W s i (crossing (W s) i j) = W s k (crossing (W s) k l) → ∀ t, X t i j = X t k l := by
    intro s hs i j k l hij hkl h1 h2 t
    rcases eq_or_ne i k with rfl | hik
    · exact hcommon s hs i j l hij.ne' hkl.ne' h1 t
    · have h3 : crossing (W s) i j = crossing (W s) i k := by
        refine ((hW s hs).eq_iff hik).1 ?_
        rw [h2, h1]
      rw [hcommon s hs i j k hij.ne' hik.symm h3 t, hsymm t i k]
      exact hcommon s hs k i l hik hkl.ne' (by rw [crossing_comm, ← h3, h1]) t
  -- the wiring diagrams for all `s` are equivalent
  have hall : TopologicallyEquivalent (W 0) (W 1) := by
    refine isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1)
      (fun s t => TopologicallyEquivalent (W s) (W t)) (fun s hs => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    obtain ⟨η, hη, hnear⟩ := exists_equivalent_of_near
      (show (1 : ℝ) ≤ 1 + Fintype.card ι * (1 / (2 * (δ / 2))) from
        le_add_of_nonneg_right (by positivity)) (hW s hs)
      (abs_wiringDiagram_sub_le (X s) hε)
    have h1 : ∀ᶠ t in 𝓝 s, ∀ i j, |X t i j - X s i j| ≤ η := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have h2 : Continuous fun t => |X t i j - X s i j| := by
        simp only [X]
        fun_prop
      have h3 : |X s i j - X s i j| < η := by rwa [sub_self, abs_zero]
      exact (h2.continuousAt.eventually_lt continuousAt_const h3).mono fun t ht => ht.le
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht'
    obtain ⟨l, hl, hWl, hlc⟩ := hnear (X t) (fun i j hij => by
      rw [hWc s hs i j hij.ne]
      exact ht i j) fun i j k l hij hkl h3 h4 => hcommon' s hs i j k l hij hkl h3 h4 t
    exact hWl.trans (topologicallyEquivalent_of_crossing_eq hl (hW t ht') fun i j hij => by
      rw [hlc i j hij, hWc t ht' i j hij.ne])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine (topologicallyEquivalent_of_crossing_eq hf (hW 0 h0) fun i j hij => ?_).trans
    (hall.trans (topologicallyEquivalent_of_crossing_eq (hW 1 h1) hg fun i j hij => ?_))
  · rw [hWc 0 h0 i j hij.ne]
    simp only [X]
    ring
  · rw [hWc 1 h1 i j hij.ne]
    simp only [X]
    ring

/-- **Affine isomorphism is topological equivalence**: two arrangements of pseudolines are affinely
isomorphic if and only if there is a homeomorphism of the plane that maps the points above, on and
below each pseudoline to the points above, on and below the corresponding pseudoline. -/
theorem affinelyIsomorphic_iff_topologicallyEquivalent (hf : IsPseudolineArrangement f)
    (hg : IsPseudolineArrangement g) : AffinelyIsomorphic f g ↔ TopologicallyEquivalent f g :=
  ⟨fun h => h.topologicallyEquivalent hf hg, fun h => h.affinelyIsomorphic hf hg⟩

end LinearOrder

end TopComb.Pseudolines
