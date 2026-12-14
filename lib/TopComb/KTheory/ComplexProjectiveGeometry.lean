module

public import TopComb.KTheory.LineBundles
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# The tautological line bundle on the charts of `ℂPᵏ`, and the cells of `ℂPᵏ`

The tautological line bundle `H` on `ℂPᵏ` is trivial on each standard affine chart
`U_i = {z_i ≠ 0}` (`TauCeti.ComplexProjectiveSpace.affineOpen`): the unit vector
`s_i([z]) = (z̄_i / |z_i|) z` does not depend on the unit representative `z` and spans the line
`[z]`, so `H = s_i s_iᴴ` on `U_i`. The closed sets `C_i = {|z_i| ≥ |z_j| for all j}` lie in
`U_i` and cover `ℂPᵏ`; hence `y = [H] − 1` restricts to zero on each of the `k + 1` closed sets
of a cover, which gives `y^{k+1} = 0` in `K(ℂPᵏ)` (Atiyah, *K-Theory*, §2.7; Hatcher,
*Vector Bundles and K-Theory*, §2.2).

* `TopComb.KTheory.cpCoordNorm k i`: the continuous function `[z] ↦ |z_i|` on `ℂPᵏ`;
* `TopComb.KTheory.cpChartClosed k i`: the closed set `C_i = {|z_i| ≥ |z_j| ∀ j}`
  (`isClosed_cpChartClosed`, `iUnion_cpChartClosed`, `cpChartClosed_subset_affineOpen`);
* `TopComb.KTheory.cpChartSection k i`: the unit section `s_i` of `H` over `U_i`
  (`continuousOn_cpChartSection`, `cpChartSection_dotProduct`, `rankOne_cpChartSection`);
* `TopComb.KTheory.cpLine_comp_affineOpen`: on `U_i`, `H` is the rank-one family of the
  continuous unit vectors `s_i`, trivialized by the column partial isometries `unitCol s_i`.

The decomposition of `ℂP^{k+1}` into a cell and a disc bundle over `ℂPᵏ` (Atiyah, *K-Theory*,
§2.7; Hatcher, *Vector Bundles and K-Theory*, §2.2): with `z_{k+1}` the last homogeneous
coordinate, `ℂP^{k+1}` is the union of the closed sets `{|z_{k+1}|² ≥ 1/2}` and
`{|z_{k+1}|² ≤ 1/2}`, which meet in `{|z_{k+1}|² = 1/2}`.

* `TopComb.KTheory.cpCapHomeomorph k`: the closed unit ball of `ℂ^{k+1}` is homeomorphic to the
  cap `cpCap k = {|z_{k+1}|² ≥ 1/2}`, through `w ↦ [w : 1]`; its boundary sphere goes to the
  intersection with the tube (`cpCapHomeomorph_mem_cpTube_iff`); the cap is contractible;
* `TopComb.KTheory.cpTubeHomeomorph k`: the disc bundle `D(H)` of the tautological line bundle on
  `ℂPᵏ` is homeomorphic to the tube `cpTube k = {|z_{k+1}|² ≤ 1/2}`, through
  `([w], v) ↦ [w : ⟨w, v⟩‾]`; the zero section goes to the hyperplane `[w] ↦ [w : 0]`
  (`cpHyperplane`, `cpTubeHomeomorph_zeroSection`), and the sphere bundle `S(H)` to the
  intersection with the cap (`cpTubeHomeomorph_mem_cpCap_iff`);
* `TopComb.KTheory.cpHyperplanePartialIsometry`: `H` on `ℂP^{k+1}` restricts to `H` on the
  hyperplane `ℂPᵏ`, through the partial isometries `(w, 0) wᴴ`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Metric WithLp TauCeti.ComplexProjectiveSpace

theorem norm_unit_mul (c : sphere (0 : ℂ) 1) (a : ℂ) : ‖(c : ℂ) * a‖ = ‖a‖ := by
  rw [norm_mul, norm_eq_of_mem_sphere c, one_mul]

/-- The norm `|z_i|` of the `i`th homogeneous coordinate of a unit representative. -/
def cpCoordNorm (k : ℕ) (i : Fin (k + 1)) : C(TauCeti.ComplexProjectiveSpace k, ℝ) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift k (fun z => ‖ofLp z.1 i‖) fun c z =>
      norm_unit_mul c (ofLp z.1 i),
    continuous_cpLift _ (continuous_norm.comp ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))⟩

theorem cpCoordNorm_mk (k : ℕ) (i : Fin (k + 1))
    (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpCoordNorm k i (mk k z) = ‖ofLp z.1 i‖ :=
  TauCeti.ComplexProjectiveSpace.lift_mk k _ _ z

/-- The closed chart `C_i = {[z] : |z_i| ≥ |z_j| for all j}`. -/
def cpChartClosed (k : ℕ) (i : Fin (k + 1)) : Set (TauCeti.ComplexProjectiveSpace k) :=
  {x | ∀ j, cpCoordNorm k j x ≤ cpCoordNorm k i x}

theorem isClosed_cpChartClosed (k : ℕ) (i : Fin (k + 1)) : IsClosed (cpChartClosed k i) := by
  simp only [cpChartClosed, Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (cpCoordNorm k j).continuous
    (cpCoordNorm k i).continuous

theorem iUnion_cpChartClosed (k : ℕ) : ⋃ i, cpChartClosed k i = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => cpCoordNorm k j x)
    Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

theorem cpChartClosed_subset_affineOpen (k : ℕ) (i : Fin (k + 1)) :
    cpChartClosed k i ⊆ affineOpen i := by
  intro x hx
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  rw [mk_mem_affineOpen_iff]
  intro hzi
  apply ne_zero_of_mem_unit_sphere z
  have hz0 : ofLp z.1 = 0 := by
    funext j
    have := hx j
    rw [cpCoordNorm_mk, cpCoordNorm_mk] at this
    have hzi' : ofLp z.1 i = 0 := hzi
    rw [hzi', norm_zero] at this
    exact norm_le_zero_iff.1 this
  rw [← toLp_ofLp 2 z.1, hz0]
  simp

/-- The unit vector `(z̄_i / |z_i|) z`, which does not depend on the unit representative. -/
def chartVec {k : ℕ} (i : Fin (k + 1)) (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    Fin (k + 1) → ℂ :=
  (star (ofLp z.1 i) / (‖ofLp z.1 i‖ : ℂ)) • ofLp z.1

theorem chartVec_smul {k : ℕ} (i : Fin (k + 1)) (c : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) : chartVec i (c • z) = chartVec i z := by
  have hc : star (c : ℂ) * c = 1 := by rw [mul_comm]; exact unit_mul_star c
  change (star ((c : ℂ) * ofLp z.1 i) / (‖(c : ℂ) * ofLp z.1 i‖ : ℂ)) • ((c : ℂ) • ofLp z.1) = _
  rw [norm_unit_mul, smul_smul, chartVec, star_mul', div_mul_eq_mul_div,
    mul_comm (star (c : ℂ)) (star (ofLp z.1 i)), mul_assoc, hc, mul_one]

/-- The unit section `s_i` of `H` over the chart `U_i` (zero outside `U_i`). -/
def cpChartSection (k : ℕ) (i : Fin (k + 1)) : TauCeti.ComplexProjectiveSpace k → Fin (k + 1) → ℂ :=
  TauCeti.ComplexProjectiveSpace.lift k (chartVec i) (chartVec_smul i)

theorem cpChartSection_mk (k : ℕ) (i : Fin (k + 1))
    (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpChartSection k i (mk k z) = chartVec i z :=
  TauCeti.ComplexProjectiveSpace.lift_mk k _ _ z

theorem continuousOn_cpChartSection (k : ℕ) (i : Fin (k + 1)) :
    ContinuousOn (cpChartSection k i) (affineOpen i) := by
  intro x hx
  obtain ⟨z, rfl⟩ := mk_surjective k x
  have hzi : ofLp z.1 i ≠ 0 := (mk_mem_affineOpen_iff i z).1 hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_lift
  have h1 : Continuous fun w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 => ofLp w.1 i :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  show ContinuousAt (fun w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 =>
    (star (ofLp w.1 i) / (‖ofLp w.1 i‖ : ℂ)) • ofLp w.1) z
  have h2 : ContinuousAt (fun w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 =>
      (star (ofLp w.1 i) / (‖ofLp w.1 i‖ : ℂ))) z :=
    (continuous_star.comp h1).continuousAt.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp h1)).continuousAt
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzi))
  exact h2.smul ((PiLp.continuous_ofLp 2 (fun _ : Fin (k + 1) => ℂ)).comp
    continuous_subtype_val).continuousAt

theorem chartVec_dotProduct {k : ℕ} (i : Fin (k + 1))
    (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) (hzi : ofLp z.1 i ≠ 0) :
    chartVec i z ⬝ᵥ star (chartVec i z) = 1 := by
  have hn : (‖ofLp z.1 i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzi)
  have ha : (star (ofLp z.1 i) / (‖ofLp z.1 i‖ : ℂ)) *
      star (star (ofLp z.1 i) / (‖ofLp z.1 i‖ : ℂ)) = 1 := by
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      mul_comm, Complex.mul_conj', ← sq, div_self (pow_ne_zero 2 hn)]
  rw [chartVec, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_star_of_mem_sphere,
    smul_eq_mul, smul_eq_mul, mul_one, ← ha]

theorem cpChartSection_dotProduct (k : ℕ) (i : Fin (k + 1)) {x : TauCeti.ComplexProjectiveSpace k}
    (hx : x ∈ affineOpen i) : cpChartSection k i x ⬝ᵥ star (cpChartSection k i x) = 1 := by
  obtain ⟨z, rfl⟩ := mk_surjective k x
  rw [cpChartSection_mk]
  exact chartVec_dotProduct i z ((mk_mem_affineOpen_iff i z).1 hx)

/-- On the chart `U_i`, `H = s_i s_iᴴ`. -/
theorem rankOne_cpChartSection (k : ℕ) (i : Fin (k + 1)) {x : TauCeti.ComplexProjectiveSpace k}
    (hx : x ∈ affineOpen i) : rankOne (cpChartSection k i x) = cpLine k x := by
  obtain ⟨z, rfl⟩ := mk_surjective k x
  have hzi := (mk_mem_affineOpen_iff i z).1 hx
  have hn : (‖ofLp z.1 i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzi)
  rw [cpChartSection_mk, cpLine_mk, chartVec, rankOne_smul]
  rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
    mul_comm, Complex.mul_conj', ← sq, div_self (pow_ne_zero 2 hn)]

/-- The section `s_i` on the chart `U_i`, as a continuous map. -/
def cpChartSectionMap (k : ℕ) (i : Fin (k + 1)) : C(affineOpen (n := k) i, Fin (k + 1) → ℂ) :=
  ⟨fun x => cpChartSection k i x,
    (continuousOn_cpChartSection k i).domRestrict⟩

/-- On the chart `U_i`, `H` is the rank-one family of the continuous unit vectors `s_i`; it is
trivial, through the column partial isometries `unitCol s_i`. -/
theorem cpLine_comp_affineOpen (k : ℕ) (i : Fin (k + 1)) :
    (cpLine k).comp ⟨Subtype.val, continuous_subtype_val⟩ =
      Proj.ofUnitVec (cpChartSectionMap k i) (fun x => cpChartSection_dotProduct k i x.2) :=
  Proj.ext fun x => (rankOne_cpChartSection k i x.2).symm

/-! ### Coordinates `ℂ^{n+1} = ℂⁿ × ℂ` -/

section Snoc

variable {n : ℕ}

/-- The vector `(w, t)` of `ℂ^{n+1}`. -/
def snocE (w : EuclideanSpace ℂ (Fin n)) (t : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  toLp 2 (Fin.snoc (α := fun _ => ℂ) (ofLp w) t)

/-- The first `n` coordinates of a vector of `ℂ^{n+1}`. -/
def initE (z : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (Fin.init (ofLp z))

@[simp]
theorem snocE_castSucc (w : EuclideanSpace ℂ (Fin n)) (t : ℂ) (i : Fin n) :
    ofLp (snocE w t) i.castSucc = ofLp w i := by
  simp [snocE]

@[simp]
theorem snocE_last (w : EuclideanSpace ℂ (Fin n)) (t : ℂ) :
    ofLp (snocE w t) (Fin.last n) = t := by
  simp [snocE]

theorem snocE_initE (z : EuclideanSpace ℂ (Fin (n + 1))) :
    snocE (initE z) (ofLp z (Fin.last n)) = z := by
  simp [snocE, initE, Fin.snoc_init_self]

theorem norm_snocE_sq (w : EuclideanSpace ℂ (Fin n)) (t : ℂ) :
    ‖snocE w t‖ ^ 2 = ‖w‖ ^ 2 + ‖t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

theorem snocE_smul (c : ℂ) (w : EuclideanSpace ℂ (Fin n)) (t : ℂ) :
    snocE (c • w) (c * t) = c • snocE w t := by
  refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem snocE_eq_smul {w w' : EuclideanSpace ℂ (Fin n)} {t t' : ℂ} {c : ℂ}
    (h : snocE w t = c • snocE w' t') : w = c • w' ∧ t = c * t' := by
  have h' := congrArg ofLp h
  refine ⟨(WithLp.ext_iff 2).2 (funext fun i => ?_), ?_⟩
  · simpa using congrFun h' (Fin.castSucc i)
  · simpa using congrFun h' (Fin.last n)

theorem continuous_snocE :
    Continuous fun p : EuclideanSpace ℂ (Fin n) × ℂ => snocE p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

theorem snocE_ne_zero {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ = 1) (t : ℂ) : snocE w t ≠ 0 := by
  intro h
  have := norm_snocE_sq w t
  rw [h, norm_zero, hw] at this
  nlinarith [norm_nonneg t]

theorem norm_initE_sq (z : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖initE z‖ ^ 2 = ‖z‖ ^ 2 - ‖ofLp z (Fin.last n)‖ ^ 2 := by
  have h := norm_snocE_sq (initE z) (ofLp z (Fin.last n))
  rw [snocE_initE] at h
  rw [h]
  ring

end Snoc

/-! ### Normalized representatives -/

section Normalize

variable {n : ℕ}

/-- `|z_i|` of the normalization of a vector `y` is `|y_i| / ‖y‖`. -/
theorem cpCoordNorm_mk_of_normalize (i : Fin (n + 1))
    (s : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (y : EuclideanSpace ℂ (Fin (n + 1)))
    (hs : s.1 = NormedSpace.normalize y) :
    cpCoordNorm n i (mk n s) = ‖ofLp y i‖ / ‖y‖ := by
  rw [cpCoordNorm_mk, hs, NormedSpace.normalize, WithLp.ofLp_smul, Pi.smul_apply, norm_smul,
    norm_inv, norm_norm, div_eq_inv_mul]

/-- Two normalized vectors with the same class are proportional. -/
theorem exists_eq_smul_of_mk_eq (s s' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (y y' : EuclideanSpace ℂ (Fin (n + 1))) (hs : s.1 = NormedSpace.normalize y)
    (hs' : s'.1 = NormedSpace.normalize y') (hy : y ≠ 0) (h : mk n s = mk n s') :
    ∃ c : ℂ, y = c • y' := by
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff n s s').1 h
  have h1 := congrArg Subtype.val hu
  change (u : ℂ) • s'.1 = s.1 at h1
  rw [hs, hs', NormedSpace.normalize, NormedSpace.normalize] at h1
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  refine ⟨(‖y‖ : ℂ) * u * (‖y'‖⁻¹ : ℝ), ?_⟩
  have h2 := congrArg (fun x => (‖y‖ : ℂ) • x) h1
  simp only [smul_smul, ← Complex.coe_smul] at h2
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul] at h2
  rw [mul_assoc]
  exact h2.symm

/-- The normalization of a nonzero multiple of a unit vector has the same class. -/
theorem mk_eq_of_normalize_smul (s z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (μ : ℂ)
    (hμ : μ ≠ 0) (hs : s.1 = NormedSpace.normalize (μ • z.1)) : mk n s = mk n z := by
  have hn : ‖μ‖ ≠ 0 := norm_ne_zero_iff.2 hμ
  let u : sphere (0 : ℂ) 1 := ⟨((‖μ‖⁻¹ : ℝ) : ℂ) * μ, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hn]⟩
  have : s = u • z := by
    apply Subtype.ext
    rw [hs, NormedSpace.normalize, norm_smul, norm_eq_of_mem_sphere z, mul_one, ← Complex.coe_smul,
      smul_smul]
    rfl
  rw [this, mk_smul]

end Normalize

/-! ### The decomposition `ℂP^{k+1} = D^{2k+2} ∪ D(H)` -/

section Cells

variable (k : ℕ)

/-- The closed `2(k+1)`-cell `{[w : 1] : ‖w‖ ≤ 1} = {|z_{k+1}|² ≥ 1/2}` of `ℂP^{k+1}`. -/
def cpCap : Set (TauCeti.ComplexProjectiveSpace (k + 1)) :=
  {x | 1 / 2 ≤ cpCoordNorm (k + 1) (Fin.last (k + 1)) x ^ 2}

/-- The closed tube `{|z_{k+1}|² ≤ 1/2}` of `ℂP^{k+1}` around the hyperplane `ℂPᵏ`, homeomorphic
to the disc bundle of `H` over `ℂPᵏ` (`cpTubeHomeomorph`). -/
def cpTube : Set (TauCeti.ComplexProjectiveSpace (k + 1)) :=
  {x | cpCoordNorm (k + 1) (Fin.last (k + 1)) x ^ 2 ≤ 1 / 2}

theorem isClosed_cpCap : IsClosed (cpCap k) :=
  isClosed_le continuous_const ((cpCoordNorm (k + 1) (Fin.last (k + 1))).continuous.pow 2)

theorem isClosed_cpTube : IsClosed (cpTube k) :=
  isClosed_le ((cpCoordNorm (k + 1) (Fin.last (k + 1))).continuous.pow 2) continuous_const

theorem cpCap_union_cpTube : cpCap k ∪ cpTube k = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    (le_total (1 / 2 : ℝ) (cpCoordNorm (k + 1) (Fin.last (k + 1)) x ^ 2)).imp id id

theorem mem_cpCap_inter_cpTube {x : TauCeti.ComplexProjectiveSpace (k + 1)} :
    x ∈ cpCap k ∩ cpTube k ↔ cpCoordNorm (k + 1) (Fin.last (k + 1)) x ^ 2 = 1 / 2 :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A unit representative of a point of `ℂPᵏ`. -/
def cpRep (x : TauCeti.ComplexProjectiveSpace k) : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
  (mk_surjective k x).choose

@[simp]
theorem mk_cpRep (x : TauCeti.ComplexProjectiveSpace k) : mk k (cpRep k x) = x :=
  (mk_surjective k x).choose_spec

theorem norm_snocE_zero {w : EuclideanSpace ℂ (Fin (k + 1))} (hw : ‖w‖ = 1) :
    ‖snocE w 0‖ = 1 := by
  have h := norm_snocE_sq w 0
  rw [hw, norm_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h)

/-- The unit vector `(w, 0)` of `ℂ^{k+2}`. -/
def snocZeroSphere (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (k + 1 + 1))) 1 :=
  ⟨snocE w.1 0, by rw [mem_sphere_zero_iff_norm]; exact norm_snocE_zero k (norm_eq_of_mem_sphere w)⟩

theorem snocZeroSphere_smul (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    snocZeroSphere k (c • w) = c • snocZeroSphere k w := by
  apply Subtype.ext
  change snocE ((c : ℂ) • w.1) 0 = (c : ℂ) • snocE w.1 0
  rw [← snocE_smul, mul_zero]

/-- The hyperplane `ℂPᵏ → ℂP^{k+1}`, `[w] ↦ [w : 0]`. -/
def cpHyperplane : C(TauCeti.ComplexProjectiveSpace k, TauCeti.ComplexProjectiveSpace (k + 1)) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift k (fun w => mk (k + 1) (snocZeroSphere k w))
      fun c w => by rw [snocZeroSphere_smul, mk_smul],
    continuous_cpLift _ <| (continuous_mk (k + 1)).comp <| Continuous.subtype_mk
      (continuous_snocE.comp (continuous_subtype_val.prodMk continuous_const)) _⟩

theorem cpHyperplane_mk (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpHyperplane k (mk k w) = mk (k + 1) (snocZeroSphere k w) :=
  TauCeti.ComplexProjectiveSpace.lift_mk k _ _ w

theorem cpLine_cpHyperplane_mk (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpLine (k + 1) (cpHyperplane k (mk k w)) = rankOne (ofLp (snocE w.1 0)) := by
  rw [cpHyperplane_mk, cpLine_mk]
  rfl

theorem dotProduct_star_snocE_zero (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    ofLp (snocE w.1 0) ⬝ᵥ star (ofLp (snocE w.1 0)) = 1 :=
  dotProduct_star_of_mem_sphere (snocZeroSphere k w)

/-- The matrix `(w, 0) wᴴ`. -/
def cpHyperplaneVecMul (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    Matrix (Fin (k + 1 + 1)) (Fin (k + 1)) ℂ :=
  vecMulVec (ofLp (snocZeroSphere k w).1) (star (ofLp w.1))

theorem cpHyperplaneVecMul_smul (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpHyperplaneVecMul k (c • w) = cpHyperplaneVecMul k w := by
  rw [cpHyperplaneVecMul, snocZeroSphere_smul]
  change vecMulVec (ofLp ((c : ℂ) • (snocZeroSphere k w).1)) (star ((c : ℂ) • ofLp w.1)) = _
  rw [WithLp.ofLp_smul, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  conv_rhs => rw [cpHyperplaneVecMul, ← one_smul ℂ (vecMulVec _ _)]
  congr 1
  exact (unit_mul_star c).trans rfl

/-- The partial isometries `(w, 0) wᴴ : ℂ^{k+1} → ℂ^{k+2}` from `H` on `ℂPᵏ` onto the
restriction of `H` on `ℂP^{k+1}` to the hyperplane. -/
def cpHyperplanePartialIsometry :
    C(TauCeti.ComplexProjectiveSpace k, Matrix (Fin (k + 1 + 1)) (Fin (k + 1)) ℂ) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift k (cpHyperplaneVecMul k) (cpHyperplaneVecMul_smul k),
    continuous_cpLift _ <|
      ((PiLp.continuous_ofLp 2 _).comp (continuous_snocE.comp
        (continuous_subtype_val.prodMk continuous_const))).matrix_vecMulVec
        (continuous_star.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))⟩

theorem cpHyperplanePartialIsometry_mk (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpHyperplanePartialIsometry k (mk k w) =
      vecMulVec (ofLp (snocE w.1 0)) (star (ofLp w.1)) :=
  TauCeti.ComplexProjectiveSpace.lift_mk k (cpHyperplaneVecMul k) (cpHyperplaneVecMul_smul k) w

/-- `Vᴴ V = H` on `ℂPᵏ`. -/
theorem conjTranspose_mul_cpHyperplanePartialIsometry (x : TauCeti.ComplexProjectiveSpace k) :
    (cpHyperplanePartialIsometry k x)ᴴ * cpHyperplanePartialIsometry k x = cpLine k x := by
  obtain ⟨w, rfl⟩ := mk_surjective k x
  rw [cpHyperplanePartialIsometry_mk, cpLine_mk, conjTranspose_vecMulVec, star_star,
    vecMulVec_mul_vecMulVec, dotProduct_comm, dotProduct_star_snocE_zero, one_smul]
  rfl

/-- `V Vᴴ` is `H` on `ℂP^{k+1}` along the hyperplane. -/
theorem cpHyperplanePartialIsometry_mul_conjTranspose (x : TauCeti.ComplexProjectiveSpace k) :
    cpHyperplanePartialIsometry k x * (cpHyperplanePartialIsometry k x)ᴴ =
      cpLine (k + 1) (cpHyperplane k x) := by
  obtain ⟨w, rfl⟩ := mk_surjective k x
  rw [cpHyperplanePartialIsometry_mk, cpLine_cpHyperplane_mk, conjTranspose_vecMulVec, star_star,
    vecMulVec_mul_vecMulVec, dotProduct_comm, dotProduct_star_of_mem_sphere, one_smul]
  rfl

/-- The vector `(w, ⟨w, v⟩‾)` of `ℂ^{k+2}`. -/
def cpTubeVec (p : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 × EuclideanSpace ℂ (Fin (k + 1))) :
    EuclideanSpace ℂ (Fin (k + 1 + 1)) :=
  snocE p.1.1 (star (inner ℂ p.1.1 p.2))

theorem continuous_cpTubeVec : Continuous (cpTubeVec k) :=
  continuous_snocE.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_star.comp ((continuous_subtype_val.comp continuous_fst).inner continuous_snd)))

/-- The normalization of `(w, ⟨w, v⟩‾)`. -/
def cpTubeSphere :
    C(sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 × EuclideanSpace ℂ (Fin (k + 1)),
      sphere (0 : EuclideanSpace ℂ (Fin (k + 1 + 1))) 1) :=
  TauCeti.normalizeToSphere (cpTubeVec k) (continuous_cpTubeVec k)
    fun p => snocE_ne_zero (norm_eq_of_mem_sphere p.1) _

theorem cpTubeSphere_coe (p) : (cpTubeSphere k p).1 = NormedSpace.normalize (cpTubeVec k p) :=
  TauCeti.coe_normalizeToSphere_apply _ _ _ _

theorem cpTubeVec_smul (c : sphere (0 : ℂ) 1) (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (v : EuclideanSpace ℂ (Fin (k + 1))) :
    cpTubeVec k (c • w, v) = (c : ℂ) • cpTubeVec k (w, v) := by
  change snocE ((c : ℂ) • w.1) (star (inner ℂ ((c : ℂ) • w.1) v)) = _
  rw [inner_smul_left, star_mul', Complex.star_def, Complex.conj_conj, ← Complex.star_def,
    snocE_smul]
  rfl

/-- The map `ℂPᵏ × ℂ^{k+1} → ℂP^{k+1}`, `([w], v) ↦ [w : ⟨w, v⟩‾]`. -/
def cpTubeMap (p : TauCeti.ComplexProjectiveSpace k × EuclideanSpace ℂ (Fin (k + 1))) :
    TauCeti.ComplexProjectiveSpace (k + 1) :=
  mk (k + 1) (cpTubeSphere k (cpRep k p.1, p.2))

theorem cpTubeMap_mk (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (v : EuclideanSpace ℂ (Fin (k + 1))) :
    cpTubeMap k (mk k w, v) = mk (k + 1) (cpTubeSphere k (w, v)) := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff k _ _).1 (mk_cpRep k (mk k w))
  have key : cpTubeSphere k (c • w, v) = c • cpTubeSphere k (w, v) := by
    apply Subtype.ext
    rw [cpTubeSphere_coe]
    show _ = (c : ℂ) • (cpTubeSphere k (w, v)).1
    rw [cpTubeSphere_coe, cpTubeVec_smul, NormedSpace.normalize, NormedSpace.normalize, norm_smul,
      norm_eq_of_mem_sphere c, one_mul, smul_comm]
  change mk (k + 1) (cpTubeSphere k (cpRep k (mk k w), v)) = _
  rw [← hc, key, mk_smul]

theorem continuous_cpTubeMap : Continuous (cpTubeMap k) := by
  have hq := (isOpenQuotientMap_mk k).prodMap
    (IsOpenQuotientMap.id (X := EuclideanSpace ℂ (Fin (k + 1))))
  refine hq.continuous_comp_iff.1 ?_
  have : cpTubeMap k ∘ Prod.map (mk k) id = fun p => mk (k + 1) (cpTubeSphere k p) :=
    funext fun p => cpTubeMap_mk k p.1 p.2
  rw [this]
  exact (continuous_mk (k + 1)).comp (cpTubeSphere k).continuous

theorem eq_inner_smul_of_mulVec_eq {w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1}
    {v : EuclideanSpace ℂ (Fin (k + 1))} (h : cpLine k (mk k w) *ᵥ ofLp v = ofLp v) :
    v = inner ℂ w.1 v • w.1 := by
  rw [cpLine_mk, rankOne_mulVec] at h
  apply (WithLp.ext_iff 2).2
  conv_lhs => rw [← h]
  rw [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem norm_eq_norm_inner_of_mulVec_eq {w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1}
    {v : EuclideanSpace ℂ (Fin (k + 1))} (h : cpLine k (mk k w) *ᵥ ofLp v = ofLp v) :
    ‖v‖ = ‖inner ℂ w.1 v‖ := by
  conv_lhs => rw [eq_inner_smul_of_mulVec_eq k h]
  rw [norm_smul, norm_eq_of_mem_sphere w, mul_one]

theorem cpCoordNorm_last_cpTubeSphere_sq (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (v : EuclideanSpace ℂ (Fin (k + 1))) :
    cpCoordNorm (k + 1) (Fin.last (k + 1)) (mk (k + 1) (cpTubeSphere k (w, v))) ^ 2 =
      ‖inner ℂ w.1 v‖ ^ 2 / (1 + ‖inner ℂ w.1 v‖ ^ 2) := by
  rw [cpCoordNorm_mk_of_normalize _ _ _ (cpTubeSphere_coe k (w, v)), div_pow, cpTubeVec]
  simp only [snocE_last, norm_star, norm_snocE_sq, norm_eq_of_mem_sphere w, one_pow]

theorem div_one_add_le_half_iff {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ 1 / 2 ↔ a ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem half_le_div_one_add_iff {a : ℝ} (ha : 0 ≤ a) : 1 / 2 ≤ a / (1 + a) ↔ 1 ≤ a := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem cpTubeMap_mem_cpTube {p : TauCeti.ComplexProjectiveSpace k × EuclideanSpace ℂ (Fin (k + 1))}
    (hp : p ∈ (cpLine k).discBundle) : cpTubeMap k p ∈ cpTube k := by
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ := mk_surjective k x
  have hn := norm_eq_norm_inner_of_mulVec_eq k hp.1
  change cpCoordNorm (k + 1) (Fin.last (k + 1)) (cpTubeMap k (mk k w, v)) ^ 2 ≤ 1 / 2
  rw [cpTubeMap_mk, cpCoordNorm_last_cpTubeSphere_sq, div_one_add_le_half_iff (by positivity),
    ← hn]
  have := hp.2
  simp only at this
  nlinarith [norm_nonneg v]

theorem cpTubeMap_mem_cpCap_iff
    {p : TauCeti.ComplexProjectiveSpace k × EuclideanSpace ℂ (Fin (k + 1))}
    (hp : p ∈ (cpLine k).discBundle) : cpTubeMap k p ∈ cpCap k ↔ ‖p.2‖ = 1 := by
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ := mk_surjective k x
  have hn := norm_eq_norm_inner_of_mulVec_eq k hp.1
  change 1 / 2 ≤ cpCoordNorm (k + 1) (Fin.last (k + 1)) (cpTubeMap k (mk k w, v)) ^ 2 ↔ _
  rw [cpTubeMap_mk, cpCoordNorm_last_cpTubeSphere_sq, half_le_div_one_add_iff (by positivity),
    ← hn]
  have := hp.2
  simp only at this ⊢
  constructor
  · intro h
    nlinarith [norm_nonneg v]
  · intro h
    rw [h]
    norm_num

/-- The map `D(H) → cpTube`, `([w], v) ↦ [w : ⟨w, v⟩‾]`. -/
def cpTubeDiscMap : C((cpLine k).discBundle, cpTube k) :=
  ⟨fun p => ⟨cpTubeMap k p.1, cpTubeMap_mem_cpTube k p.2⟩,
    ((continuous_cpTubeMap k).comp continuous_subtype_val).subtype_mk _⟩

theorem cpTubeDiscMap_injective : Function.Injective (cpTubeDiscMap k) := by
  rintro ⟨⟨x, v⟩, hp⟩ ⟨⟨x', v'⟩, hp'⟩ h
  obtain ⟨w, rfl⟩ := mk_surjective k x
  obtain ⟨w', rfl⟩ := mk_surjective k x'
  have h1 : mk (k + 1) (cpTubeSphere k (w, v)) = mk (k + 1) (cpTubeSphere k (w', v')) := by
    have := congrArg Subtype.val h
    change cpTubeMap k (mk k w, v) = cpTubeMap k (mk k w', v') at this
    rwa [cpTubeMap_mk, cpTubeMap_mk] at this
  obtain ⟨c, hc⟩ := exists_eq_smul_of_mk_eq _ _ _ _ (cpTubeSphere_coe k (w, v))
    (cpTubeSphere_coe k (w', v')) (snocE_ne_zero (norm_eq_of_mem_sphere w) _) h1
  obtain ⟨hw, ha⟩ := snocE_eq_smul hc
  have hcn : ‖c‖ = 1 := by
    have := congrArg norm hw
    rwa [norm_smul, norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere w', mul_one, eq_comm] at this
  let c' : sphere (0 : ℂ) 1 := ⟨c, by simpa using hcn⟩
  have hcc : star c * c = 1 := by
    rw [mul_comm]
    exact unit_mul_star c'
  have hx : mk k w = mk k w' := (mk_eq_mk_iff k w w').2 ⟨c', Subtype.ext hw.symm⟩
  have hv : v = v' := by
    have e1 : v = inner ℂ w.1 v • w.1 := eq_inner_smul_of_mulVec_eq k hp.1
    have e2 : v' = inner ℂ w'.1 v' • w'.1 := eq_inner_smul_of_mulVec_eq k hp'.1
    simp only at ha hw
    have ha' : inner ℂ w.1 v = star c * inner ℂ w'.1 v' := by
      have := congrArg star ha
      rwa [star_star, star_mul', star_star] at this
    rw [e1, e2, ha', hw, smul_smul]
    congr 1
    linear_combination inner ℂ w'.1 v' * hcc
  apply Subtype.ext
  change (mk k w, v) = (mk k w', v')
  rw [hx, hv]

theorem cpTubeDiscMap_surjective : Function.Surjective (cpTubeDiscMap k) := by
  rintro ⟨q, hq⟩
  obtain ⟨z, rfl⟩ := mk_surjective (k + 1) q
  set zl := ofLp z.1 (Fin.last (k + 1)) with hzl
  have hq' : ‖zl‖ ^ 2 ≤ 1 / 2 := by
    have := hq
    simp only [cpTube, Set.mem_ofPred_eq, cpCoordNorm_mk] at this
    exact this
  set z' := initE z.1 with hz'def
  have hz' : ‖z'‖ ^ 2 = 1 - ‖zl‖ ^ 2 := by
    rw [norm_initE_sq, norm_eq_of_mem_sphere z, one_pow]
  set ρ := ‖z'‖ with hρdef
  have hρ : 0 < ρ := by
    have h2 : 0 < ρ ^ 2 := by rw [hz']; linarith
    rcases (norm_nonneg z').lt_or_eq with h | h
    · exact h
    · have h0 : ρ = 0 := hρdef.trans h.symm
      rw [h0] at h2
      norm_num at h2
  have hzlρ : ‖zl‖ ≤ ρ := by nlinarith [norm_nonneg zl]
  obtain ⟨w, hwdef⟩ : ∃ w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1,
      w.1 = ((ρ⁻¹ : ℝ) : ℂ) • z' := ⟨⟨((ρ⁻¹ : ℝ) : ℂ) • z', by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ), inv_mul_cancel₀ hρ.ne']⟩, rfl⟩
  set a := star (((ρ⁻¹ : ℝ) : ℂ) * zl) with ha
  have hw1 : ‖w.1‖ = 1 := norm_eq_of_mem_sphere w
  have hvD : ((mk k w, a • w.1) : TauCeti.ComplexProjectiveSpace k × _) ∈
      (cpLine k).discBundle := by
    refine ⟨?_, ?_⟩
    · change cpLine k (mk k w) *ᵥ ofLp (a • w.1) = ofLp (a • w.1)
      rw [cpLine_mk, WithLp.ofLp_smul, mulVec_smul,
        rankOne_mulVec_self (dotProduct_star_of_mem_sphere w)]
    · change ‖a • w.1‖ ≤ 1
      rw [norm_smul, hw1, mul_one, ha, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one]
      exact hzlρ
  refine ⟨⟨(mk k w, a • w.1), hvD⟩, Subtype.ext ?_⟩
  change cpTubeMap k (mk k w, a • w.1) = mk (k + 1) z
  rw [cpTubeMap_mk]
  have hinner : inner ℂ w.1 (a • w.1) = a := by
    rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one hw1, mul_one]
  have hvec : cpTubeVec k (w, a • w.1) = ((ρ⁻¹ : ℝ) : ℂ) • z.1 := by
    change snocE w.1 (star (inner ℂ w.1 (a • w.1))) = _
    rw [hinner, ha, star_star, hwdef]
    conv_rhs => rw [← snocE_initE z.1]
    rw [← snocE_smul]
  exact mk_eq_of_normalize_smul _ _ _ (Complex.ofReal_ne_zero.2 (inv_ne_zero hρ.ne'))
    (by rw [cpTubeSphere_coe, hvec])

/-- **The tube is the disc bundle of `H`.** The closed tube `{|z_{k+1}|² ≤ 1/2}` of `ℂP^{k+1}`
is homeomorphic to the disc bundle `D(H)` of the tautological line bundle over `ℂPᵏ`. -/
def cpTubeHomeomorph : (cpLine k).discBundle ≃ₜ cpTube k :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨cpTubeDiscMap_injective k, cpTubeDiscMap_surjective k⟩)
    (cpTubeDiscMap k).continuous

theorem cpTubeHomeomorph_apply (p : (cpLine k).discBundle) :
    (cpTubeHomeomorph k p : TauCeti.ComplexProjectiveSpace (k + 1)) = cpTubeMap k p.1 := rfl

/-- The zero section of `D(H)` goes to the hyperplane `ℂPᵏ ⊆ ℂP^{k+1}`. -/
theorem cpTubeHomeomorph_zeroSection (x : TauCeti.ComplexProjectiveSpace k) :
    (cpTubeHomeomorph k ((cpLine k).zeroSection x) : TauCeti.ComplexProjectiveSpace (k + 1)) =
      cpHyperplane k x := by
  obtain ⟨w, rfl⟩ := mk_surjective k x
  rw [cpTubeHomeomorph_apply, Proj.zeroSection_apply_coe, cpTubeMap_mk, cpHyperplane_mk]
  congr 1
  apply Subtype.ext
  rw [cpTubeSphere_coe]
  change NormedSpace.normalize (snocE w.1 (star (inner ℂ w.1 0))) = snocE w.1 0
  rw [inner_zero_right, star_zero, NormedSpace.normalize,
    norm_snocE_zero k (norm_eq_of_mem_sphere w), inv_one, one_smul]

/-- A point of `D(H)` goes to the cap exactly when it lies in the sphere bundle `S(H)`. -/
theorem cpTubeHomeomorph_mem_cpCap_iff (p : (cpLine k).discBundle) :
    (cpTubeHomeomorph k p : TauCeti.ComplexProjectiveSpace (k + 1)) ∈ cpCap k ↔
      p.1 ∈ (cpLine k).sphereBundle := by
  rw [cpTubeHomeomorph_apply, cpTubeMap_mem_cpCap_iff k p.2]
  exact ⟨fun h => ⟨p.2.1, h⟩, fun h => h.2⟩

/-- The vector `(w, 1)` of `ℂ^{k+2}`. -/
theorem snocE_one_ne_zero (w : EuclideanSpace ℂ (Fin (k + 1))) : snocE w 1 ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℂ (Fin (k + 1 + 1)) => ofLp y (Fin.last (k + 1))) h
  simp at this

/-- The normalization of `(w, 1)`. -/
def cpCapSphere :
    C(closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℂ (Fin (k + 1 + 1))) 1) :=
  TauCeti.normalizeToSphere (fun w => snocE w.1 1)
    (continuous_snocE.comp (continuous_subtype_val.prodMk continuous_const))
    fun w => snocE_one_ne_zero k w.1

theorem cpCapSphere_coe (w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (cpCapSphere k w).1 = NormedSpace.normalize (snocE w.1 1) :=
  TauCeti.coe_normalizeToSphere_apply _ _ _ _

theorem cpCoordNorm_last_cpCapSphere_sq (w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    cpCoordNorm (k + 1) (Fin.last (k + 1)) (mk (k + 1) (cpCapSphere k w)) ^ 2 =
      1 / (‖w.1‖ ^ 2 + 1) := by
  rw [cpCoordNorm_mk_of_normalize _ _ _ (cpCapSphere_coe k w), div_pow, snocE_last,
    norm_snocE_sq]
  simp

theorem mk_cpCapSphere_mem_cpCap (w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    mk (k + 1) (cpCapSphere k w) ∈ cpCap k := by
  change 1 / 2 ≤ _
  rw [cpCoordNorm_last_cpCapSphere_sq]
  have := mem_closedBall_zero_iff.1 w.2
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [norm_nonneg w.1]

/-- The map `D^{2k+2} → cpCap`, `w ↦ [w : 1]`. -/
def cpCapMap : C(closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1, cpCap k) :=
  ⟨fun w => ⟨mk (k + 1) (cpCapSphere k w), mk_cpCapSphere_mem_cpCap k w⟩,
    ((continuous_mk (k + 1)).comp (cpCapSphere k).continuous).subtype_mk _⟩

theorem cpCapMap_injective : Function.Injective (cpCapMap k) := by
  intro w w' h
  have h1 : mk (k + 1) (cpCapSphere k w) = mk (k + 1) (cpCapSphere k w') :=
    congrArg Subtype.val h
  obtain ⟨c, hc⟩ := exists_eq_smul_of_mk_eq _ _ _ _ (cpCapSphere_coe k w) (cpCapSphere_coe k w')
    (snocE_one_ne_zero k _) h1
  obtain ⟨hw, h1c⟩ := snocE_eq_smul hc
  rw [mul_one] at h1c
  rw [← h1c, one_smul] at hw
  exact Subtype.ext hw

theorem cpCapMap_surjective : Function.Surjective (cpCapMap k) := by
  rintro ⟨q, hq⟩
  obtain ⟨z, rfl⟩ := mk_surjective (k + 1) q
  set zl := ofLp z.1 (Fin.last (k + 1)) with hzl
  have hq' : 1 / 2 ≤ ‖zl‖ ^ 2 := by
    have := hq
    simp only [cpCap, Set.mem_ofPred_eq, cpCoordNorm_mk] at this
    exact this
  have hz' : ‖initE z.1‖ ^ 2 = 1 - ‖zl‖ ^ 2 := by
    rw [norm_initE_sq, norm_eq_of_mem_sphere z, one_pow]
  have hzl0 : zl ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq'
    norm_num at hq'
  have hzln : 0 < ‖zl‖ := norm_pos_iff.2 hzl0
  let w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 := ⟨zl⁻¹ • initE z.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, inv_mul_le_iff₀ hzln, mul_one]
    nlinarith [norm_nonneg (initE z.1), norm_nonneg zl]⟩
  refine ⟨w, Subtype.ext ?_⟩
  change mk (k + 1) (cpCapSphere k w) = mk (k + 1) z
  have hvec : snocE w.1 1 = zl⁻¹ • z.1 := by
    change snocE (zl⁻¹ • initE z.1) 1 = _
    conv_rhs => rw [← snocE_initE z.1]
    rw [← snocE_smul, inv_mul_cancel₀ hzl0]
  exact mk_eq_of_normalize_smul _ _ _ (inv_ne_zero hzl0) (by rw [cpCapSphere_coe, hvec])

/-- **The cap is a closed `2(k+1)`-cell.** The closed unit ball of `ℂ^{k+1}` is homeomorphic to
the cap `{|z_{k+1}|² ≥ 1/2}` of `ℂP^{k+1}`, through `w ↦ [w : 1]`. -/
def cpCapHomeomorph : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 ≃ₜ cpCap k :=
  haveI : CompactSpace (closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨cpCapMap_injective k, cpCapMap_surjective k⟩)
    (cpCapMap k).continuous

theorem cpCapHomeomorph_apply (w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (cpCapHomeomorph k w : TauCeti.ComplexProjectiveSpace (k + 1)) =
      mk (k + 1) (cpCapSphere k w) := rfl

/-- The boundary sphere of the cell goes to the intersection of the cap with the tube. -/
theorem cpCapHomeomorph_mem_cpTube_iff (w : closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (cpCapHomeomorph k w : TauCeti.ComplexProjectiveSpace (k + 1)) ∈ cpTube k ↔ ‖w.1‖ = 1 := by
  change cpCoordNorm (k + 1) (Fin.last (k + 1)) (mk (k + 1) (cpCapSphere k w)) ^ 2 ≤ 1 / 2 ↔ _
  rw [cpCoordNorm_last_cpCapSphere_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
  have := mem_closedBall_zero_iff.1 w.2
  constructor
  · intro h
    nlinarith [norm_nonneg w.1]
  · intro h
    rw [h]
    norm_num

/-- The cap is contractible. -/
instance contractibleSpace_cpCap : ContractibleSpace (cpCap k) :=
  haveI : ContractibleSpace (closedBall (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  (cpCapHomeomorph k).symm.contractibleSpace

end Cells

end TopComb.KTheory
