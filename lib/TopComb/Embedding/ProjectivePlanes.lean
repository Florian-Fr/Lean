module

public import TopComb.Index.Antipodal
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

@[expose] public section

/-!
# The real projective plane in `ℝ⁴` and the complex projective plane in `ℝ⁸`

The map `[x : y : z] ↦ (x² - y², xy, xz, yz)` on unit vectors is a topological embedding of
the real projective plane `ℝP²` (Tau Ceti's `RealProjectiveSpace 2`, the antipodal quotient of
the unit sphere `S²`) into `ℝ⁴`. Its coordinates determine the products `xᵢ xⱼ` of a unit
vector, and these determine the vector up to sign. This is the embedding used for the lower
bound of Corollary 1.1 of arXiv:2010.11996 for `ℝP²`.

Similarly `[z] ↦ z z*` embeds `ℂP²` (Tau Ceti's `ComplexProjectiveSpace 2`, the quotient of the
unit sphere of `ℂ³` by unit scalars) into the trace-one Hermitian `3 × 3` matrices, an affine
space of real dimension `8`. The real coordinates are `|z₀|², |z₁|²` and the real and imaginary
parts of `z₀z̄₁, z₀z̄₂, z₁z̄₂`. This gives the lower bound `8⌊d/8⌋ - 1` of Corollary 1.1 of
arXiv:2010.11996 for `ℂP²`.
-/

noncomputable section

open Topology ComplexConjugate

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Two unit vectors of `ℝ³` with the same products `x² - y²`, `xy`, `xz`, `yz` agree up to
sign. The square of their inner product is `(x² + y² + z²)² = 1`. -/
theorem eq_or_eq_neg_of_veronese {x y z x' y' z' : ℝ} (hn : x^2+y^2+z^2 = 1)
    (hn' : x'^2+y'^2+z'^2 = 1) (h1 : x^2-y^2 = x'^2-y'^2) (h2 : x*y = x'*y')
    (h3 : x*z = x'*z') (h4 : y*z = y'*z') :
    (x = x' ∧ y = y' ∧ z = z') ∨ (x = -x' ∧ y = -y' ∧ z = -z') := by
  have hs2 : (x^2+y^2)^2 = (x'^2+y'^2)^2 := by
    linear_combination (x^2-y^2 + (x'^2-y'^2)) * h1 + (4*(x*y) + 4*(x'*y')) * h2
  have hs : x^2+y^2 = x'^2+y'^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp hs2
  have hx : x'^2 = x^2 := by linarith
  have hy : y'^2 = y^2 := by linarith
  have hz : z'^2 = z^2 := by linarith
  have ht : (x*x'+y*y'+z*z')^2 = 1 := by
    linear_combination x^2*hx + y^2*hy + z^2*hz - 2*(x*y)*h2 - 2*(x*z)*h3 - 2*(y*z)*h4
      + (x^2+y^2+z^2+1)*hn
  rcases sq_eq_one_iff.mp ht with h | h
  · left
    have h0 : (x-x')^2+(y-y')^2+(z-z')^2 = 0 := by linear_combination hn + hn' - 2*h
    have a := sq_nonneg (x-x'); have b := sq_nonneg (y-y'); have c := sq_nonneg (z-z')
    refine ⟨?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;>
      apply pow_eq_zero_iff (n := 2) two_ne_zero |>.mp <;> linarith
  · right
    have h0 : (x+x')^2+(y+y')^2+(z+z')^2 = 0 := by linear_combination hn + hn' + 2*h
    have a := sq_nonneg (x+x'); have b := sq_nonneg (y+y'); have c := sq_nonneg (z+z')
    refine ⟨?_, ?_, ?_⟩ <;> apply eq_neg_of_add_eq_zero_left <;>
      apply pow_eq_zero_iff (n := 2) two_ne_zero |>.mp <;> linarith

/-- The coordinates of a unit vector of `ℝ³` have squares summing to one. -/
theorem sphere_two_sq_sum (v : Sphere 2) : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
  have h := v.property
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The map `(x, y, z) ↦ (x² - y², xy, xz, yz)` on the unit sphere `S²`. -/
def rp2Veronese (v : Sphere 2) : E 4 :=
  WithLp.toLp 2 ![v.val 0 ^ 2 - v.val 1 ^ 2, v.val 0 * v.val 1, v.val 0 * v.val 2,
    v.val 1 * v.val 2]

theorem rp2Veronese_neg (v : Sphere 2) : rp2Veronese (-v) = rp2Veronese v := by
  simp [rp2Veronese]

theorem continuous_rp2Veronese : Continuous rp2Veronese := by
  have hc (i : Fin 3) : Continuous fun v : Sphere 2 => v.val i :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((hc 0).pow 2).sub ((hc 1).pow 2)
  · exact (hc 0).mul (hc 1)
  · exact (hc 0).mul (hc 2)
  · exact (hc 1).mul (hc 2)

/-- The embedding `ℝP² → ℝ⁴`, `[x : y : z] ↦ (x² - y², xy, xz, yz)`. -/
def rp2Embedding : C(TauCeti.RealProjectiveSpace 2, E 4) :=
  ⟨TauCeti.RealProjectiveSpace.lift 2 rp2Veronese rp2Veronese_neg,
    (TauCeti.RealProjectiveSpace.isQuotientMap_mk 2).continuous_iff.mpr (by
      have h : TauCeti.RealProjectiveSpace.lift 2 rp2Veronese rp2Veronese_neg ∘
          TauCeti.RealProjectiveSpace.mk 2 = rp2Veronese :=
        funext (TauCeti.RealProjectiveSpace.lift_mk 2 rp2Veronese rp2Veronese_neg)
      rw [h]
      exact continuous_rp2Veronese)⟩

theorem rp2Embedding_mk (v : Sphere 2) :
    rp2Embedding (TauCeti.RealProjectiveSpace.mk 2 v) = rp2Veronese v :=
  TauCeti.RealProjectiveSpace.lift_mk 2 rp2Veronese rp2Veronese_neg v

theorem rp2Embedding_injective : Function.Injective rp2Embedding := by
  intro a b hab
  induction a using TauCeti.RealProjectiveSpace.inductionOn with | h v => ?_
  induction b using TauCeti.RealProjectiveSpace.inductionOn with | h w => ?_
  rw [rp2Embedding_mk, rp2Embedding_mk] at hab
  have hi (i : Fin 4) := congrArg (fun u : E 4 => u i) hab
  have h1 := hi 0; have h2 := hi 1; have h3 := hi 2; have h4 := hi 3
  simp only [rp2Veronese, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3 h4
  rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
  rcases eq_or_eq_neg_of_veronese (sphere_two_sq_sum v) (sphere_two_sq_sum w) h1 h2 h3 h4 with
    ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · left
    apply Subtype.ext
    ext i
    fin_cases i <;> assumption
  · right
    apply Subtype.ext
    ext i
    fin_cases i <;> simpa

/-- `ℝP²` embeds into `ℝ⁴`. -/
theorem rp2Embedding_isEmbedding : IsEmbedding rp2Embedding :=
  (rp2Embedding.continuous.isClosedEmbedding rp2Embedding_injective).isEmbedding

/-- Two vectors `z, w` of `ℂ³` with `zᵢ z̄ⱼ = wᵢ w̄ⱼ` for all `i, j`, `z ≠ 0`, differ by a unit
scalar. -/
theorem exists_unit_of_outer_eq {z w : Fin 3 → ℂ} (hz : z ≠ 0)
    (h : ∀ i j, z i * conj (z j) = w i * conj (w j)) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, c * w i = z i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  have hkk := h k k
  rw [Complex.mul_conj, Complex.mul_conj] at hkk
  have hn : Complex.normSq (z k) = Complex.normSq (w k) := by exact_mod_cast hkk
  have hwk : w k ≠ 0 := by
    intro h0
    rw [h0, map_zero, Complex.normSq_eq_zero] at hn
    exact hk hn
  refine ⟨z k / w k, ?_, fun i => ?_⟩
  · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hwk)]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  · have hik := h i k
    have hck : conj (z k) ≠ 0 := (map_ne_zero _).mpr hk
    have : z k * w i * conj (z k) = z i * w k * conj (z k) := by
      have e1 : z k * conj (z k) = w k * conj (w k) := by
        rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hkk
      linear_combination (w i) * e1 - (w k) * hik
    have := mul_right_cancel₀ hck this
    field_simp
    linear_combination this

local notation "S⁵" => Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1

/-- The real coordinates `|z₀|², |z₁|², z₀z̄₁, z₀z̄₂, z₁z̄₂` of the projector `z z*`. -/
def cp2Hermitian (z : S⁵) : E 8 :=
  WithLp.toLp 2 ![Complex.normSq (z.val 0), Complex.normSq (z.val 1),
    (z.val 0 * conj (z.val 1)).re, (z.val 0 * conj (z.val 1)).im,
    (z.val 0 * conj (z.val 2)).re, (z.val 0 * conj (z.val 2)).im,
    (z.val 1 * conj (z.val 2)).re, (z.val 1 * conj (z.val 2)).im]

theorem cp2Hermitian_smul (c : Metric.sphere (0 : ℂ) 1) (z : S⁵) :
    cp2Hermitian (c • z) = cp2Hermitian z := by
  have hc : c.val * conj c.val = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp c.property]
    simp
  have hs (i : Fin 3) : (c • z).val i = c.val * z.val i := rfl
  have hn (i : Fin 3) : Complex.normSq (c.val * z.val i) = Complex.normSq (z.val i) := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq c.val,
      mem_sphere_zero_iff_norm.mp c.property, one_pow, one_mul]
  have hm (i j : Fin 3) : c.val * z.val i * conj (c.val * z.val j) = z.val i * conj (z.val j) := by
    rw [map_mul]
    linear_combination (z.val i * conj (z.val j)) * hc
  simp only [cp2Hermitian, hs, hn, hm]

theorem continuous_cp2Hermitian : Continuous cp2Hermitian := by
  have hc (i : Fin 3) : Continuous fun z : S⁵ => z.val i :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The embedding `ℂP² → ℝ⁸`, `[z] ↦ z z*` in coordinates. -/
def cp2Embedding : C(TauCeti.ComplexProjectiveSpace 2, E 8) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift 2 cp2Hermitian cp2Hermitian_smul,
    (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk 2).isQuotientMap.continuous_iff.mpr (by
      have h : TauCeti.ComplexProjectiveSpace.lift 2 cp2Hermitian cp2Hermitian_smul ∘
          TauCeti.ComplexProjectiveSpace.mk 2 = cp2Hermitian :=
        funext (TauCeti.ComplexProjectiveSpace.lift_mk 2 cp2Hermitian cp2Hermitian_smul)
      rw [h]
      exact continuous_cp2Hermitian)⟩

theorem cp2Embedding_mk (z : S⁵) :
    cp2Embedding (TauCeti.ComplexProjectiveSpace.mk 2 z) = cp2Hermitian z :=
  TauCeti.ComplexProjectiveSpace.lift_mk 2 cp2Hermitian cp2Hermitian_smul z

theorem sphere_normSq_sum (z : S⁵) :
    Complex.normSq (z.val 0) + Complex.normSq (z.val 1) + Complex.normSq (z.val 2) = 1 := by
  have h := z.property
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_three] at h
  simpa only [Complex.normSq_eq_norm_sq] using h

theorem cp2Embedding_injective : Function.Injective cp2Embedding := by
  intro a b hab
  induction a using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  induction b using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [cp2Embedding_mk, cp2Embedding_mk] at hab
  have hi (i : Fin 8) := congrArg (fun u : E 8 => u i) hab
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
  have h4 := hi 4; have h5 := hi 5; have h6 := hi 6; have h7 := hi 7
  simp [cp2Hermitian] at h0 h1 h2 h3 h4 h5 h6 h7
  have hz2 : Complex.normSq (z.val 2) = Complex.normSq (w.val 2) := by
    linarith [sphere_normSq_sum z, sphere_normSq_sum w]
  have hd (i : Fin 3) (hn : Complex.normSq (z.val i) = Complex.normSq (w.val i)) :
      z.val i * conj (z.val i) = w.val i * conj (w.val i) := by
    rw [Complex.mul_conj, Complex.mul_conj, hn]
  have ho : ∀ i j : Fin 3, i < j → z.val i * conj (z.val j) = w.val i * conj (w.val j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> apply Complex.ext <;> simp <;> assumption
  have hall : ∀ i j, z.val i * conj (z.val j) = w.val i * conj (w.val j) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ho i j hij
    · fin_cases i
      · exact hd 0 h0
      · exact hd 1 h1
      · exact hd 2 hz2
    · have := congrArg conj (ho j i hij)
      simpa [mul_comm] using this
  have hzne : (z.val : Fin 3 → ℂ) ≠ 0 := by
    intro h0
    have := sphere_normSq_sum z
    simp [show ∀ i, z.val i = 0 from fun i => congrFun h0 i] at this
  obtain ⟨c, hc, hcw⟩ := exists_unit_of_outer_eq hzne hall
  rw [TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
  refine ⟨⟨c, by simpa using hc⟩, Subtype.ext ?_⟩
  ext i
  exact hcw i

/-- `ℂP²` embeds into `ℝ⁸`. -/
theorem cp2Embedding_isEmbedding : IsEmbedding cp2Embedding :=
  (cp2Embedding.continuous.isClosedEmbedding cp2Embedding_injective).isEmbedding

end TopComb.Embedding
