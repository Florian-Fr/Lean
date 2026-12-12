module

public import TopComb.Embedding.ProjectiveComplexes
public import TopComb.Embedding.ProjectivePlanes

@[expose] public section

/-!
# The six-vertex complex maps injectively into `ℝP²`

The realization of the six-vertex complex `rp2Six` (the hemi-icosahedron) admits a continuous
injection into the real projective plane, used for Corollary 1.1 of arXiv:2010.11996 for the
manifold `ℝP²`. The six vertices are sent to the lines through
`(0, 2, 3), (0, -2, 3), (3, 0, 2), (2, 3, 0), (-2, 3, 0), (3, 0, -2)`, half of the vertices of a
slightly perturbed icosahedron, and a point `x` of the facet `F` goes to the line through
`∑ᵢ xᵢ sᵢ wᵢ`, for a choice of signs `sᵢ = ±1` on `F`. The signs are those for which the twenty
signed triangles `±{sᵢ wᵢ}` are the faces of the polytope `conv {±wᵢ}`, so the map is the radial
projection of its boundary followed by the antipodal quotient.

Continuity is read off the composite with the embedding `ℝP² → ℝ⁴`, which is a rational
function of `x` independent of the facet. Injectivity uses, for every facet `F`, an integer
normal vector `n_F` with `⟨n_F, sᵢ wᵢ⟩ = c_F` on `F` and `|⟨n_F, wⱼ⟩| < c_F` off `F`, and the
linear independence of the three signed vertices of `F`. All integer identities are checked by
`decide`.
-/

namespace TopComb.Embedding.Hemi

/-- The ten facets of `rp2Six`, in the order of `rp2SixFacets`. -/
def facet : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 2, 3}, {0, 1, 5}, {0, 4, 5}, {0, 3, 4},
    {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}]

/-- The vertex vectors `wᵢ ∈ ℤ³`. -/
def vtx : Fin 6 → Fin 3 → ℤ :=
  ![![0, 2, 3], ![0, -2, 3], ![3, 0, 2], ![2, 3, 0], ![-2, 3, 0], ![3, 0, -2]]

/-- The signs `sᵢ` on each facet, and `0` off the facet. -/
def sgn : Fin 10 → Fin 6 → ℤ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 0, -1], ![1, 0, 0, 0, 1, -1],
    ![1, 0, 0, 1, 1, 0], ![0, 1, 1, 0, -1, 0], ![0, 1, 0, -1, -1, 0], ![0, 1, 0, -1, 0, -1],
    ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 0, -1, 1]]

/-- The normal vectors `n_F`. -/
def nrm : Fin 10 → Fin 3 → ℤ :=
  ![![4, 0, 12], ![7, 7, 7], ![-4, 0, 12], ![-7, 7, 7], ![0, 12, 4], ![7, -7, 7], ![0, -12, 4],
    ![-7, -7, 7], ![12, 4, 0], ![12, -4, 0]]

/-- The constants `c_F = ⟨n_F, sᵢ wᵢ⟩` for `i ∈ F`. -/
def cst : Fin 10 → ℤ := ![36, 35, 36, 35, 36, 35, 36, 35, 36, 36]

/-- The products `sᵢ sⱼ`, which do not depend on the facet containing `i` and `j`. -/
def eps : Fin 6 → Fin 6 → ℤ :=
  ![![1, 1, 1, 1, 1, -1], ![1, 1, 1, -1, -1, -1], ![1, 1, 1, 1, -1, 1], ![1, -1, 1, 1, 1, 1],
    ![1, -1, -1, 1, 1, -1], ![-1, -1, 1, 1, -1, 1]]

/-- Dual vectors of the three signed vertices of each facet (cross products). -/
def dual : Fin 10 → Fin 6 → Fin 3 → ℤ :=
  ![![![-4, 9, 6], ![-4, -9, 6], ![12, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-6, 4, 9], ![0, 0, 0], ![9, -6, 4], ![4, 9, -6], ![0, 0, 0], ![0, 0, 0]],
    ![![-4, -9, -6], ![-4, 9, -6], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![12, 0, 0]],
    ![![6, 4, 9], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![-4, 9, -6], ![-9, -6, 4]],
    ![![0, 0, 12], ![0, 0, 0], ![0, 0, 0], ![9, 6, -4], ![-9, 6, -4], ![0, 0, 0]],
    ![![0, 0, 0], ![6, 4, -9], ![-9, -6, -4], ![0, 0, 0], ![-4, 9, 6], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 12], ![0, 0, 0], ![-9, -6, -4], ![9, -6, -4], ![0, 0, 0]],
    ![![0, 0, 0], ![-6, 4, -9], ![0, 0, 0], ![4, 9, 6], ![0, 0, 0], ![9, -6, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![-6, 4, -9], ![0, -12, 0], ![0, 0, 0], ![-6, 4, 9]],
    ![![0, 0, 0], ![0, 0, 0], ![6, 4, 9], ![0, 0, 0], ![0, -12, 0], ![6, 4, -9]]]

/-- The determinants of the three signed vertices of each facet. -/
def det : Fin 10 → ℤ := ![36, 35, -36, 35, 36, -35, 36, -35, -36, 36]

/-- The dot product of integer vectors. -/
def dotZ (a b : Fin 3 → ℤ) : ℤ := ∑ k, a k * b k

theorem facets_cover : ∀ t ∈ rp2SixFacets, ∃ f, t = facet f := by decide

theorem sgn_sq : ∀ f i, i ∈ facet f → sgn f i * sgn f i = 1 := by decide

theorem sgn_eps : ∀ f i j, i ∈ facet f → j ∈ facet f → sgn f i * sgn f j = eps i j := by decide

theorem nrm_on : ∀ f i, i ∈ facet f → dotZ (nrm f) (vtx i) = sgn f i * cst f := by decide

theorem sgn_nrm_le : ∀ f g j, -cst f ≤ sgn g j * dotZ (nrm f) (vtx j) ∧
    sgn g j * dotZ (nrm f) (vtx j) ≤ cst f := by decide

theorem sgn_nrm_eq : ∀ f g j, j ∈ facet g → ∀ σ ∈ ({1, -1} : Finset ℤ),
    σ * (sgn g j * dotZ (nrm f) (vtx j)) = cst f → j ∈ facet f ∧ sgn g j = σ * sgn f j := by
  decide

theorem cst_pos : ∀ f, 0 < cst f := by decide

theorem dual_spec : ∀ f i j, i ∈ facet f → j ∈ facet f →
    sgn f j * dotZ (dual f i) (vtx j) = if i = j then det f else 0 := by decide

theorem det_ne : ∀ f, det f ≠ 0 := by decide

/-- The point `∑ᵢ xᵢ sᵢ wᵢ` of `ℝ³` for the signs of facet `f`. -/
noncomputable def vec (f : Fin 10) (x : Fin 6 → ℝ) : Fin 3 → ℝ :=
  fun k => ∑ i, x i * sgn f i * vtx i k

/-- The pairing of an integer vector with a real vector of `ℝ³`. -/
noncomputable def dotR (a : Fin 3 → ℤ) (v : Fin 3 → ℝ) : ℝ := ∑ k, (a k : ℝ) * v k

theorem dotR_vec (a : Fin 3 → ℤ) (f : Fin 10) (x : Fin 6 → ℝ) :
    dotR a (vec f x) = ∑ i, x i * sgn f i * dotZ a (vtx i) := by
  simp only [dotR, vec, dotZ, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem dotR_smul (a : Fin 3 → ℤ) (μ : ℝ) (v : Fin 3 → ℝ) :
    dotR a (fun k => μ * v k) = μ * dotR a v := by
  simp only [dotR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A point of the simplex supported on facet `f`. -/
structure OnFacet (f : Fin 10) (x : Fin 6 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  sum_eq : ∑ i, x i = 1
  supp : ∀ i, x i ≠ 0 → i ∈ facet f

theorem dotR_nrm_self {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) :
    dotR (nrm f) (vec f x) = cst f := by
  rw [dotR_vec]
  have : ∀ i, x i * sgn f i * dotZ (nrm f) (vtx i) = x i * cst f := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · have hi := hx.supp i h
      rw [nrm_on f i hi]
      have := sgn_sq f i hi
      have : (sgn f i : ℝ) * sgn f i = 1 := by exact_mod_cast this
      push_cast
      linear_combination (x i * cst f) * this
  simp only [this, ← Finset.sum_mul, hx.sum_eq, one_mul]

theorem abs_dotR_nrm_le (f : Fin 10) {g : Fin 10} {y : Fin 6 → ℝ} (hy : OnFacet g y) :
    |dotR (nrm f) (vec g y)| ≤ cst f := by
  rw [dotR_vec, abs_le]
  have hl : ∀ j, y j * (-cst f : ℝ) ≤ y j * sgn g j * dotZ (nrm f) (vtx j) := fun j => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (sgn_nrm_le f g j).1) (hy.nonneg j)
  have hr : ∀ j, y j * sgn g j * dotZ (nrm f) (vtx j) ≤ y j * cst f := fun j => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (sgn_nrm_le f g j).2) (hy.nonneg j)
  constructor
  · calc (-cst f : ℝ) = ∑ j, y j * (-cst f : ℝ) := by rw [← Finset.sum_mul, hy.sum_eq, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hl j
  · calc _ ≤ ∑ j, y j * (cst f : ℝ) := Finset.sum_le_sum fun j _ => hr j
      _ = cst f := by rw [← Finset.sum_mul, hy.sum_eq, one_mul]

/-- Points of facets `f` and `g` on the same line through the origin are equal. -/
theorem eq_of_vec_eq_smul {f g : Fin 10} {x y : Fin 6 → ℝ} (hx : OnFacet f x) (hy : OnFacet g y)
    {μ : ℝ} (h : ∀ k, vec f x k = μ * vec g y k) : x = y := by
  have hvx : vec f x = fun k => μ * vec g y k := funext h
  have hcf : (cst f : ℝ) = μ * dotR (nrm f) (vec g y) := by
    rw [← dotR_smul, ← hvx, dotR_nrm_self hx]
  have hcg : dotR (nrm g) (vec f x) = μ * cst g := by
    rw [hvx, dotR_smul, dotR_nrm_self hy]
  have hpf : (0 : ℝ) < cst f := by exact_mod_cast cst_pos f
  have hpg : (0 : ℝ) < cst g := by exact_mod_cast cst_pos g
  have h1 := abs_dotR_nrm_le g hx
  have h2 := abs_dotR_nrm_le f hy
  rw [hcg, abs_mul, abs_of_pos hpg] at h1
  have hμ1 : |μ| ≤ 1 := by nlinarith
  have hμ2 : 1 ≤ |μ| := by
    have : (cst f : ℝ) = |μ| * |dotR (nrm f) (vec g y)| := by rw [← abs_mul, ← hcf, abs_of_pos hpf]
    nlinarith [abs_nonneg μ]
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ ({1, -1} : Finset ℤ), μ = σ := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp (le_antisymm hμ1 hμ2) with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h]⟩
  have hσ2 : (σ : ℝ) * σ = 1 := by
    rcases Finset.mem_insert.mp hσ with h | h
    · simp [h]
    · simp at h; simp [h]
  -- every vertex of `y` lies on facet `f`, with sign `σ`
  have hsum : ∑ j, y j * ((cst f : ℝ) - σ * (sgn g j * dotZ (nrm f) (vtx j))) = 0 := by
    have : ∑ j, y j * ((cst f : ℝ) - σ * (sgn g j * dotZ (nrm f) (vtx j))) =
        cst f - σ * dotR (nrm f) (vec g y) := by
      rw [dotR_vec, Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.sum_eq, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    linear_combination hcf
  have hon : ∀ j, y j ≠ 0 → j ∈ facet f ∧ sgn g j = σ * sgn f j := by
    intro j hj
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ y j * ((cst f : ℝ) - σ * (sgn g j * dotZ (nrm f) (vtx j))) := by
      intro j _
      refine mul_nonneg (hy.nonneg j) (sub_nonneg.mpr ?_)
      have := sgn_nrm_le f g j
      rcases Finset.mem_insert.mp hσ with h | h
      · rw [h]; push_cast; rw [one_mul]; exact_mod_cast this.2
      · rw [Finset.mem_singleton.mp h]; push_cast; rw [neg_one_mul, neg_le]
        exact_mod_cast this.1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
    have he : (σ * (sgn g j * dotZ (nrm f) (vtx j)) : ℝ) = cst f := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hj
      · linarith
    exact sgn_nrm_eq f g j (hy.supp j hj) σ hσ (by exact_mod_cast he)
  have hyf : OnFacet f y := ⟨hy.nonneg, hy.sum_eq, fun j hj => (hon j hj).1⟩
  have hvec : ∀ k, vec f x k = vec f y k := by
    intro k
    rw [h k, vec, vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : y j = 0
    · simp [hj]
    · rw [(hon j hj).2]; push_cast
      linear_combination (y j * sgn f j * vtx j k) * hσ2
  -- the three signed vertices of facet `f` are linearly independent
  have hdual : ∀ {z : Fin 6 → ℝ}, OnFacet f z → ∀ i ∈ facet f,
      dotR (dual f i) (vec f z) = z i * det f := by
    intro z hz i hi
    rw [dotR_vec, Finset.sum_eq_single i]
    · have := dual_spec f i i hi hi
      rw [ite_eq_left (c := i = i) rfl] at this
      rw [mul_assoc]; exact_mod_cast congrArg (fun t : ℤ => z i * (t : ℝ)) this
    · intro j _ hji
      by_cases hz0 : z j = 0
      · simp [hz0]
      · have := dual_spec f i j hi (hz.supp j hz0)
        rw [ite_eq_right (c := i = j) (Ne.symm hji)] at this
        rw [mul_assoc, ← Int.cast_mul, this, Int.cast_zero, mul_zero]
    · simp
  funext i
  by_cases hi : i ∈ facet f
  · have hd : (det f : ℝ) ≠ 0 := by exact_mod_cast det_ne f
    have := (hdual hx i hi).symm.trans ((congrArg (dotR (dual f i)) (funext hvec)).trans
      (hdual hyf i hi))
    exact mul_right_cancel₀ hd this
  · rw [not_imp_comm.mp (hx.supp i) hi, not_imp_comm.mp (hyf.supp i) hi]

/-- Coefficient matrices of `x² - y²`, `xy`, `xz`, `yz` and `x² + y² + z²`. -/
def quad : Fin 5 → Fin 3 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]]

/-- A quadratic form on `ℝ³` with integer coefficients. -/
noncomputable def quadR (q : Fin 3 → Fin 3 → ℤ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ k, ∑ l, (q k l : ℝ) * v k * v l

/-- The quadratic polynomial on `ℝ⁶` that agrees with `quadR q ∘ vec f` on every facet `f`. -/
noncomputable def form (q : Fin 3 → Fin 3 → ℤ) (x : Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * (eps i j * ∑ k, ∑ l, q k l * vtx i k * vtx j l : ℤ)

theorem quad_expand (Q : Fin 3 → Fin 3 → ℝ) (a : Fin 6 → ℝ) (W : Fin 6 → Fin 3 → ℝ) :
    ∑ k, ∑ l, Q k l * (∑ i, a i * W i k) * (∑ j, a j * W j l) =
      ∑ i, ∑ j, a i * a j * ∑ k, ∑ l, Q k l * W i k * W j l := by
  have e1 : ∀ k l, Q k l * (∑ i, a i * W i k) * (∑ j, a j * W j l) =
      ∑ i, ∑ j, a i * a j * (Q k l * W i k * W j l) := fun k l => by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  calc _ = ∑ k, ∑ l, ∑ i, ∑ j, a i * a j * (Q k l * W i k * W j l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => e1 k l
    _ = ∑ k, ∑ i, ∑ l, ∑ j, a i * a j * (Q k l * W i k * W j l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, a i * a j * (Q k l * W i k * W j l) := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, a i * a j * (Q k l * W i k * W j l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (Q k l * W i k * W j l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Finset.mul_sum]

theorem quadR_vec (q : Fin 3 → Fin 3 → ℤ) (f : Fin 10) (x : Fin 6 → ℝ) :
    quadR q (vec f x) = ∑ i, ∑ j, (x i * sgn f i) * (x j * sgn f j) *
      ∑ k, ∑ l, (q k l : ℝ) * vtx i k * vtx j l :=
  quad_expand (fun k l => (q k l : ℝ)) (fun i => x i * sgn f i) (fun i k => (vtx i k : ℝ))

theorem form_eq {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) (q : Fin 3 → Fin 3 → ℤ) :
    form q x = quadR q (vec f x) := by
  rw [quadR_vec, form]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  have := sgn_eps f i j (hx.supp i hi) (hx.supp j hj)
  have : (eps i j : ℝ) = sgn f i * sgn f j := by exact_mod_cast this.symm
  push_cast
  rw [this]
  ring

theorem quadR_four (v : Fin 3 → ℝ) : quadR (quad 4) v = ∑ k, v k ^ 2 := by
  simp [quadR, quad, Fin.sum_univ_three]
  ring

theorem vec_ne_zero {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) : vec f x ≠ 0 := by
  intro h
  have := dotR_nrm_self hx
  rw [h] at this
  have hp : (0 : ℝ) < cst f := by exact_mod_cast cst_pos f
  simp [dotR] at this
  linarith

theorem form_four_pos {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) : 0 < form (quad 4) x := by
  rw [form_eq hx, quadR_four]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (vec_ne_zero hx)
  exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hk) 2 |>.trans_eq (sq_abs _))
    (Finset.single_le_sum (fun k _ => sq_nonneg (vec f x k)) (Finset.mem_univ k))

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The unit vector in the direction of a nonzero vector of `ℝ³`. -/
noncomputable def unit (v : Fin 3 → ℝ) (hv : v ≠ 0) : Examples.Sphere 2 :=
  ⟨‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (by simpa using hv)⟩

theorem norm_toLp_sq (v : Fin 3 → ℝ) : ‖(WithLp.toLp 2 v : E 3)‖ ^ 2 = ∑ k, v k ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem rp2Veronese_unit {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) :
    rp2Veronese (unit (vec f x) (vec_ne_zero hx)) =
      WithLp.toLp 2 (fun m : Fin 4 => form (quad m.castSucc) x / form (quad 4) x) := by
  have hD := form_four_pos hx
  rw [form_eq hx, quadR_four, ← norm_toLp_sq] at hD ⊢
  ext m
  simp only [rp2Veronese, unit, PiLp.toLp_apply, form_eq hx]
  fin_cases m
  · simp [quadR, quad, Fin.sum_univ_three]
    field_simp
    ring
  all_goals simp [quadR, quad, Fin.sum_univ_three]; field_simp

theorem exists_smul_of_unit {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : unit u hu = unit v hv ∨ unit u hu = -unit v hv) : ∃ μ : ℝ, ∀ k, u k = μ * v k := by
  have hn : ‖(WithLp.toLp 2 u : E 3)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hu)
  have key : ∀ k, u k = ‖(WithLp.toLp 2 u : E 3)‖ * (unit u hu).val k := fun k => by
    simp [unit, hn]
  rcases h with h | h
  · refine ⟨‖(WithLp.toLp 2 u : E 3)‖ * ‖(WithLp.toLp 2 v : E 3)‖⁻¹, fun k => ?_⟩
    rw [key k, h]; simp [unit]; ring
  · refine ⟨-(‖(WithLp.toLp 2 u : E 3)‖ * ‖(WithLp.toLp 2 v : E 3)‖⁻¹), fun k => ?_⟩
    rw [key k, h]; simp [unit]; ring

theorem continuous_form (q : Fin 3 → Fin 3 → ℤ) : Continuous (form q) := by
  unfold form
  fun_prop

end TopComb.Embedding.Hemi

namespace TopComb.Embedding

open Hemi

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

theorem Hemi.exists_onFacet (x : rp2Six.space) : ∃ f, OnFacet f x.val := by
  obtain ⟨hnn, hsum, -, t, ht, hsub⟩ := x.property
  obtain ⟨f, rfl⟩ := facets_cover t ht
  exact ⟨f, hnn, hsum, fun i hi => hsub (mem_supp.mpr hi)⟩

noncomputable section

/-- The map `|Σ_{ℝP²}| → ℝP²`, `x ↦ [∑ᵢ xᵢ sᵢ wᵢ]`, where `x` lies on a facet with signs `sᵢ`. -/
def hemiIcosahedronMap : C(rp2Six.space, TauCeti.RealProjectiveSpace 2) where
  toFun x := TauCeti.RealProjectiveSpace.mk 2
    (unit (vec (exists_onFacet x).choose x.val) (vec_ne_zero (exists_onFacet x).choose_spec))
  continuous_toFun := by
    refine rp2Embedding_isEmbedding.continuous_iff.mpr ?_
    have h : (fun x : rp2Six.space => rp2Embedding (TauCeti.RealProjectiveSpace.mk 2
        (unit (vec (exists_onFacet x).choose x.val) (vec_ne_zero (exists_onFacet x).choose_spec))))
        = fun x => WithLp.toLp 2 (fun m : Fin 4 => form (quad m.castSucc) x.val /
          form (quad 4) x.val) := by
      funext x
      rw [rp2Embedding_mk, rp2Veronese_unit (exists_onFacet x).choose_spec]
    rw [Function.comp_def, h]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
    exact ((continuous_form _).comp continuous_subtype_val).div
      ((continuous_form _).comp continuous_subtype_val)
      fun x => (form_four_pos (exists_onFacet x).choose_spec).ne'

theorem hemiIcosahedronMap_injective : Function.Injective hemiIcosahedronMap := by
  intro x y h
  have h' := (TauCeti.RealProjectiveSpace.mk_eq_mk_iff _ _ _).mp h
  obtain ⟨μ, hμ⟩ := exists_smul_of_unit h'
  exact Subtype.ext (eq_of_vec_eq_smul (exists_onFacet x).choose_spec
    (exists_onFacet y).choose_spec hμ)

end

end TopComb.Embedding
