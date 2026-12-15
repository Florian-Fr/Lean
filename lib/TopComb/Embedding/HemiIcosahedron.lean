module

public import TopComb.Embedding.ProjectiveComplexes
public import TopComb.Embedding.ProjectivePlanes

@[expose] public section

/-!
# The six-vertex complex is homeomorphic to `ℝP²`

The realization of the six-vertex complex `rp2Six` (the hemi-icosahedron) is homeomorphic to the
real projective plane (`hemiIcosahedronHomeomorph`); the continuous injection is used for
Corollary 1.1 of arXiv:2010.11996 for the manifold `ℝP²`, and the homeomorphism for the example
`Z(K₆ ∖ C₅)` of arXiv:2210.11316. The six vertices are sent to the lines through
`(0, 2, 3), (0, -2, 3), (3, 0, 2), (2, 3, 0), (-2, 3, 0), (3, 0, -2)`, half of the vertices of a
slightly perturbed icosahedron, and a point `x` of the facet `F` goes to the line through
`∑ᵢ xᵢ sᵢ wᵢ`, for a choice of signs `sᵢ = ±1` on `F`. The signs are those for which the twenty
signed triangles `±{sᵢ wᵢ}` are the faces of the polytope `conv {±wᵢ}`, so the map is the radial
projection of its boundary followed by the antipodal quotient.

Continuity is read off the composite with the embedding `ℝP² → ℝ⁴`, which is a rational
function of `x` independent of the facet. Injectivity uses, for every facet `F`, an integer
normal vector `n_F` with `⟨n_F, sᵢ wᵢ⟩ = c_F` on `F` and `|⟨n_F, wⱼ⟩| < c_F` off `F`, and the
linear independence of the three signed vertices of `F`. Surjectivity: for a nonzero `u ∈ ℝ³`,
choose the facet `F` and the sign `±` for which `±⟨n_F, u⟩ / c_F` is largest; comparing with the
facet across each edge of `F` (`adj_spec`) shows that `±u` is a nonnegative combination of the
signed vertices of `F`. All integer identities are checked by `decide`. The realization is
compact, so the continuous bijection is a homeomorphism.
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

/-! ### Surjectivity -/

/-- For a facet `f` and a vertex `i ∈ f`, the facet `adj f i` contains the two other vertices of
`f`, with the signs `adjSgn f i * sgn f j`. -/
def adj : Fin 10 → Fin 6 → Fin 10 :=
  ![![5, 1, 2, 0, 0, 0], ![8, 0, 4, 0, 0, 0], ![7, 3, 0, 0, 0, 0], ![9, 0, 0, 0, 2, 4],
    ![6, 0, 0, 3, 1, 0], ![0, 9, 6, 0, 0, 0], ![0, 4, 0, 5, 7, 0], ![0, 8, 0, 2, 0, 6],
    ![0, 0, 7, 9, 0, 1], ![0, 0, 3, 0, 8, 5]]

/-- The relative sign of the facet `adj f i`. -/
def adjSgn : Fin 10 → Fin 6 → ℤ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 1], ![-1, 0, 0, 0, 1, 1],
    ![-1, 0, 0, 1, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, -1, 0, 1, 1, 0], ![0, -1, 0, 1, 0, 1],
    ![0, 0, -1, 1, 0, 1], ![0, 0, -1, 0, 1, 1]]

/-- `c_f ε ⟨n_g, sᵢ wᵢ⟩ - c_g c_f` for `g = adj f i` and `ε = adjSgn f i`. -/
def lam (f : Fin 10) (i : Fin 6) : ℤ :=
  cst f * adjSgn f i * dotZ (nrm (adj f i)) (fun k => sgn f i * vtx i k) - cst (adj f i) * cst f

/-- `c_f ε n_g - c_g n_f` vanishes on the two signed vertices of `f` other than `i`, so it is a
multiple of the dual vector of `i`, with a negative factor. -/
theorem adj_spec : ∀ f i, i ∈ facet f → adjSgn f i * adjSgn f i = 1 ∧ lam f i < 0 ∧
    ∀ k, det f * (cst f * adjSgn f i * nrm (adj f i) k - cst (adj f i) * nrm f k) =
      lam f i * dual f i k := by decide

/-- The dual vectors invert the matrix of the signed vertices of a facet. -/
theorem sum_sgn_vtx_dual : ∀ f k l, ∑ i, sgn f i * vtx i k * dual f i l =
    if k = l then det f else 0 := by decide

theorem dual_eq_zero : ∀ f i, i ∉ facet f → dual f i = 0 := by decide

theorem facet_mem : ∀ f, facet f ∈ rp2SixFacets := by decide

/-- Every line through the origin of `ℝ³` meets the cone over the signed vertices of some facet:
choose the facet and the sign for which `±⟨n_F, u⟩ / c_F` is largest. -/
theorem exists_onFacet_vec (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    ∃ f x, OnFacet f x ∧ ∃ c : ℝ, c ≠ 0 ∧ vec f x = fun k => c * u k := by
  classical
  obtain ⟨⟨f, b⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 10 × Bool))
    (fun p => (if p.2 then (1 : ℝ) else -1) * dotR (nrm p.1) u / cst p.1) Finset.univ_nonempty
  set s : ℝ := if b then 1 else -1 with hsdef
  have hs : s * s = 1 := by by_cases hb : b <;> simp [hsdef, hb]
  set u' : Fin 3 → ℝ := fun k => s * u k with hu'
  have hpos : ∀ g, (0 : ℝ) < cst g := fun g => by exact_mod_cast cst_pos g
  -- maximality for `u'`
  have hmax' : ∀ g (ε : ℝ), ε * ε = 1 → ε * dotR (nrm g) u' / cst g ≤ dotR (nrm f) u' / cst f := by
    intro g ε hε
    have hε' : ε = 1 ∨ ε = -1 := by
      have : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hb' : ∃ b' : Bool, (if b' then (1 : ℝ) else -1) = ε * s := by
      rcases hε' with rfl | rfl <;> by_cases hb : b <;> simp [hsdef, hb]
    obtain ⟨b', hb'⟩ := hb'
    have := hmax ⟨g, b'⟩ (Finset.mem_univ _)
    simp only [hb'] at this
    rw [hu', dotR_smul, dotR_smul]
    calc ε * (s * dotR (nrm g) u) / cst g = ε * s * dotR (nrm g) u / cst g := by ring
      _ ≤ s * dotR (nrm f) u / cst f := this
  set a : Fin 6 → ℝ := fun i => dotR (dual f i) u' / det f with hadef
  have hdet : (det f : ℝ) ≠ 0 := by exact_mod_cast det_ne f
  have ha0 : ∀ i, i ∉ facet f → a i = 0 := fun i hi => by
    simp [hadef, dual_eq_zero f i hi, dotR]
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    by_cases hi : i ∈ facet f
    · obtain ⟨hε, hl, hk⟩ := adj_spec f i hi
      set g := adj f i
      set ε : ℤ := adjSgn f i
      have hε' : (ε : ℝ) * ε = 1 := by exact_mod_cast hε
      have key : (det f : ℝ) * (cst f * ε * dotR (nrm g) u' - cst g * dotR (nrm f) u') =
          lam f i * dotR (dual f i) u' := by
        simp only [dotR, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := congrArg (Int.cast : ℤ → ℝ) (hk k)
        push_cast at this
        linear_combination (u' k) * this
      have hle : (cst f : ℝ) * ε * dotR (nrm g) u' - cst g * dotR (nrm f) u' ≤ 0 := by
        have h := hmax' g ε hε'
        rw [div_le_div_iff₀ (hpos g) (hpos f)] at h
        nlinarith
      have hl' : (lam f i : ℝ) < 0 := by exact_mod_cast hl
      have : (lam f i : ℝ) * a i ≤ 0 := by
        rw [hadef, mul_div_assoc', ← key, mul_div_cancel_left₀ _ hdet]
        exact hle
      by_contra hneg
      push Not at hneg
      nlinarith
    · rw [ha0 i hi]
  -- `u'` is the combination of the signed vertices with coefficients `a`
  have hrec : ∀ k, ∑ i, a i * sgn f i * vtx i k = u' k := by
    intro k
    have hr : ∀ l, ∑ i, (sgn f i : ℝ) * vtx i k * dual f i l = if k = l then det f else 0 := by
      intro l
      have := congrArg (Int.cast : ℤ → ℝ) (sum_sgn_vtx_dual f k l)
      push_cast at this
      rw [this]; split_ifs <;> simp
    calc ∑ i, a i * sgn f i * vtx i k
        = ∑ l, u' l / det f * ∑ i, (sgn f i : ℝ) * vtx i k * dual f i l := by
          simp only [hadef, dotR, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = u' k := by
          simp only [hr]
          push_cast
          simp [mul_ite, hdet]
  set S := ∑ i, a i with hS
  have hSpos : 0 < S := by
    rcases (Finset.sum_nonneg fun i _ => ha i).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h.symm
      apply hu
      funext k
      have h1 := hrec k
      simp only [hz _ (Finset.mem_univ _), zero_mul, Finset.sum_const_zero, hu'] at h1
      have : s * (s * u k) = 0 := by rw [← h1]; ring
      rw [← mul_assoc, hs, one_mul] at this
      exact this
  refine ⟨f, fun i => a i / S, ⟨fun i => div_nonneg (ha i) hSpos.le, ?_, fun i hi => ?_⟩,
    s / S, div_ne_zero (by by_cases hb : b <;> simp [hsdef, hb]) hSpos.ne', ?_⟩
  · rw [← Finset.sum_div, ← hS, div_self hSpos.ne']
  · by_contra hf
    exact hi (by rw [ha0 i hf, zero_div])
  · funext k
    simp only [vec]
    have := hrec k
    rw [hu'] at this
    calc ∑ i, a i / S * sgn f i * vtx i k = (∑ i, a i * sgn f i * vtx i k) / S := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = s / S * u k := by rw [this]; ring

/-- Two facets containing the support of `x` give the same line: `vec g x = ± vec f x`. -/
theorem vec_eq_smul_of_onFacet {f g : Fin 10} {x : Fin 6 → ℝ} (hf : OnFacet f x)
    (hg : OnFacet g x) : ∃ σ : ℝ, σ ≠ 0 ∧ vec g x = fun k => σ * vec f x k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    have := hf.sum_eq
    simp [h] at this
  have hf₀ := hf.supp i₀ hi₀
  have hg₀ := hg.supp i₀ hi₀
  refine ⟨sgn g i₀ * sgn f i₀, ?_, ?_⟩
  · have h1 := sgn_sq f i₀ hf₀
    have h2 := sgn_sq g i₀ hg₀
    intro h
    have : ((sgn g i₀ * sgn f i₀ : ℤ) : ℝ) = 0 := by exact_mod_cast h
    have h3 : (sgn g i₀ * sgn f i₀) * (sgn g i₀ * sgn f i₀) = 1 := by
      linear_combination (sgn g i₀ * sgn g i₀) * h1 + h2
    have : sgn g i₀ * sgn f i₀ = 0 := by exact_mod_cast this
    rw [this] at h3; simp at h3
  · funext k
    simp only [vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · have e1 := sgn_eps f i₀ i hf₀ (hf.supp i hi)
      have e2 := sgn_eps g i₀ i hg₀ (hg.supp i hi)
      have h2 := sgn_sq g i₀ hg₀
      have : sgn g i = sgn g i₀ * sgn f i₀ * sgn f i := by
        linear_combination (-(sgn g i₀)) * e1 + (sgn g i₀) * e2 - (sgn g i) * h2
      rw [this]; push_cast; ring


theorem unit_congr {v w : Fin 3 → ℝ} (h : v = w) (hv : v ≠ 0) (hw : w ≠ 0) :
    unit v hv = unit w hw := by
  subst h; rfl

/-- A nonzero multiple of a unit vector `y` spans the line of `y`. -/
theorem mk_unit_smul (y : Examples.Sphere 2) {c : ℝ} (hc : c ≠ 0)
    (h : (fun k => c * (y : E 3) k) ≠ 0) :
    TauCeti.RealProjectiveSpace.mk 2 (unit (fun k => c * (y : E 3) k) h) =
      TauCeti.RealProjectiveSpace.mk 2 y := by
  have hy : ‖(y : E 3)‖ = 1 := by simp
  have hsm : (WithLp.toLp 2 (fun k => c * (y : E 3) k) : E 3) = c • (y : E 3) := by
    ext k; simp
  have hval : ((unit (fun k => c * (y : E 3) k) h : Examples.Sphere 2) : E 3) =
      (c / |c|) • (y : E 3) := by
    simp only [unit]
    rw [hsm, norm_smul, hy, Real.norm_eq_abs, mul_one, smul_smul, inv_mul_eq_div]
  rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · right
    apply Subtype.ext
    rw [hval, abs_of_neg hneg, div_neg, div_self hc]
    simp
  · left
    apply Subtype.ext
    rw [hval, abs_of_pos hpos, div_self hc, one_smul]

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

theorem Hemi.mem_space_of_onFacet {f : Fin 10} {x : Fin 6 → ℝ} (hx : OnFacet f x) :
    x ∈ rp2Six.space := by
  refine ⟨hx.nonneg, hx.sum_eq, ?_, facet f, facet_mem f, fun i hi => hx.supp i (mem_supp.1 hi)⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    have := hx.sum_eq
    simp [h] at this
  exact ⟨i, mem_supp.2 hi⟩

/-- `hemiIcosahedronMap` is onto: every line through the origin meets the boundary of the
polytope `conv {±wᵢ}` in a signed triangle. -/
theorem hemiIcosahedronMap_surjective : Function.Surjective hemiIcosahedronMap := by
  intro P
  obtain ⟨y, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 P
  have hu : (fun k => (y : E 3) k) ≠ 0 := by
    intro h
    have hy : ‖(y : E 3)‖ = 1 := by simp
    have : (y : E 3) = 0 := by ext k; exact congrFun h k
    rw [this, norm_zero] at hy
    exact zero_ne_one hy
  obtain ⟨f, x, hx, c, hc, hvec⟩ := exists_onFacet_vec _ hu
  refine ⟨⟨x, mem_space_of_onFacet hx⟩, ?_⟩
  have hg := (exists_onFacet ⟨x, mem_space_of_onFacet hx⟩).choose_spec
  obtain ⟨σ, hσ, hσv⟩ := vec_eq_smul_of_onFacet hx hg
  have hv : vec (exists_onFacet ⟨x, mem_space_of_onFacet hx⟩).choose x =
      fun k => (σ * c) * (y : E 3) k := by
    rw [hσv, hvec]; funext k; ring
  show TauCeti.RealProjectiveSpace.mk 2 (unit _ _) = _
  rw [unit_congr hv _ (by rw [← hv]; exact vec_ne_zero hg)]
  exact mk_unit_smul y (mul_ne_zero hσ hc) _

theorem Hemi.isCompact_onFacet (f : Fin 10) : IsCompact {x : Fin 6 → ℝ | OnFacet f x} := by
  have hset : {x : Fin 6 → ℝ | OnFacet f x} = (⋂ i, {x : Fin 6 → ℝ | 0 ≤ x i}) ∩
      {x | ∑ i, x i = 1} ∩ ⋂ i ∈ (facet f)ᶜ, {x : Fin 6 → ℝ | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    exact ⟨fun h => ⟨⟨h.nonneg, h.sum_eq⟩, fun i hi => by_contra fun h' => hi (h.supp i h')⟩,
      fun h => ⟨h.1.1, h.1.2, fun i hi => by_contra fun h' => hi (h.2 i h')⟩⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [hset]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 6 → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.nonneg i), ← hx.sum_eq]
    exact Finset.single_le_sum (fun j _ => hx.nonneg j) (Finset.mem_univ i)

instance : CompactSpace rp2Six.space := by
  refine isCompact_iff_compactSpace.1 ?_
  have : rp2Six.space = ⋃ f, {x : Fin 6 → ℝ | OnFacet f x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx => exists_onFacet ⟨x, hx⟩, fun ⟨f, hf⟩ => mem_space_of_onFacet hf⟩
  rw [this]
  exact isCompact_iUnion isCompact_onFacet

/-- The realization of the six-vertex complex `rp2Six` is homeomorphic to `ℝP²`, by
`hemiIcosahedronMap`. -/
def hemiIcosahedronHomeomorph : rp2Six.space ≃ₜ TauCeti.RealProjectiveSpace 2 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hemiIcosahedronMap_injective, hemiIcosahedronMap_surjective⟩)
    hemiIcosahedronMap.continuous

theorem hemiIcosahedronHomeomorph_apply (x : rp2Six.space) :
    hemiIcosahedronHomeomorph x = hemiIcosahedronMap x := rfl

end

end TopComb.Embedding
