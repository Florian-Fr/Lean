module

public import TopComb.Index.HomogeneousHeight
public import TopComb.Rips.Plateau.JoinHeight
public import TopComb.Rips.Plateau.SimplexCoindexUpper
public import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# The height of the space of inscribed regular 5-simplices is at least 4

Let `F₄` be the space of regular `5`-simplices inscribed in `S⁴`, with the antipodal involution.
This file proves `ω(F₄)⁴ ≠ 0` for the Stiefel–Whitney class `ω`, i.e. `ht F₄ ≥ 4`
(`heightGE_simplexSpace_four`), and so `ht J₄ ≥ 9` for the join `J₄ = S⁴ ∗ F₄`
(`heightGE_simplexJoin_four`).

In the coordinates `(b₁, b₂, s₁, s₂, s₃)` of `ℝ⁵` let `P` be the simplex with the vertices
`√(2/5) d_i ± √(3/5) s_i`, where `d₁, d₂, d₃` are the vertices of a regular triangle in the plane of
`b₁, b₂` (`FiveSimplex.vertex`). There is `U ∈ SO(5)` with `U² = 1` and `U P = -P`. Let `r_t` be the
rotation by `t` in the plane `(b₁, b₂)`, and let `c_t` be the rotation by `t` in the plane
`(s₁, s₂)` and by `2t` in the plane `(b₁, s₃)`. Both are inverted by the conjugation with `U`. Let
`H' ⊆ SO(5)` be the subgroup that fixes `r_t P` for all `t`, and let `H` be the subgroup of the `g`
with `c_t⁻¹ g c_t ∈ H'` for all `t`. The right multiplication by `U` is a free involution of
`SO(5)`, `SO(5)/H` and `SO(5)/H'`, and `Z2.HomogeneousInvolution.heightGE_succ` gives

`1 ≤ ht SO(5) < ht (SO(5)/H) < ht (SO(5)/H') < ht F₄`

with a path from `1` to an element that conjugates `U` into `H`, the path `c_t` for `0 ≤ t ≤ π/4`,
and the path `r_t` for `0 ≤ t ≤ π/2`.

The value `ht F₄ = 4` is part of Proposition 5.9 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau
for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355. The lower bound is obtained there from
an odd map of a closed `4`-manifold to `F₄`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology
open scoped unitInterval RealInnerProductSpace Matrix

namespace TopComb.Rips.Plateau

open CriticalSphere CriticalSphere.RegularFrame

namespace FiveSimplex

/-! ### The simplex -/

/-- The vertices `√(2/5) d_i ± √(3/5) s_i`. -/
def coord : Fin 6 → Fin 5 → ℝ :=
  ![![-(√(2 / 5) / 2), √(3 / 10), √(3 / 5), 0, 0], ![-(√(2 / 5) / 2), √(3 / 10), -√(3 / 5), 0, 0],
    ![-(√(2 / 5) / 2), -√(3 / 10), 0, √(3 / 5), 0], ![-(√(2 / 5) / 2), -√(3 / 10), 0, -√(3 / 5), 0],
    ![√(2 / 5), 0, 0, 0, √(3 / 5)], ![√(2 / 5), 0, 0, 0, -√(3 / 5)]]

theorem inner_coord (i j : Fin 6) :
    ⟪(WithLp.toLp 2 (coord i) : SphereAmbient 4), WithLp.toLp 2 (coord j)⟫ =
      if i = j then 1 else -1 / 5 := by
  have h1 : √(2 / 5) * √(2 / 5) = 2 / 5 := Real.mul_self_sqrt (by norm_num)
  have h2 : √(3 / 10) * √(3 / 10) = 3 / 10 := Real.mul_self_sqrt (by norm_num)
  have h3 : √(3 / 5) * √(3 / 5) = 3 / 5 := Real.mul_self_sqrt (by norm_num)
  rw [EuclideanSpace.inner_toLp_toLp]
  generalize hp : √(2 / 5) = p at h1
  generalize hq : √(3 / 10) = q at h2
  generalize hb : √(3 / 5) = b at h3
  fin_cases i <;> fin_cases j <;>
    simp [coord, dotProduct, Fin.sum_univ_five, hp, hq, hb] <;> linarith

/-- The vertices as points of the sphere. -/
def vertex (i : Fin 6) : AngSphere (SphereAmbient 4) :=
  AngSphere.ofSphere ⟨WithLp.toLp 2 (coord i), by
    have h := inner_coord i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h.trans (one_pow 2).symm)⟩

theorem coe_vertex (i : Fin 6) : (vertex i : SphereAmbient 4) = WithLp.toLp 2 (coord i) := rfl

theorem vertex_injective : Function.Injective vertex := fun i j h => by
  by_contra hn
  have h1 := inner_coord i j
  rw [ite_eq_right hn, ← coe_vertex, ← coe_vertex, ← h, coe_vertex, inner_coord,
    ite_eq_left rfl] at h1
  norm_num at h1

open scoped Classical in
theorem vertices_regular : IsRegularSphereSimplex (Finset.univ.image vertex) := by
  refine ⟨?_, fun x hx y hy hxy => ?_⟩
  · rw [Finset.card_image_of_injective _ vertex_injective]
    simp [SphereAmbient]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have h := inner_coord i j
    rw [ite_eq_right fun h => hxy (congrArg vertex h)] at h
    rw [coe_vertex, coe_vertex, h]
    norm_num [SphereAmbient]

open scoped Classical in
theorem exists_point : ∃ P : SimplexSpace 4,
    P.1.1.weights.support = Finset.univ.image vertex :=
  ⟨(simplexSpaceEquiv 4).symm ⟨_, vertices_regular⟩, by
    rw [← coe_simplexSpaceEquiv, Equiv.apply_symm_apply]⟩

/-- The simplex `P`. -/
def point : SimplexSpace 4 := exists_point.choose

open scoped Classical in
theorem support_point : point.1.1.weights.support = Finset.univ.image vertex :=
  exists_point.choose_spec

theorem rotateLaw_point_eq (g : Rotation 4) {τ : Fin 6 → Fin 6} (hτ : Function.Surjective τ)
    (h : ∀ i, g.1 *ᵥ coord i = coord (τ i)) : rotateLaw g point = point := by
  classical
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, support_point, Finset.image_image]
  have h1 : rotatePoint g ∘ vertex = vertex ∘ τ := funext fun i =>
    AngSphere.ext (congrArg (WithLp.toLp 2) (h i))
  rw [h1, ← Finset.image_image, Finset.image_univ_of_surjective hτ]

theorem rotateLaw_point_eq_neg (g : Rotation 4) {τ : Fin 6 → Fin 6} (hτ : Function.Surjective τ)
    (h : ∀ i, g.1 *ᵥ coord i = -coord (τ i)) : rotateLaw g point = (-1 : ℤˣ) • point := by
  classical
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, support_smul_zeroMeanLaws, support_point, Finset.image_image]
  have h1 : rotatePoint g ∘ vertex = ((-1 : ℤˣ) • ·) ∘ vertex ∘ τ := funext fun i => by
    change _ = (-1 : ℤˣ) • vertex (τ i)
    rw [neg_one_units_smul]
    exact AngSphere.ext (congrArg (WithLp.toLp 2) (h i))
  rw [h1, ← Finset.image_image, ← Finset.image_image, Finset.image_univ_of_surjective hτ]

/-! ### The rotations -/

/-- An orthogonal matrix of determinant one as a rotation. -/
def rot (A : Matrix (Fin 5) (Fin 5) ℝ) (h : A * Aᵀ = 1) (hd : A.det = 1) : Rotation 4 :=
  ⟨A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h, hd⟩⟩

/-- The rotation by `t` in the plane `(b₁, b₂)`. -/
def rMat (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Real.cos t, -Real.sin t, 0, 0, 0; Real.sin t, Real.cos t, 0, 0, 0; 0, 0, 1, 0, 0;
    0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The rotation by `t` in the plane `(s₁, s₂)` and by `2t` in the plane `(b₁, s₃)`. -/
def cMat (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Real.cos (2 * t), 0, 0, 0, -Real.sin (2 * t); 0, 1, 0, 0, 0;
    0, 0, Real.cos t, -Real.sin t, 0; 0, 0, Real.sin t, Real.cos t, 0;
    Real.sin (2 * t), 0, 0, 0, Real.cos (2 * t)]

/-- The involution `U`, with `U P = -P`. -/
def uMat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, 1]

/-- The product `r_π U`, with `r_π U P = P`. -/
def wMat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, 1]

/-- The change of the signs of `s₁, s₂`. -/
def dMat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 1]

/-- The change of the signs of `s₁, s₃`. -/
def eMat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, -1]

/-- The rotation by `π/2` in the plane `(s₂, s₃)`. -/
def qMat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 1, 0]

/-- Entrywise check of an identity of products of explicit `5 × 5` matrices. -/
local macro "matrix_check" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, $ts,*]))

/-- The rotation `r_t`. -/
def r (t : ℝ) : Rotation 4 := rot (rMat t)
  (by
    have h := Real.sin_sq_add_cos_sq t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rMat, Matrix.mul_apply, Fin.sum_univ_five] <;>
      nlinarith)
  (by
    have h := Real.sin_sq_add_cos_sq t
    simp [rMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    nlinarith)

/-- The rotation `c_t`. -/
def c (t : ℝ) : Rotation 4 := rot (cMat t)
  (by
    have h := Real.sin_sq_add_cos_sq t
    have h' := Real.sin_sq_add_cos_sq (2 * t)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cMat, Matrix.mul_apply, Fin.sum_univ_five] <;>
      nlinarith)
  (by
    have h := Real.sin_sq_add_cos_sq t
    have h' := Real.sin_sq_add_cos_sq (2 * t)
    simp [cMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination h' + (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) * h)

/-- The rotation `U`. -/
def U : Rotation 4 := rot uMat (by matrix_check [uMat])
  (by simp [uMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])

/-- The rotation `r_π U`. -/
def W : Rotation 4 := rot wMat (by matrix_check [wMat])
  (by simp [wMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])

/-- The rotation `diag(1, 1, -1, -1, 1)`. -/
def D : Rotation 4 := rot dMat (by matrix_check [dMat])
  (by simp [dMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])

/-- The rotation `diag(1, 1, -1, 1, -1)`. -/
def E : Rotation 4 := rot eMat (by matrix_check [eMat])
  (by simp [eMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])

/-- The rotation by `π/2` in the plane `(s₂, s₃)`. -/
def Q : Rotation 4 := rot qMat (by matrix_check [qMat])
  (by simp [qMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])

theorem r_zero : r 0 = 1 := Subtype.ext (by change rMat 0 = 1; matrix_check [rMat])

theorem c_zero : c 0 = 1 := Subtype.ext (by change cMat 0 = 1; matrix_check [cMat])

theorem U_mul_U : U * U = 1 := Subtype.ext (by change uMat * uMat = 1; matrix_check [uMat])

theorem U_mul_r (t : ℝ) : U * r t = r (-t) * U :=
  Subtype.ext (by change uMat * rMat t = rMat (-t) * uMat; matrix_check [uMat, rMat])

theorem U_mul_c (t : ℝ) : U * c t = c (-t) * U :=
  Subtype.ext (by change uMat * cMat t = cMat (-t) * uMat; matrix_check [uMat, cMat])

theorem D_mul_r (t : ℝ) : D * r t = r t * D :=
  Subtype.ext (by change dMat * rMat t = rMat t * dMat; matrix_check [dMat, rMat])

theorem E_mul_r (t : ℝ) : E * r t = r t * E :=
  Subtype.ext (by change eMat * rMat t = rMat t * eMat; matrix_check [eMat, rMat])

theorem D_mul_c (t : ℝ) : D * c t = c t * D :=
  Subtype.ext (by change dMat * cMat t = cMat t * dMat; matrix_check [dMat, cMat])

theorem E_mul_Q : E * Q = Q * D :=
  Subtype.ext (by change eMat * qMat = qMat * dMat; matrix_check [eMat, qMat, dMat])

theorem U_mul_r_pi_div_two : U * r (Real.pi / 2) = r (Real.pi / 2) * W :=
  Subtype.ext (by
    change uMat * rMat (Real.pi / 2) = rMat (Real.pi / 2) * wMat
    matrix_check [uMat, rMat, wMat])

theorem U_mul_c_pi_div_four : U * c (Real.pi / 4) = c (Real.pi / 4) * E :=
  Subtype.ext (by
    change uMat * cMat (Real.pi / 4) = cMat (Real.pi / 4) * eMat
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    matrix_check [uMat, cMat, eMat, h])

theorem continuous_r : Continuous r :=
  Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [rMat] <;> fun_prop) _

theorem continuous_c : Continuous c :=
  Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [cMat] <;> fun_prop) _

theorem rotateLaw_U : rotateLaw U point = (-1 : ℤˣ) • point :=
  rotateLaw_point_eq_neg U (τ := ![2, 3, 0, 1, 5, 4]) (by decide) fun i => by
    change uMat *ᵥ _ = _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [uMat, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

theorem rotateLaw_W : rotateLaw W point = point :=
  rotateLaw_point_eq W (τ := ![3, 2, 1, 0, 4, 5]) (by decide) fun i => by
    change wMat *ᵥ _ = _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [wMat, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

theorem rotateLaw_D : rotateLaw D point = point :=
  rotateLaw_point_eq D (τ := ![1, 0, 3, 2, 4, 5]) (by decide) fun i => by
    change dMat *ᵥ _ = _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [dMat, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

theorem rotateLaw_E : rotateLaw E point = point :=
  rotateLaw_point_eq E (τ := ![1, 0, 2, 3, 5, 4]) (by decide) fun i => by
    change eMat *ᵥ _ = _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [eMat, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-! ### The subgroups -/

/-- The subgroup `H'` that fixes the simplices `r_t P` for all `t`. -/
def subgroupR : Subgroup (Rotation 4) where
  carrier := {g | ∀ t, rotateLaw g (rotateLaw (r t) point) = rotateLaw (r t) point}
  one_mem' := fun _ => rotateLaw_one _
  mul_mem' := fun ha hb t => by rw [rotateLaw_mul, hb t, ha t]
  inv_mem' := fun {g} hg t => by
    conv_lhs => rw [← hg t]
    rw [← rotateLaw_mul, inv_mul_cancel, rotateLaw_one]

theorem mem_subgroupR {g : Rotation 4} :
    g ∈ subgroupR ↔ ∀ t, rotateLaw g (rotateLaw (r t) point) = rotateLaw (r t) point := Iff.rfl

/-- The subgroup `H` of the rotations `g` with `c_t⁻¹ g c_t ∈ H'` for all `t`. -/
def subgroupC : Subgroup (Rotation 4) where
  carrier := {g | ∀ t, (c t)⁻¹ * g * c t ∈ subgroupR}
  one_mem' := fun t => by simp
  mul_mem' := fun {a b} ha hb t => by
    convert subgroupR.mul_mem (ha t) (hb t) using 1
    group
  inv_mem' := fun {g} hg t => by
    convert subgroupR.inv_mem (hg t) using 1
    group

theorem isClosed_subgroupR : IsClosed (subgroupR : Set (Rotation 4)) := by
  have h : (subgroupR : Set (Rotation 4)) =
      ⋂ t, {g | rotateLaw g (rotateLaw (r t) point) = rotateLaw (r t) point} := by
    ext g
    simp [mem_subgroupR]
  rw [h]
  exact isClosed_iInter fun t => isClosed_eq (continuous_rotateLaw_fixed _) continuous_const

theorem isClosed_subgroupC : IsClosed (subgroupC : Set (Rotation 4)) := by
  have h : (subgroupC : Set (Rotation 4)) =
      ⋂ t, (fun g => (c t)⁻¹ * g * c t) ⁻¹' (subgroupR : Set (Rotation 4)) := by
    ext g
    simp [subgroupC]
  rw [h]
  exact isClosed_iInter fun t => isClosed_subgroupR.preimage (by fun_prop)

theorem conj_mem_subgroupR {g : Rotation 4} (hg : g ∈ subgroupR) : U⁻¹ * g * U ∈ subgroupR :=
  fun t => by
    have h : rotateLaw g (rotateLaw U (rotateLaw (r t) point)) =
        rotateLaw U (rotateLaw (r t) point) := by
      rw [← rotateLaw_mul U, U_mul_r, rotateLaw_mul (r (-t)), rotateLaw_U, rotateLaw_units_smul,
        rotateLaw_units_smul, hg]
    rw [rotateLaw_mul, rotateLaw_mul, h, ← rotateLaw_mul, inv_mul_cancel, rotateLaw_one]

theorem conj_mem_subgroupC {g : Rotation 4} (hg : g ∈ subgroupC) : U⁻¹ * g * U ∈ subgroupC :=
  fun t => by
    have h := conj_mem_subgroupR (hg (-t))
    have h1 : c (-t) = U * c t * U⁻¹ := by rw [U_mul_c, mul_inv_cancel_right]
    rw [h1] at h
    convert h using 1
    group

theorem U_notMem_subgroupR : U ∉ subgroupR := fun h => by
  have h1 := h 0
  rw [r_zero, rotateLaw_one, rotateLaw_U] at h1
  have := isCancelSMul_simplexSpace (m := 4) (by norm_num)
  exact Z2.neg_one_smul_ne point h1

theorem subgroupC_le : subgroupC ≤ subgroupR := fun g hg => by
  have h := hg 0
  rwa [c_zero, inv_one, one_mul, mul_one] at h

theorem mem_subgroupR_of_commute {g : Rotation 4} (h : ∀ t, g * r t = r t * g)
    (hg : rotateLaw g point = point) : g ∈ subgroupR := fun t => by
  rw [← rotateLaw_mul, h, rotateLaw_mul, hg]

theorem D_mem_subgroupC : D ∈ subgroupC := fun t => by
  rw [mul_assoc, D_mul_c, inv_mul_cancel_left]
  exact mem_subgroupR_of_commute D_mul_r rotateLaw_D

/-! ### The three steps -/

/-- The free involution of `SO(5)` by `U`. -/
def involutionOne : Z2.HomogeneousInvolution (Rotation 4) where
  H := ⊥
  u := U
  isClosed := by simp
  sq_mem := by rw [U_mul_U]; exact one_mem _
  conj_mem := fun h hh => by simp [Subgroup.mem_bot.1 hh]
  notMem := fun h => U_notMem_subgroupR (by rw [Subgroup.mem_bot.1 h]; exact one_mem _)

/-- The free involution of `SO(5)/H` by `U`. -/
def involutionC : Z2.HomogeneousInvolution (Rotation 4) where
  H := subgroupC
  u := U
  isClosed := isClosed_subgroupC
  sq_mem := by rw [U_mul_U]; exact one_mem _
  conj_mem := fun _ => conj_mem_subgroupC
  notMem := fun h => U_notMem_subgroupR (subgroupC_le h)

/-- The free involution of `SO(5)/H'` by `U`. -/
def involutionR : Z2.HomogeneousInvolution (Rotation 4) where
  H := subgroupR
  u := U
  isClosed := isClosed_subgroupR
  sq_mem := by rw [U_mul_U]; exact one_mem _
  conj_mem := fun _ => conj_mem_subgroupR
  notMem := U_notMem_subgroupR

theorem heightGE_involutionC : Z2.HeightGE involutionC.Space 2 := by
  let p : Path (1 : Rotation 4) (c (Real.pi / 4) * Q) := PathConnectedSpace.somePath _ _
  refine involutionOne.heightGE_succ_space (d' := involutionC) rfl involutionOne.heightGE_one
    p.toContinuousMap p.source (fun h hh t => ?_) ?_
  · rw [Subgroup.mem_bot.1 hh, mul_one, inv_mul_cancel]
    exact one_mem _
  · have h1 : p.toContinuousMap 1 = c (Real.pi / 4) * Q := p.target
    rw [h1]
    change (c (Real.pi / 4) * Q)⁻¹ * U * (c (Real.pi / 4) * Q) ∈ subgroupC
    have h2 : U * (c (Real.pi / 4) * Q) = c (Real.pi / 4) * Q * D := by
      rw [← mul_assoc, U_mul_c_pi_div_four, mul_assoc, E_mul_Q, mul_assoc]
    rw [mul_assoc, h2, inv_mul_cancel_left]
    exact D_mem_subgroupC

theorem heightGE_involutionR : Z2.HeightGE involutionR.Space 3 := by
  refine involutionC.heightGE_succ_space (d' := involutionR) rfl heightGE_involutionC
    ⟨fun t : I => c (Real.pi / 4 * t), continuous_c.comp (by fun_prop)⟩ ?_
    (fun h hh t => hh _) ?_
  · change c (Real.pi / 4 * (0 : ℝ)) = 1
    rw [mul_zero, c_zero]
  · change (c (Real.pi / 4 * (1 : ℝ)))⁻¹ * U * c (Real.pi / 4 * (1 : ℝ)) ∈ subgroupR
    rw [mul_one, mul_assoc, U_mul_c_pi_div_four, inv_mul_cancel_left]
    exact mem_subgroupR_of_commute E_mul_r rotateLaw_E

end FiveSimplex

open FiveSimplex in
/-- **`ω(F₄)⁴ ≠ 0`** for the space `F₄` of regular `5`-simplices inscribed in `S⁴`: the lower bound
`ht F₄ ≥ 4` in Proposition 5.9 of arXiv:2612.10355. -/
theorem heightGE_simplexSpace_four : Z2.HeightGE (SimplexSpace 4) 4 := by
  have := isCancelSMul_simplexSpace (m := 4) (by norm_num)
  refine involutionR.heightGE_succ heightGE_involutionR
    ⟨fun g => rotateLaw g point, continuous_rotateLaw_fixed _⟩ (fun g => ?_)
    ⟨fun t : I => r (Real.pi / 2 * t), continuous_r.comp (by fun_prop)⟩ ?_
    (fun g h hh t => ?_) fun g => ?_
  · change rotateLaw (g * U) point = (-1 : ℤˣ) • rotateLaw g point
    rw [rotateLaw_mul, rotateLaw_U, rotateLaw_units_smul]
  · change r (Real.pi / 2 * (0 : ℝ)) = 1
    rw [mul_zero, r_zero]
  · change rotateLaw (g * h * r (Real.pi / 2 * t)) point = rotateLaw (g * r (Real.pi / 2 * t)) point
    rw [rotateLaw_mul, rotateLaw_mul, rotateLaw_mul, hh]
  · change rotateLaw (g * U * r (Real.pi / 2 * (1 : ℝ))) point =
      rotateLaw (g * r (Real.pi / 2 * (1 : ℝ))) point
    rw [mul_one, mul_assoc, U_mul_r_pi_div_two, ← mul_assoc, rotateLaw_mul, rotateLaw_W]

/-- `ht F₄ ≥ 4`. -/
theorem four_le_ht_simplexSpace_four : ((4 : ℕ) : WithBot ℕ∞) ≤ Z2.ht (SimplexSpace 4) :=
  Z2.le_ht_iff.2 heightGE_simplexSpace_four

/-- `ht J₄ ≥ 9`. -/
theorem nine_le_ht_simplexJoin_four : ((9 : ℕ) : WithBot ℕ∞) ≤ Z2.ht (SimplexJoin 4) := by
  rw [ht_simplexJoin (by norm_num)]
  exact add_le_add_right four_le_ht_simplexSpace_four ((5 : ℕ) : WithBot ℕ∞)

end TopComb.Rips.Plateau
