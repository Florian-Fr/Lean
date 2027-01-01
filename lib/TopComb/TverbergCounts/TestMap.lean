module

public import TopComb.Index.PFoldPoints
public import TopComb.TverbergCounts.Basic
public import Mathlib.Analysis.Convex.Combination

/-!
# The test map of a map of the simplex

Let `Λ` be a finite set of labels and `f : Δ_n → ℝ^d`. The test map of `f` sends the point
`∑_c t_c x_c` of the join of the copies of `Δ_n` indexed by `Λ` to the family of the vectors
`t_c (1, f(x_c)) - |Λ|⁻¹ ∑_b t_b (1, f(x_b))` in `ℝ^{d+1}`. This is formula (4) of arXiv:2610.32086.

* `TopComb.TverbergCounts.TestSpace`: the Euclidean space `W^{⊕(d+1)}` of the families
  `(y_c)_{c ∈ Λ}` in `ℝ^{d+1}` with sum zero, and its dimension (`finrank_testSpace`);
* `TopComb.TverbergCounts.testRep`: the action of a group that acts on the labels;
* `TopComb.TverbergCounts.testMap`, `TopComb.TverbergCounts.testMap_smul`: the test map and its
  equivariance;
* `TopComb.TverbergCounts.isTverbergFace_of_testMap_eq_zero`: **the configuration space test map
  scheme** (Lemma 2.3 of arXiv:2610.32086), for arbitrary maps;
* `TopComb.TverbergCounts.testMap_affine`: the test map of an affine map is affine (Lemma 2.1), and
  `TopComb.TverbergCounts.inner_testVertex` computes the scalar products with its values on the
  vertices (Lemma 2.2);
* `TopComb.TverbergCounts.exists_forall_inner_neg`: for an affine map and a set `σ` of vertices that
  is not a Tverberg face there is a vector with negative scalar products with the values on `σ`.
-/

@[expose] public section

noncomputable section

open Finset Module TopologicalSpace
open TopComb.PFoldPoints (wt testCoord)

namespace TopComb.TverbergCounts

variable {Λ : Type} [Fintype Λ] {n d : ℕ}

/-! ### The space -/

variable (Λ d) in
/-- The families `(y_c)_{c ∈ Λ}` of vectors of `ℝ^{d+1}`. -/
abbrev Columns : Type := PiLp 2 fun _ : Λ => EuclideanSpace ℝ (Fin (d + 1))

variable (Λ d) in
/-- The sum of the columns. -/
def columnSum : Columns Λ d →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := ∑ c, y c
  map_add' y z := by simp [sum_add_distrib]
  map_smul' t y := by simp [smul_sum]

variable (Λ d) in
/-- The space `W^{⊕(d+1)}`, `W = {w ∈ ℝ^Λ | ∑_c w_c = 0}`: the families `(y_c)_{c ∈ Λ}` of vectors
of `ℝ^{d+1}` with sum zero. The vectors `y_c` are the columns of the matrices in Section 2.1 of
arXiv:2610.32086. -/
def TestSpace : Submodule ℝ (Columns Λ d) := LinearMap.ker (columnSum Λ d)

theorem mem_testSpace {y : Columns Λ d} : y ∈ TestSpace Λ d ↔ ∑ c, y c = 0 := Iff.rfl

variable (Λ d) in
theorem finrank_testSpace [Nonempty Λ] :
    finrank ℝ (TestSpace Λ d) = (d + 1) * (Fintype.card Λ - 1) := by
  classical
  obtain ⟨c⟩ := ‹Nonempty Λ›
  have hs : Function.Surjective (columnSum Λ d) := fun v =>
    ⟨WithLp.toLp 2 (Pi.single c v), by simp [columnSum]⟩
  have h := (columnSum Λ d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_euclideanSpace_fin] at h
  have h1 : finrank ℝ (Columns Λ d) = Fintype.card Λ * (d + 1) := by
    rw [(WithLp.linearEquiv 2 ℝ (∀ _ : Λ, EuclideanSpace ℝ (Fin (d + 1)))).finrank_eq,
      finrank_pi_fintype]
    simp
  rw [h1] at h
  change finrank ℝ (LinearMap.ker (columnSum Λ d)) = _
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card Λ = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨c⟩)).symm⟩
  rw [hm] at h ⊢
  rw [Nat.add_sub_cancel]
  linarith

variable (Λ d) in
/-- The projection to `W^{⊕(d+1)}`: subtract the mean value of the columns. -/
def center : Columns Λ d →ₗ[ℝ] TestSpace Λ d where
  toFun z := ⟨WithLp.toLp 2 fun c => z c - (Fintype.card Λ : ℝ)⁻¹ • ∑ b, z b, by
    rw [mem_testSpace]
    rcases isEmpty_or_nonempty Λ with h | h
    · simp
    · simp [sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]⟩
  map_add' y z := by
    refine Subtype.ext (PiLp.ext fun c => ?_)
    simp only [Submodule.coe_add, PiLp.add_apply, sum_add_distrib, smul_add]
    abel
  map_smul' t z := by
    refine Subtype.ext (PiLp.ext fun c => ?_)
    simp only [Submodule.coe_smul, PiLp.smul_apply, ← smul_sum, smul_sub, RingHom.id_apply,
      smul_comm t]

theorem center_apply (z : Columns Λ d) (c : Λ) :
    (center Λ d z).1 c = z c - (Fintype.card Λ : ℝ)⁻¹ • ∑ b, z b := rfl

theorem center_eq_zero_iff [Nonempty Λ] {z : Columns Λ d} :
    center Λ d z = 0 ↔ ∀ c c', z c = z c' := by
  constructor
  · intro h c c'
    have key : ∀ c, z c = (Fintype.card Λ : ℝ)⁻¹ • ∑ b, z b := fun c => sub_eq_zero.1 (by
      rw [← center_apply, h]; rfl)
    rw [key c, ← key c']
  · intro h
    refine Subtype.ext (PiLp.ext fun c => ?_)
    rw [center_apply, sum_congr rfl fun b _ => h b c]
    simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem inner_center (y : TestSpace Λ d) (z : Columns Λ d) :
    inner ℝ y (center Λ d z) = ∑ c, inner ℝ (y.1 c) (z c) := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [center_apply, inner_sub_right, sum_sub_distrib]
  rw [← sum_inner, mem_testSpace.1 y.2, inner_zero_left, sub_zero]

/-! ### The action on the labels -/

section Action

variable (G : Type) [Group G] [MulAction G Λ]

variable {G} in
/-- The linear map `y ↦ (y_{g⁻¹ c})_c` of `W^{⊕(d+1)}`. -/
def permuteColumns (g : G) : TestSpace Λ d →ₗ[ℝ] TestSpace Λ d where
  toFun y := ⟨WithLp.toLp 2 fun c => y.1 (g⁻¹ • c), by
    rw [mem_testSpace]
    exact (Equiv.sum_comp (MulAction.toPerm g⁻¹) fun c => y.1 c).trans y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G} in
theorem permuteColumns_apply (g : G) (y : TestSpace Λ d) (c : Λ) :
    (permuteColumns g y).1 c = y.1 (g⁻¹ • c) := rfl

variable {G} in
/-- The isometry `y ↦ (y_{g⁻¹ c})_c` of `W^{⊕(d+1)}`. -/
def permuteColumnsIsometry (g : G) : TestSpace Λ d ≃ₗᵢ[ℝ] TestSpace Λ d where
  toLinearEquiv := LinearEquiv.ofLinearMap (permuteColumns g) (permuteColumns g⁻¹)
    (LinearMap.ext fun y => Subtype.ext (PiLp.ext fun c =>
      congrArg y.1 (by rw [inv_inv, smul_inv_smul])))
    (LinearMap.ext fun y => Subtype.ext (PiLp.ext fun c =>
      congrArg y.1 (by rw [inv_inv, inv_smul_smul])))
  norm_map' y := by
    change ‖(WithLp.toLp 2 fun c => y.1 (g⁻¹ • c) : Columns Λ d)‖ = ‖y.1‖
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Equiv.sum_comp (MulAction.toPerm g⁻¹) fun c => ‖y.1 c‖ ^ 2)

variable (Λ d) in
/-- The orthogonal representation of `G` on `W^{⊕(d+1)}` by permutations of the columns:
`(g y)_c = y_{g⁻¹ c}`. -/
def testRep : G →* (TestSpace Λ d ≃ₗᵢ[ℝ] TestSpace Λ d) where
  toFun g := permuteColumnsIsometry g
  map_one' := LinearIsometryEquiv.ext fun y => Subtype.ext (PiLp.ext fun c => by
    change y.1 ((1 : G)⁻¹ • c) = y.1 c
    rw [inv_one, one_smul])
  map_mul' g h := LinearIsometryEquiv.ext fun y => Subtype.ext (PiLp.ext fun c => by
    change y.1 ((g * h)⁻¹ • c) = y.1 (h⁻¹ • g⁻¹ • c)
    rw [mul_inv_rev, mul_smul])

variable {G}

@[simp] theorem testRep_apply (g : G) (y : TestSpace Λ d) (c : Λ) :
    (testRep Λ d G g y).1 c = y.1 (g⁻¹ • c) := rfl

/-- The projection to `W^{⊕(d+1)}` is equivariant. -/
theorem center_smul (g : G) (z : Columns Λ d) :
    center Λ d (WithLp.toLp 2 fun c => z (g⁻¹ • c)) = testRep Λ d G g (center Λ d z) := by
  refine Subtype.ext (PiLp.ext fun c => ?_)
  rw [testRep_apply, center_apply, center_apply]
  exact congrArg (fun v => z (g⁻¹ • c) - (Fintype.card Λ : ℝ)⁻¹ • v)
    (Equiv.sum_comp (MulAction.toPerm g⁻¹) fun c => z c)

end Action

/-! ### The test map -/

/-- The coordinates `(j ↦ x_{⟨j, c⟩})` of a point of the join in the copy of `Δ_n` with the label
`c`. -/
def copy (x : Vertex n Λ → ℝ) (c : Λ) : Fin (n + 1) → ℝ := fun j => x ⟨j, c⟩

/-- The **test map** of `f : Δ_n → ℝ^d`. The point `∑_c t_c x_c` of the join has the barycentric
coordinates `x_{⟨j, c⟩} = t_c (x_c)_j`, and its image has the columns
`t_c (1, f(x_c)) - |Λ|⁻¹ ∑_b t_b (1, f(x_b))`. -/
def testMap (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (x : Vertex n Λ → ℝ) : TestSpace Λ d :=
  center Λ d (WithLp.toLp 2 fun c => testCoord f (copy x c))

theorem testMap_smul {G : Type} [Group G] [MulAction G Λ] (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (g : G) (x : Vertex n Λ → ℝ) :
    testMap f (fun v => x (g⁻¹ • v)) = testRep Λ d G g (testMap f x) :=
  center_smul g (WithLp.toLp 2 fun c => testCoord f (copy x c))

theorem sum_wt_copy (x : Vertex n Λ → ℝ) : ∑ c, wt (copy x c) = ∑ v, x v := by
  rw [Fintype.sum_sigma, sum_comm]
  rfl

theorem inv_wt_smul_mem_simplex {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 ≤ w j) (h : 0 < wt w) :
    (wt w)⁻¹ • w ∈ Simplex n :=
  ⟨fun j => mul_nonneg (inv_nonneg.2 h.le) (hw j), by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ h.ne'⟩

theorem continuous_testMap {X : Type*} [TopologicalSpace X] {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) {x : X → Vertex n Λ → ℝ} (hx : Continuous x)
    (h0 : ∀ q v, 0 ≤ x q v) : Continuous fun q => testMap f (x q) := by
  refine (LinearMap.continuous_of_finiteDimensional (center Λ d)).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_))
  exact PFoldPoints.continuous_testCoord
    (continuous_pi fun j => (continuous_apply (⟨j, c⟩ : Vertex n Λ)).comp hx) (fun q j => h0 q _)
    (isCompact_Simplex n) (fun q hq => inv_wt_smul_mem_simplex (fun j => h0 q _) hq) hf

variable [DecidableEq Λ]

/-- **The configuration space test map scheme**, Lemma 2.3 of arXiv:2610.32086, for an arbitrary map
`f`: if the test map is zero at the point `x` of the join with support in `σ`, then `σ` is a
Tverberg face. -/
theorem isTverbergFace_of_testMap_eq_zero [Nonempty Λ] {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {x : Vertex n Λ → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) (h : testMap f x = 0)
    {σ : Finset (Vertex n Λ)} (hσ : ∀ v, x v ≠ 0 → v ∈ σ) : IsTverbergFace f σ := by
  have hall : ∀ c c', testCoord f (copy x c) = testCoord f (copy x c') := center_eq_zero_iff.1 h
  obtain ⟨b⟩ := ‹Nonempty Λ›
  have hw (c : Λ) : wt (copy x c) = wt (copy x b) := PFoldPoints.wt_eq_of_testCoord_eq (hall c b)
  have hpos : 0 < wt (copy x b) := by
    refine lt_of_le_of_ne (sum_nonneg fun j _ => h0 _) fun hb => ?_
    rw [← sum_wt_copy, sum_congr rfl fun c _ => (hw c).trans hb.symm, sum_const_zero] at h1
    exact zero_ne_one h1
  refine ⟨f ((wt (copy x b))⁻¹ • copy x b), Set.mem_iInter.2 fun c =>
    ⟨(wt (copy x c))⁻¹ • copy x c, ⟨inv_wt_smul_mem_simplex (fun j => h0 _) (hw c ▸ hpos),
      fun j hj => ?_⟩, PFoldPoints.eq_of_testCoord_eq (hall c b) (hw c ▸ hpos)⟩⟩
  refine mem_labelFace.2 (hσ _ fun hx => mem_supp.1 hj ?_)
  change (wt (copy x c))⁻¹ * x ⟨j, c⟩ = 0
  rw [hx, mul_zero]

/-! ### Affine maps -/

/-- The vector `(1, a(p_j)) ∈ ℝ^{d+1}` of a vertex `p_j` of `Δ_n`. -/
def lift (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 (a (Pi.single j 1)))

theorem testCoord_affine (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {w : Fin (n + 1) → ℝ}
    (hw : ∀ j, 0 ≤ w j) : testCoord a w = ∑ j, w j • lift a j := by
  have hsum : w = ∑ j, w j • (Pi.single j 1 : Fin (n + 1) → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [testCoord, lift, wt]
  · simp only [testCoord, lift, Fin.cons_succ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rcases (show 0 ≤ wt w from sum_nonneg fun j _ => hw j).lt_or_eq with h | h
    · have h1 : a ((wt w)⁻¹ • w) = ∑ j, ((wt w)⁻¹ * w j) • a (Pi.single j 1) := by
        have hs : ∑ j, (wt w)⁻¹ * w j = 1 := by
          rw [← mul_sum]
          exact inv_mul_cancel₀ h.ne'
        have h2 := Finset.map_affineCombination univ (fun j => (Pi.single j 1 : Fin (n + 1) → ℝ))
          (fun j => (wt w)⁻¹ * w j) hs a
        rw [affineCombination_eq_linear_combination _ _ _ hs,
          affineCombination_eq_linear_combination _ _ _ hs] at h2
        have h3 : ∑ j, ((wt w)⁻¹ * w j) • (Pi.single j 1 : Fin (n + 1) → ℝ) = (wt w)⁻¹ • w := by
          simp only [mul_smul, ← smul_sum, ← hsum]
        rwa [h3] at h2
      rw [ite_eq_left h, h1, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel_left₀ h.ne']
    · have h0 : ∀ j, w j = 0 := fun j =>
        (sum_eq_zero_iff_of_nonneg fun j _ => hw j).1 h.symm j (mem_univ j)
      simp [← h, h0]

/-- The value `w_v` of the test map of `a` at the vertex `v = ⟨j, c⟩` of the join: the columns are
`(δ_{cb} - |Λ|⁻¹) (1, a(p_j))`. -/
def testVertex (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (v : Vertex n Λ) : TestSpace Λ d :=
  center Λ d (WithLp.toLp 2 (Pi.single v.2 (lift a v.1)))

/-- **The test map of an affine map is affine** on the join, Lemma 2.1 of arXiv:2610.32086. -/
theorem testMap_affine (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {x : Vertex n Λ → ℝ}
    (hx : ∀ v, 0 ≤ x v) : testMap a x = ∑ v, x v • testVertex a v := by
  simp only [testMap, testVertex, ← map_smul, ← map_sum]
  congr 1
  ext c : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change testCoord a (copy x c) = _
  rw [testCoord_affine a (w := copy x c) fun j => hx _, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single c]
  · simp [copy]
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The scalar product of `y` with the value of the test map at the vertex `⟨j, c⟩` is the value at
`a(p_j)` of the affine function given by the column `y_c`, Lemma 2.2 of arXiv:2610.32086. -/
theorem inner_testVertex (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (y : TestSpace Λ d)
    (v : Vertex n Λ) : inner ℝ y (testVertex a v) = inner ℝ (y.1 v.2) (lift a v.1) := by
  rw [testVertex, inner_center, sum_eq_single v.2]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_inner_testVertex (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (y : TestSpace Λ d)
    (j : Fin (n + 1)) : ∑ c, inner ℝ y (testVertex a (⟨j, c⟩ : Vertex n Λ)) = 0 := by
  simp only [inner_testVertex]
  rw [← sum_inner, mem_testSpace.1 y.2, inner_zero_left]

/-- Let `σ` be a set of vertices of the join that is not a Tverberg face of the affine map `a`. Then
there is a vector whose scalar products with the values of the test map at the vertices in `σ` are
negative. -/
theorem exists_forall_inner_neg [Nonempty Λ] (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    {σ : Finset (Vertex n Λ)} (hσ : ¬ IsTverbergFace a σ) :
    ∃ y : TestSpace Λ d, ∀ v ∈ σ, inner ℝ y (testVertex a v) < 0 := by
  classical
  let C : Set (TestSpace Λ d) := convexHull ℝ (σ.image (testVertex a) : Finset _)
  have h0 : (0 : TestSpace Λ d) ∉ C := by
    intro h
    -- the points of the join with support in `σ`
    let D : Set (Vertex n Λ → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v ∉ σ, x v = 0}
    have hD : Convex ℝ D := by
      rintro x ⟨hx0, hx1, hx⟩ y ⟨hy0, hy1, hy⟩ s t hs ht hst
      refine ⟨fun v => add_nonneg (mul_nonneg hs (hx0 v)) (mul_nonneg ht (hy0 v)), ?_,
        fun v hv => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx1, hy1]
        linarith
      · simp [hx v hv, hy v hv]
    have hC : C ⊆ Fintype.linearCombination ℝ (testVertex a : Vertex n Λ → TestSpace Λ d) '' D := by
      refine convexHull_min ?_ (hD.linear_image _)
      intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      refine ⟨Pi.single v 1, ⟨fun w => ?_, by simp, fun w hw => ?_⟩, by
        simp [Fintype.linearCombination_apply]⟩
      · by_cases h : w = v
        · subst h; simp
        · simp [h]
      · exact Pi.single_eq_of_ne (fun h => hw (by rwa [h])) _
    obtain ⟨x, ⟨hx0, hx1, hx⟩, hx'⟩ := hC h
    exact hσ (isTverbergFace_of_testMap_eq_zero hx0 hx1 ((testMap_affine a hx0).trans hx')
      fun v hv => by_contra fun h => hv (hx v h))
  have hC : IsClosed C :=
    ((σ.image (testVertex a)).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hC h0
  rw [map_zero] at hu
  refine ⟨(InnerProductSpace.toDual ℝ (TestSpace Λ d)).symm f, fun v hv => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hf _ (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv)))).trans hu

end TopComb.TverbergCounts
