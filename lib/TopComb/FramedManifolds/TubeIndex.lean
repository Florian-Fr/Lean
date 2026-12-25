module

public import TopComb.FramedManifolds.EndIndex
public import TopComb.FramedManifolds.LoopCopies
public import TauCeti.Geometry.Manifold.PontryaginThom.Basic

@[expose] public section

/-!
# Framed tubes with a collapse map of finite order

Let `M` be a closed connected oriented manifold of dimension `d = 2m`, `m` even, with a framed tube
`M × ℝʳ → (0, 1)ᴺ`, `N = d + r`, whose collapse map is submersive. If the class of the collapse map
in `π_N(ℝʳ ∪ {∞})` has finite order, then `M` has index `0`
(`TopComb.FramedManifolds.cupIndex_eq_zero_of_tube`).
-/

noncomputable section

open Function Set Topology Module TauCeti TopologicalSpace Filter unitInterval
open scoped ContDiff

namespace TopComb.FramedManifolds

variable {N : ℕ} {F : Type} [NormedAddCommGroup F] {M : Type} [TopologicalSpace M]

section Collapse

variable [CompactSpace M] (e : FramedEmbedding M F (Fin N → ℝ))

/-- The collapse map of a framed embedding: `e(x, z) ↦ z` and `∞` outside the image. -/
def collapse : C(Fin N → ℝ, OnePoint F) :=
  ⟨pontryaginThomCollapse e.toMap, continuous_pontryaginThomCollapse e.isOpenEmbedding⟩

theorem collapse_toMap (z : M × F) : collapse e (e.toMap z) = (z.2 : OnePoint F) :=
  pontryaginThomCollapse_apply e.isOpenEmbedding.injective z.1 z.2

theorem collapse_ne_infty {x : Fin N → ℝ} (hx : collapse e x ≠ OnePoint.infty) :
    ∃ z, e.toMap z = x := by
  by_contra h
  exact hx (pontryaginThomCollapse_of_notMem_range h)

/-- The collapse map of a framed embedding in the open cube, as a map of the cube that is constant
on the boundary. -/
def collapseLoop (he : ∀ z, e.toMap z ∈ openCube N) :
    GenLoop (Fin N) (OnePoint F) OnePoint.infty :=
  ⟨(collapse e).comp ⟨fun t j => (t j : ℝ), by fun_prop⟩, by
    rintro t ⟨j, hj⟩
    by_contra h
    obtain ⟨z, hz⟩ := collapse_ne_infty e h
    have h₁ := he z j
    rw [hz] at h₁
    rcases hj with hj | hj
    · exact h₁.1.ne' (congrArg Subtype.val hj)
    · exact h₁.2.ne (congrArg Subtype.val hj)⟩

theorem collapseLoop_clamp (he : ∀ z, e.toMap z ∈ openCube N) {x : Fin N → ℝ}
    (hx : x ∈ openCube N) : collapseLoop e he (clamp N x) = collapse e x :=
  congrArg (collapse e) (funext fun j => coe_clamp hx j)

end Collapse

section Affine

variable {ι : Type} {i : Fin N} {α β : ι → ℝ}

/-- The affine map of a coordinate, as a homeomorphism. -/
def coordHomeo (i : Fin N) {a : ℝ} (ha : a ≠ 0) (b : ℝ) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) where
  toFun := coordMap i a b
  invFun := coordMap i a⁻¹ (-(a⁻¹ * b))
  left_inv x := by
    rw [coordMap_coordMap, inv_mul_cancel₀ ha, add_neg_cancel, coordMap_one_zero]
  right_inv x := by
    rw [coordMap_coordMap, mul_inv_cancel₀ ha, mul_neg, mul_inv_cancel_left₀ ha, neg_add_cancel,
      coordMap_one_zero]

theorem contDiff_coordMap (i : Fin N) (a b : ℝ) : ContDiff ℝ ∞ (coordMap i a b) := by
  refine contDiff_pi.2 fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · simp only [coordMap_same]
    fun_prop
  · simp only [coordMap_of_ne h]
    fun_prop

/-- The linear homotopy from the identity to an affine map of a coordinate. -/
def coordHomotopy (i : Fin N) (a b : ℝ) :
    (ContinuousMap.id (Fin N → ℝ)).Homotopy (coordMap i a b) where
  toFun q := coordMap i ((1 - (q.1 : ℝ)) + q.1 * a) (q.1 * b) q.2
  continuous_toFun := by
    change Continuous fun q : I × (Fin N → ℝ) =>
      update q.2 i (((1 - (q.1 : ℝ)) + q.1 * a) * q.2 i + q.1 * b)
    fun_prop
  map_zero_left x := by simp [coordMap_one_zero]
  map_one_left x := by simp

end Affine

/-- **Framed tubes with a collapse map of finite order.** Let `M` be a closed connected oriented
manifold of dimension `d = 2m`, `m` even, and let `e : M × ℝʳ → (0, 1)ᴺ` be a framed embedding,
`N = d + r`, such that `e(x, z) ↦ z` is smooth with surjective derivatives. If the elements of
`π_N(ℝʳ ∪ {∞})` have finite order, then the index of `M` is `0`. -/
theorem cupIndex_eq_zero_of_tube [CompactSpace M] [T2Space M] [ConnectedSpace M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m d r : ℕ}
    (o : HomologicalOrientation M E d) (hE : finrank ℝ E = d) (hm : Even m) (hmd : m + m = d)
    (hr : 2 ≤ r) (hN : d + r = N) [Nonempty (Fin N)]
    (htors : ∀ a : HomotopyGroup (Fin N) (OnePoint (EuclideanSpace ℝ (Fin r))) OnePoint.infty,
      ∃ n : ℕ, a ^ (n + 1) = 1)
    (e : FramedEmbedding M (EuclideanSpace ℝ (Fin r)) (Fin N → ℝ))
    (he : ∀ z, e.toMap z ∈ openCube N)
    (hs : ∀ z, ∃ g : (Fin N → ℝ) → EuclideanSpace ℝ (Fin r), ContDiffAt ℝ ∞ g (e.toMap z) ∧
      (∀ᶠ q in 𝓝 z, g (e.toMap q) = q.2) ∧ Surjective (fderiv ℝ g (e.toMap z)))
    (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) : cupIndex hmd μ = 0 := by
  let F := EuclideanSpace ℝ (Fin r)
  let c := collapseLoop e he
  obtain ⟨n, hn⟩ := htors (loopClass c)
  let i : Fin N := Classical.arbitrary _
  obtain ⟨ι, _, _, α, β, g, hg, hC⟩ := exists_copies i c n
  rw [hn, HomotopyGroup.one_def] at hg
  obtain ⟨Hg⟩ : GenLoop.Homotopic g GenLoop.const := Quotient.exact hg
  -- the copies
  let T (j : ι) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) := coordHomeo i (hC.pos j).ne' (β j)
  have hT (j) (x) : T j x = coordMap i (α j) (β j) x := rfl
  let e' (j : ι) : FramedEmbedding M F (Fin N → ℝ) :=
    { toMap := (coordMap i (α j) (β j)).comp e.toMap
      isOpenEmbedding := (T j).isOpenEmbedding.comp e.isOpenEmbedding
      isClosed_core := (isCompact_range (by fun_prop)).isClosed }
  have he' (j z) : (e' j).toMap z = coordMap i (α j) (β j) (e.toMap z) := rfl
  -- values of the loops
  have hgT (j) (x) (hx : x ∈ openCube N) :
      g (clamp N (coordMap i (α j) (β j) x)) = collapse e x :=
    (hC.apply_eq j x hx).trans (collapseLoop_clamp e he hx)
  have hg' (x) (hx : g (clamp N x) ≠ OnePoint.infty) : ∃ j z, (e' j).toMap z = x := by
    obtain ⟨j, x', hx', rfl⟩ := hC.exists_eq x hx
    rw [hgT j x' hx'] at hx
    obtain ⟨z, rfl⟩ := collapse_ne_infty e hx
    exact ⟨j, z, rfl⟩
  -- the homotopy
  let h : C((Fin N → ℝ) × ℝ, OnePoint F) :=
    ⟨fun p => Hg (projIcc 0 1 zero_le_one p.2, clamp N p.1), by fun_prop⟩
  have h₀ (x t) (ht : t ≤ 0) : h (x, t) = g (clamp N x) := by
    change Hg (projIcc 0 1 zero_le_one t, clamp N x) = _
    rw [projIcc_of_le_left zero_le_one ht]
    exact Hg.map_zero_left _
  have hK (p : (Fin N → ℝ) × ℝ) (hp : h p ≠ OnePoint.infty) : p.1 ∈ Icc 0 1 ∧ p.2 ≤ 1 := by
    constructor
    · by_contra hcon
      have h₁ : p.1 ∉ openCube N := fun h₁ =>
        hcon ⟨fun j => (h₁ j).1.le, fun j => (h₁ j).2.le⟩
      exact hp ((Hg.eq_fst _ (clamp_mem_boundary h₁)).trans
        (GenLoop.boundary g _ (clamp_mem_boundary h₁)))
    · by_contra hcon
      refine hp ?_
      change Hg (projIcc 0 1 zero_le_one p.2, clamp N p.1) = _
      rw [projIcc_of_right_le zero_le_one (not_le.1 hcon).le]
      exact Hg.map_one_left _
  have hsub : IsSubmersiveCollapse fun x => g (clamp N x) := by
    intro x hx
    obtain ⟨j, z, rfl⟩ := hg' x hx
    obtain ⟨g₀, hg₀, hg₁, hg₂⟩ := hs z
    let T' := coordMap i (α j)⁻¹ (-((α j)⁻¹ * β j))
    have hT' (x) : T' (coordMap i (α j) (β j) x) = x := (T j).symm_apply_apply x
    have hT'd : ContDiff ℝ ∞ T' := contDiff_coordMap _ _ _
    refine ⟨g₀ ∘ T', ?_, ?_, ?_⟩
    · refine ContDiffAt.comp _ ?_ hT'd.contDiffAt
      rw [he', hT']
      exact hg₀
    · rw [← (e' j).isOpenEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [hg₁] with q hq
      rw [he', hgT j _ (he q), collapse_toMap, Function.comp_apply, hT', hq]
    · have h₁ : DifferentiableAt ℝ T' ((e' j).toMap z) := hT'd.differentiable (by simp) _
      have h₂ : DifferentiableAt ℝ g₀ (T' ((e' j).toMap z)) := by
        rw [he', hT']
        exact hg₀.differentiableAt (by simp)
      have h₃ : Surjective (fderiv ℝ T' (coordMap i (α j) (β j) (e.toMap z))) :=
        surjective_fderiv_of_rightInverse (hT'd.differentiable (by simp) _)
          ((contDiff_coordMap _ _ _).differentiable (by simp) _) (.of_forall hT')
      rw [fderiv_comp _ h₂ h₁, he', hT']
      exact hg₂.comp h₃
  obtain ⟨B⟩ := exists_bordism h hsub h₀
  have H : IsCollapseEnd h e' :=
    { apply_eq := fun j z t ht => by
        rw [h₀ _ _ (by linarith), he', hgT j _ (he z), collapse_toMap]
      exists_eq := fun x t ht hx => by
        rw [h₀ _ _ (by linarith)] at hx
        exact hg' x hx }
  -- a bound for the homotopies of the copies
  obtain ⟨R, hR₀, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ j, (α j)⁻¹ ≤ R := by
    refine ⟨1 + ∑ j, (α j)⁻¹, ?_, fun j => ?_⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (inv_pos.2 (hC.pos j)).le)
    · have := Finset.single_le_sum (f := fun j => (α j)⁻¹)
        (fun j _ => (inv_pos.2 (hC.pos j)).le) (Finset.mem_univ j)
      linarith
  refine cupIndex_eq_zero_of_bordism B (F := F) (e := e') (K := Icc 0 1) (b := 1) o hE hm hmd
    (by rw [finrank_euclideanSpace_fin, finrank_fin_fun, hN]) (by rwa [finrank_euclideanSpace_fin])
    H (fun j k z w hzw => hC.disjoint j k _ (he z) _ (he w) hzw) isCompact_Icc hK e
    (fun j => coordMap i (α j) (β j)) he' (fun j => (T j).injective)
    (fun j => coordHomotopy i (α j) (β j)) (R := R) ?_ μ
  rintro j t x ⟨z, hz⟩
  have hx : coordMap i ((1 - (t : ℝ)) + t * α j) (t * β j) x ∈ openCube N :=
    (show _ = _ from hz) ▸ hC.mem_openCube j (he z)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_
  rcases eq_or_ne k i with hk | hk
  · have h₁ := hx i
    rw [coordMap_same] at h₁
    have hα := hC.pos j
    have hβ := hC.nonneg j
    have hαβ := hC.add_le j
    have ht₀ := t.2.1
    have ht₁ := t.2.2
    have h₂ : α j ≤ (1 - (t : ℝ)) + t * α j := by nlinarith
    have h₃ : 0 ≤ (t : ℝ) * β j := mul_nonneg ht₀ hβ
    have h₄ : (t : ℝ) * β j ≤ 1 := by nlinarith
    have h₅ : α j * |x i| ≤ 1 := by
      have h₆ : |((1 - (t : ℝ)) + t * α j) * x i| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      rw [abs_mul, abs_of_pos (hα.trans_le h₂)] at h₆
      exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans h₆
    rw [hk, Real.norm_eq_abs]
    refine le_trans ?_ (hR j)
    rw [← one_div, le_div_iff₀ hα, mul_comm]
    exact h₅
  · have h₁ := hx k
    rw [coordMap_of_ne hk] at h₁
    rw [Real.norm_eq_abs, abs_of_pos h₁.1]
    linarith [h₁.2]

end TopComb.FramedManifolds
