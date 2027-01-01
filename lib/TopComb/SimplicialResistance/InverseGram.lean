module

public import TopComb.SimplicialResistance.Metrics
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The inverse Gram criterion for squared resistance

Theorem 8.9 of arXiv:2511.10749v2. A discrete minimum principle for the
inverse Gram matrix implies that the angles at each point are nonobtuse.
The triangle inequality for squared distances follows by polarization.
-/

@[expose] public section

noncomputable section

open LinearMap Matrix TopComb.MetricEmbeddings TopComb.Laplacian

namespace TopComb.SimplicialResistance

variable {ι : Type*} [Fintype ι]

/-- The sign and row sum inequalities in Equation (43) for a matrix `B`. -/
structure RowConditions (B : Matrix ι ι ℝ) : Prop where
  off (i j : ι) (h : i ≠ j) : B i j ≤ 0
  total (i : ι) : 0 ≤ ∑ j, B i j

/-- Minimum principle. Truncate the difference from the proposed lower bound
to its negative part. It must have nonpositive energy, hence vanish. -/
theorem RowConditions.lower_bound {B : Matrix ι ι ℝ} (h : RowConditions B) (hp : B.PosDef)
    (u : ι → ℝ) {c : ℝ} (hc : c ≤ 0) (hu : ∀ i, u i < c → 0 ≤ (B *ᵥ u) i) :
    ∀ i, c ≤ u i := by
  let v := fun i => min (u i - c) 0
  have hv (i : ι) (hi : u i < c) : 0 ≤ (B *ᵥ v) i := by
    calc
      0 ≤ (B *ᵥ u) i - (∑ j, B i j) * c :=
        sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (h.total i) hc).trans (hu i hi))
      _ = ∑ j, B i j * (u j - c) := by
        simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ ≤ (B *ᵥ v) i := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          exact le_of_eq (congrArg (B i i * ·) (min_eq_left (sub_nonpos.mpr hi.le)).symm)
        exact mul_le_mul_of_nonpos_left (min_le_left _ _) (h.off i j hij)
  have hzero : v = 0 := by
    by_contra hn
    refine (hp.dotProduct_mulVec_pos hn).not_ge (Finset.sum_nonpos fun i _ => ?_)
    rw [Pi.star_apply, star_trivial]
    by_cases hi : u i < c
    · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hv i hi)
    · have eq : v i = 0 := min_eq_right (sub_nonneg.mpr (le_of_not_gt hi))
      rw [eq,zero_mul]
  intro i
  have hi : min (u i - c) 0 = 0 := congrFun hzero i
  exact sub_nonneg.mp (hi ▸ min_le_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq ι]

/-- Under the inverse Gram criterion, the given points together with the
origin have nonobtuse angles at every point. -/
theorem nonobtuse_of_inverse_gram {v : ι → E} (hv : LinearIndependent ℝ v)
    (h : RowConditions (gram ℝ v)⁻¹) {x y z : E}
    (hx : x ∈ insert 0 (Set.range v)) (hy : y ∈ insert 0 (Set.range v))
    (hz : z ∈ insert 0 (Set.range v)) :
    0 ≤ inner ℝ (x - y) (z - y) := by
  let B := (gram ℝ v)⁻¹
  let u := fun (a : E) (i : ι) => inner ℝ (v i) a
  have hp : (gram ℝ v).PosDef := posDef_gram_of_linearIndependent hv
  have he (i j : ι) : (B *ᵥ u (v j)) i = if i = j then 1 else 0 := by
    change (B * gram ℝ v) i j = _
    rw [show B * gram ℝ v = 1 from nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      Matrix.one_apply]
  have h0 : u 0 = 0 := by ext; simp [u]
  have hu (a : E) (ha : a ∈ insert 0 (Set.range v)) (i : ι) :
      0 ≤ (B *ᵥ u a) i ∧ (v i ≠ a → (B *ᵥ u a) i = 0) := by
    rcases ha with rfl | ⟨j,rfl⟩
    · simp [h0]
    rw [he]
    split
    · subst j
      simp
    simp
  have diag : inner ℝ y (x - y) ≤ 0 := by
    rw [inner_sub_right, sub_nonpos, real_inner_comm x y]
    rcases hx with rfl | ⟨i,rfl⟩
    · rw [inner_zero_left]
      exact real_inner_self_nonneg
    have ht (j : ι) (hj : (-u y) j < -inner ℝ y y) : 0 ≤ (B *ᵥ (-u y)) j := by
      have hn : v j ≠ y := by
        intro heq
        exact (lt_irrefl _ (by simpa only [Pi.neg_apply, u, heq] using hj))
      rw [mulVec_neg, Pi.neg_apply, (hu y hy j).2 hn, neg_zero]
    exact neg_le_neg_iff.mp
      (h.lower_bound hp.inv (-u y) (neg_nonpos.mpr real_inner_self_nonneg) ht i)
  rw [real_inner_comm, inner_sub_left, sub_nonneg]
  rcases hz with rfl | ⟨i,rfl⟩
  · rw [inner_zero_left]
    exact diag
  refine h.lower_bound hp.inv (u (x - y)) diag (fun j hj => ?_) i
  have hn : v j ≠ y := by
    intro heq
    exact lt_irrefl _ (by simpa only [u, heq] using hj)
  have hsub : u (x - y) = u x - u y := by ext; simp [u,inner_sub_right]
  rw [hsub,mulVec_sub,Pi.sub_apply,(hu y hy j).2 hn,sub_zero]
  exact (hu x hx j).1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (d : E →ₗ[ℝ] F)

/-- The Gram matrix in Theorem 8.9. -/
def boundaryGram (b : ι → F) : Matrix ι ι ℝ :=
  Matrix.of fun i j => boundaryForm d (b i) (b j)

/-- The translated family, including its base point. -/
def sample (a : F) (b : ι → F) : Set F := insert a (Set.range fun i => a + b i)

/-- **Theorem 8.9.** The square of the finite branch of the boundary distance
is a metric on the translated family under Equation (43). -/
theorem squared_metric (a : F) (b : ι → F) (hb : ∀ i, b i ∈ range d)
    (hl : LinearIndependent ℝ b) (h : RowConditions (boundaryGram d b)⁻¹) :
    IsMetric (fun x y : sample a b => boundaryDist d x y ^ 2) := by
  let v := pseudoInverse d ∘ b
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp d (by
    have he : d ∘ v = b := funext fun i => apply_pseudoInverse_of_mem d (hb i)
    rwa [he])
  have hg : boundaryGram d b = gram ℝ v :=
    Matrix.ext fun i j => boundaryForm_eq d (hb i) (hb j)
  rw [hg] at h
  have hm (x : sample a b) : x.val ∈ coset d a ∧
      pseudoInverse d (x.val - a) ∈ insert 0 (Set.range v) := by
    obtain ⟨x,hx⟩ := x
    change x - a ∈ range d ∧ pseudoInverse d (x - a) ∈ _
    rcases hx with rfl | ⟨i,rfl⟩
    · simp
    rw [add_sub_cancel_left]
    exact ⟨hb i,.inr ⟨i,rfl⟩⟩
  constructor
  · constructor
    · intro x
      simp [boundaryDist]
    · intro x y
      simp only [boundaryDist,map_sub,norm_sub_rev (pseudoInverse d y.val) (pseudoInverse d x.val)]
    · intro x y z
      have ha := nonobtuse_of_inverse_gram hv h (hm x).2 (hm y).2 (hm z).2
      rw [← map_sub, ← map_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at ha
      unfold boundaryDist
      rw [← sub_sub_sub_cancel_right x.val z.val y.val, map_sub, norm_sub_sq_real,
        show y.val - z.val = -(z.val - y.val) from (neg_sub _ _).symm,
        map_neg, norm_neg]
      linarith
  · intro x y he
    exact Subtype.ext (boundaryDist_separates d (sub_mem_range d (hm x).1 (hm y).1)
      (sq_eq_zero_iff.mp he))

/-- Theorem 8.9 for weighted simplicial chains. -/
theorem squared_metric_chains {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
    (W : FaceWeight K) (p : ℕ) (a : Chains K (p+1)) (b : ι → Chains K (p+1))
    (hb : ∀ i, b i ∈ range (boundary W (p+1))) (hl : LinearIndependent ℝ b)
    (h : RowConditions (boundaryGram (boundary W (p+1)) b)⁻¹) :
    IsMetric (fun x y : sample a b => boundaryDist (boundary W (p+1)) x y ^ 2) :=
  squared_metric _ _ _ hb hl h

end TopComb.SimplicialResistance
