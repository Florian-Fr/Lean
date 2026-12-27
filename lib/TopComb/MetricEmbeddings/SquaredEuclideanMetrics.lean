module

public import TopComb.MetricEmbeddings.DistanceSums
public import TopComb.MetricEmbeddings.EuclideanPointSets
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The cone of squared Euclidean metrics

Let `V` be a finite set. The functions `(u, v) ↦ ‖f u - f v‖²` for the maps `f` of `V` to Euclidean
spaces form a closed convex cone. A metric `ρ` on `V` has a Euclidean `D`-embedding if and only if
this cone contains a function `y` with `ρ² ≤ y ≤ D² ρ²`.

## Main definitions

* `squaredEuclideanCone V`: the cone of the functions `(u, v) ↦ ‖f u - f v‖²`.

## Main results

* `dist_sq_mem_squaredEuclideanCone`: the cone contains these functions for the maps to all inner
  product spaces.
* `isClosed_squaredEuclideanCone`: the cone is closed.
* `exists_isDEmbeddingOf_iff_mem_cone`: `D`-embeddings in terms of the cone.
* `exists_isDEmbeddingOf_iff_posSemidef`: `D`-embeddings in terms of positive semidefinite
  matrices.
* `exists_isLeast_isDEmbeddingOf`: there is a least `D` such that a finite metric space has a
  Euclidean `D`-embedding.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.MetricEmbeddings

variable {V : Type*}

/-! ### The cone -/

variable (V) in
/-- **The cone of squared Euclidean metrics** on the finite set `V`: the functions
`(u, v) ↦ ‖f u - f v‖²` for the maps `f` of `V` to the spaces `ℓ_2^k`
(J. Matoušek, *Lectures on Discrete Geometry*, Observation 15.5.3). -/
def squaredEuclideanCone [Finite V] : PointedCone ℝ (V → V → ℝ) where
  carrier := {x | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), ∀ u v, x u v = dist (f u) (f v) ^ 2}
  zero_mem' := ⟨0, fun _ => 0, fun u v => by simp⟩
  add_mem' := by
    rintro x y ⟨k, f, hf⟩ ⟨l, g, hg⟩
    have := Fintype.ofFinite V
    obtain ⟨h, hh⟩ := exists_dist_eq_euclideanSpace fun v => WithLp.toLp 2 (f v, g v)
    refine ⟨_, h, fun u v => ?_⟩
    rw [hh, dist_eq_norm, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2, Pi.add_apply,
      Pi.add_apply, hf, hg, dist_eq_norm, dist_eq_norm]
    rfl
  smul_mem' := by
    rintro ⟨c, hc⟩ x ⟨k, f, hf⟩
    refine ⟨k, fun v => √c • f v, fun u v => ?_⟩
    rw [dist_smul₀, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc, ← hf]
    rfl

theorem mem_squaredEuclideanCone [Finite V] {x : V → V → ℝ} : x ∈ squaredEuclideanCone V ↔
    ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), ∀ u v, x u v = dist (f u) (f v) ^ 2 := Iff.rfl

/-- The cone contains the squares of the distances of the points of any inner product space. -/
theorem dist_sq_mem_squaredEuclideanCone [Finite V] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E) :
    (fun u v => dist (f u) (f v) ^ 2) ∈ squaredEuclideanCone V := by
  have := Fintype.ofFinite V
  obtain ⟨g, hg⟩ := exists_dist_eq_euclideanSpace f
  exact ⟨_, g, fun u v => by rw [hg]⟩

/-- For `n` points the dimension `n - 1` is enough. -/
theorem exists_eq_dist_sq [Fintype V] {x : V → V → ℝ} (h : x ∈ squaredEuclideanCone V) :
    ∃ f : V → EuclideanSpace ℝ (Fin (Fintype.card V - 1)), ∀ u v, x u v = dist (f u) (f v) ^ 2 := by
  obtain ⟨k, f, hf⟩ := h
  obtain ⟨g, hg⟩ := exists_dist_eq_euclideanSpace f
  exact ⟨g, fun u v => by rw [hf, hg]⟩

theorem symm_of_mem_squaredEuclideanCone [Finite V] {x : V → V → ℝ}
    (h : x ∈ squaredEuclideanCone V) (u v : V) : x u v = x v u := by
  obtain ⟨k, f, hf⟩ := h
  rw [hf, hf, dist_comm]

theorem self_of_mem_squaredEuclideanCone [Finite V] {x : V → V → ℝ}
    (h : x ∈ squaredEuclideanCone V) (u : V) : x u u = 0 := by
  obtain ⟨k, f, hf⟩ := h
  rw [hf, dist_self, sq, zero_mul]

/-- **The cone of squared Euclidean metrics is closed.** -/
theorem isClosed_squaredEuclideanCone [Finite V] :
    IsClosed (squaredEuclideanCone V : Set (V → V → ℝ)) := by
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have h1 : (squaredEuclideanCone V : Set (V → V → ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨0, fun _ => 0, fun u => isEmptyElim u⟩
    rw [h1]
    exact isClosed_univ
  refine isClosed_of_closure_subset fun x hx => ?_
  -- near `x` it is enough to consider maps with bounded values
  let W := EuclideanSpace ℝ (Fin (Fintype.card V - 1))
  let C : V → ℝ := fun v => |x v o| + 1
  let K : Set (V → W) := Set.pi Set.univ fun v => Metric.closedBall 0 √(C v)
  let F : (V → W) → V → V → ℝ := fun f u v => dist (f u) (f v) ^ 2
  have hK : IsCompact K := isCompact_univ_pi fun v => isCompact_closedBall _ _
  have hF : Continuous F := continuous_pi fun u => continuous_pi fun v =>
    ((continuous_apply u).dist (continuous_apply v)).pow 2
  let U : Set (V → V → ℝ) := {y | ∀ v, y v o < C v}
  have hU : IsOpen U := by
    have h1 : U = ⋂ v, {y : V → V → ℝ | y v o < C v} := by
      ext y
      simp [U]
    rw [h1]
    exact isOpen_iInter_of_finite fun v =>
      isOpen_lt ((continuous_apply o).comp (continuous_apply v)) continuous_const
  have hxU : x ∈ U := fun v => (le_abs_self _).trans_lt (lt_add_one _)
  have hsub : U ∩ squaredEuclideanCone V ⊆ F '' K := by
    rintro y ⟨hyU, hy⟩
    obtain ⟨f, hf⟩ := exists_eq_dist_sq hy
    refine ⟨fun v => f v - f o, fun v _ => ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hf]
      exact (hyU v).le
    · ext u v
      simp only [F, dist_sub_right, hf]
  have h1 : x ∈ closure (U ∩ squaredEuclideanCone V) :=
    hU.inter_closure ⟨hxU, hx⟩
  obtain ⟨f, -, hf⟩ := closure_minimal hsub (hK.image hF).isClosed h1
  rw [← hf]
  exact dist_sq_mem_squaredEuclideanCone f

/-! ### Embeddings of a metric -/

/-- The least `D` does not depend on the class of Euclidean spaces: a `D`-embedding into an inner
product space gives a `D`-embedding into a space `ℓ_2^k`. -/
theorem IsDEmbeddingOf.exists_euclideanSpace [Finite V] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : ℝ} {ρ : V → V → ℝ} {f : V → E} (h : IsDEmbeddingOf D ρ f) :
    ∃ (k : ℕ) (g : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ g := by
  have := Fintype.ofFinite V
  obtain ⟨g, hg⟩ := exists_dist_eq_euclideanSpace f
  refine ⟨_, g, h.1, ?_⟩
  simpa only [hg] using h.2

/-- **Euclidean embeddings and the cone of squared Euclidean metrics**: for `D ≥ 1` the distances
`ρ` have a Euclidean `D`-embedding if and only if the cone contains a function between `ρ²` and
`D² ρ²`. -/
theorem exists_isDEmbeddingOf_iff_mem_cone [Finite V] {ρ : V → V → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    {D : ℝ} (hD : 1 ≤ D) :
    (∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f) ↔
      ∃ y ∈ squaredEuclideanCone V, ∀ u v, ρ u v ^ 2 ≤ y u v ∧ y u v ≤ D ^ 2 * ρ u v ^ 2 := by
  have hD0 : 0 ≤ D := by linarith
  constructor
  · rintro ⟨k, f, hf⟩
    obtain ⟨c, -, h⟩ := hf.exists_smul one_pos
    refine ⟨_, dist_sq_mem_squaredEuclideanCone fun v => c • f v, fun u v => ?_⟩
    obtain ⟨h1, h2⟩ := h u v
    rw [one_mul] at h1
    rw [mul_one] at h2
    rw [← mul_pow]
    exact ⟨pow_le_pow_left₀ (hρ u v) h1 2, pow_le_pow_left₀ dist_nonneg h2 2⟩
  · rintro ⟨y, ⟨k, f, hf⟩, hy⟩
    refine ⟨k, f, hD, 1, one_pos, fun u v => ?_⟩
    obtain ⟨h1, h2⟩ := hy u v
    rw [hf] at h1 h2
    rw [← mul_pow] at h2
    rw [one_mul, mul_one]
    exact ⟨le_of_sq_le_sq h1 dist_nonneg, le_of_sq_le_sq h2 (mul_nonneg hD0 (hρ u v))⟩

private theorem dist_sq_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : dist x y ^ 2 = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y := by
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- **The semidefinite criterion** for Euclidean embeddings: for `D ≥ 1` the distances `ρ` on a
finite set `V` have a Euclidean `D`-embedding if and only if there is a positive semidefinite matrix
`Q` with `ρ(u, v)² ≤ q(u, u) + q(v, v) - 2 q(u, v) ≤ D² ρ(u, v)²` for all `u` and `v`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_isDEmbeddingOf_iff_posSemidef [Fintype V] {ρ : V → V → ℝ}
    (hρ : ∀ u v, 0 ≤ ρ u v) {D : ℝ} (hD : 1 ≤ D) :
    (∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f) ↔
      ∃ Q : Matrix V V ℝ, Q.PosSemidef ∧ ∀ u v,
        ρ u v ^ 2 ≤ Q u u + Q v v - 2 * Q u v ∧
          Q u u + Q v v - 2 * Q u v ≤ D ^ 2 * ρ u v ^ 2 := by
  rw [exists_isDEmbeddingOf_iff_mem_cone hρ hD]
  constructor
  · rintro ⟨y, ⟨k, f, hf⟩, hy⟩
    refine ⟨Matrix.gram ℝ f, Matrix.posSemidef_gram ℝ f, fun u v => ?_⟩
    simp only [Matrix.gram_apply]
    rw [← dist_sq_eq_inner, ← hf]
    exact hy u v
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hQ
    let f : V → EuclideanSpace ℝ V := fun v => WithLp.toLp 2 fun w => A w v
    have h1 : ∀ u v, Q u v = inner ℝ (f u) (f v) := fun u v => by
      rw [hA, Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    refine ⟨_, dist_sq_mem_squaredEuclideanCone f, fun u v => ?_⟩
    rw [dist_sq_eq_inner, ← h1, ← h1, ← h1]
    exact h u v

/-- Every metric on a finite set has a Euclidean `D`-embedding for some `D`. -/
theorem IsMetric.exists_isDEmbeddingOf [Finite V] {ρ : V → V → ℝ} (h : IsMetric ρ) :
    ∃ (D : ℝ) (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : V × V => ρ p.1 p.2).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range fun p : V × V => (ρ p.1 p.2)⁻¹).bddAbove
  have h1 : ∀ u v, ρ u v ≤ max M 1 := fun u v => (hM ⟨(u, v), rfl⟩).trans (le_max_left _ _)
  have h2 : ∀ u v, (ρ u v)⁻¹ ≤ max M' 1 := fun u v => (hM' ⟨(u, v), rfl⟩).trans (le_max_left _ _)
  set a := max M 1
  set b := max M' 1
  have ha : 1 ≤ a := le_max_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have hdist : ∀ u v : V, u ≠ v →
      dist (EuclideanSpace.single u (1 : ℝ)) (EuclideanSpace.single v (1 : ℝ)) = √2 := by
    intro u v huv
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      EuclideanSpace.inner_single_left]
    simp [huv]
    norm_num
  have h3 : IsDEmbeddingOf (√2 * b / (√2 / a)) ρ
      fun u : V => EuclideanSpace.single u (1 : ℝ) := by
    refine IsDEmbeddingOf.of_bounds (by positivity) ?_ fun u v => ?_
    · calc √2 / a ≤ √2 := div_le_self (by positivity) ha
        _ ≤ √2 * b := le_mul_of_one_le_right (by positivity) hb
    · rcases eq_or_ne u v with rfl | huv
      · rw [h.self, dist_self]
        simp
      · have h4 := h.pos huv
        rw [hdist u v huv]
        constructor
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (h1 u v) (by positivity)
        · rw [mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          exact (inv_le_iff_one_le_mul₀ h4).1 (h2 u v)
  exact ⟨_, h3.exists_euclideanSpace⟩

/-- **The least distortion is attained**: for every metric on a finite set there is a least `D` such
that a Euclidean `D`-embedding exists (J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 15.5.2). -/
theorem IsMetric.exists_isLeast_isDEmbeddingOf [Finite V] {ρ : V → V → ℝ} (h : IsMetric ρ) :
    ∃ D, IsLeast
      {D : ℝ | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f} D := by
  have := Fintype.ofFinite V
  obtain ⟨D₀, k, f, hf⟩ := h.exists_isDEmbeddingOf
  have hρ := h.toIsPseudometric.nonneg
  -- a compact set of pairs of a number `D` and an element of the cone
  let T : Set (ℝ × (V → V → ℝ)) := {p | p.1 ∈ Set.Icc 1 D₀ ∧ p.2 ∈ squaredEuclideanCone V ∧
    ∀ u v, ρ u v ^ 2 ≤ p.2 u v ∧ p.2 u v ≤ p.1 ^ 2 * ρ u v ^ 2}
  have hT0 : T.Nonempty := by
    obtain ⟨y, hy, h1⟩ := (exists_isDEmbeddingOf_iff_mem_cone hρ hf.one_le).1 ⟨k, f, hf⟩
    exact ⟨(D₀, y), ⟨hf.one_le, le_rfl⟩, hy, h1⟩
  have hTc : IsClosed T := by
    have h1 : T = (Prod.fst ⁻¹' Set.Icc 1 D₀) ∩
        ((Prod.snd ⁻¹' (squaredEuclideanCone V : Set (V → V → ℝ))) ∩
          ⋂ u, ⋂ v, {p : ℝ × (V → V → ℝ) |
            ρ u v ^ 2 ≤ p.2 u v ∧ p.2 u v ≤ p.1 ^ 2 * ρ u v ^ 2}) := by
      ext p
      simp [T]
    rw [h1]
    refine (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_squaredEuclideanCone.preimage continuous_snd).inter
        (isClosed_iInter fun u => isClosed_iInter fun v => ?_))
    have h2 : Continuous fun p : ℝ × (V → V → ℝ) => p.2 u v :=
      (continuous_apply v).comp ((continuous_apply u).comp continuous_snd)
    exact (isClosed_le continuous_const h2).inter
      (isClosed_le h2 ((continuous_fst.pow 2).mul continuous_const))
  have hTk : IsCompact T := by
    refine ((isCompact_Icc (a := (1 : ℝ)) (b := D₀)).prod
      (isCompact_univ_pi fun u => isCompact_univ_pi fun v =>
        isCompact_Icc (a := ρ u v ^ 2) (b := D₀ ^ 2 * ρ u v ^ 2))).of_isClosed_subset hTc ?_
    rintro ⟨D, y⟩ ⟨h1, -, h2⟩
    refine ⟨h1, fun u _ v _ => ⟨(h2 u v).1, (h2 u v).2.trans ?_⟩⟩
    have h3 : 0 ≤ D := zero_le_one.trans h1.1
    have h4 : D ≤ D₀ := h1.2
    change D ^ 2 * ρ u v ^ 2 ≤ _
    gcongr
  obtain ⟨⟨D, y⟩, ⟨h1, h2, h3⟩, hmin⟩ := hTk.exists_isMinOn hT0 continuous_fst.continuousOn
  refine ⟨D, (exists_isDEmbeddingOf_iff_mem_cone hρ h1.1).2 ⟨y, h2, h3⟩, ?_⟩
  rintro D' ⟨l, g, hg⟩
  rcases le_total D₀ D' with h4 | h4
  · exact h1.2.trans h4
  · obtain ⟨z, hz, h5⟩ := (exists_isDEmbeddingOf_iff_mem_cone hρ hg.one_le).1 ⟨l, g, hg⟩
    exact isMinOn_iff.1 hmin (D', z) ⟨⟨hg.one_le, h4⟩, hz, h5⟩

end TopComb.MetricEmbeddings
