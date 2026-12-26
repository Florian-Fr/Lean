module

public import TopComb.Index.Products.Stiefel
public import TauCeti.Topology.Grassmannian.Plucker
public import TauCeti.Topology.Grassmannian.Tautological
public import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Vector fields on Grassmannians with a common projection

The points of the Grassmannian `G_m(ℝⁿ)` are the `m`-dimensional linear subspaces `V` of `ℝⁿ`
(`TauCeti.finiteGrassmannian ℝ m n`, with `V.toEuclidean` in Euclidean space).

* `CenterTransversal.exists_starProjection_eq_zero`: for at most `n - m` continuous maps
  `s i : G_m(ℝⁿ) → ℝⁿ` there is a `V` that is orthogonal to all vectors `s i V`. In other words,
  `n - m` sections of the tautological bundle have a common zero; this is the geometric form of
  `w_m(γ)^{n-m} ≠ 0`.
* `CenterTransversal.exists_starProjection_eq`: for at most `n - m + 1` maps there is a `V` such
  that all `s i V` have the same orthogonal projection to `V`.
* `CenterTransversal.exists_starProjection_eq_of_convex`: the same for maps with convex sets as
  values, in place of vectors, that have locally constant selections.

The first statement is deduced from the theorem of E. Fadell and S. Husseini on Stiefel manifolds
(`TopComb.Products.exists_zero_stiefel_le`), applied to the coordinates of the projections with
respect to an orthonormal frame.
-/

public section

open Module Set Topology TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace

namespace TopComb.CenterTransversal

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-- The subspace spanned by a frame, as a point of the Grassmannian. -/
private noncomputable def spanFrame (f : Z2.Stiefel m n) : finiteGrassmannian ℝ m n :=
  frameSpan (finiteOrthonormalFrame.toFullRankFrame f)

private theorem toEuclidean_spanFrame (f : Z2.Stiefel m n) : (spanFrame f).toEuclidean =
    Submodule.span ℝ (range fun i => (WithLp.toLp 2 (f.vec i) : EuclideanSpace ℝ (Fin n))) :=
  (toEuclidean_frameSpan _).trans (congrArg (fun g : Fin m → Fin n → ℝ => Submodule.span ℝ
    (range fun i => (WithLp.toLp 2 (g i) : EuclideanSpace ℝ (Fin n))))
      (finiteOrthonormalFrame.coe_toFullRankFrame f))

private theorem spanFrame_negAt (i : Fin m) (f : Z2.Stiefel m n) :
    spanFrame (f.negAt i) = spanFrame f := by
  have hle (g : Z2.Stiefel m n) :
      (spanFrame (g.negAt i)).toEuclidean ≤ (spanFrame g).toEuclidean := by
    rw [toEuclidean_spanFrame, toEuclidean_spanFrame, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := Submodule.subset_span (R := ℝ) (mem_range_self
      (f := fun i => (WithLp.toLp 2 (g.vec i) : EuclideanSpace ℝ (Fin n))) j)
    rw [Z2.Stiefel.vec_negAt]
    by_cases h : j = i
    · subst h
      simpa [WithLp.toLp_neg] using hj
    · simpa [h] using hj
  refine toEuclidean_injective (le_antisymm (hle f) ?_)
  have h := hle (f.negAt i)
  rwa [show (f.negAt i).negAt i = f from Z2.Stiefel.ext (by simp [Z2.Stiefel.vec_negAt])] at h

/-- **Common zeros of sections of the tautological bundle.** For at most `n - m` continuous maps
`s i` that assign vectors of `ℝⁿ` to the `m`-dimensional subspaces of `ℝⁿ` there is a subspace `V`
such that all vectors `s i V` are orthogonal to `V`. -/
theorem exists_starProjection_eq_zero (h : Fintype.card ι + m ≤ n)
    (s : ι → finiteGrassmannian ℝ m n → EuclideanSpace ℝ (Fin n)) (hs : ∀ i, Continuous (s i)) :
    ∃ V : finiteGrassmannian ℝ m n, ∀ i, V.toEuclidean.starProjection (s i V) = 0 := by
  let e := Fintype.equivFin ι
  have hspan : Continuous (spanFrame (m := m) (n := n)) :=
    finiteGrassmannian.continuous_frameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame
  have hvec (j : Fin m) : Continuous fun f : Z2.Stiefel m n =>
      (WithLp.toLp 2 (f.vec j) : EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp (Z2.Stiefel.continuous_vec _ _))
  obtain ⟨f, hf⟩ := Products.exists_zero_stiefel_le (k := m) (n := n) (fun _ => Fintype.card ι)
    (fun j => by have := j.isLt; omega)
    (fun f p => ⟪(WithLp.toLp 2 (f.vec p.1) : EuclideanSpace ℝ (Fin n)),
      s (e.symm p.2) (spanFrame f)⟫_ℝ)
    (continuous_pi fun p => (hvec p.1).inner ((hs _).comp hspan)) fun f i p => by
      rw [spanFrame_negAt, Z2.Stiefel.vec_negAt]
      by_cases hi : i = p.1
      · simp [hi, WithLp.toLp_neg]
      · simp [hi, Ne.symm hi]
  refine ⟨spanFrame f, fun i => ?_⟩
  rw [Submodule.starProjection_apply_eq_zero_iff, toEuclidean_spanFrame,
    Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    simpa using congrFun hf ⟨j, e i⟩
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- For at most `n - m + 1` continuous maps `s i` that assign vectors of `ℝⁿ` to the
`m`-dimensional subspaces of `ℝⁿ`, `m ≤ n`, there is a subspace `V` such that all vectors `s i V`
have the same orthogonal projection to `V`. -/
theorem exists_starProjection_eq (hm : m ≤ n) (h : Fintype.card ι + m ≤ n + 1)
    (s : ι → finiteGrassmannian ℝ m n → EuclideanSpace ℝ (Fin n)) (hs : ∀ i, Continuous (s i)) :
    ∃ V : finiteGrassmannian ℝ m n, ∃ x ∈ V.toEuclidean, ∀ i,
      V.toEuclidean.starProjection (s i V) = x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain ⟨V⟩ := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ)).2 hm
    exact ⟨V, 0, zero_mem _, isEmptyElim⟩
  obtain ⟨V, hV⟩ := exists_starProjection_eq_zero (ι := {i : ι // i ≠ i₀}) (m := m) (n := n)
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have := Fintype.card_pos_iff.2 ⟨i₀⟩
        omega) (fun i V => s i V - s i₀ V) fun i => (hs i).sub (hs i₀)
  refine ⟨V, V.toEuclidean.starProjection (s i₀ V), Submodule.starProjection_apply_mem _ _,
    fun i => ?_⟩
  by_cases hi : i = i₀
  · rw [hi]
  · simpa [sub_eq_zero] using hV ⟨i, hi⟩

/-- For at most `n - m + 1` families `t i` that assign convex subsets of `ℝⁿ` to the
`m`-dimensional subspaces of `ℝⁿ`, `m ≤ n`, and have locally constant selections, there are a
subspace `V` and a point `x` of `V` that is the orthogonal projection of a point of `t i V` for
every `i`. -/
theorem exists_starProjection_eq_of_convex (hm : m ≤ n) (h : Fintype.card ι + m ≤ n + 1)
    (t : ι → finiteGrassmannian ℝ m n → Set (EuclideanSpace ℝ (Fin n)))
    (ht : ∀ i V, Convex ℝ (t i V)) (hloc : ∀ i V, ∃ c, ∀ᶠ W in 𝓝 V, c ∈ t i W) :
    ∃ V : finiteGrassmannian ℝ m n, ∃ x ∈ V.toEuclidean, ∀ i, ∃ y ∈ t i V,
      V.toEuclidean.starProjection y = x := by
  choose g hg using fun i => exists_continuous_forall_mem_convex_of_local_const (ht i) (hloc i)
  obtain ⟨V, x, hx, hV⟩ := exists_starProjection_eq hm h (fun i => g i) fun i => (g i).continuous
  exact ⟨V, x, hx, fun i => ⟨g i V, hg i V, hV i⟩⟩

end TopComb.CenterTransversal
