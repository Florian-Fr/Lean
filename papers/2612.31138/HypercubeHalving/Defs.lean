module

public import TopComb.Index.Products.StiefelConstrained
public import TopComb.MassPartition.HalfSpace
public import TopComb.MassPartition.WeakContinuity

/-!
# Mass assignments and hypercubes

The definitions of E. Mighdoll, P. Soberón, *Partitions of mass assignments with hypercubes*,
arXiv:2612.31138.

* `frameMap v`: the isometry `ℝ^k → ℝ^d`, `x ↦ x₁ v₁ + ⋯ + x_k v_k`, of an orthonormal `k`-frame
  `v`.
* `rotate v U`: the right action `v · U` of `O(k)` on the Stiefel manifold `V_k(ℝ^d)`, the change of
  the orthonormal basis `v` of its span.
* `MassAssignment k d`: a mass assignment on the `k`-dimensional subspaces of `ℝ^d`.
* `MassAssignment.onSubspace μ L`: the mass `μ^L` of the subspace `L`, as a measure on `ℝ^d`. It is
  the image of `μ v` under `frameMap v` for every orthonormal basis `v` of `L`
  (`MassAssignment.onSubspace_range`).
* `IsHypercube L K`, `IsDegenerateHypercube L K`, `IsClosedHalfspace L K`: hypercubes of a subspace
  `L`, intersections of half-spaces of `L` with pairwise orthogonal normal vectors, and closed
  half-spaces of `L`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open TopComb TopComb.MassPartition
open scoped RealInnerProductSpace

namespace HypercubeHalving

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The Stiefel manifold `V_k(ℝ^d)` of orthonormal `k`-frames in `ℝ^d`. -/
abbrev Stiefel (k d : ℕ) : Type := Z2.Stiefel k d

variable {k d : ℕ}

/-! ### Frames -/

/-- The linear isometry `ℝ^k → ℝ^d`, `x ↦ x₁ v₁ + ⋯ + x_k v_k`, of an orthonormal frame `v`. Its
range is the span of the frame. -/
def frameMap (v : Stiefel k d) : E k →ₗᵢ[ℝ] E d :=
  ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ
    fun i => (WithLp.toLp 2 (v.vec i) : E d)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
    (by simp)
    (by
      convert v.orthonormal using 1
      funext i
      simp only [Function.comp_apply, Basis.constr_basis])

theorem frameMap_apply (v : Stiefel k d) (x : E k) :
    frameMap v x = ∑ i, x i • (WithLp.toLp 2 (v.vec i) : E d) := by
  change ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ _) x = _
  simp [Basis.constr_apply_fintype]

theorem frameMap_single (v : Stiefel k d) (i : Fin k) :
    frameMap v (EuclideanSpace.single i 1) = WithLp.toLp 2 (v.vec i) := by
  simp [frameMap_apply, PiLp.single_apply, ite_smul]

theorem frameMap_injective_frame {v w : Stiefel k d} (h : ∀ x, frameMap v x = frameMap w x) :
    v = w :=
  Z2.Stiefel.ext (funext fun i => by
    simpa [frameMap_single] using h (EuclideanSpace.single i 1))

/-- The right action of `O(k)`, the group of linear isometries of `ℝ^k`, on `V_k(ℝ^d)`: the frame
`v · U` has the vectors `(v · U)_j = ∑ i, U_{ij} v_i`, the images of the unit vectors under
`frameMap v ∘ U`. -/
def rotate (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) : Stiefel k d :=
  (⟨fun j => WithLp.ofLp (frameMap v (U (EuclideanSpace.single j 1))), by
    have h := ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).comp_linearIsometryEquiv
      U).comp_linearIsometry (frameMap v)
    exact h⟩ : TauCeti.finiteOrthonormalFrame ℝ k d)

/-- `v · U` is the frame of the isometry `frameMap v ∘ U`. -/
theorem frameMap_rotate (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) (x : E k) :
    frameMap (rotate v U) x = frameMap v (U x) := by
  have h : ((frameMap (rotate v U)).toLinearMap : E k →ₗ[ℝ] E d) =
      (frameMap v).toLinearMap ∘ₗ (U.toLinearEquiv : E k →ₗ[ℝ] E k) := by
    refine (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.ext fun j => ?_
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact frameMap_single (rotate v U) j
  exact congrArg (fun f : E k →ₗ[ℝ] E d => f x) h

/-- Two frames with the same span differ by an element of `O(k)`. -/
theorem exists_rotate_eq {v w : Stiefel k d}
    (h : LinearMap.range (frameMap v).toLinearMap = LinearMap.range (frameMap w).toLinearMap) :
    ∃ U : E k ≃ₗᵢ[ℝ] E k, w = rotate v U := by
  let U : E k ≃ₗᵢ[ℝ] E k := ((frameMap w).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ h.symm)).trans (frameMap v).equivRange.symm
  refine ⟨U, frameMap_injective_frame fun x => ?_⟩
  rw [frameMap_rotate]
  have h1 : (frameMap v).equivRange (U x) =
      LinearIsometryEquiv.ofEq _ _ h.symm ((frameMap w).equivRange x) := by simp [U]
  exact (congrArg Subtype.val h1).symm

/-- The reflection of `ℝ^k` that changes the sign of the coordinate `i`. -/
def flip (i : Fin k) : E k ≃ₗᵢ[ℝ] E k :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (i : Fin k) (x : E k) (j : Fin k) :
    flip i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [flip, h]

theorem flip_flip (i : Fin k) (x : E k) : flip i (flip i x) = x := by
  ext j
  by_cases h : j = i <;> simp [flip_apply, h]

/-- The change of the sign of one vector is the action of a reflection. -/
theorem rotate_flip (v : Stiefel k d) (i : Fin k) : rotate v (flip i) = v.negAt i := by
  refine frameMap_injective_frame fun x => ?_
  rw [frameMap_rotate, frameMap_apply, frameMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [flip_apply, Z2.Stiefel.negAt_vec_self, WithLp.toLp_neg]
  · simp [flip_apply, h, Z2.Stiefel.negAt_vec_of_ne v h]

/-! ### Mass assignments -/

/-- **Mass assignments** (Section 1 of arXiv:2612.31138). A mass assignment on the `k`-dimensional
subspaces of `ℝ^d` is a continuous map `μ` from the Stiefel manifold `V_k(ℝ^d)` to the finite
measures on `ℝ^k`, with the weak topology, such that every `μ v` is a mass, i.e. affine hyperplanes
are null sets, and `μ (v · U) (A) = μ v (U A)` for `U ∈ O(k)` and Borel sets `A`. Measures that
are absolutely continuous with respect to Lebesgue measure are masses. -/
structure MassAssignment (k d : ℕ) where
  /-- The measure on the span of the frame `v`, in the coordinates of `v`. -/
  toFun : Stiefel k d → FiniteMeasure (E k)
  continuous_toFun : Continuous toFun
  null : ∀ v, NullHyperplanes (toFun v : Measure (E k))
  apply_rotate : ∀ v (U : E k ≃ₗᵢ[ℝ] E k) (A : Set (E k)), MeasurableSet A →
    (toFun (rotate v U) : Measure (E k)) A = (toFun v : Measure (E k)) (U '' A)

instance : CoeFun (MassAssignment k d) fun _ => Stiefel k d → FiniteMeasure (E k) :=
  ⟨MassAssignment.toFun⟩

open Classical in
/-- The mass `μ^L` of a `k`-dimensional subspace `L`, as a measure on `ℝ^d`: the image of `μ v`
under `frameMap v` for an orthonormal basis `v` of `L`. It is zero if `L` is not `k`-dimensional.
-/
def MassAssignment.onSubspace (μ : MassAssignment k d) (L : Submodule ℝ (E d)) : Measure (E d) :=
  if h : ∃ v : Stiefel k d, LinearMap.range (frameMap v).toLinearMap = L then
    (μ h.choose : Measure (E k)).map (frameMap h.choose) else 0

/-- The mass of a subspace does not depend on the orthonormal basis. -/
theorem MassAssignment.onSubspace_range (μ : MassAssignment k d) (v : Stiefel k d) :
    μ.onSubspace (LinearMap.range (frameMap v).toLinearMap) =
      (μ v : Measure (E k)).map (frameMap v) := by
  have h : ∃ w : Stiefel k d, LinearMap.range (frameMap w).toLinearMap =
    LinearMap.range (frameMap v).toLinearMap := ⟨v, rfl⟩
  rw [onSubspace, dite_eq_left h]
  obtain ⟨U, hU⟩ := exists_rotate_eq h.choose_spec.symm
  have hm (w : Stiefel k d) : Measurable (frameMap w) := (frameMap w).continuous.measurable
  ext B hB
  rw [Measure.map_apply (hm _) hB, Measure.map_apply (hm _) hB, hU,
    μ.apply_rotate _ _ _ ((hm _) hB)]
  congr 1
  ext x
  simp only [mem_image, mem_preimage, frameMap_rotate]
  exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun hx => ⟨U.symm x, by simpa using hx, by simp⟩⟩

/-! ### Hypercubes -/

/-- A hypercube in the subspace `L`, with centre `c ∈ L`, facets orthogonal to the vectors of an
orthonormal basis `b` of `L`, and edges of length `2 r > 0`. -/
def IsHypercube (L : Submodule ℝ (E d)) (K : Set (E d)) : Prop :=
  ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ L) (c : L) (r : ℝ), 0 < r ∧
    K = {x | x ∈ L ∧ ∀ i, |⟪(b i : E d), x - c⟫| ≤ r}

/-- A degenerate hypercube in the subspace `L`: an intersection of finitely many closed half-spaces
of `L` whose normal vectors are pairwise orthogonal. -/
def IsDegenerateHypercube (L : Submodule ℝ (E d)) (K : Set (E d)) : Prop :=
  ∃ (n : ℕ) (u : Fin n → E d) (a : Fin n → ℝ), (∀ i, u i ∈ L ∧ u i ≠ 0) ∧
    Pairwise (fun i j => ⟪u i, u j⟫ = 0) ∧ K = {x | x ∈ L ∧ ∀ i, a i ≤ ⟪u i, x⟫}

/-- A closed half-space of the subspace `L`. -/
def IsClosedHalfspace (L : Submodule ℝ (E d)) (K : Set (E d)) : Prop :=
  ∃ (u : E d) (a : ℝ), u ∈ L ∧ u ≠ 0 ∧ K = {x | x ∈ L ∧ a ≤ ⟪u, x⟫}

theorem IsClosedHalfspace.isDegenerateHypercube {L : Submodule ℝ (E d)} {K : Set (E d)}
    (h : IsClosedHalfspace L K) : IsDegenerateHypercube L K := by
  obtain ⟨u, a, hu, h0, rfl⟩ := h
  exact ⟨1, fun _ => u, fun _ => a, fun _ => ⟨hu, h0⟩,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, by simp⟩

end HypercubeHalving
