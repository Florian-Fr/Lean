module

public import TopComb.MassAssignments.OneHyperplane
public import TopComb.MassAssignments.SphereScheme

/-!
# Equipartitions of mass assignments by hyperplanes

Let `F` be a vector bundle over a topological space `X`, given as a family of projections of a
space `V` of finite dimension, with unit sphere bundle `S(F)`, and let `E(1), …, E(k)` be subbundles
of `F` of ranks `n₁, …, n_k`. The integrals are with respect to the surface measure of the spheres
`S(F_b)`. For unit vectors `u₁, …, u_k` in `F_b` the `2^k` orthants are the sets
`{z ∈ S(F_b) : ε_r ⟪z, u_r⟫ > 0 for all r}` for the signs `ε`; the nonempty ones are the components
of the complement of the hyperplanes with the normals `u_r`.

* `exists_hyperplanes_of_notMem`: if `e_k^j` is not in the ideal
  `(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then for `j` continuous
  functions on `S(F)` there are a point `b` and unit vectors `u_r ∈ E(r)_b` such that for each of
  the functions all `2^k` orthants have the same integral; `exists_hyperplanes_self` is the case
  `E(r) = F`, and `exists_hyperplanes_of_le_bundleIota` the form with the number `ι_k`;
* `exists_hyperplanes_of_le_iota`: the case `j ≤ ι_k(n₁, …, n_k)`, for all bundles of these ranks;
* `exists_hyperplane_of_dualSW_ne_zero`: one hyperplane, with the dual Stiefel–Whitney classes;
* `exists_hyperplane_of_lt_rank`: one hyperplane and at most `n - 1` functions;
* `exists_subspace_containing`: for a subspace `W` of dimension `l - 1` of `V`, `dim V = d`, and
  `d - 1` continuous functions on the sphere bundle of the tautological bundle over the Grassmannian
  of the `l`-dimensional subspaces there are an `l`-dimensional subspace that contains `W` and a
  hyperplane in it such that the two halves have the same integral for each function.

No hypothesis on `X` is needed for the results that assume that a class is not zero.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104.
* I. Axelrod-Freed, P. Soberón, *Bisections of mass assignments using flags of affine spaces*,
  Discrete Comput. Geom. (2022).
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : ProjectionBundle X V} {k j : ℕ}
  {E : Fin k → ProjectionBundle X V} {n : Fin k → ℕ}

theorem filter_nonempty_eq_erase (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin k) => S.Nonempty) = Finset.univ.erase ∅ := by
  ext S
  simp [Finset.nonempty_iff_ne_empty]

/-- **Equipartitions with prescribed subbundles** (P. V. M. Blagojević, M. C. Crabb, *Many
partitions of mass assignments*, Doc. Math. 30 (2025)). Let `E(1), …, E(k)` be subbundles of `F`, of
ranks `n₁, …, n_k`. If the power `e_k^j` of the product of the nonzero linear forms in `x₁, …, x_k`
is not in the ideal `(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then for
continuous functions `φ₁, …, φ_j` on the sphere bundle of `F` there are a point `b` and `k`
hyperplanes in the fibre `F_b`, with unit normals `u_r ∈ E(r)_b`, such that for every `i` the
integrals of `φ_i` over the `2^k` orthants of the sphere `S(F_b)` are equal. -/
theorem exists_hyperplanes_of_notMem (hF : ∀ r x, (E r).fiber x ≤ F.fiber x)
    (hE : ∀ r, (E r).HasRank (n r)) (h : eulerForm k (HRing X) ^ j ∉ swIdeal hE)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' := by
  rw [← nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at h
  obtain ⟨y, u, hu, hφ⟩ := exists_orthantIntegral_eq F E hF φ (FibProj.base E) FibProj.proj
    FibProj.toBase_proj h
  have hpt : ∀ r, (u r).pt = FibProj.base E y := fun r => by
    rw [← (E r).toBase_line, hu, FibProj.toBase_proj]
  exact ⟨FibProj.base E y, fun r => (u r).vec, fun r => ⟨hpt r ▸ (u r).vec_mem, (u r).norm_vec⟩,
    fun i ε ε' => (hφ i ε).trans (hφ i ε').symm⟩

/-- **Equipartitions by `k` hyperplanes** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of
mass assignments*, Doc. Math. 30 (2025)). Let `F` be a bundle of rank `m` over `X`. If the power
`e_k^j` of the product of the nonzero linear forms in `x₁, …, x_k` is not in the ideal
`(∑_s w_{m - s}(F) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then for continuous functions
`φ₁, …, φ_j` on the sphere bundle of `F` there are a point `b` and `k` hyperplanes in the fibre
`F_b` such that for every `i` the integrals of `φ_i` over the `2^k` orthants of `S(F_b)` are
equal. -/
theorem exists_hyperplanes_self {m : ℕ} (hF : F.HasRank m)
    (h : eulerForm k (HRing X) ^ j ∉ swIdeal (E := fun _ : Fin k => F) fun _ => hF)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ F.fiber b ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_hyperplanes_of_notMem (fun _ _ => le_rfl) (fun _ => hF) h φ

/-- **Equipartitions with prescribed subbundles, with the number `ι_k`.** Let `E(1), …, E(k)`,
`k ≥ 1`, be subbundles of positive ranks of a bundle `F` over a nonempty space. If
`j ≤ ι_k(E(1), …, E(k))`, then for `j` continuous functions on the sphere bundle of `F` there are a
point `b` and `k` hyperplanes in `F_b` with unit normals `u_r ∈ E(r)_b` such that for each function
the integrals over the `2^k` orthants of `S(F_b)` are equal. -/
theorem exists_hyperplanes_of_le_bundleIota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r)
    (hF : ∀ r x, (E r).fiber x ≤ F.fiber x) (hE : ∀ r, (E r).HasRank (n r))
    (h : j ≤ bundleIota hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_hyperplanes_of_notMem hF hE ((le_bundleIota_iff hE hk hn).1 h) φ

/-- The case `j ≤ ι_k(n₁, …, n_k)`, for all subbundles of the ranks `n₁, …, n_k` over a nonempty
space. -/
theorem exists_hyperplanes_of_le_iota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r)
    (hF : ∀ r x, (E r).fiber x ≤ F.fiber x) (hE : ∀ r, (E r).HasRank (n r)) (h : j ≤ iota n)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_hyperplanes_of_le_bundleIota hk hn hF hE (h.trans (iota_le_bundleIota hE hk hn)) φ

/-! ### One hyperplane -/

theorem orthantIntegral_one (φ : F.Sph → ℝ) (b : X) (u : Fin 1 → V) :
    orthantIntegral φ b u (fun _ => 1) =
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | 0 < ⟪((z : F.fiber b) : V), u 0⟫},
        φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere := by
  rw [orthantIntegral]
  congr 2
  ext z
  simp

theorem orthantIntegral_neg_one (φ : F.Sph → ℝ) (b : X) (u : Fin 1 → V) :
    orthantIntegral φ b u (fun _ => -1) =
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | ⟪((z : F.fiber b) : V), u 0⟫ < 0},
        φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere := by
  rw [orthantIntegral]
  congr 2
  ext z
  simp

/-- One hyperplane, for a space with a map to the projective bundle of a subbundle such that the
`j`-th power of the pullback of the class `x` is not zero. -/
theorem exists_hyperplane_of_pow_ne_zero {E : ProjectionBundle X V}
    (hF : ∀ x, E.fiber x ≤ F.fiber x) {Y : Type} [TopologicalSpace Y] (g : C(Y, E.Projective))
    (h : pullRing g E.tautRing ^ j ≠ 0) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ y, ∃ u ∈ E.fiber (E.toBase (g y)), ‖u‖ = 1 ∧ ∀ i,
      ∫ z in {z : Metric.sphere (0 : F.fiber (E.toBase (g y))) 1 |
          0 < ⟪((z : F.fiber (E.toBase (g y))) : V), u⟫},
        φ i (fiberPoint F _ z) ∂(volume : Measure (F.fiber (E.toBase (g y)))).toSphere =
      ∫ z in {z : Metric.sphere (0 : F.fiber (E.toBase (g y))) 1 |
          ⟪((z : F.fiber (E.toBase (g y))) : V), u⟫ < 0},
        φ i (fiberPoint F _ z) ∂(volume : Measure (F.fiber (E.toBase (g y)))).toSphere := by
  have h1 : (Finset.univ : Finset (Finset (Fin 1))).erase ∅ = {{0}} := by decide
  obtain ⟨y, u, hu, hφ⟩ := exists_orthantIntegral_eq F (fun _ : Fin 1 => E) (fun _ => hF) φ
    (E.toBase.comp g) (fun _ => g) (fun _ _ => rfl)
    (by rwa [h1, Finset.prod_singleton, Finset.sum_singleton])
  have hpt : (u 0).pt = E.toBase (g y) := by rw [← E.toBase_line, hu]
  refine ⟨y, (u 0).vec, hpt ▸ (u 0).vec_mem, (u 0).norm_vec, fun i => ?_⟩
  have h2 := (hφ i fun _ => 1).trans (hφ i fun _ => -1).symm
  rwa [orthantIntegral_one, orthantIntegral_neg_one] at h2

/-- **One hyperplane and dual classes.** Let `E` be a subbundle of rank `n` of `F`. If the dual
class `w̄_i(E) = w_i(-E)` is not zero and `j ≤ i + n - 1`, then for `j` continuous functions on the
sphere bundle of `F` there are a point `b` and a hyperplane in `F_b` with unit normal `u ∈ E_b` such
that for each function the integrals over the two halves of the sphere `S(F_b)` are equal. -/
theorem exists_hyperplane_of_dualSW_ne_zero {E : ProjectionBundle X V} {n : ℕ}
    (hF : ∀ x, E.fiber x ≤ F.fiber x) (hE : E.HasRank n) {i : ℕ} (hi : hE.dualSW i ≠ 0)
    (hj : j < i + n) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u ∈ E.fiber b, ‖u‖ = 1 ∧ ∀ i,
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | 0 < ⟪((z : F.fiber b) : V), u⟫},
        φ i (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere =
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | ⟪((z : F.fiber b) : V), u⟫ < 0},
        φ i (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere := by
  obtain ⟨y, hy⟩ := exists_hyperplane_of_pow_ne_zero hF (.id _)
    (by rw [pullRing_id]; exact hE.tautRing_pow_ne_zero hi hj) φ
  exact ⟨_, hy⟩

/-- **The ham-sandwich theorem for vector bundles.** For a bundle `F` of rank `n` over a nonempty
space and at most `n - 1` continuous functions on its sphere bundle there are a point `b` and a
hyperplane in the fibre `F_b` such that for each function the integrals over the two halves of
`S(F_b)` are equal. -/
theorem exists_hyperplane_of_lt_rank [Nonempty X] {n : ℕ} (hF : F.HasRank n) (hj : j < n)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u ∈ F.fiber b, ‖u‖ = 1 ∧ ∀ i,
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | 0 < ⟪((z : F.fiber b) : V), u⟫},
        φ i (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere =
      ∫ z in {z : Metric.sphere (0 : F.fiber b) 1 | ⟪((z : F.fiber b) : V), u⟫ < 0},
        φ i (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere :=
  exists_hyperplane_of_dualSW_ne_zero (fun _ => le_rfl) hF (i := 0)
    (by rw [HasRank.dualSW_zero]; exact one_ne_zero) (by omega) φ

/-- **The spherical form of the theorem of Axelrod-Freed and Soberón** (P. V. M. Blagojević,
M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025); I. Axelrod-Freed,
P. Soberón, *Bisections of mass assignments using flags of affine spaces*). Let `V` have dimension
`d`, let `W` be a subspace of dimension `l - 1`, `1 ≤ l ≤ d`, and let `φ₁, …, φ_j`, `j ≤ d - 1`, be
continuous functions on the sphere bundle of the tautological bundle over the Grassmannian of the
`l`-dimensional subspaces of `V`. Then there are an `l`-dimensional subspace `A` that contains `W`
and a hyperplane in `A`, with unit normal `u ∈ A`, such that for each function the integrals over
the two halves of the unit sphere of `A` are equal. -/
theorem exists_subspace_containing {l : ℕ} (hl : l ≤ finrank ℝ V) (W : Submodule ℝ V)
    (hW : finrank ℝ W + 1 = l) (hj : j ≤ finrank ℝ V - 1)
    (φ : Fin j → C((universal V l).Sph, ℝ)) :
    ∃ A : Grassmannian V l, W ≤ (universal V l).fiber A ∧
      ∃ u ∈ (universal V l).fiber A, ‖u‖ = 1 ∧ ∀ i,
        ∫ z in {z : Metric.sphere (0 : (universal V l).fiber A) 1 |
            0 < ⟪((z : (universal V l).fiber A) : V), u⟫},
          φ i (fiberPoint _ A z) ∂(volume : Measure ((universal V l).fiber A)).toSphere =
        ∫ z in {z : Metric.sphere (0 : (universal V l).fiber A) 1 |
            ⟪((z : (universal V l).fiber A) : V), u⟫ < 0},
          φ i (fiberPoint _ A z) ∂(volume : Measure ((universal V l).fiber A)).toSphere := by
  have hC : (containing W).HasRank l := by
    rw [← hW, Nat.add_comm]
    exact hasRank_containing W
  have h : pullRing hC.toUniversal.projMap (universal V l).tautRing ^ j ≠ 0 := by
    rw [tautRing, pullRing_cls, FiberMap.pull_projMap]
    intro h0
    refine tautRing_containing_pow_ne_zero W (by omega) ?_
    rw [← Nat.sub_add_cancel hj, pow_add]
    exact (congrArg _ h0).trans (mul_zero _)
  obtain ⟨y, hy⟩ := exists_hyperplane_of_pow_ne_zero (E := universal V l) (fun _ => le_rfl)
    hC.toUniversal.projMap h φ
  refine ⟨_, ?_, hy⟩
  have h1 : (universal V l).toBase (hC.toUniversal.projMap y) =
      hC.classify ((containing W).toBase y) :=
    DFunLike.congr_fun hC.toUniversal.toBase_projMap y
  rw [h1]
  exact le_fiber_containing W _

end TopComb.MassAssignments
