module

public import TopComb.MassAssignments.FlagNumbers
public import TopComb.MassAssignments.Hyperplanes

/-!
# Partitions of mass assignments by hyperplanes that contain parts of a flag

Let `V` be a Euclidean space of dimension `d`, and let `n 0 ≤ ⋯ ≤ n (k - 1) ≤ d` be numbers with
`n r ≥ r + 1`, for instance strictly increasing positive numbers. For a flag
`W 0 ≤ ⋯ ≤ W (k - 1)` of subspaces of `V` with `dim (W r) = n r` consider `k` hyperplanes in the
largest member `A = W (k - 1)` such that the `r`-th one has a unit normal `u r` in `W r`;
equivalently, the `r`-th hyperplane contains the orthogonal complement of `W r` in `A`. They cut the
unit sphere of `A` into `2^k` parts, the sets of all `v` with `ε r * ⟪v, u r⟫ > 0` for every `r`,
for the signs `ε`.

* `exists_flag_hyperplanes_of_le_iota`: for `j ≤ ι_k(d, …, d)` and `j` real functions `φ i (W, v)`
  that are continuous in the flag `W` and the unit vector `v ∈ W (k - 1)` there are a flag and `k`
  such hyperplanes for which the `2^k` integrals of each function are equal;
* `exists_flag_hyperplanes`: this holds for `j ≤ 2^t + s` with `0 ≤ s < 2^t` if
  `d ≥ 2^{t+k-1} + s + 1`;
* `exists_flag_hyperplanes_of_strictMono`: the case of strictly increasing dimensions.

For `k = 1` the bound on `d` cannot be improved, by the coordinate functions, see
`TopComb.MassAssignments.TautologicalPartitions`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, Corollary 2.11 (number of arXiv:2303.01085v2).
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k j : ℕ} {n : Fin k → ℕ}

/-- Integrals over parts of the unit spheres of equal subspaces. -/
theorem setIntegral_sphere_congr {A B : Submodule ℝ V} (h : A = B) (S : Set V)
    {f : Metric.sphere (0 : A) 1 → ℝ} {g : Metric.sphere (0 : B) 1 → ℝ}
    (hfg : ∀ (x : Metric.sphere (0 : A) 1) (y : Metric.sphere (0 : B) 1),
      ((x : A) : V) = ((y : B) : V) → f x = g y) :
    ∫ x in {x : Metric.sphere (0 : A) 1 | ((x : A) : V) ∈ S}, f x ∂(volume : Measure A).toSphere =
      ∫ x in {x : Metric.sphere (0 : B) 1 | ((x : B) : V) ∈ S}, g x
        ∂(volume : Measure B).toSphere := by
  subst h
  rw [show f = g from funext fun x => hfg x x rfl]

namespace FlagManifold

/-- A function of a flag and a unit vector as a function on the sphere bundle. -/
def toSph (r : Fin k) : C((taut V n r).Sph, Sphere V n r) where
  toFun z := ⟨(z.pt, z.vec), by rw [← fiber_taut]; exact z.vec_mem, z.norm_vec⟩
  continuous_toFun := (Sph.continuous_pt.prodMk Sph.continuous_vec).subtype_mk _

/-- The integral of a function over the set of all `v` with `ε i * ⟪v, u i⟫ > 0` for every `i` in
the unit sphere of the member `W r` of a flag. -/
theorem orthantIntegral_toSph {κ : Type*} (r : Fin k) (φ : C(Sphere V n r, ℝ))
    (W : FlagManifold V n) (u : κ → V) (ε : κ → ℤˣ) :
    orthantIntegral (φ.comp (toSph r)) W u ε =
      ∫ v in {v : Metric.sphere (0 : W.space r) 1 |
          ∀ i, 0 < ((ε i : ℤ) : ℝ) * ⟪((v : W.space r) : V), u i⟫},
        φ (W.point r v) ∂(volume : Measure (W.space r)).toSphere :=
  setIntegral_sphere_congr (fiber_taut r W) {v | ∀ i, 0 < ((ε i : ℤ) : ℝ) * ⟪v, u i⟫}
    fun _ _ h => congrArg φ (Subtype.ext (Prod.ext rfl h))

end FlagManifold

section Statements

variable [NeZero k]

/-- The common argument: the condition on `e_k^j` gives the flag and the hyperplanes. -/
theorem exists_flag_hyperplanes_of_eulerPowNotMemRel (h : EulerPowNotMemRel
      (fun r => (FlagManifold.hasRank_taut (V := V) (n := n) r).swPoly) j)
    (φ : Fin j → C(FlagManifold.Sphere V n ⊤, ℝ)) :
    ∃ (W : FlagManifold V n) (u : Fin k → V),
      (∀ r, u r ∈ W.space r ∧ ‖u r‖ = 1 ∧ (W.space r)ᗮ ≤ (ℝ ∙ u r)ᗮ) ∧
      ∀ i (ε ε' : Fin k → ℤˣ),
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere =
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere := by
  obtain ⟨W, u, hu, h1⟩ := exists_hyperplanes_of_notMem (F := FlagManifold.taut V n ⊤)
    (E := FlagManifold.taut V n) (j := j) (fun r W => by
      rw [FlagManifold.fiber_taut, FlagManifold.fiber_taut]
      exact W.space_mono le_top) FlagManifold.hasRank_taut
    (by rw [swIdeal_eq_relIdeal]; exact h) fun i => (φ i).comp (FlagManifold.toSph ⊤)
  have hu' : ∀ r, u r ∈ W.space r := fun r => by
    rw [← FlagManifold.fiber_taut]
    exact (hu r).1
  refine ⟨W, u, fun r => ⟨hu' r, (hu r).2, Submodule.orthogonal_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 (hu' r))⟩, fun i ε ε' => ?_⟩
  rw [← FlagManifold.orthantIntegral_toSph, ← FlagManifold.orthantIntegral_toSph]
  exact h1 i ε ε'

/-- **Hyperplanes that contain parts of a flag, with the number `ι_k`.** Let `V` have dimension
`d`, let `n 0 ≤ ⋯ ≤ n (k - 1) ≤ d` with `n r ≥ r + 1`, and let `j ≤ ι_k(d, …, d)`. For `j`
continuous functions of a flag `W` of the dimensions `n r` and a unit vector in its largest member
`A = W (k - 1)` there are a flag `W` and unit vectors `u r ∈ W r` such that for each function the
integrals over the `2^k` parts of the unit sphere of `A` cut out by the hyperplanes orthogonal to
the `u r` are equal. The `r`-th hyperplane contains the orthogonal complement of `W r`. -/
theorem exists_flag_hyperplanes_of_le_iota (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) (hj : j ≤ iota fun _ : Fin k => finrank ℝ V)
    (φ : Fin j → C(FlagManifold.Sphere V n ⊤, ℝ)) :
    ∃ (W : FlagManifold V n) (u : Fin k → V),
      (∀ r, u r ∈ W.space r ∧ ‖u r‖ = 1 ∧ (W.space r)ᗮ ≤ (ℝ ∙ u r)ᗮ) ∧
      ∀ i (ε ε' : Fin k → ℤˣ),
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere =
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere :=
  exists_flag_hyperplanes_of_eulerPowNotMemRel
    ((isGreatest_iota_flag (Nat.pos_of_neZero k) hn h1 hd).1.anti hj) φ

/-- **Hyperplanes that contain parts of a flag.** Let `V` have dimension `d`, let
`n 0 ≤ ⋯ ≤ n (k - 1) ≤ d` with `n r ≥ r + 1`, and let `j ≤ 2^t + s` with `0 ≤ s < 2^t` and
`d ≥ 2^{t+k-1} + s + 1`. For `j` continuous functions of a flag `W` of the dimensions `n r` and a
unit vector in its largest member `A = W (k - 1)` there are a flag `W` and unit vectors `u r ∈ W r`
such that for each function the integrals over the `2^k` parts of the unit sphere of `A` cut out by
the hyperplanes orthogonal to the `u r` are equal. For constant `n` this is a statement on the
Grassmannian. -/
theorem exists_flag_hyperplanes {t s : ℕ} (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) (hs : s < 2 ^ t) (h : 2 ^ (t + k - 1) + s + 1 ≤ finrank ℝ V)
    (hj : j ≤ 2 ^ t + s) (φ : Fin j → C(FlagManifold.Sphere V n ⊤, ℝ)) :
    ∃ (W : FlagManifold V n) (u : Fin k → V),
      (∀ r, u r ∈ W.space r ∧ ‖u r‖ = 1 ∧ (W.space r)ᗮ ≤ (ℝ ∙ u r)ᗮ) ∧
      ∀ i (ε ε' : Fin k → ℤˣ),
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere =
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere :=
  exists_flag_hyperplanes_of_eulerPowNotMemRel
    ((eulerPowNotMemRel_flag hn h1 hd hs h).anti hj) φ

/-- **Corollary 2.11 of Blagojević and Crabb, *Many partitions of mass assignments* (2025)**, with
`d ≥ 2^{t+k-1} + s + 1`. Let `V` have dimension `d`, let `0 < n 0 < ⋯ < n (k - 1) ≤ d`, and let
`j = 2^t + s` with `0 ≤ s < 2^t` and `d ≥ 2^{t+k-1} + s + 1`. For `j` continuous functions of a flag
`W 0 < ⋯ < W (k - 1)` of subspaces of `V` of the dimensions `n r` and of a unit vector in the
largest member `A = W (k - 1)` there are a flag `W` and `k` hyperplanes in `A`, with unit normals
`u r ∈ W r`, such that for each function the integrals over the `2^k` parts of the unit sphere of
`A` cut out by these hyperplanes are equal. The hyperplane orthogonal to `u r` contains the
orthogonal complement of `W r`. -/
theorem exists_flag_hyperplanes_of_strictMono {t s : ℕ} (hn : StrictMono n) (h0 : ∀ r, 0 < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) (hs : s < 2 ^ t) (h : 2 ^ (t + k - 1) + s + 1 ≤ finrank ℝ V)
    (φ : Fin (2 ^ t + s) → C(FlagManifold.Sphere V n ⊤, ℝ)) :
    ∃ (W : FlagManifold V n) (u : Fin k → V),
      (∀ r, u r ∈ W.space r ∧ ‖u r‖ = 1 ∧ (W.space r)ᗮ ≤ (ℝ ∙ u r)ᗮ) ∧
      ∀ i (ε ε' : Fin k → ℤˣ),
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere =
        ∫ v in {v : Metric.sphere (0 : W.space ⊤) 1 |
            ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪((v : W.space ⊤) : V), u r⟫},
          φ i (W.point ⊤ v) ∂(volume : Measure (W.space ⊤)).toSphere :=
  exists_flag_hyperplanes hn.monotone (lt_apply_of_strictMono hn h0) hd hs h le_rfl φ

end Statements

end TopComb.MassAssignments
