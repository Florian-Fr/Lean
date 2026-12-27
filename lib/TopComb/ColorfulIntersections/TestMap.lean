module

public import TopComb.ColorfulIntersections.Defs
public import TopComb.ColorfulIntersections.Separation
public import TopComb.Index.HomComplexConn
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The test map of a family of sets without Tverberg partition

An affine function on `ℝ^d` is a pair `(a, c)` with the value `∑ l, x l * a l + c` at `x`
(`affineEval`). Let `P` be a finite family of nonempty finite sets of points in `ℝ^d`, indexed by
`ι`, that has no Tverberg partition into `k` parts. Then every map `φ` from `ι` onto `Fin k` has `k`
affine functions `α j` with sum `0` such that `α (φ v)` is positive on `P v` for all `v`
(`exists_affine_of_not_hasTverbergPartition`). They can be chosen equivariantly for the permutations
of `Fin k` (`exists_equivariant_affine`).

`exists_testMap` combines them to a continuous equivariant map `F` from the deleted product
`DP ι (Fin k)` of the simplex on `ι` to the `k`-tuples of affine functions with sum `0`. For every
point `x` there is an injective map `ρ : Fin k → ι` such that `F x j` is positive on `P (ρ j)` for
all `j`. This is the test map of Section 2.3 of arXiv:2403.14909 for one family, on the deleted
product in place of the complex of surjective maps.
-/

@[expose] public section

noncomputable section

open Function Set

namespace TopComb.ColorfulIntersections

/-- The value at `x ∈ ℝ^d` of the affine function given by `(a, c)`: `∑ l, x l * a l + c`. -/
def affineEval {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) × ℝ →ₗ[ℝ] ℝ where
  toFun a := ∑ l, x l * a.1 l + a.2
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
      Finset.mul_sum, mul_left_comm]

theorem affineEval_apply {d : ℕ} (x : Fin d → ℝ) (a : (Fin d → ℝ) × ℝ) :
    affineEval x a = ∑ l, x l * a.1 l + a.2 :=
  rfl

variable {d k : ℕ} {ι : Type} [Fintype ι] {P : ι → Set (Fin d → ℝ)}

/-- If the partition given by a map `φ` onto `Fin k` is not a Tverberg partition of the family `P`
of finite sets, there are affine functions `α j` with sum `0` such that `α (φ v)` is positive on
`P v` for all `v`. -/
theorem exists_affine_of_not_hasTverbergPartition (hfin : ∀ v, (P v).Finite)
    (hne : ∀ v, (P v).Nonempty) (hP : ¬ HasTverbergPartition P k) {φ : ι → Fin k}
    (hφ : Surjective φ) :
    ∃ α : Fin k → (Fin d → ℝ) × ℝ, ∑ j, α j = 0 ∧
      ∀ v, ∀ x ∈ P v, 0 < affineEval x (α (φ v)) := by
  let K (j : Fin k) : Set (Fin d → ℝ) := convexHull ℝ (⋃ (v) (_ : φ v = j), P v)
  have hK : ⋂ j, K j = ∅ := not_nonempty_iff_eq_empty.1 fun h => hP ⟨φ, hφ, h⟩
  obtain ⟨g, c, hg, hc, hpos⟩ := exists_affine_sum_eq_zero (K := K)
    (fun j => by
      obtain ⟨v, hv⟩ := hφ j
      obtain ⟨x, hx⟩ := hne v
      exact ⟨x, subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨v, hv, hx⟩)⟩)
    (fun j => Finite.isCompact_convexHull ℝ (finite_iUnion fun v => finite_iUnion fun _ => hfin v))
    (fun j => convex_convexHull ℝ _) hK
  refine ⟨fun j => (fun l => g j (Pi.single l 1), c j), ?_, fun v x hx => ?_⟩
  · refine Prod.ext (funext fun l => ?_) ?_
    · simpa [Prod.fst_sum] using DFunLike.congr_fun hg (Pi.single l 1)
    · simpa [Prod.snd_sum] using hc
  · have h := hpos (φ v) x (subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨v, rfl, hx⟩))
    have hx' : g (φ v) x = ∑ l, x l * g (φ v) (Pi.single l 1) := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rwa [hx'] at h

/-- The affine functions of `exists_affine_of_not_hasTverbergPartition` for all maps onto `Fin k`,
chosen equivariantly for the permutations of `Fin k`: the sum of the translates of an arbitrary
choice. -/
theorem exists_equivariant_affine (hfin : ∀ v, (P v).Finite) (hne : ∀ v, (P v).Nonempty)
    (hP : ¬ HasTverbergPartition P k) :
    ∃ a : (ι → Fin k) → Fin k → (Fin d → ℝ) × ℝ, (∀ φ, ∑ j, a φ j = 0) ∧
      (∀ φ, Surjective φ → ∀ v, ∀ x ∈ P v, 0 < affineEval x (a φ (φ v))) ∧
      ∀ (σ : Equiv.Perm (Fin k)) φ j, a (σ ∘ φ) (σ j) = a φ j := by
  have h (φ : ι → Fin k) : ∃ α : Fin k → (Fin d → ℝ) × ℝ, ∑ j, α j = 0 ∧
      (Surjective φ → ∀ v, ∀ x ∈ P v, 0 < affineEval x (α (φ v))) := by
    by_cases hφ : Surjective φ
    · obtain ⟨α, h1, h2⟩ := exists_affine_of_not_hasTverbergPartition hfin hne hP hφ
      exact ⟨α, h1, fun _ => h2⟩
    · exact ⟨0, by simp, fun h => absurd h hφ⟩
  choose b hb0 hb using h
  refine ⟨fun φ j => ∑ σ : Equiv.Perm (Fin k), b (σ ∘ φ) (σ j), fun φ => ?_, fun φ hφ v x hx => ?_,
    fun τ φ j => ?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ => (Equiv.sum_comp σ (b (σ ∘ φ))).trans (hb0 _)
  · rw [map_sum]
    exact Finset.sum_pos (fun σ _ => hb (σ ∘ φ) (σ.surjective.comp hφ) v x hx)
      Finset.univ_nonempty
  · exact Equiv.sum_comp (Equiv.mulRight τ)
      fun σ : Equiv.Perm (Fin k) => b (σ ∘ φ) (σ j)

/-! ### The weights of the maps `ι → Fin k` -/

/-- The weight of `φ : ι → Fin k` at a point `x` of the deleted product: the product of the numbers
`x_{φ(v)}(v) + max (0, 1/n - ∑ j, x_j(v))` over the `n` elements `v` of `ι`. -/
def mapWeight (φ : ι → Fin k) (x : Fin k → ι → ℝ) : ℝ :=
  ∏ v, (x (φ v) v + max 0 ((Fintype.card ι : ℝ)⁻¹ - ∑ j, x j v))

theorem continuous_mapWeight (φ : ι → Fin k) : Continuous (mapWeight φ) := by
  unfold mapWeight
  fun_prop

theorem mapWeight_nonneg (φ : ι → Fin k) {x : Fin k → ι → ℝ}
    (hx : x ∈ DeletedProduct.DP ι (Fin k)) : 0 ≤ mapWeight φ x :=
  Finset.prod_nonneg fun v _ => add_nonneg ((hx.1 _).1 v) (le_max_left _ _)

theorem mapWeight_smul (φ : ι → Fin k) (σ : Equiv.Perm (Fin k)) (x : DeletedProduct.DP ι (Fin k)) :
    mapWeight (σ ∘ φ) (σ • x).1 = mapWeight φ x.1 := by
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : ∑ j, (σ • x).1 j v = ∑ j, x.1 j v :=
    Equiv.sum_comp σ⁻¹ fun j => x.1 j v
  rw [h, comp_apply, DeletedProduct.perm_smul_val, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Some map `ι → Fin k` has positive weight. -/
theorem exists_mapWeight_pos {x : Fin k → ι → ℝ} (hx : x ∈ DeletedProduct.DP ι (Fin k))
    (hk : 0 < k) : ∃ φ : ι → Fin k, 0 < mapWeight φ x := by
  have h (v : ι) : ∃ j, 0 < x j v + max 0 ((Fintype.card ι : ℝ)⁻¹ - ∑ j, x j v) := by
    by_cases hv : ∃ j, x j v ≠ 0
    · obtain ⟨j, hj⟩ := hv
      exact ⟨j, add_pos_of_pos_of_nonneg (lt_of_le_of_ne ((hx.1 j).1 v) hj.symm) (le_max_left _ _)⟩
    · push Not at hv
      refine ⟨⟨0, hk⟩, ?_⟩
      have : Nonempty ι := ⟨v⟩
      simp [hv, Fintype.card_pos]
  choose φ hφ using h
  exact ⟨φ, Finset.prod_pos fun v _ => hφ v⟩

/-- For a point `x` of the deleted product there is a map `ρ : Fin k → ι` that is a right inverse of
every map `ι → Fin k` with nonzero weight at `x`. -/
theorem exists_rightInverse_of_mapWeight_ne_zero {x : Fin k → ι → ℝ}
    (hx : x ∈ DeletedProduct.DP ι (Fin k)) :
    ∃ ρ : Fin k → ι, ∀ φ : ι → Fin k, mapWeight φ x ≠ 0 → ∀ j, φ (ρ j) = j := by
  have h (j : Fin k) : ∃ v, (Fintype.card ι : ℝ)⁻¹ ≤ x j v := by
    by_contra! hlt
    have hne : (Finset.univ : Finset ι).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := (hx.1 j).2
      rw [h0, Finset.sum_empty] at this
      exact zero_ne_one this
    have h1 := Finset.sum_lt_sum_of_nonempty hne fun v _ => hlt v
    have : Nonempty ι := Finset.univ_nonempty_iff.1 hne
    rw [(hx.1 j).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)] at h1
    exact lt_irrefl _ h1
  choose ρ hρ using h
  refine ⟨ρ, fun φ hφ j => ?_⟩
  by_contra hj
  have : Nonempty ι := ⟨ρ j⟩
  have hpos : 0 < x j (ρ j) :=
    (inv_pos.2 (by exact_mod_cast Fintype.card_pos)).trans_le (hρ j)
  have h0 : x (φ (ρ j)) (ρ j) = 0 := (hx.2 _ _ hj (ρ j)).resolve_right hpos.ne'
  have h1 : x j (ρ j) ≤ ∑ i, x i (ρ j) :=
    Finset.single_le_sum (f := fun i => x i (ρ j)) (fun i _ => (hx.1 i).1 _) (Finset.mem_univ j)
  refine Finset.prod_ne_zero_iff.1 hφ (ρ j) (Finset.mem_univ _) ?_
  rw [h0, zero_add, max_eq_left]
  linarith [hρ j]

/-! ### The test map -/

/-- **The test map of a family without Tverberg partition.** Let `P` be a finite family of nonempty
finite sets in `ℝ^d` without Tverberg partition into `k ≥ 1` parts. There is a continuous map `F`
from the deleted product of the simplex on `ι` to the `k`-tuples of affine functions on `ℝ^d` with
sum `0`, equivariant for the permutations of `Fin k`, such that for every `x` there is an injective
map `ρ : Fin k → ι` for which `F x j` is positive on `P (ρ j)` for all `j`. -/
theorem exists_testMap (hk : 0 < k) (hfin : ∀ v, (P v).Finite) (hne : ∀ v, (P v).Nonempty)
    (hP : ¬ HasTverbergPartition P k) :
    ∃ F : DeletedProduct.DP ι (Fin k) → Fin k → (Fin d → ℝ) × ℝ, Continuous F ∧
      (∀ x, ∑ j, F x j = 0) ∧ (∀ (σ : Equiv.Perm (Fin k)) x j, F (σ • x) (σ j) = F x j) ∧
      ∀ x, ∃ ρ : Fin k → ι, Injective ρ ∧ ∀ j, ∀ y ∈ P (ρ j), 0 < affineEval y (F x j) := by
  classical
  obtain ⟨a, ha0, ha, hσ⟩ := exists_equivariant_affine hfin hne hP
  refine ⟨fun x j => ∑ φ, mapWeight φ x.1 • a φ j, ?_, fun x => ?_, fun σ x j => ?_, fun x => ?_⟩
  · exact continuous_pi fun j => continuous_finsetSum _ fun φ _ =>
      ((continuous_mapWeight φ).comp continuous_subtype_val).smul continuous_const
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun φ _ => by rw [← Finset.smul_sum, ha0, smul_zero]
  · refine (Equiv.sum_comp (Equiv.piCongrRight fun _ : ι => σ) _).symm.trans ?_
    refine Finset.sum_congr rfl fun φ _ => ?_
    change mapWeight (σ ∘ φ) _ • a (σ ∘ φ) _ = _
    rw [mapWeight_smul, hσ]
  · obtain ⟨ρ, hρ⟩ := exists_rightInverse_of_mapWeight_ne_zero x.2
    obtain ⟨φ₀, hφ₀⟩ := exists_mapWeight_pos x.2 hk
    refine ⟨ρ, LeftInverse.injective (hρ φ₀ hφ₀.ne'), fun j y hy => ?_⟩
    have hpos (φ : ι → Fin k) (hφ : mapWeight φ x.1 ≠ 0) : 0 < affineEval y (a φ j) := by
      have h := ha φ (LeftInverse.surjective (g := ρ) (f := φ) (hρ φ hφ)) (ρ j) y hy
      rwa [hρ φ hφ j] at h
    rw [map_sum]
    refine Finset.sum_pos' (fun φ _ => ?_) ⟨φ₀, Finset.mem_univ _, ?_⟩
    · rw [map_smul, smul_eq_mul]
      by_cases hφ : mapWeight φ x.1 = 0
      · rw [hφ, zero_mul]
      · exact mul_nonneg (mapWeight_nonneg φ x.2) (hpos φ hφ).le
    · rw [map_smul, smul_eq_mul]
      exact mul_pos hφ₀ (hpos φ₀ hφ₀.ne')

end TopComb.ColorfulIntersections
