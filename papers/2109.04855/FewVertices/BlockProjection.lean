module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! # Centering disjoint blocks of simplex coordinates

The projection subtracts the average within each block and fixes the other coordinates. A
nonnegative vector with a zero in each block is recovered from its projection. If the blocks
cover the vertices, every vector in the range has such a representative. -/

@[expose] public section

noncomputable section
namespace FewVertices
open Function Set

variable {n ν : ℕ}

/-- The vector of averages of the block coordinates. -/
def blockAverage (S : Fin ν → Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin ν → ℝ) :=
  LinearMap.pi fun i => ((S i).card : ℝ)⁻¹ • ∑ v ∈ S i, LinearMap.proj v

theorem blockAverage_apply (S : Fin ν → Finset (Fin n)) (x : Fin n → ℝ) (i : Fin ν) :
    blockAverage S x i = ((S i).card : ℝ)⁻¹ * ∑ v ∈ S i, x v := by
  simp [blockAverage, LinearMap.sum_apply]

/-- Extend one constant per block by zero on vertices outside the blocks. -/
def blockFill (S : Fin ν → Finset (Fin n)) : (Fin ν → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun v => ∑ i ∈ Finset.univ.filter (fun i => v ∈ S i), LinearMap.proj i

theorem blockFill_of_mem (S : Fin ν → Finset (Fin n)) (hdisj : Pairwise (Disjoint on S))
    (c : Fin ν → ℝ) {i : Fin ν} {v : Fin n} (hv : v ∈ S i) : blockFill S c v = c i := by
  have hset : Finset.univ.filter (fun j => v ∈ S j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => by_contra fun h => Finset.disjoint_left.mp (hdisj h) hj hv, fun h => h ▸ hv⟩
  simp [blockFill, hset]

theorem blockFill_of_notMem (S : Fin ν → Finset (Fin n)) (c : Fin ν → ℝ) {v : Fin n}
    (hv : ∀ i, v ∉ S i) : blockFill S c v = 0 := by
  have hset : Finset.univ.filter (fun i => v ∈ S i) = ∅ := by ext i; simp [hv]
  simp [blockFill, hset]

theorem blockAverage_fill (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (c : Fin ν → ℝ) : blockAverage S (blockFill S c) = c := by
  funext i
  rw [blockAverage_apply, Finset.sum_congr rfl (fun v hv => blockFill_of_mem S hdisj c hv), Finset.sum_const]
  have hc : ((S i).card : ℝ) ≠ 0 := by exact_mod_cast (hne i).card_pos.ne'
  simp [nsmul_eq_mul, hc]

/-- Subtract the block averages, leaving every other coordinate in place. -/
def blockProjection (S : Fin ν → Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.id - (blockFill S).comp (blockAverage S)

theorem blockProjection_apply (S : Fin ν → Finset (Fin n)) (x : Fin n → ℝ) :
    blockProjection S x = x - blockFill S (blockAverage S x) := rfl

theorem blockProjection_of_mem (S : Fin ν → Finset (Fin n)) (hdisj : Pairwise (Disjoint on S))
    (x : Fin n → ℝ) {i : Fin ν} {v : Fin n} (hv : v ∈ S i) :
    blockProjection S x v = x v - blockAverage S x i := by
  rw [blockProjection_apply, Pi.sub_apply, blockFill_of_mem S hdisj _ hv]

theorem blockProjection_of_notMem (S : Fin ν → Finset (Fin n)) (x : Fin n → ℝ)
    {v : Fin n} (hv : ∀ i, v ∉ S i) : blockProjection S x v = x v := by
  rw [blockProjection_apply, Pi.sub_apply, blockFill_of_notMem S _ hv, sub_zero]

theorem blockProjection_fill (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (c : Fin ν → ℝ) : blockProjection S (blockFill S c) = 0 := by
  rw [blockProjection_apply, blockAverage_fill S hne hdisj, sub_self]

theorem range_blockProjection (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) : (blockProjection S).range = (blockAverage S).ker := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change blockAverage S (blockProjection S x) = 0
    rw [blockProjection_apply, map_sub, blockAverage_fill S hne hdisj, sub_self]
  · intro hy
    exact ⟨y, by rw [blockProjection_apply, LinearMap.mem_ker.mp hy, map_zero, sub_zero]⟩

theorem blockProjection_finrank (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) : Module.finrank ℝ (blockProjection S).range = n-ν := by
  have surj : Function.Surjective (blockAverage S) := fun c => ⟨blockFill S c, blockAverage_fill S hne hdisj c⟩
  have h := (blockAverage S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  rw [range_blockProjection S hne hdisj]
  omega

/-- Nonnegative coordinates with at least one zero in every forbidden block. -/
def blockSafe (S : Fin ν → Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ i, ∃ v ∈ S i, x v = 0

theorem blockSafe_smul {S : Fin ν → Finset (Fin n)} {x : Fin n → ℝ} (hx : blockSafe S x)
    {a : ℝ} (ha : 0 ≤ a) : blockSafe S (a • x) := by
  refine ⟨fun v => mul_nonneg ha (hx.1 v), ?_⟩
  intro i
  obtain ⟨v, hv, he⟩ := hx.2 i
  exact ⟨v, hv, by simp [Pi.smul_apply, he]⟩

/-- The blockwise zero determines the omitted constant on every block. -/
theorem blockProjection_injOn (S : Fin ν → Finset (Fin n)) (hdisj : Pairwise (Disjoint on S)) :
    InjOn (blockProjection S) {x | blockSafe S x} := by
  intro x hx y hy h
  have havg : blockAverage S x = blockAverage S y := by
    funext i
    have eq {v : Fin n} (hv : v ∈ S i) : x v - blockAverage S x i = y v - blockAverage S y i := by
      simpa only [blockProjection_of_mem S hdisj _ hv] using congrFun h v
    obtain ⟨u, hu, hxu⟩ := hx.2 i
    obtain ⟨v, hv, hyv⟩ := hy.2 i
    linarith [eq hu, eq hv, hx.1 v, hy.1 u]
  simpa only [blockProjection_apply, havg, sub_left_inj] using h

/-- A linear identification of the centered subspace with the `n-ν` Euclidean coordinates. -/
def blockRangeEquiv (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) : (blockProjection S).range ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n-ν)) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [blockProjection_finrank S hne hdisj]; simp)

/-- Coordinates for the block projection in its actual dimension. -/
def blockCoordinates (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n-ν)) :=
  (blockRangeEquiv S hne hdisj).toLinearMap.comp (blockProjection S).rangeRestrict

theorem blockCoordinates_eq_iff (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) {x y : Fin n → ℝ} :
    blockCoordinates S hne hdisj x = blockCoordinates S hne hdisj y ↔ blockProjection S x = blockProjection S y := by
  change blockRangeEquiv S hne hdisj _ = blockRangeEquiv S hne hdisj _ ↔ _
  exact (blockRangeEquiv S hne hdisj).injective.eq_iff.trans Subtype.ext_iff

theorem blockCoordinates_surjective (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) : Function.Surjective (blockCoordinates S hne hdisj) :=
  (blockRangeEquiv S hne hdisj).surjective.comp (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)

theorem blockCoordinates_ray (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) {x y : Fin n → ℝ} (hx : blockSafe S x) (hy : blockSafe S y)
    {a : ℝ} (ha : 0 < a) (hxy : blockCoordinates S hne hdisj x = a • blockCoordinates S hne hdisj y) :
    x = a • y := by
  rw [← map_smul, blockCoordinates_eq_iff] at hxy
  exact blockProjection_injOn S hdisj hx (blockSafe_smul hy ha.le) hxy

theorem blockCoordinates_ne_zero (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) {x : Fin n → ℝ} (hx : blockSafe S x) (hsum : ∑ v, x v = 1) :
    blockCoordinates S hne hdisj x ≠ 0 := by
  have hsafe : blockSafe S 0 := ⟨fun _ => le_rfl, fun i => (hne i).imp fun _ hv => ⟨hv, rfl⟩⟩
  intro he
  have hP := (blockCoordinates_eq_iff S hne hdisj (x := x) (y := 0)).1 (by simpa using he)
  have hx0 := blockProjection_injOn S hdisj hx hsafe hP
  simp [hx0] at hsum

/-- If the blocks cover all coordinates, every nonzero direction in the centered space comes
from a simplex point omitting a vertex of each block. Subtract the minimum on each block and
normalize the resulting nonnegative family to total mass one. -/
theorem blockCoordinates_covers (S : Fin ν → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise (Disjoint on S)) (hcov : ∀ v, ∃ i, v ∈ S i)
    (y : EuclideanSpace ℝ (Fin (n-ν))) (hy : y ≠ 0) :
    ∃ x, blockSafe S x ∧ (∑ v, x v) = 1 ∧ ∃ a : ℝ, 0 < a ∧ blockCoordinates S hne hdisj x = a • y := by
  classical
  obtain ⟨w, hw⟩ := blockCoordinates_surjective S hne hdisj y
  choose b hb hmin using fun i => (S i).exists_min_image w (hne i)
  let z := w - blockFill S (fun i => w (b i))
  have hzcoord {i : Fin ν} {v : Fin n} (hv : v ∈ S i) : z v = w v - w (b i) :=
    congrArg (w v - ·) (blockFill_of_mem S hdisj _ hv)
  have hsafe : blockSafe S z := by
    constructor
    · intro v
      obtain ⟨i, hv⟩ := hcov v
      rw [hzcoord hv]
      exact sub_nonneg.mpr (hmin i v hv)
    · intro i
      exact ⟨b i, hb i, by rw [hzcoord (hb i), sub_self]⟩
  have hzproj : blockCoordinates S hne hdisj z = y := by
    rw [← hw, blockCoordinates_eq_iff]
    change blockProjection S (w - blockFill S _) = blockProjection S w
    rw [map_sub, blockProjection_fill S hne hdisj, sub_zero]
  have hpos : ∃ v, 0 < z v := by
    by_contra! h
    have hz : z = 0 := funext fun v => le_antisymm (h v) (hsafe.1 v)
    exact hy (by rw [← hzproj, hz, map_zero])
  obtain ⟨v, hv⟩ := hpos
  have hsum : 0 < ∑ v, z v := Finset.sum_pos' (fun i _ => hsafe.1 i) ⟨v, Finset.mem_univ _, hv⟩
  refine ⟨(∑ v, z v)⁻¹ • z, blockSafe_smul hsafe (inv_nonneg.mpr hsum.le), ?_,
    (∑ v, z v)⁻¹, inv_pos.mpr hsum, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  · rw [map_smul, hzproj]

end FewVertices
