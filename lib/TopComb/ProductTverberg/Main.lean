module

public import TopComb.ProductTverberg.Defs
public import TopComb.ProductTverberg.ProductMap
public import TopComb.Tverberg.JoinTestMapPrimePower

/-!
# The topological product Tverberg theorem

`hasLayerPartition_of_isPrimePow` is the main theorem of arXiv:2412.16055 (A. F. Holmsen,
G. McCourt, D. McGinnis, S. Zerbib, *A topological product Tverberg Theorem*): let the vertices of a
simplex be arranged in the array `[n]^m`, let `p` be a prime power, and let `f` be a continuous map
from the simplex to `ℝ^d`. If `(d + m) (p - 1) < m n`, there are a direction `i` and a partition of
`[n]` into `p` parts such that the images of the `p` faces spanned by the layers of the parts in
direction `i` have a common point. The case `m = 1` is the topological Tverberg theorem.

* `hasLayerPartition_of_ceil_le`: the bound as printed, `n ≥ ⌈(d/m + 1) (p - 1) + 1/m⌉`.
* `hasLayerPartition_three_three`: a continuous map to `ℝ³` from the simplex whose vertices form a
  `3 × 3` array; the rows or the columns can be partitioned into two parts such that the images of
  the two faces intersect.

The configuration space is the join of a deleted join and `m - 1` deleted products
(`isConnBelow_iteratedJoin_configFactor`). It is mapped to the join of `p` copies of the simplex by
the explicit equivariant map `productMap`. Volovikov's theorem in the form
`exists_imagesMeet_of_isPrimePow` gives the `p` faces.
-/

@[expose] public section

open Function Set

namespace TopComb.ProductTverberg

variable {d m n p : ℕ}

/-- **The topological product Tverberg theorem** (Theorem 1 of arXiv:2412.16055). Let `p` be a prime
power, let `(d + m) (p - 1) < m n`, and let `f` be a continuous map to `ℝ^d` from the simplex whose
vertices form the array `[n]^m`. There are a direction `i` and a partition of `[n]` into `p` parts
such that the images of the `p` faces spanned by the layers of the parts in direction `i` have a
common point. -/
theorem hasLayerPartition_of_isPrimePow (hp : IsPrimePow p) (hn : (d + m) * (p - 1) < m * n)
    {f : ((Fin m → Fin n) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (arraySimplex m n)) :
    HasLayerPartition f p := by
  classical
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by simp [h] at hn
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Fin (m + 1) → Fin n) = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (N + 1) ≃ (Fin (m + 1) → Fin n) := (Fintype.equivFinOfCardEq hN).symm
  let g (x : Fin (N + 1) → ℝ) : Fin d → ℝ := f (x ∘ e.symm)
  have hmem {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : x ∘ e.symm ∈ arraySimplex (m + 1) n :=
    ⟨fun v => hx.1 _, (Equiv.sum_comp e.symm x).trans hx.2⟩
  have hg : ContinuousOn g (Simplex N) :=
    hf.comp (Continuous.continuousOn (by fun_prop)) fun x hx => hmem hx
  obtain ⟨z, -, y, hy⟩ := exists_imagesMeet_of_isPrimePow hp
    (isConnBelow_iteratedJoin_configFactor hp.pos hn)
    (ι := fun z j u => productMap z j (e u))
    (continuous_pi fun j => continuous_pi fun u =>
      (continuous_apply (e u)).comp ((continuous_apply j).comp continuous_productMap))
    (fun z => ⟨fun j u => productMap_nonneg z j _,
      (Finset.sum_congr rfl fun j _ => Equiv.sum_comp e (productMap z j)).trans
        (sum_productMap hp.pos.ne' hn0 z)⟩)
    (fun π z => by funext j u; rw [productMap_smul]; rfl) hg
  obtain ⟨i, hi⟩ := exists_productMap_ne_zero_imp z
  refine hasLayerPartition_of_disjoint hp.pos i (A := fun j => {w | (z.coord i).1 j w ≠ 0})
    (fun j k hjk => ?_) ⟨y, mem_iInter.2 fun j => ?_⟩
  · refine Set.disjoint_left.2 fun w hj hk => ?_
    exact ((z.coord i).2.2.1 j k hjk w).elim hj hk
  · obtain ⟨x, hx, hxy⟩ := hy j
    refine ⟨x ∘ e.symm, ⟨hmem hx.1, fun v hv => hi j v ?_⟩, hxy⟩
    have h := mem_supp.1 (hx.2 (mem_supp.2 hv))
    rwa [Equiv.apply_symm_apply] at h

/-- Theorem 1 of arXiv:2412.16055 with the printed number of layers: for `m ≥ 1` and a prime power
`p` it suffices that `n` is at least `⌈(d/m + 1) (p - 1) + 1/m⌉`. -/
theorem hasLayerPartition_of_ceil_le (hp : IsPrimePow p) (hm : 1 ≤ m)
    (hn : ⌈((d : ℝ) / m + 1) * (p - 1) + 1 / m⌉₊ ≤ n)
    {f : ((Fin m → Fin n) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (arraySimplex m n)) :
    HasLayerPartition f p := by
  refine hasLayerPartition_of_isPrimePow hp ?_ hf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_left (Nat.ceil_le.1 hn) hm'.le
  have h1 : (m : ℝ) * (((d : ℝ) / m + 1) * (p - 1) + 1 / m) = (d + m) * (p - 1) + 1 := by
    field_simp
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.pos, Nat.cast_one]
  rw [h1, ← hp1] at h
  exact Nat.lt_of_succ_le (by exact_mod_cast h)

/-- The special case stated in the abstract of arXiv:2412.16055: the vertices of the 8-dimensional
simplex are arranged in a `3 × 3` array. For every continuous map from the simplex to `ℝ³`, the rows
or the columns can be partitioned into two parts such that the images of the two disjoint faces
spanned by the parts intersect. -/
theorem hasLayerPartition_three_three {f : ((Fin 2 → Fin 3) → ℝ) → Fin 3 → ℝ}
    (hf : ContinuousOn f (arraySimplex 2 3)) :
    ∃ (i : Fin 2) (A : Set (Fin 3)), A.Nonempty ∧ Aᶜ.Nonempty ∧
      (f '' layerFace i A ∩ f '' layerFace i Aᶜ).Nonempty := by
  obtain ⟨i, c, hc, y, hy⟩ :=
    hasLayerPartition_of_isPrimePow Nat.prime_two.isPrimePow (by norm_num) hf
  have h0 : c ⁻¹' {1} = (c ⁻¹' {0})ᶜ := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
    omega
  obtain ⟨a, ha⟩ := hc 0
  obtain ⟨b, hb⟩ := hc 1
  exact ⟨i, c ⁻¹' {0}, ⟨a, ha⟩, ⟨b, h0 ▸ hb⟩, y, mem_iInter.1 hy 0, h0 ▸ mem_iInter.1 hy 1⟩

end TopComb.ProductTverberg
