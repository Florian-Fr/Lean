module

public import TopComb.Combinatorics.NondegenerateHyperplaneCovers
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Hyperplanes with bounded integer coefficients that slice all edges of the cube

A hyperplane slices an edge of the cube `[0, 1]^n` if it contains exactly one interior point of the
edge, that is, if the endpoints of the edge are on different sides of the hyperplane. If the
hyperplanes in a finite set `𝓗` have normal vectors in `{-C, …, C}^n` and slice all edges of the
cube, then `|𝓗| ≥ n / (4C)`.

Let `H = {x | ⟨a, x⟩ = b}` be a hyperplane that slices an edge at the vertex `v` in the direction
of the `i`-th coordinate. Then `a i ≠ 0` and `|⟨a, v⟩ - b| < C`, so `⟨a, v⟩` is one of the `2C`
integers in the interval `(⌊b⌋ - C, ⌊b⌋ + C]`. So the hyperplanes `{x | ⟨a, x⟩ = z}` for these
integers `z` and all `H ∈ 𝓗` form a nondegenerate cover of the vertices with at most `2C |𝓗|`
elements.

## Main results

* `TopComb.Slices`: a hyperplane contains exactly one point of an open segment.
* `TopComb.slices_iff`: the description by the signs at the endpoints.
* `TopComb.card_div_le_card_of_slices`: the bound `n / (4C) ≤ |𝓗|`.
* `TopComb.exists_slices_card_eq`: `n` hyperplanes with normal vectors in `{0, 1}^n` that slice all
  edges.

## References

* L. Sauermann, Z. Xu, *Nondegenerate hyperplane covers of the hypercube*, arXiv:2507.00773
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- The set `H` slices the segment with the endpoints `v` and `v'`: it contains exactly one interior
point of the segment. -/
def Slices (H : Set (ι → ℝ)) (v v' : ι → ℝ) : Prop :=
  ∃! x, x ∈ H ∧ x ∈ openSegment ℝ v v'

/-- **A hyperplane `{x | ⟨a, x⟩ = b}` slices the edge `v v'` exactly if `⟨a, v⟩ - b` and
`⟨a, v'⟩ - b` are nonzero and have different signs.** -/
theorem slices_iff {v v' a : ι → ℝ} (hne : v ≠ v') (b : ℝ) :
    Slices {x | a ⬝ᵥ x = b} v v' ↔
      (a ⬝ᵥ v < b ∧ b < a ⬝ᵥ v') ∨ (b < a ⬝ᵥ v ∧ a ⬝ᵥ v' < b) := by
  have hval (t : ℝ) : a ⬝ᵥ (v + t • (v' - v)) - b
      = (1 - t) * (a ⬝ᵥ v - b) + t * (a ⬝ᵥ v' - b) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  have hinj {s t : ℝ} (h : v + s • (v' - v) = v + t • (v' - v)) : s = t :=
    smul_left_injective ℝ (sub_ne_zero.2 hne.symm) (add_left_cancel h)
  simp only [Slices, openSegment_eq_image', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨hx, t, ⟨ht0, ht1⟩, rfl⟩, huniq⟩
    have h0 := hval t
    rw [hx, sub_self] at h0
    rcases lt_trichotomy (a ⬝ᵥ v) b with h | h | h
    · exact Or.inl ⟨h, by nlinarith⟩
    · -- otherwise the entire segment is contained in the hyperplane
      have h' : a ⬝ᵥ v' - b = 0 := by
        rw [h, sub_self, mul_zero, zero_add] at h0
        exact (mul_eq_zero.1 h0.symm).resolve_left ht0.ne'
      have hall (s : ℝ) : a ⬝ᵥ (v + s • (v' - v)) = b := by
        have := hval s
        rw [h, h', sub_self] at this
        linarith
      have h1 := hinj (huniq _ ⟨hall (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
      have h2 := hinj (huniq _ ⟨hall (1 / 3), 1 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩)
      norm_num [← h1] at h2
    · exact Or.inr ⟨h, by nlinarith⟩
  · intro h
    have hd : a ⬝ᵥ v - a ⬝ᵥ v' ≠ 0 := by
      rcases h with h | h <;> intro h0 <;> linarith
    have hroot (s : ℝ) : a ⬝ᵥ (v + s • (v' - v)) = b ↔
        s = (a ⬝ᵥ v - b) / (a ⬝ᵥ v - a ⬝ᵥ v') := by
      rw [eq_div_iff hd, ← sub_eq_zero, hval]
      constructor <;> intro h <;> linarith
    refine ⟨_, ⟨(hroot _).2 rfl, _, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rcases h with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    · rcases h with h | h
      · rw [div_lt_one_of_neg (by linarith)]
        linarith
      · rw [div_lt_one (by linarith)]
        linarith
    · rintro _ ⟨hy, s, -, rfl⟩
      rw [(hroot s).1 hy]

/-- Every edge of the cube is sliced by a hyperplane in `𝓗`, and the hyperplanes in `𝓗` have normal
vectors in `{-C, …, C}^n`. The bound `n ≤ 4C |𝓗|` in integers. -/
theorem card_le_mul_card_of_slices {C : ℕ} {𝓗 : Finset (Set (ι → ℝ))}
    (h𝓗 : ∀ H ∈ 𝓗, ∃ a : ι → ℤ, HasNormal H (fun i => (a i : ℝ)) ∧ ∀ i, |a i| ≤ C)
    (hslice : ∀ v v', IsCubeEdge v v' → ∃ H ∈ 𝓗, Slices H v v') :
    Fintype.card ι ≤ 4 * C * #𝓗 := by
  classical
  choose! a ha haC using h𝓗
  have hb (H : Set (ι → ℝ)) (hH : H ∈ 𝓗) : ∃ b, H = {x | (fun i => (a H i : ℝ)) ⬝ᵥ x = b} :=
    (ha H hH).2
  choose! b hb using hb
  -- the hyperplanes parallel to `H ∈ 𝓗` with integer right hand sides close to `b H`
  let 𝓖 : Finset (Set (ι → ℝ)) := 𝓗.biUnion fun H =>
    (Ioc (⌊b H⌋ - C) (⌊b H⌋ + C)).image fun z : ℤ => {x | (fun i => (a H i : ℝ)) ⬝ᵥ x = z}
  have hcard : #𝓖 ≤ #𝓗 * (2 * C) := by
    refine card_biUnion_le_card_mul _ _ _ fun H _ => card_image_le.trans ?_
    rw [Int.card_Ioc]
    omega
  have hcover : IsNondegenerateCover 𝓖 := by
    constructor
    · intro G hG
      obtain ⟨H, hH, hG⟩ := mem_biUnion.1 hG
      obtain ⟨z, -, rfl⟩ := mem_image.1 hG
      exact ⟨_, hasNormal_setOf (ha H hH).1 _⟩
    · intro v hv i
      have hedge := isCubeEdge_add_single hv i
      obtain ⟨H, hH, hs⟩ := hslice _ _ hedge
      have hne : v ≠ v + Pi.single i (1 - 2 * v i) := by
        obtain ⟨j, hj, -⟩ := hedge.2.2
        exact fun h => hj (congrFun h j)
      rw [hb H hH, slices_iff hne, dotProduct_add, dotProduct_single] at hs
      -- the value at `v` is an integer
      obtain ⟨z, hz⟩ : ∃ z : ℤ, (fun i => (a H i : ℝ)) ⬝ᵥ v = z := by
        refine ⟨∑ j, if v j = 1 then a H j else 0, ?_⟩
        rw [dotProduct, Int.cast_sum]
        refine sum_congr rfl fun j _ => ?_
        rcases hv j with h | h <;> simp [h]
      have haC' : |(a H i : ℝ)| ≤ C := by exact_mod_cast haC H hH i
      obtain ⟨h1, h2⟩ := abs_le.1 haC'
      have hbound : (a H i : ℝ) ≠ 0 ∧ b H - C < z ∧ z < b H + C := by
        rw [hz] at hs
        rcases hv i with h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;>
          refine ⟨fun h0 => ?_, ?_, ?_⟩ <;> (try rw [h0] at hs) <;> linarith
      have hz1 : ⌊b H⌋ - C < z := by
        have : ((⌊b H⌋ - C : ℤ) : ℝ) < z := by
          push_cast
          linarith [Int.floor_le (b H)]
        exact_mod_cast this
      have hz2 : z ≤ ⌊b H⌋ + C := by
        have : z - (C : ℤ) ≤ ⌊b H⌋ := Int.le_floor.2 (by push_cast; linarith)
        linarith
      exact ⟨_, mem_biUnion.2 ⟨H, hH, mem_image.2 ⟨z, mem_Ioc.2 ⟨hz1, hz2⟩, rfl⟩⟩, hz, _,
        hasNormal_setOf (ha H hH).1 _, hbound.1⟩
  have h1 : Fintype.card ι ≤ 2 * #𝓖 := by
    have := hcover.half_le_card
    have : (Fintype.card ι : ℝ) ≤ 2 * #𝓖 := by linarith
    exact_mod_cast this
  calc Fintype.card ι ≤ 2 * #𝓖 := h1
    _ ≤ 2 * (#𝓗 * (2 * C)) := Nat.mul_le_mul_left 2 hcard
    _ = 4 * C * #𝓗 := by ring

/-- **Hyperplanes with bounded integer coefficients that slice all edges of the cube.** Let `𝓗` be a
finite set of hyperplanes in `ℝ^n` with normal vectors in `{-C, …, C}^n` such that every edge of the
cube `[0, 1]^n` is sliced by some `H ∈ 𝓗`. Then `|𝓗| ≥ n / (4C)`. Corollary 1.2 of
arXiv:2507.00773. For `C = 0` the hypotheses imply `n = 0`. -/
theorem card_div_le_card_of_slices {C : ℕ} {𝓗 : Finset (Set (ι → ℝ))}
    (h𝓗 : ∀ H ∈ 𝓗, ∃ a : ι → ℤ, HasNormal H (fun i => (a i : ℝ)) ∧ ∀ i, |a i| ≤ C)
    (hslice : ∀ v v', IsCubeEdge v v' → ∃ H ∈ 𝓗, Slices H v v') :
    (Fintype.card ι : ℝ) / (4 * C) ≤ #𝓗 := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have := card_le_mul_card_of_slices h𝓗 hslice
  rw [mul_comm] at this
  exact_mod_cast this

/-- **The bound is tight up to a factor that depends only on `C`:** the `n` hyperplanes
`x_i = 1 / 2`, with normal vectors in `{0, 1}^n`, slice all edges of the cube. -/
theorem exists_slices_card_eq (n : ℕ) :
    ∃ 𝓗 : Finset (Set (Fin n → ℝ)),
      (∀ H ∈ 𝓗, ∃ a : Fin n → ℤ, HasNormal H (fun i => (a i : ℝ)) ∧ ∀ i, |a i| ≤ 1) ∧
      (∀ v v', IsCubeEdge v v' → ∃ H ∈ 𝓗, Slices H v v') ∧ #𝓗 = n := by
  classical
  let H (i : Fin n) : Set (Fin n → ℝ) := {x | Pi.single i 1 ⬝ᵥ x = 1 / 2}
  refine ⟨univ.image H, fun G hG => ?_, fun v v' he => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hG
    refine ⟨Pi.single i 1, ⟨fun h => ?_, 1 / 2, ?_⟩, fun j => ?_⟩
    · simpa using congrFun h i
    · have : (fun j => ((Pi.single i 1 : Fin n → ℤ) j : ℝ)) = Pi.single i 1 := by
        ext j
        by_cases h : j = i <;> simp [h]
      rw [this]
    · by_cases h : j = i <;> simp [h]
  · obtain ⟨hv, hv', i, hi, -⟩ := he
    refine ⟨H i, mem_image_of_mem _ (mem_univ i), ?_⟩
    rw [slices_iff fun h => hi (congrFun h i), single_dotProduct, single_dotProduct]
    rcases hv i with h | h <;> rcases hv' i with h' | h' <;> rw [h, h'] at hi ⊢
    · exact absurd rfl hi
    · left
      norm_num
    · right
      norm_num
    · exact absurd rfl hi
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    have h : Pi.single i (1 / 2) ∈ H i := by simp [H]
    rw [hij] at h
    by_contra hne
    simp [H, Ne.symm hne] at h

end TopComb
