module

public import TopComb.Expanders.RegularGraphs
public import TopComb.MetricEmbeddings.ExpanderDistortion

/-!
# Finite metric spaces of logarithmic distortion

There is a number `c > 0` such that for every `n ≥ 2` some metric space with `n` points has
distortion at least `c log n` for all maps to Euclidean spaces and to `ℓ_1`. For the numbers
`n = c₀ m²` this is the graph metric of a regular expander, and for the other `n` such a space is
enlarged by further points.

## Main results

* `IsMetric.exists_extension`: a metric on a nonempty subset extends to a metric on the whole set.
* `exists_metric_log_le_distortion`: the lower bound `c log n`, for all `n ≥ 2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

open Finset

namespace TopComb.MetricEmbeddings

open Laplacian Expanders

/-- **Extension of a metric by further points**: for an injective map `i : V → W` of a nonempty set
`V` and a metric `ρ` on `V` there is a metric on `W` that agrees with `ρ` on the image of `V`. -/
theorem IsMetric.exists_extension {V W : Type*} [Nonempty V] {ρ : V → V → ℝ} (h : IsMetric ρ)
    {i : V → W} (hi : i.Injective) :
    ∃ ρ' : W → W → ℝ, IsMetric ρ' ∧ ∀ u v, ρ' (i u) (i v) = ρ u v := by
  classical
  let p : W → V := Function.invFun i
  have hp : ∀ v, p (i v) = v := Function.leftInverse_invFun hi
  -- the points outside of the image have distance `1` from all others in the second summand
  let q : W → Option W := fun x => if x ∈ Set.range i then none else some x
  let δ : W → W → ℝ := fun x y => if q x = q y then 0 else 1
  have hρ := h.toIsPseudometric.nonneg
  have hδ : ∀ x y, 0 ≤ δ x y := fun x y => by
    simp only [δ]
    split_ifs <;> norm_num
  have hq : ∀ x ∈ Set.range i, q x = none := fun x hx => ite_eq_left hx
  have hq' : ∀ x, x ∉ Set.range i → q x = some x := fun x hx => ite_eq_right hx
  refine ⟨fun x y => ρ (p x) (p y) + δ x y, ⟨⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_⟩,
    fun u v => ?_⟩
  · simp [h.self, δ]
  · simp only [δ, h.comm (p x) (p y), eq_comm (a := q x)]
  · have h1 := h.triangle (p x) (p y) (p z)
    have h2 : δ x z ≤ δ x y + δ y z := by
      simp only [δ]
      by_cases hxy : q x = q y
      · rw [hxy]
        simp
      · by_cases hyz : q y = q z
        · rw [hyz]
          simp
        · rw [ite_eq_right hxy, ite_eq_right hyz]
          split_ifs <;> norm_num
    linarith
  · intro x y hxy
    have h1 : ρ (p x) (p y) = 0 := le_antisymm (by linarith [hδ x y]) (hρ _ _)
    have h2 : δ x y = 0 := by linarith
    have h3 : q x = q y := by
      by_contra hne
      rw [show δ x y = 1 from ite_eq_right hne] at h2
      exact one_ne_zero h2
    by_cases hx : x ∈ Set.range i
    · by_cases hy : y ∈ Set.range i
      · obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        rw [hp, hp] at h1
        rw [h.eq_of_eq_zero h1]
      · rw [hq x hx, hq' y hy] at h3
        cases h3
    · by_cases hy : y ∈ Set.range i
      · rw [hq' x hx, hq y hy] at h3
        cases h3
      · rw [hq' x hx, hq' y hy] at h3
        exact Option.some_injective _ h3
  · simp only [hp, δ, hq _ ⟨u, rfl⟩, hq _ ⟨v, rfl⟩, ite_true, add_zero]

/-- **Finite metric spaces of logarithmic distortion.** There is a number `c > 0` such that for
every `n ≥ 2` there is a metric on a set with `n` points for which every `D`-embedding into a
Euclidean space, and also every `D`-embedding into a space `ℓ_1`, satisfies `D ≥ c log n`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_metric_log_le_distortion : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ ρ : Fin n → Fin n → ℝ, IsMetric ρ ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Fin n → E) (D : ℝ),
        IsDEmbeddingOf D ρ f → c * Real.log n ≤ D) ∧
      ∀ {ι : Type*} (f : Fin n → lp (fun _ : ι => ℝ) 1) (D : ℝ),
        IsDEmbeddingOf D ρ f → c * Real.log n ≤ D := by
  obtain ⟨r, c₀, β, hr, hc₀, hβ, h⟩ := exists_regular_lapGap
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlogr : 0 < Real.log (r + 1) := Real.log_pos (by linarith)
  set c₁ := √(β / (8 * r)) / Real.log (r + 1) with hc₁
  set c₂ := β / (4 * r) / Real.log (r + 1) with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hc₀' : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  set K := Real.log (4 * c₀) with hK
  have hK0 : 0 < K := Real.log_pos (by linarith)
  set c := min (min c₁ c₂ / 2) (1 / (2 * K)) with hc
  have hc0 : 0 < c := by positivity
  have hcc : c ≤ min c₁ c₂ / 2 := min_le_left _ _
  refine ⟨c, hc0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rcases lt_or_ge (Real.log n) (2 * K) with hsmall | hlarge
  · -- for small `n` the bound is at most `1`
    have h1 : c * Real.log n ≤ 1 := by
      calc c * Real.log n ≤ 1 / (2 * K) * (2 * K) :=
            mul_le_mul (min_le_right _ _) hsmall.le hlogn (by positivity)
        _ = 1 := by field_simp
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨_, isMetric_graphDist (SimpleGraph.connected_top (V := Fin n)),
      fun f D hf => h1.trans hf.one_le, fun f D hf => h1.trans hf.one_le⟩
  -- the largest `m` with `c₀ m² ≤ n`
  have hn1 : 4 * c₀ ≤ n := by
    have h1 : K ≤ Real.log n := by linarith
    have h2 := (Real.log_le_log_iff (by linarith) hn0).1 h1
    exact_mod_cast h2
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, 1 ≤ m ∧ c₀ * m ^ 2 ≤ n ∧ n < c₀ * (m + 1) ^ 2 := by
    have hex : ∃ m, n < c₀ * (m + 1) ^ 2 := ⟨n, by nlinarith⟩
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · by_contra h0
      have h1 : Nat.find hex = 0 := by omega
      have h2 := Nat.find_spec hex
      rw [h1] at h2
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]
        simp
      · have h1 := Nat.find_min hex (Nat.sub_one_lt h0.ne')
        rw [not_lt, Nat.sub_add_cancel h0] at h1
        exact h1
  have hN1 : 1 ≤ c₀ * m ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG := h m hm1
  obtain ⟨N, hN⟩ : ∃ N, N = c₀ * m ^ 2 := ⟨_, rfl⟩
  rw [← hN] at hm2 hN1 hG
  obtain ⟨G, hG, hgap⟩ := hG
  have hNn : n ≤ 4 * c₀ * N := by
    have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    calc n ≤ c₀ * (m + 1) ^ 2 := hm3.le
      _ ≤ c₀ * (4 * m ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 4 * (1 * N) := by rw [hN]; ring
      _ ≤ 4 * (c₀ * N) := by gcongr
      _ = _ := by ring
  have hlogN : Real.log n / 2 ≤ Real.log N := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : Real.log n ≤ K + Real.log N := by
      rw [hK, ← Real.log_mul (by positivity) hN0.ne']
      exact Real.log_le_log hn0 (by exact_mod_cast hNn)
    linarith
  have hN2 : 2 ≤ Fintype.card (Fin N) := by
    have h1 := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet ⟨0, hN1⟩))
    rw [hG, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    omega
  have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
  obtain ⟨ρ, hρ, hρG⟩ := (isMetric_graphDist (hgap.connected hβ)).exists_extension
    (Fin.castLE_injective hm2)
  have key : ∀ {c' D : ℝ}, min c₁ c₂ ≤ c' →
      c' * Real.log (Fintype.card (Fin N)) < D → c * Real.log n ≤ D := by
    intro c' D h1 h2
    rw [Fintype.card_fin] at h2
    refine le_trans ?_ h2.le
    have h3 : 0 < min c₁ c₂ := lt_min hc₁0 hc₂0
    have h4 : 0 ≤ c' := h3.le.trans h1
    calc c * Real.log n ≤ min c₁ c₂ / 2 * Real.log n := by gcongr
      _ = min c₁ c₂ * (Real.log n / 2) := by ring
      _ ≤ c' * Real.log N := by gcongr
  refine ⟨ρ, hρ, fun f D hf => ?_, fun f D hf => ?_⟩
  · have h1 := hf.comp_right (Fin.castLE hm2)
    simp only [hρG] at h1
    exact key (min_le_left _ _) (hgap.log_lt_of_isDEmbeddingOf hβ hN2 (fun v => (hG v).le) h1)
  · have h1 := hf.comp_right (Fin.castLE hm2)
    simp only [hρG] at h1
    exact key (min_le_right _ _)
      (hgap.log_lt_of_isDEmbeddingOf_lp_one hβ hN2 (fun v => (hG v).le) h1)

end TopComb.MetricEmbeddings
