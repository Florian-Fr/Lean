module

public import TopComb.Prescribable.Defs
import TopComb.Prescribable.Complex
import TopComb.TverbergNumbers.SelectionLemma

/-!
# Weak `ε`-nets for continuous maps of a simplex

For every `d` and `ε > 0` there is a number `p` such that for every continuous map `f` from a
simplex of dimension `N` to `ℝ^d` some `p` points meet the images of all faces of dimension `⌈ε N⌉`
(`exists_weak_net_of_continuousOn`). For affine maps this is the weak `ε`-net theorem for convex
sets of N. Alon, I. Bárány, Z. Füredi and D. J. Kleitman. The statement is Proposition 8 of A. F.
Holmsen, A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023.

The points are chosen one after another. If the image of a face `σ` of dimension `r = ⌈ε N⌉`
contains none of the points chosen before, then by the topological first selection lemma
(`TopComb.TverbergNumbers.exists_div_four_mul_choose_le`) some point lies in the images of a
positive fraction of the `d`-dimensional faces of `σ`. If `r ≥ 2 d`, these are at least a fixed
fraction of the `d`-dimensional faces of the whole simplex, and none of them has been met before. So
the number of steps is bounded. If `r < 2 d`, then `N` is bounded, and the images of the vertices
suffice.
-/

public section

open Finset

namespace TopComb.OverlapHelly

variable {N d r : ℕ}

open scoped Classical in
/-- The topological first selection lemma for a face of a simplex: some point lies in the images of
a fixed fraction of the `d`-dimensional faces of the face. -/
theorem exists_mul_choose_le_card_faces (hdr : d ≤ r) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex N)) {σ : Finset (Fin (N + 1))} (hσ : #σ = r + 1) :
    ∃ y : Fin d → ℝ, ((d + 1).factorial : ℝ) / (4 ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1)) *
      (r + 1).choose (d + 1) ≤ #((σ.powersetCard (d + 1)).filter fun τ => y ∈ f '' face τ) := by
  let e := σ.orderEmbOfFin hσ
  obtain ⟨y, hy⟩ := TverbergNumbers.exists_div_four_mul_choose_le hdr
    (hf.comp (TverbergNumbers.continuous_vertexPush e).continuousOn
      fun _ hx => TverbergNumbers.vertexPush_mem_Simplex e hx)
  refine ⟨y, hy.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun τ => τ.map e.toEmbedding) ?_
    (map_injective _).injOn))⟩
  intro τ hτ
  obtain ⟨h1, x, hx, hxy⟩ := mem_filter.1 hτ
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun w hw => ?_, ?_⟩, ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_map.1 hw
    exact orderEmbOfFin_mem σ hσ v
  · rw [card_map, (mem_powersetCard.1 h1).2]
  · refine ⟨_, ?_, hxy⟩
    have h := TverbergNumbers.vertexPush_mem_face e hx
    beta_reduce
    rwa [map_eq_image]

/-- If `r ≥ 2 d` and `r + 1 ≥ ε (N + 1)`, the number of the `d`-dimensional faces of a simplex of
dimension `r` is at least `(ε / 2)^(d + 1)` times the number for a simplex of dimension `N`. -/
theorem half_pow_mul_choose_le_choose (hdr : 2 * d ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε * (N + 1) ≤ r + 1) :
    (ε / 2) ^ (d + 1) * (N + 1).choose (d + 1) ≤ (r + 1).choose (d + 1) := by
  have h1 : ((r + 1 - d : ℕ) : ℝ) ^ (d + 1) ≤ (r + 1).descFactorial (d + 1) := by
    have := Nat.pow_sub_le_descFactorial (r + 1) (d + 1)
    rw [show r + 1 + 1 - (d + 1) = r + 1 - d by omega] at this
    exact_mod_cast this
  have h2 : ((N + 1).descFactorial (d + 1) : ℝ) ≤ ((N : ℝ) + 1) ^ (d + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow (N + 1) (d + 1)
  have h3 : ε / 2 * (N + 1) ≤ ((r + 1 - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * d : ℝ) ≤ r := by exact_mod_cast hdr
    push_cast
    linarith
  have h4 : (0 : ℝ) < (d + 1).factorial := by exact_mod_cast (d + 1).factorial_pos
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h1 h2
  refine le_of_mul_le_mul_left ?_ h4
  calc _ = (ε / 2) ^ (d + 1) * ((d + 1).factorial * (N + 1).choose (d + 1)) := by ring
    _ ≤ (ε / 2) ^ (d + 1) * ((N : ℝ) + 1) ^ (d + 1) := by gcongr
    _ = (ε / 2 * (N + 1)) ^ (d + 1) := (mul_pow _ _ _).symm
    _ ≤ ((r + 1 - d : ℕ) : ℝ) ^ (d + 1) := by gcongr
    _ ≤ _ := h1

/-- **Weak `ε`-nets for continuous maps** (Proposition 8 of A. F. Holmsen, A. Hubard,
arXiv:2609.10023). For every `d` and `ε > 0` there is a number `p` such that for every `N` and every
continuous map `f` from the simplex of dimension `N` to `ℝ^d` there are `p` points in `ℝ^d` such
that the image of every face of dimension `⌈ε N⌉` contains one of them. -/
theorem exists_weak_net_of_continuousOn (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ), ContinuousOn f (Simplex N) →
      ∃ y : Fin p → Fin d → ℝ, ∀ σ : Finset (Fin (N + 1)), #σ = ⌈ε * N⌉₊ + 1 →
        ∃ i, y i ∈ f '' face σ := by
  classical
  let c : ℝ := ((d + 1).factorial : ℝ) / (4 ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1))
  have hc : 0 < c := by positivity
  let δ : ℝ := c * (ε / 2) ^ (d + 1)
  have hδ : 0 < δ := by positivity
  let M : ℕ := ⌈2 * d / ε⌉₊
  let k₀ : ℕ := ⌊δ⁻¹⌋₊ + 1
  -- fewer points suffice
  have hext : ∀ {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {q p : ℕ}, q ≤ p →
      (∃ y : Fin q → Fin d → ℝ, ∀ σ : Finset (Fin (N + 1)), #σ = ⌈ε * N⌉₊ + 1 →
        ∃ i, y i ∈ f '' face σ) →
      ∃ y : Fin p → Fin d → ℝ, ∀ σ : Finset (Fin (N + 1)), #σ = ⌈ε * N⌉₊ + 1 →
        ∃ i, y i ∈ f '' face σ := by
    rintro N f q p hqp ⟨y, hy⟩
    refine ⟨fun i => if h : i.1 < q then y ⟨i, h⟩ else 0, fun σ hσ => ?_⟩
    obtain ⟨i, hi⟩ := hy σ hσ
    exact ⟨Fin.castLE hqp i, by simpa using hi⟩
  refine ⟨max (M + 1) k₀, fun N f hf => ?_⟩
  rcases le_or_gt N M with hN | hN
  · -- the images of the vertices
    refine hext ((Nat.succ_le_succ hN).trans (le_max_left _ _)) ?_
    choose x hx using fun v : Fin (N + 1) => face_nonempty (singleton_nonempty v)
    refine ⟨fun v => f (x v), fun σ hσ => ?_⟩
    obtain ⟨v, hv⟩ := card_pos.1 (hσ.symm ▸ Nat.succ_pos _ : 0 < #σ)
    exact ⟨v, x v, ⟨(hx v).1, (hx v).2.trans (singleton_subset_iff.2 hv)⟩, rfl⟩
  · refine hext (le_max_right _ _) ?_
    set r := ⌈ε * N⌉₊ with hr
    have hεN : ε * N ≤ r := Nat.le_ceil _
    have hdr : 2 * d ≤ r := by
      have h1 : 2 * d / ε ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 hN.le)
      rw [div_le_iff₀ hε] at h1
      have h2 : ((2 * d : ℕ) : ℝ) ≤ r := by push_cast; linarith
      exact_mod_cast h2
    let A : ∀ {k : ℕ}, (Fin k → Fin d → ℝ) → Finset (Finset (Fin (N + 1))) := fun y =>
      (univ.powersetCard (d + 1)).filter fun τ => ∃ i, y i ∈ f '' face τ
    by_contra! hcon
    -- the greedy choice
    have key : ∀ k ≤ k₀, ∃ y : Fin k → Fin d → ℝ, k * (δ * (N + 1).choose (d + 1)) ≤ #(A y) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨Fin.elim0, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨y, hy⟩ := ih (by omega)
        obtain ⟨σ, hσ, hσy⟩ : ∃ σ : Finset (Fin (N + 1)), #σ = r + 1 ∧ ∀ i, y i ∉ f '' face σ := by
          by_contra! h
          obtain ⟨y', hy'⟩ := hext (show k ≤ k₀ by omega) ⟨y, h⟩
          obtain ⟨σ, hσ, h2⟩ := hcon y'
          exact (hy' σ hσ).elim h2
        obtain ⟨z, hz⟩ := exists_mul_choose_le_card_faces (show d ≤ r by omega) hf hσ
        have hrN : r ≤ N := by
          have := card_le_univ σ
          rw [hσ, Fintype.card_fin] at this
          omega
        have hεr : ε * (N + 1) ≤ r + 1 := by
          have h1 : (r : ℝ) ≤ N := by exact_mod_cast hrN
          have h2 : ε ≤ 1 ∨ 1 < ε := le_or_gt _ _
          rcases h2 with h2 | h2
          · linarith
          · have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le M).trans_lt hN
            nlinarith
        have h1 := half_pow_mul_choose_le_choose (N := N) hdr hε.le hεr
        refine ⟨Fin.snoc y z, ?_⟩
        have hdisj : Disjoint (A y) ((σ.powersetCard (d + 1)).filter fun τ => z ∈ f '' face τ) := by
          refine disjoint_left.2 fun τ hτ hτ' => ?_
          obtain ⟨-, i, x, hx, hxy⟩ := mem_filter.1 hτ
          exact hσy i ⟨x, ⟨hx.1, hx.2.trans (mem_powersetCard.1 (mem_filter.1 hτ').1).1⟩, hxy⟩
        have hsub : A y ∪ ((σ.powersetCard (d + 1)).filter fun τ => z ∈ f '' face τ) ⊆
            A (Fin.snoc y z : Fin (k + 1) → Fin d → ℝ) := by
          refine union_subset (fun τ hτ => ?_) fun τ hτ => ?_
          · obtain ⟨h2, i, hi⟩ := mem_filter.1 hτ
            exact mem_filter.2 ⟨h2, i.castSucc, by simpa using hi⟩
          · obtain ⟨h2, h3⟩ := mem_filter.1 hτ
            exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 h2).2⟩,
              Fin.last k, by simpa using h3⟩
        have h4 := card_le_card hsub
        rw [card_union_of_disjoint hdisj] at h4
        have h5 : (#(A y) : ℝ) + #((σ.powersetCard (d + 1)).filter fun τ => z ∈ f '' face τ) ≤
            #(A (Fin.snoc y z : Fin (k + 1) → Fin d → ℝ)) := by exact_mod_cast h4
        have h6 : δ * (N + 1).choose (d + 1) ≤ c * (r + 1).choose (d + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hc.le
        push_cast
        linarith
    obtain ⟨y, hy⟩ := key k₀ le_rfl
    obtain ⟨σ, hσ, -⟩ := hcon y
    have h1 : (0 : ℝ) < (N + 1).choose (d + 1) := by
      have := card_le_univ σ
      rw [hσ, Fintype.card_fin] at this
      exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (#(A y) : ℝ) ≤ (N + 1).choose (d + 1) := by
      refine Nat.cast_le.2 ((card_filter_le _ _).trans_eq ?_)
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    have h3 : 1 < k₀ * δ := by
      have := Nat.lt_floor_add_one δ⁻¹
      rw [inv_lt_iff_one_lt_mul₀ hδ] at this
      simpa [k₀] using this
    nlinarith

end TopComb.OverlapHelly
