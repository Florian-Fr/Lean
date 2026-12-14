module

public import TopComb.PL.Intersection
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Designs for the finger-crossing construction

This file contains the linear algebra of step 2 ("design") of the finger-crossing proof of
[paper, Lemma 5.1] (the steps are listed in `PLTop/Finger.lean`), together with step 7 (sign
change).

Fix the vertex sets `μ k` (`k : Fin r`) of `r` faces of `Δ_N`. Write `E k = edges (μ k)` for the
vertices of `μ k` other than its least vertex `minV (μ k)`; the vectors `e_v - e_{minV (μ k)}`,
`v ∈ E k`, span the tangent space `T k` of the face `μ k`. A `Design r N d μ` consists of vectors
`b k v ∈ ℝ^d` (`v ∈ E k`) and linear functionals `γ k` on `ℝ^d` such that

1. `∑ₖ γ k = 0`;
2. `γ k (b k v) = 0` for `v ∈ E k`;
3. (joint injectivity) if `∑_{v ∈ E k} a k v • b k v = ζ` for every `k`, then `ζ = 0` and all
   `a k v = 0`;
4. `γ = (γ k)ₖ : ℝ^d → ℝ^r` maps onto `{t | ∑ₖ t k = 0}`.

The linear map `B k = bmap k : ℝ^{N+1} → ℝ^d` sends `e_v - e_{minV (μ k)}` to `b k v`
(`bmap_edge`) and satisfies `γ k ∘ B k = 0` (`γ_bmap`).

* `exists_robust` (robust transversality): there is `C > 0` such that `‖B k (u k) - ζ‖ ≤ δ` for
  all `k`, with `u k ∈ T k`, implies `‖u k‖ ≤ C δ`. It follows from axiom 3, since an injective
  linear map on a finite-dimensional space is antilipschitz.
* `eq_zero_of_crossing`: the crossing matrix of step 6 is injective, because `∑ₖ γ k` kills all
  columns except the time column.
* `exists_γ_eq_one`, `exists_pos`: the vector `v₀` of step 4 and the nonempty open set `O` of
  step 3.
* `exists_sum_neg`: a linear change of target coordinates (`Design.map`), followed by negation
  of `γ` (`Design.neg`), makes `∑ₖ γ k (c k) < 0` when the `c k` are not all equal.
* `Design.flip` (step 7) negates one vector `b k₀ v₀`; the result is again a design.

## The model

`exists_design` constructs a design when `dim μ k < d` and `∑ₖ dim μ k = (r-1)d - 1`. Put
`m k = dim μ k = #(E k)`. The coordinates `Fin d` are split as
`Fin d ≃ {k // k ≠ k₀} ⊕ Σ k, Fin (d - 1 - m k)` (with `k₀ = 0`): one coordinate `j k` for each
`k ≠ k₀`, and a block of size `d - 1 - m k` for each `k`. Let `j k₀ = j k₁` (`k₁ = 1`) and let
`Z k` be the `k`-th block together with `j k`, so `#(Z k) ≤ d - m k` and the `Z k` cover
`Fin d`. Then (`nonempty_design_of_data`)
* `γ k = e*_{j k}` for `k ≠ k₀` and `γ k₀ = -∑_{k ≠ k₀} e*_{j k}`;
* `b k v` is the projection of `e_{ι k v}` onto `ker γ k` along `e_{j k}`, where `ι k` injects
  `E k` into the complement of `Z k`. For `k ≠ k₀` this projection fixes `e_{ι k v}`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- The edge vertices of a face. -/
abbrev edges (s : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) := s.erase (minV s)

/-- The least vertex is not an edge vertex. -/
theorem minV_notMem_edges (s : Finset (Fin (N + 1))) : minV s ∉ edges s :=
  notMem_erase _ _

/-- `dim σ` is the number of edge vertices of `σ`. -/
theorem card_edges (s : Finset (Fin (N + 1))) : #(edges s) = #s - 1 := card_erase_minV s

/-- A design for the faces `μ k` (step 2 of the finger-crossing proof): vectors `b k v ∈ ℝ^d`, the
images of the edge vectors `e_v - e_{minV (μ k)}`, and functionals `γ k` on `ℝ^d`. -/
structure Design (r N d : ℕ) (μ : Fin r → Finset (Fin (N + 1))) where
  /-- The image of the edge vector `e_v - e_{minV (μ k)}` (used for `v ∈ edges (μ k)`). -/
  b : Fin r → Fin (N + 1) → Fin d → ℝ
  /-- The functionals `γ k`. -/
  γ : Fin r → (Fin d → ℝ) →L[ℝ] ℝ
  /-- `∑ₖ γ k = 0`. -/
  sum_γ : ∀ z, ∑ k, γ k z = 0
  /-- `γ k` vanishes on the vectors `b k v`. -/
  γ_b : ∀ k, ∀ v ∈ edges (μ k), γ k (b k v) = 0
  /-- Joint injectivity. -/
  inj : ∀ (a : Fin r → Fin (N + 1) → ℝ) (ζ : Fin d → ℝ),
    (∀ k, ∑ v ∈ edges (μ k), a k v • b k v = ζ) → ζ = 0 ∧ ∀ k, ∀ v ∈ edges (μ k), a k v = 0
  /-- `γ` maps onto `{t | ∑ₖ t k = 0}`. -/
  surj : ∀ t : Fin r → ℝ, ∑ k, t k = 0 → ∃ z, ∀ k, γ k z = t k

namespace Design

variable {μ : Fin r → Finset (Fin (N + 1))}

/-- `p ↦ ∑_{v ∈ E k} p v • b k v`. -/
def bmap (D : Design r N d μ) (k : Fin r) : (Fin (N + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∑ v ∈ edges (μ k), (ContinuousLinearMap.proj v : (Fin (N + 1) → ℝ) →L[ℝ] ℝ).smulRight (D.b k v)

/-- Explicit form of `bmap`. -/
theorem bmap_apply (D : Design r N d μ) (k : Fin r) (p : Fin (N + 1) → ℝ) :
    D.bmap k p = ∑ v ∈ edges (μ k), p v • D.b k v := by
  simp [bmap]

/-- `γ k` vanishes on combinations of the vectors `b k v`. -/
theorem γ_sum (D : Design r N d μ) (k : Fin r) (p : Fin (N + 1) → ℝ) :
    D.γ k (∑ v ∈ edges (μ k), p v • D.b k v) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun v hv => by rw [map_smul, D.γ_b k v hv, smul_zero]

/-- `γ k ∘ bmap k = 0`. -/
theorem γ_bmap (D : Design r N d μ) (k : Fin r) (p : Fin (N + 1) → ℝ) :
    D.γ k (D.bmap k p) = 0 := by
  rw [bmap_apply, γ_sum]

/-- `bmap k` sends the edge vector `e_v - e_{minV (μ k)}` to `b k v`. -/
theorem bmap_edge (D : Design r N d μ) (k : Fin r) {v : Fin (N + 1)} (hv : v ∈ edges (μ k)) :
    D.bmap k (vertVec (v : ℕ) - vertVec (minV (μ k) : ℕ)) = D.b k v := by
  rw [bmap_apply, sum_eq_single v]
  · have hne : v ≠ minV (μ k) := ne_of_mem_erase hv
    simp [vertVec, Fin.val_inj, hne]
  · intro w hw hwv
    have hne : w ≠ minV (μ k) := ne_of_mem_erase hw
    simp [vertVec, Fin.val_inj, hne, hwv]
  · intro h; exact absurd hv h

/-- The linear map `Ψ(u, ζ) = ((bmap k (u k) - ζ)ₖ, (u k v for v ∉ μ k)ₖᵥ, (∑ᵥ u k v)ₖ)` behind
robust transversality. -/
def robustMap (D : Design r N d μ) :
    ((Fin r → Fin (N + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ]
      ((Fin r → Fin d → ℝ) × (Fin r → Fin (N + 1) → ℝ) × (Fin r → ℝ)) where
  toFun p := (fun k => D.bmap k (p.1 k) - p.2, fun k v => if v ∈ μ k then 0 else p.1 k v,
    fun k => ∑ v, p.1 k v)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext k
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
    · funext v; by_cases hv : v ∈ μ k <;> simp [hv]
    · simp [sum_add_distrib]
  map_smul' c p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext k
    · simp [smul_sub]
    · funext v; by_cases hv : v ∈ μ k <;> simp [hv]
    · simp [mul_sum]

/-- Joint injectivity makes `robustMap` injective. -/
theorem robustMap_injective (D : Design r N d μ) : Function.Injective D.robustMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u, ζ⟩ h
  simp only [robustMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : ∀ k, ∑ v ∈ edges (μ k), u k v • D.b k v = ζ := fun k => by
    rw [← bmap_apply]; exact sub_eq_zero.1 (congrFun h1 k)
  obtain ⟨hζ, hu⟩ := D.inj u ζ h1'
  have hne : ∀ k v, v ≠ minV (μ k) → u k v = 0 := by
    intro k v hv
    by_cases hvμ : v ∈ μ k
    · exact hu k v (mem_erase.2 ⟨hv, hvμ⟩)
    · simpa [hvμ] using congrFun (congrFun h2 k) v
  refine Prod.ext (funext fun k => funext fun v => ?_) hζ
  by_cases hv : v = minV (μ k)
  · subst hv
    have := congrFun h3 k
    rwa [Pi.zero_apply, sum_eq_single (minV (μ k)) (fun w _ hw => hne k w hw)
      (fun h => absurd (mem_univ _) h)] at this
  · exact hne k v hv

/-- **Robust transversality.** If `‖bmap k (u k) - ζ‖ ≤ δ` for all `k`, where each `u k` is a
tangent vector of the face `μ k` (supported on `μ k`, coordinate sum zero), then
`‖u k‖ ≤ C δ`. -/
theorem exists_robust (D : Design r N d μ) : ∃ C : ℝ, 0 < C ∧
    ∀ (u : Fin r → Fin (N + 1) → ℝ) (ζ : Fin d → ℝ) (δ : ℝ),
      (∀ k, ∀ v ∉ μ k, u k v = 0) → (∀ k, ∑ v, u k v = 0) →
      (∀ k, ‖D.bmap k (u k) - ζ‖ ≤ δ) → ∀ k, ‖u k‖ ≤ C * δ := by
  obtain ⟨K, hK, hKΨ⟩ := D.robustMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 D.robustMap_injective)
  refine ⟨K, hK, fun u ζ δ hsupp hsum hδ k => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ k)
  have hΨ : ‖D.robustMap (u, ζ)‖ ≤ δ := by
    have h2 : (fun k v => if v ∈ μ k then 0 else u k v) = 0 := by
      funext k v; split_ifs with hv
      · rfl
      · exact hsupp k v hv
    have h3 : (fun k => ∑ v, u k v) = 0 := funext hsum
    simp only [robustMap, LinearMap.coe_mk, AddHom.coe_mk, h2, h3, Prod.norm_def, norm_zero,
      max_self]
    exact max_le ((pi_norm_le_iff_of_nonneg hδ0).2 hδ) hδ0
  calc ‖u k‖ ≤ ‖(u, ζ)‖ := (norm_le_pi_norm u k).trans (norm_fst_le (u, ζ))
    _ ≤ K * ‖D.robustMap (u, ζ)‖ := ZeroHomClass.bound_of_antilipschitz D.robustMap hKΨ _
    _ ≤ K * δ := mul_le_mul_of_nonneg_left hΨ K.2

/-- The crossing columns are independent: applying `∑ γ k` to the equations kills everything
except the extra column `τ • w` in block `k₀`. -/
theorem eq_zero_of_crossing (D : Design r N d μ) (a : Fin r → Fin (N + 1) → ℝ) (ζ : Fin d → ℝ)
    (τ : ℝ) (k₀ : Fin r) (w : Fin d → ℝ) (hw : D.γ k₀ w ≠ 0)
    (h : ∀ k, ∑ v ∈ edges (μ k), a k v • D.b k v + ζ + (if k = k₀ then τ • w else 0) = 0) :
    τ = 0 ∧ ζ = 0 ∧ ∀ k, ∀ v ∈ edges (μ k), a k v = 0 := by
  have hγ : ∀ k, D.γ k ζ + (if k = k₀ then τ * D.γ k₀ w else 0) = 0 := fun k => by
    have := congrArg (D.γ k) (h k)
    rw [map_add, map_add, γ_sum, zero_add, map_zero] at this
    split_ifs at this ⊢ with hk
    · subst hk; rwa [map_smul, smul_eq_mul] at this
    · rwa [map_zero] at this
  have hτ : τ * D.γ k₀ w = 0 := by
    have := sum_congr rfl fun k (_ : k ∈ univ) => hγ k
    simpa [sum_add_distrib, D.sum_γ] using this
  have hτ0 : τ = 0 := (mul_eq_zero.1 hτ).resolve_right hw
  have h' : ∀ k, ∑ v ∈ edges (μ k), a k v • D.b k v = -ζ := fun k => by
    have := h k
    rw [hτ0, zero_smul, ite_self, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨hζ, ha⟩ := D.inj a (-ζ) h'
  exact ⟨hτ0, neg_eq_zero.1 hζ, ha⟩

/-- For `r ≥ 2`, every `γ k` is nonzero. -/
theorem exists_γ_eq_one (D : Design r N d μ) (hr : 2 ≤ r) (k : Fin r) : ∃ v, D.γ k v = 1 := by
  obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) k
  obtain ⟨z, hz⟩ := D.surj (Pi.single k 1 - Pi.single k' 1) (by simp [sum_sub_distrib])
  exact ⟨z, by simpa [hk'.symm] using hz k⟩

/-- If `∑ γ k (c k) < 0`, there is `z` with `γ k (z - c k) > 0` for all `k`. -/
theorem exists_pos (D : Design r N d μ) (c : Fin r → Fin d → ℝ) (hS : ∑ k, D.γ k (c k) < 0) :
    ∃ z, ∀ k, 0 < D.γ k (z - c k) := by
  set S := ∑ k, D.γ k (c k) with hSdef
  have hr : (r : ℝ) ≠ 0 := by
    rintro h
    have : r = 0 := by exact_mod_cast h
    subst this
    simp [hSdef] at hS
  obtain ⟨z, hz⟩ := D.surj (fun k => D.γ k (c k) - S / r) (by
    rw [sum_sub_distrib, ← hSdef, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hr, sub_self])
  refine ⟨z, fun k => ?_⟩
  rw [map_sub, hz k, sub_sub_cancel_left, neg_pos]
  have : (0 : ℝ) < r := lt_of_le_of_ne (Nat.cast_nonneg r) (Ne.symm hr)
  exact div_neg_of_neg_of_pos hS this

/-- Negate the vector `b k₀ v₀` (same `γ`). -/
def flip (D : Design r N d μ) (k₀ : Fin r) (v₀ : Fin (N + 1)) : Design r N d μ where
  b k v := if k = k₀ ∧ v = v₀ then -D.b k v else D.b k v
  γ := D.γ
  sum_γ := D.sum_γ
  γ_b k v hv := by split_ifs <;> simp [D.γ_b k v hv]
  inj a ζ h := by
    set a' : Fin r → Fin (N + 1) → ℝ := fun k v => if k = k₀ ∧ v = v₀ then -a k v else a k v
    have h' : ∀ k, ∑ v ∈ edges (μ k), a' k v • D.b k v = ζ := fun k => by
      rw [← h k]
      refine sum_congr rfl fun v _ => ?_
      simp only [a']
      split_ifs <;> simp
    obtain ⟨h1, h2⟩ := D.inj a' ζ h'
    refine ⟨h1, fun k v hv => ?_⟩
    have := h2 k v hv
    simp only [a'] at this
    split_ifs at this
    · exact neg_eq_zero.1 this
    · exact this
  surj := D.surj

/-- `flip` keeps `γ`. -/
theorem flip_γ (D : Design r N d μ) (k₀ : Fin r) (v₀ : Fin (N + 1)) : (D.flip k₀ v₀).γ = D.γ :=
  rfl

/-- `flip k₀ v₀` negates `b k₀ v₀`. -/
theorem flip_b_self (D : Design r N d μ) (k₀ : Fin r) (v₀ : Fin (N + 1)) :
    (D.flip k₀ v₀).b k₀ v₀ = -D.b k₀ v₀ := by
  simp [flip]

/-- `flip k₀ v₀` keeps every other vector `b k v`. -/
theorem flip_b_of_ne (D : Design r N d μ) {k₀ k : Fin r} {v₀ v : Fin (N + 1)}
    (h : k ≠ k₀ ∨ v ≠ v₀) : (D.flip k₀ v₀).b k v = D.b k v := by
  have : ¬(k = k₀ ∧ v = v₀) := by tauto
  simp [flip, this]

/-- Transport along a linear automorphism `M` of `ℝ^d`: `b' = M⁻¹ ∘ b`, `γ' = γ ∘ M`. -/
def map (D : Design r N d μ) (M : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Design r N d μ where
  b k v := M.symm (D.b k v)
  γ k := (D.γ k).comp (LinearMap.toContinuousLinearMap (M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
  sum_γ z := by simpa using D.sum_γ (M z)
  γ_b k v hv := by simpa using D.γ_b k v hv
  inj a ζ h := by
    have h' : ∀ k, ∑ v ∈ edges (μ k), a k v • D.b k v = M ζ := fun k => by
      rw [← h k, map_sum]
      simp
    obtain ⟨h1, h2⟩ := D.inj a (M ζ) h'
    exact ⟨by simpa using h1, h2⟩
  surj t ht := by
    obtain ⟨z, hz⟩ := D.surj t ht
    exact ⟨M.symm z, by simpa using hz⟩

/-- The functionals of `D.map M` are `γ k ∘ M`. -/
theorem map_γ_apply (D : Design r N d μ) (M : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (k : Fin r)
    (z : Fin d → ℝ) : (D.map M).γ k z = D.γ k (M z) :=
  rfl

/-- Negate all `γ k` (same `b`). -/
def neg (D : Design r N d μ) : Design r N d μ where
  b := D.b
  γ k := -D.γ k
  sum_γ z := by simp [sum_neg_distrib, D.sum_γ z]
  γ_b k v hv := by simp [D.γ_b k v hv]
  inj := D.inj
  surj t ht := by
    obtain ⟨z, hz⟩ := D.surj (-t) (by simp [ht])
    exact ⟨z, fun k => by simp [hz k]⟩

/-- The functionals of `D.neg` are `-γ k`. -/
theorem neg_γ_apply (D : Design r N d μ) (k : Fin r) (z : Fin d → ℝ) :
    D.neg.γ k z = -D.γ k z :=
  rfl

/-- A linear change of target coordinates makes `∑ γ k (c k) ≠ 0`, unless all `c k` are
equal. -/
theorem exists_sum_ne (D : Design r N d μ) (c : Fin r → Fin d → ℝ) (hc : ∃ k l, c k ≠ c l) :
    ∃ D' : Design r N d μ, ∑ k, D'.γ k (c k) ≠ 0 := by
  by_cases hS : ∑ k, D.γ k (c k) = 0
  swap
  · exact ⟨D, hS⟩
  obtain ⟨k, l, hkl⟩ := hc
  obtain ⟨i, hi⟩ : ∃ i, c k i ≠ c l i := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  obtain ⟨a, ha⟩ := D.surj (Pi.single k 1 - Pi.single l 1) (by simp [sum_sub_distrib])
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, t ≠ 0 ∧ 1 + t * a i ≠ 0 := by
    by_cases h : 1 + a i = 0
    · exact ⟨2, two_ne_zero, by linarith⟩
    · exact ⟨1, one_ne_zero, by simpa using h⟩
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.id + t • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight a
  have hL : ∀ z, L z = z + (t * z i) • a := fun z => by
    simp [L, mul_smul]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [hL] at hz
    have hzi : z i * (1 + t * a i) = 0 := by
      have := congrFun hz i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    have hzi0 : z i = 0 := (mul_eq_zero.1 hzi).resolve_right ht
    rw [hzi0, mul_zero, zero_smul, add_zero] at hz
    exact hz
  refine ⟨D.map (LinearEquiv.ofInjectiveEndo L hinj), ?_⟩
  simp only [map_γ_apply, LinearEquiv.coe_ofInjectiveEndo, hL, map_add, map_smul, smul_eq_mul,
    ha, sum_add_distrib, hS, zero_add, Pi.sub_apply, Pi.single_apply, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  intro h
  apply hi
  have := mul_left_cancel₀ ht0 (by linear_combination h : t * c k i = t * c l i)
  exact this

/-- Transport by a linear change of target coordinates, then negation: make
`∑ γ k (c k) < 0`. -/
theorem exists_sum_neg (D : Design r N d μ) (_hr : 2 ≤ r) (c : Fin r → Fin d → ℝ)
    (hc : ∃ k l, c k ≠ c l) : ∃ D' : Design r N d μ, ∑ k, D'.γ k (c k) < 0 := by
  obtain ⟨D', hD'⟩ := D.exists_sum_ne c hc
  rcases hD'.lt_or_gt with h | h
  · exact ⟨D', h⟩
  · refine ⟨D'.neg, ?_⟩
    simp only [neg_γ_apply, sum_neg_distrib, neg_neg_iff_pos]
    exact h

end Design

/-- An injection of `s` into `t` when `#s ≤ #t` (extended by `b₀` off `s`). -/
private theorem exists_injOn_of_card_le {α β : Type*} {s : Finset α} {t : Finset β} (h : #s ≤ #t)
    (b₀ : β) : ∃ f : α → β, Set.InjOn f s ∧ ∀ a ∈ s, f a ∈ t := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := t) (by simpa using h)
  refine ⟨fun a => if ha : a ∈ s then (g ⟨a, ha⟩ : β) else b₀, ?_, ?_⟩
  · intro a ha a' ha' hf
    have ha : a ∈ s := ha
    have ha' : a' ∈ s := ha'
    simp only [ha, ha', dite_true] at hf
    simpa using g.injective (Subtype.ext hf)
  · intro a ha
    simp [ha]

/-- The model design, from combinatorial data: coordinates `j k ∈ Z k` of `ℝ^d` (injective
off `k₀`, with `j k₀ = j k₁`), sets `Z k` covering `Fin d`, and injections `ι k` of the edge
vertices of `μ k` into the complement of `Z k`. Here `γ k = e*_{j k}` for `k ≠ k₀`,
`γ k₀ = -∑_{k ≠ k₀} e*_{j k}`, and `b k v` is the projection of `e_{ι k v}` onto `ker γ k`
along `e_{j k}`. -/
theorem nonempty_design_of_data {μ : Fin r → Finset (Fin (N + 1))} {k₀ k₁ : Fin r}
    (hk : k₁ ≠ k₀) (j : Fin r → Fin d) (Z : Fin r → Finset (Fin d))
    (ι : Fin r → Fin (N + 1) → Fin d) (hj : ∀ k l, k ≠ k₀ → l ≠ k₀ → j k = j l → k = l)
    (hj₀ : j k₀ = j k₁) (hjZ : ∀ k, j k ∈ Z k) (hcov : ∀ x, ∃ k, x ∈ Z k)
    (hιZ : ∀ k, ∀ v ∈ edges (μ k), ι k v ∉ Z k) (hιinj : ∀ k, Set.InjOn (ι k) (edges (μ k))) :
    Nonempty (Design r N d μ) := by
  classical
  let e : Fin d → Fin d → ℝ := fun x => Pi.single x 1
  have he : ∀ x y, e x y = if y = x then 1 else 0 := fun x y => by simp [e, Pi.single_apply]
  let γ : Fin r → (Fin d → ℝ) →L[ℝ] ℝ := fun k =>
    if k = k₀ then -∑ l ∈ univ.erase k₀, ContinuousLinearMap.proj (j l)
    else ContinuousLinearMap.proj (j k)
  have hγ : ∀ k z, γ k z = if k = k₀ then -∑ l ∈ univ.erase k₀, z (j l) else z (j k) := by
    intro k z
    by_cases hk : k = k₀ <;> simp [γ, hk]
  have hje : ∀ l m, l ≠ k₀ → m ≠ k₀ → e (j l) (j m) = if l = m then 1 else 0 := by
    intro l m hl hm
    rw [he]
    by_cases hlm : l = m
    · simp [hlm]
    · rw [ite_eq_right fun h => hlm (hj l m hl hm h.symm), ite_eq_right hlm]
  have hγe : ∀ k l, l ≠ k₀ → γ k (e (j l)) = if k = l then 1 else if k = k₀ then -1 else 0 := by
    intro k l hl
    rw [hγ]
    by_cases hk : k = k₀
    · subst k
      have hkl : k₀ ≠ l := fun h => hl h.symm
      rw [ite_eq_left rfl, ite_eq_right hkl, ite_eq_left rfl,
        sum_eq_single l
          (fun m hm hml => by rw [hje l m hl (ne_of_mem_erase hm)]; simp [Ne.symm hml])
          (fun h => absurd (mem_erase.2 ⟨hl, mem_univ l⟩) h), hje l l hl hl, ite_eq_left rfl]
    · rw [ite_eq_right hk, hje l k hl hk, ite_eq_right hk]
      by_cases hkl : k = l
      · simp [hkl]
      · simp [hkl, Ne.symm hkl]
  -- `g k := γ k (e (j k)) ≠ 0`
  have hg : ∀ k, γ k (e (j k)) ≠ 0 := by
    intro k
    by_cases hk' : k = k₀
    · subst k
      rw [hj₀, hγe k₀ k₁ hk, ite_eq_right (Ne.symm hk), ite_eq_left rfl]
      norm_num
    · rw [hγe k k hk', ite_eq_left rfl]
      exact one_ne_zero
  -- the projection onto `ker γ k` along `e (j k)`
  let Q : Fin r → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun k =>
    ContinuousLinearMap.id ℝ (Fin d → ℝ) - (γ k).smulRight ((γ k (e (j k)))⁻¹ • e (j k))
  have hQ : ∀ k w, Q k w = w - (γ k w * (γ k (e (j k)))⁻¹) • e (j k) := fun k w => by
    simp [Q, mul_smul]
  have hγQ : ∀ k w, γ k (Q k w) = 0 := fun k w => by
    rw [hQ, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (hg k), mul_one, sub_self]
  have hQoff : ∀ k w x, x ≠ j k → Q k w x = w x := fun k w x hx => by
    rw [hQ]; simp [he, hx]
  have hQ0 : ∀ k w, Q k w = 0 → w (j k) = 0 → w = 0 := by
    intro k w hw hwj
    have h1 : w = (γ k w * (γ k (e (j k)))⁻¹) • e (j k) := by
      rw [hQ] at hw; exact sub_eq_zero.1 hw
    have h2 : γ k w * (γ k (e (j k)))⁻¹ = 0 := by
      have := congrFun h1 (j k)
      rw [hwj, Pi.smul_apply, he, ite_eq_left rfl, smul_eq_mul, mul_one] at this
      exact this.symm
    rw [h1, h2, zero_smul]
  let b : Fin r → Fin (N + 1) → Fin d → ℝ := fun k v => Q k (e (ι k v))
  refine ⟨⟨b, γ, ?_, ?_, ?_, ?_⟩⟩
  · -- `∑ γ k = 0`
    intro z
    have hz : ∀ k ∈ univ.erase k₀, γ k z = z (j k) := fun k hk => by
      rw [hγ, ite_eq_right (ne_of_mem_erase hk)]
    rw [← add_sum_erase _ _ (mem_univ k₀), hγ, ite_eq_left rfl, sum_congr rfl hz]
    exact neg_add_cancel _
  · -- `γ k (b k v) = 0`
    intro k v _
    exact hγQ k _
  · -- joint injectivity
    intro a ζ h
    set W : Fin r → Fin d → ℝ := fun k => ∑ v ∈ edges (μ k), a k v • e (ι k v) with hW
    have hQW : ∀ k, Q k (W k) = ζ := fun k => by
      rw [← h k, hW, map_sum]
      simp only [map_smul, b]
    have hWZ : ∀ k, ∀ x ∈ Z k, W k x = 0 := by
      intro k x hx
      simp only [hW, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
      refine sum_eq_zero fun v hv => ?_
      rw [ite_eq_right fun (h : x = ι k v) => hιZ k v hv (h ▸ hx), mul_zero]
    have hζj : ∀ l, l ≠ k₀ → ζ (j l) = 0 := by
      intro l hl
      have := hγQ l (W l)
      rwa [hQW, hγ, ite_eq_right hl] at this
    have hζ : ζ = 0 := by
      funext x
      obtain ⟨k, hk⟩ := hcov x
      by_cases hx : x = j k
      · by_cases hkk : k = k₀
        · subst hkk; rw [hx, hj₀]; exact hζj k₁ hk
        · rw [hx]; exact hζj k hkk
      · rw [← hQW k, hQoff k _ x hx]; exact hWZ k x hk
    refine ⟨hζ, fun k v hv => ?_⟩
    have hW0 : W k = 0 := hQ0 k (W k) (by rw [hQW, hζ]) (hWZ k (j k) (hjZ k))
    have := congrFun hW0 (ι k v)
    simp only [hW, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, Pi.zero_apply] at this
    rwa [sum_eq_single v (fun w hw hwv => by rw [ite_eq_right fun h => hwv (hιinj k hv hw h).symm,
      mul_zero]) (fun h => absurd hv h), ite_eq_left rfl, mul_one] at this
  · -- `γ` maps onto `{t | ∑ t = 0}`
    intro t ht
    refine ⟨∑ l ∈ univ.erase k₀, t l • e (j l), fun k => ?_⟩
    have hz : ∀ m, m ≠ k₀ → (∑ l ∈ univ.erase k₀, t l • e (j l)) (j m) = t m := by
      intro m hm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_eq_single m
        (fun l hl hlm => by rw [hje l m (ne_of_mem_erase hl) hm, ite_eq_right hlm, mul_zero])
        (fun h => absurd (mem_erase.2 ⟨hm, mem_univ m⟩) h), hje m m hm hm, ite_eq_left rfl,
        mul_one]
    rw [hγ]
    by_cases hk : k = k₀
    · subst hk
      rw [ite_eq_left rfl, sum_congr rfl fun m hm => hz m (ne_of_mem_erase hm)]
      rw [← add_sum_erase _ _ (mem_univ k)] at ht
      linarith
    · rw [ite_eq_right hk, hz k hk]

/-- **Existence of a design** for faces `μ k` of dimension `< d` with `∑ dim μ k = (r-1)d - 1`. -/
theorem exists_design {μ : Fin r → Finset (Fin (N + 1))} (hr : 2 ≤ r) (hle : ∀ k, #(μ k) ≤ d)
    (hsum : ∑ k, (#(μ k) - 1) + 1 = (r - 1) * d) : Nonempty (Design r N d μ) := by
  classical
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hsum
    · exact h
  let k₀ : Fin r := ⟨0, by omega⟩
  let k₁ : Fin r := ⟨1, by omega⟩
  have hk : k₁ ≠ k₀ := by simp [k₀, k₁, Fin.ext_iff]
  -- `m k = dim μ k`, `n k + 1 = d - m k`
  set m : Fin r → ℕ := fun k => #(edges (μ k)) with hm
  have hmd : ∀ k, m k + 1 ≤ d := fun k => by
    have := hle k
    simp only [hm, card_edges]
    omega
  set n : Fin r → ℕ := fun k => d - 1 - m k
  have hcard : Fintype.card ({k : Fin r // k ≠ k₀} ⊕ Σ k : Fin r, Fin (n k)) = d := by
    have h1 : ∑ k, n k + ∑ k, m k = r * (d - 1) := by
      rw [← sum_add_distrib, sum_congr rfl fun k _ => Nat.sub_add_cancel (by have := hmd k; omega),
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : ∑ k, m k + 1 = (r - 1) * d := by simpa [hm, card_edges] using hsum
    have h3 : r * (d - 1) + r = r * d := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    have h4 : (r - 1) * d + d = r * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    omega
  let e : Fin d ≃ ({k : Fin r // k ≠ k₀} ⊕ Σ k : Fin r, Fin (n k)) :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let σ : Fin r → {k : Fin r // k ≠ k₀} := fun k => if h : k = k₀ then ⟨k₁, hk⟩ else ⟨k, h⟩
  let j : Fin r → Fin d := fun k => e.symm (Sum.inl (σ k))
  let Z : Fin r → Finset (Fin d) := fun k =>
    insert (j k) (univ.image fun i : Fin (n k) => e.symm (Sum.inr ⟨k, i⟩))
  have hZ : ∀ k, #(Z k) ≤ n k + 1 := fun k =>
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_image_le).trans (by simp)))
  have hι : ∀ k, ∃ f : Fin (N + 1) → Fin d,
      Set.InjOn f (edges (μ k)) ∧ ∀ v ∈ edges (μ k), f v ∉ Z k := by
    intro k
    obtain ⟨f, hf1, hf2⟩ := exists_injOn_of_card_le (s := edges (μ k)) (t := (Z k)ᶜ)
      (by
        rw [card_compl, Fintype.card_fin]
        have h1 := hZ k
        have h2 := hmd k
        have h3 : n k = d - 1 - m k := rfl
        have h4 : m k = #(edges (μ k)) := rfl
        omega) (j k)
    exact ⟨f, hf1, fun v hv => by simpa using hf2 v hv⟩
  choose ι hι1 hι2 using hι
  refine nonempty_design_of_data hk j Z ι ?_ ?_ ?_ ?_ hι2 hι1
  · intro k l hk hl hkl
    simpa [j, σ, hk, hl] using hkl
  · simp [j, σ, hk]
  · intro k
    exact mem_insert_self _ _
  · intro x
    rcases h : e x with ⟨l, hl⟩ | ⟨l, i⟩
    · refine ⟨l, mem_insert.2 (Or.inl ?_)⟩
      simp [j, σ, hl, ← h]
    · refine ⟨l, mem_insert.2 (Or.inr (mem_image.2 ⟨i, mem_univ _, ?_⟩))⟩
      simp [← h]

end TopComb

end
