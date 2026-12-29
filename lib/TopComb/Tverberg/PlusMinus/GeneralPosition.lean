module

public import TopComb.LinAlg.AffineCodimensionBound
public import TopComb.Tverberg.PlusMinus.Transfer

@[expose] public section

/-!
# Plus minus partitions of points in strong general position

For `(r - 1)(d + 1) + 1` points of `ℝ^d` in strong general position (`StrongGenPos`), the
conclusion of the plus minus theorems (`IsPlusMinusPartition`) takes the sharper form of
I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630, as described after Theorem 1.1 of
P. V. M. Blagojević, G. M. Ziegler, *Plus minus analogues for affine Tverberg type results*,
arXiv:1905.07715.

* `IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos`: the faces contain all vertices, and
  the coefficients are negative exactly on `μ` and positive exactly on the complementary face.
* `IsPlusMinusPartition.eq_of_strongGenPos`: the affine hulls of the images of the faces have only
  one common point.

The affine hulls of the images of the `r` faces have codimensions with sum at least `r (d + 1)`
minus the number of vertices used. This sum is at most `d`, since the affine hulls meet, so all
vertices are used, and the affine hulls meet in codimension `d`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ} {p : Fin (N + 1) → Fin d → ℝ}

/-- If the affine hulls of `r` pairwise disjoint sets of points in strong general position have a
common point, the sets have at least `(r - 1)(d + 1) + 1` elements in total. -/
theorem StrongGenPos.lt_sum_card_of_mem_affineSpan (hp : StrongGenPos p)
    {σ : Fin r → Finset (Fin (N + 1))} (hr : 1 ≤ r) (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {b : Fin d → ℝ} (hb : ∀ i, b ∈ affineSpan ℝ (p '' (σ i : Set (Fin (N + 1))))) :
    (r - 1) * (d + 1) < ∑ i, #(σ i) := by
  have h1 := hp.sum_acodim_le_of_mem σ (fun i j hij => hdisj i j hij) b hb
  have h2 : r * (d + 1) ≤
      ∑ i, #(σ i) + ∑ i, acodim d (affineSpan ℝ (p '' (σ i : Set (Fin (N + 1))))) := by
    rw [← sum_add_distrib]
    calc r * (d + 1) = ∑ _i : Fin r, (d + 1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => dim_add_one_le_card_add_acodim p (σ i)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [Nat.succ_mul] at h2
  omega

variable {μ : Finset (Fin (N + 1))} {σ : Fin r → Finset (Fin (N + 1))} {b : Fin d → ℝ}
  {c : Fin (N + 1) → ℝ}

/-- **Signs for points in strong general position** (the remark after Theorem 1.1 of
arXiv:1905.07715). For `N = (r - 1)(d + 1)` and vertex images in strong general position, the faces
of a plus minus partition contain all vertices of `Δ_N`, and the coefficient of a vertex is negative
if and only if the vertex belongs to `μ`, and positive if and only if it does not. -/
theorem IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos
    (h : IsPlusMinusPartition p μ σ b c) (hp : StrongGenPos p) (hr : 2 ≤ r)
    (hN : N = (r - 1) * (d + 1)) :
    (∀ v, ∃ i, v ∈ σ i) ∧ (∀ v, v ∈ μ ↔ c v < 0) ∧ ∀ v, v ∉ μ ↔ 0 < c v := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  have h' := h.filter_ne_zero
  have h1 := hp.lt_sum_card_of_mem_affineSpan (by omega) h'.disjoint fun i =>
    affineSpan_convexHull (𝕜 := ℝ) (p '' _) ▸ h'.mem_affineSpan i
  rw [← card_biUnion fun i _ j _ hij => h'.disjoint i j hij] at h1
  have huniv : (univ.biUnion fun i => (σ i).filter fun v => c v ≠ 0) = univ :=
    eq_univ_of_card _ ((card_le_univ _).antisymm (by rw [Fintype.card_fin]; omega))
  have hmem : ∀ v, ∃ i, v ∈ σ i ∧ c v ≠ 0 := fun v => by
    have hv := mem_univ v
    rw [← huniv, mem_biUnion] at hv
    obtain ⟨i, -, hi⟩ := hv
    exact ⟨i, mem_filter.1 hi⟩
  have hne : ∀ v, c v ≠ 0 := fun v => (hmem v).choose_spec.2
  refine ⟨fun v => (hmem v).imp fun i hi => hi.1, fun v => ⟨fun hv => ?_, fun hv => ?_⟩,
    fun v => ⟨fun hv => ?_, fun hv hv' => ?_⟩⟩
  · exact (h.nonpos v hv).lt_of_ne (hne v)
  · by_contra hv'
    exact absurd (h.nonneg v hv') hv.not_ge
  · exact (h.nonneg v hv).lt_of_ne (hne v).symm
  · exact absurd (h.nonpos v hv') hv.not_ge

/-- **Uniqueness of the point for points in strong general position** (the remark after Theorem 1.1
of arXiv:1905.07715). For `N = (r - 1)(d + 1)` and vertex images in strong general position, the
affine hulls of the images of the faces of a plus minus partition have only one common point. -/
theorem IsPlusMinusPartition.eq_of_strongGenPos (h : IsPlusMinusPartition p μ σ b c)
    (hp : StrongGenPos p) (hr : 1 ≤ r) (hN : N = (r - 1) * (d + 1)) {b' : Fin d → ℝ}
    (hb' : ∀ i, b' ∈ affineSpan ℝ (convexHull ℝ (p '' (σ i : Set (Fin (N + 1)))))) : b' = b := by
  simp only [affineSpan_convexHull] at hb'
  have hb : ∀ i, b ∈ affineSpan ℝ (p '' (σ i : Set (Fin (N + 1)))) := fun i =>
    affineSpan_convexHull (𝕜 := ℝ) (p '' _) ▸ h.mem_affineSpan i
  set A := ⨅ i, affineSpan ℝ (p '' (σ i : Set (Fin (N + 1)))) with hA
  have hbA : b ∈ A := (AffineSubspace.mem_iInf_iff _ _).2 hb
  have hbA' : b' ∈ A := (AffineSubspace.mem_iInf_iff _ _).2 hb'
  have h2 : r * (d + 1) ≤
      ∑ i, #(σ i) + ∑ i, acodim d (affineSpan ℝ (p '' (σ i : Set (Fin (N + 1))))) := by
    rw [← sum_add_distrib]
    calc r * (d + 1) = ∑ _i : Fin r, (d + 1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => dim_add_one_le_card_add_acodim p (σ i)
  have h3 : ∑ i, #(σ i) ≤ N + 1 := by
    rw [← card_biUnion fun i _ j _ hij => h.disjoint i j hij]
    simpa using card_le_univ (univ.biUnion σ)
  have h4 : d ≤ ∑ i, acodim d (affineSpan ℝ (p '' (σ i : Set (Fin (N + 1))))) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hN
    rw [Nat.succ_mul] at h2
    omega
  have h5 := hp r σ h.disjoint
  rw [← hA] at h5
  have hne : A ≠ ⊥ := fun h0 => AffineSubspace.notMem_bot ℝ _ b (h0 ▸ hbA)
  simp only [acodim, hne, ↓reduceIte] at h4 h5
  have h6 : Module.finrank ℝ A.direction = 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Nat.le_zero.1 ((Submodule.finrank_le _).trans (by simp))
    have h7 : Module.finrank ℝ A.direction ≤ d := (Submodule.finrank_le _).trans (by simp)
    omega
  have h8 := A.vsub_mem_direction hbA' hbA
  rw [Submodule.finrank_eq_zero.1 h6, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at h8
  exact h8

end TopComb
