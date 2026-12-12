module

public import SkeletonBarycenters.Simplex
public import TopComb.Barycenter.Dobbins
public import TopComb.Polytope.Product

@[expose] public section

/-!
# Inhomogeneous skeleta: Theorems 1.1, 2.1, 2.2 and Proposition 2.3

* `theorem_2_1`: Dobbins' theorem (arXiv:1809.01613, Theorem 2.1), from the library's
  `TopComb.Polytope.exists_sum_mem_skeleton_eq`;
* `theorem_2_2`: `𝒫(d; k, …, k, k+1, …, k+1)` with `n − r` entries `k` and `r` entries `k + 1`,
  for `d = nk + r`, `0 ≤ r < n`. The proof is the paper's: Dobbins' theorem for `P × Δ^{n−r}`
  and the counting form of Lemma 2.4 (`lemma_2_4_card`);
* `theorem_1_1`: Theorem 1.1, the case `p = 0` of Theorem 2.2;
* `proposition_2_3_a`, `proposition_2_3_b`: Proposition 2.3, with the witnesses `Δ^d` and
  `Δ^{nk} × Δ^r`.
-/

noncomputable section

open Finset TopComb TopComb.Polytope

namespace SkeletonBarycenters

/-- **Theorem 2.1** of arXiv:1809.01613 (Dobbins, arXiv:1312.4411, Theorem 1, cited): if
`P ⊂ ℝ^{nk}` is a polytope with `0 ∈ P`, there are `x₁, …, xₙ ∈ P^{(k)}` with
`x₁ + ⋯ + xₙ = 0`. -/
theorem theorem_2_1 {n k : ℕ} {P : Set (Fin (n * k) → ℝ)} (hP : Convex.IsPolytope P)
    (h0 : 0 ∈ P) : ∃ x : Fin n → Fin (n * k) → ℝ, (∀ i, x i ∈ skeleton P k) ∧ ∑ i, x i = 0 := by
  have hd : Convex.affineDim P ≤ n * k := by
    rw [Convex.affineDim_def]
    exact (Submodule.finrank_le _).trans (by simp)
  obtain ⟨x, hx, hsum⟩ := exists_sum_mem_skeleton_eq hP hd h0
  exact ⟨x, hx, by rw [hsum, smul_zero]⟩

/-- A permutation of `Fin n` that moves `m ≤ #G` indices of `G` to the first `m` places. -/
theorem exists_perm_forall_lt_mem {n m : ℕ} (G : Finset (Fin n)) (hm : m ≤ #G) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (i : ℕ) < m → σ i ∈ G := by
  obtain ⟨T, hTG, hT⟩ := Finset.exists_subset_card_eq hm
  have hmn : m ≤ n := hm.trans ((card_le_univ G).trans (by simp))
  have hcard : Fintype.card {i : Fin n // (i : ℕ) < m} = Fintype.card {i : Fin n // i ∈ T} := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, Fintype.card_coe, hT]
    omega
  let e : {i : Fin n // (i : ℕ) < m} ≃ {i : Fin n // i ∈ T} := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, fun i hi => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact hTG (e ⟨i, hi⟩).2

/-- The tuple `(k, …, k, k+1, …, k+1)` with `n − r` entries `k` and `r` entries `k + 1`. -/
def inhomTuple (n k r : ℕ) : Fin n → ℕ := fun i => if (i : ℕ) < n - r then k else k + 1

/-- **Theorem 2.2** of arXiv:1809.01613: for `d = nk + r` with `0 ≤ r < n`, the statement
`𝒫(d; k, …, k, k+1, …, k+1)`, with `n − r` entries `k` and `r` entries `k + 1`, holds. -/
theorem theorem_2_2 {n k r : ℕ} (hr : r < n) : BarycenterProp (n * k + r) (inhomTuple n k r) := by
  classical
  intro E _ _ _ P hP hdim p hp
  set s := n - r with hs
  have hs1 : 1 ≤ s := by omega
  have hsn : s ≤ n := by omega
  have hn : n ≠ 0 := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hΔ := isPolytope_simplex s
  -- Dobbins' theorem for `Q = P × Δ^s` and the target point `(p, lemma24Point n s)`.
  have hQ : Convex.IsPolytope (P ×ˢ Simplex s) := isPolytope_prod hP hΔ
  have hQdim : Convex.affineDim (P ×ˢ Simplex s) ≤ n * (k + 1) := by
    rw [affineDim_prod ⟨p, hp⟩ ⟨_, ctr_mem s⟩, affineDim_simplex]
    rw [mul_add, mul_one]
    omega
  have hq : (p, lemma24Point n s) ∈ P ×ˢ Simplex s := ⟨hp, lemma24Point_mem hs1 hsn⟩
  obtain ⟨y, hy, hysum⟩ := exists_sum_mem_skeleton_eq hQ hQdim hq
  have hyQ : ∀ i, y i ∈ P ×ˢ Simplex s := fun i => skeleton_subset _ _ (hy i)
  have hdims : ∀ i, Convex.affineDim (Convex.minimalFace P (y i).1) +
      Convex.affineDim (Convex.minimalFace (Simplex s) (y i).2) ≤ k + 1 := fun i =>
    (mem_skeleton_prod_iff hP hΔ (hyQ i).1 (hyQ i).2).1 (by simpa only [Prod.mk.eta] using hy i)
  have hsum1 : ∑ i, (y i).1 = n • p := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hysum
  have hbar2 : (n : ℝ)⁻¹ • ∑ i, (y i).2 = lemma24Point n s := by
    have hsum2 : ∑ i, (y i).2 = n • lemma24Point n s := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hysum
    rw [hsum2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  -- If the first component is not in `P^{(k)}`, the second one is a vertex of `Δ^s`.
  have hB : ({i | (y i).1 ∉ skeleton P k} : Finset (Fin n)) ⊆
      ({i | ∃ j, (y i).2 = Pi.single j 1} : Finset (Fin n)) := by
    intro i hi
    have h1 : ¬ Convex.affineDim (Convex.minimalFace P (y i).1) ≤ k := fun h =>
      (mem_filter.1 hi).2 ((mem_skeleton_iff hP (hyQ i).1).2 h)
    have h2 : Convex.affineDim (Convex.minimalFace (Simplex s) (y i).2) ≤ 0 := by
      have := hdims i
      omega
    exact mem_filter.2 ⟨mem_univ _,
      mem_skeleton_zero_simplex_iff.1 ((mem_skeleton_iff hΔ (hyQ i).2).2 h2)⟩
  have hBcard := (card_le_card hB).trans (lemma_2_4_card hsn _ (fun i => (hyQ i).2) hbar2)
  have hG : n - r ≤ #({i | (y i).1 ∈ skeleton P k} : Finset (Fin n)) := by
    have := card_filter_add_card_filter_not (s := univ)
      (fun i : Fin n => (y i).1 ∈ skeleton P k)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  -- Reorder so that the points of `P^{(k)}` come first.
  obtain ⟨σ, hσ⟩ := exists_perm_forall_lt_mem _ hG
  refine ⟨fun i => (y (σ i)).1, fun i => ?_, ?_⟩
  · unfold inhomTuple
    split_ifs with hi
    · exact (mem_filter.1 (hσ i hi)).2
    · exact (mem_skeleton_iff hP (hyQ _).1).2 (by have := hdims (σ i); omega)
  · rw [Equiv.sum_comp σ (fun i => (y i).1), hsum1, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn', one_smul]

/-- **Theorem 1.1** of arXiv:1809.01613: let `P` be a `d`-polytope with `0 ∈ P`, `n ≥ 2`, and
`d = nk + r` with `0 ≤ r < n`. Then there are `x₁, …, x_{n−r}` in `k`-faces and
`x_{n−r+1}, …, xₙ` in `(k+1)`-faces of `P` with `x₁ + ⋯ + xₙ = 0`. -/
theorem theorem_1_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) {d n k r : ℕ} (hdim : Convex.affineDim P = d)
    (h0 : (0 : E) ∈ P) (hn : 2 ≤ n) (hr : r < n) (hd : d = n * k + r) :
    ∃ x : Fin n → E, (∀ i : Fin n, (i : ℕ) < n - r → x i ∈ skeleton P k) ∧
      (∀ i : Fin n, n - r ≤ (i : ℕ) → x i ∈ skeleton P (k + 1)) ∧ ∑ i, x i = 0 := by
  obtain ⟨x, hx, hbar⟩ := theorem_2_2 (k := k) hr E P hP (by omega) 0 h0
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  refine ⟨x, fun i hi => by simpa [inhomTuple, hi] using hx i,
    fun i hi => by simpa [inhomTuple, not_lt.2 hi] using hx i, ?_⟩
  exact (smul_eq_zero.1 hbar).resolve_left hn'

/-- **Proposition 2.3(a)** of arXiv:1809.01613: for `d ≥ nk`, the statement
`𝒫(d; k−1, d, …, d)` is false. The witness is `Δ^d` with its barycenter. -/
theorem proposition_2_3_a {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : n * k ≤ d) :
    ¬ BarycenterProp d (fun i : Fin n => if (i : ℕ) = 0 then k - 1 else d) := by
  intro h
  obtain ⟨x, hx, hbar⟩ := h (Fin (d + 1) → ℝ) (Simplex d) (isPolytope_simplex d)
    (affineDim_simplex d).le (ctr d) (ctr_mem d)
  have hxs : ∀ i, x i ∈ Simplex d := fun i => skeleton_subset _ _ (hx i)
  have h0 := hx ⟨0, hn⟩
  simp only [↓reduceIte] at h0
  have h1 := (mem_skeleton_simplex_iff (hxs _)).1 h0
  have h2 := le_card_supp_of_barycenter_ctr hd x hxs hbar ⟨0, hn⟩
  omega

/-- **Proposition 2.3(b)** of arXiv:1809.01613: for `d = nk + r` with `1 ≤ r ≤ n − 1`, the
statement `𝒫(d; k, …, k, d, …, d)`, with `n − r + 1` entries `k` and `r − 1` entries `d`, is
false. The witness is `Δ^{nk} × Δ^r` with the point `(ctr (nk), lemma24Point n r)`. -/
theorem proposition_2_3_b {n k r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    ¬ BarycenterProp (n * k + r)
      (fun i : Fin n => if (i : ℕ) < n - r + 1 then k else n * k + r) := by
  classical
  intro h
  have hΔ₁ := isPolytope_simplex (n * k)
  have hΔ₂ := isPolytope_simplex r
  have hP := isPolytope_prod hΔ₁ hΔ₂
  have hdim : Convex.affineDim (Simplex (n * k) ×ˢ Simplex r) ≤ n * k + r := by
    rw [affineDim_prod ⟨_, ctr_mem _⟩ ⟨_, ctr_mem _⟩, affineDim_simplex, affineDim_simplex]
  obtain ⟨x, hx, hbar⟩ := h _ _ hP hdim (ctr (n * k), lemma24Point n r)
    ⟨ctr_mem _, lemma24Point_mem hr hrn.le⟩
  have hxP : ∀ i, x i ∈ Simplex (n * k) ×ˢ Simplex r := fun i => skeleton_subset _ _ (hx i)
  have hbar1 : (n : ℝ)⁻¹ • ∑ i, (x i).1 = ctr (n * k) := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hbar
  have hbar2 : (n : ℝ)⁻¹ • ∑ i, (x i).2 = lemma24Point n r := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hbar
  -- The first `n − r + 1` second components are vertices of `Δ^r`.
  have hV : ({i | (i : ℕ) < n - r + 1} : Finset (Fin n)) ⊆
      ({i | ∃ j, (x i).2 = Pi.single j 1} : Finset (Fin n)) := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    have hsk := hx i
    simp only [hi', ↓reduceIte] at hsk
    have hd := (mem_skeleton_prod_iff hΔ₁ hΔ₂ (hxP i).1 (hxP i).2).1
      (by simpa only [Prod.mk.eta] using hsk)
    have hc := le_card_supp_of_barycenter_ctr le_rfl (fun i => (x i).1) (fun i => (hxP i).1)
      hbar1 i
    have hm := affineDim_minimalFace_simplex (hxP i).1
    have h0 : Convex.affineDim (Convex.minimalFace (Simplex r) (x i).2) ≤ 0 := by
      omega
    exact mem_filter.2 ⟨mem_univ _,
      mem_skeleton_zero_simplex_iff.1 ((mem_skeleton_iff hΔ₂ (hxP i).2).2 h0)⟩
  have h1 := card_le_card hV
  rw [Fin.card_filter_val_lt] at h1
  have h2 := lemma_2_4_card hrn.le _ (fun i => (hxP i).2) hbar2
  omega

end SkeletonBarycenters
