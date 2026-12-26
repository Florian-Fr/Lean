module

public import TopComb.Laplacian.Simplex
public import TopComb.Laplacian.Hodge
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Spectral gaps of complexes without large missing faces

A *missing face* of a complex `S` is a set that is not a face, all of whose proper subsets are
faces. Let `S` be a complex on `N` vertices all of whose missing faces have at most `d + 1` vertices
(`MissingFacesLE S (d + 1)`), and let `μ_k` be the least eigenvalue of the Laplacian in degree `k`.
For a flag complex `d = 1`.

* `HasSpectralBound.succ`: **`(k - d + 1) μ_k ≥ (k + 1) μ_{k-1} - d N`**. For flag complexes this is
  the theorem of R. Aharoni, E. Berger, R. Meshulam, *Eigenvalues and homology of flag complexes and
  vector representations of graphs* (2005, arXiv:math/0312482), `k μ_k ≥ (k + 1) μ_{k-1} - N`. The
  general case is due to A. Lew, *Spectral gaps of simplicial complexes without large missing faces*
  (arXiv:1706.00358).
* `HasSpectralBound.choose`: `μ_k ≥ C(k + 1, d) μ_{d-1} - (C(k + 1, d) - 1) N`;
* `hZero_of_spectralBound`: if `μ_{d-1} > (1 - C(k + 1, d)⁻¹) N`, then `H̃_j(S; ℝ) = 0` for
  `d - 1 ≤ j ≤ k`;
* `hasSpectralBound_of_degree`: `μ_k ≥ (d + 1) (δ_k + k + 1) - d N`, where `δ_k` is the minimal
  degree of a face of dimension `k` (A. Lew, *Spectral gaps, missing faces and minimal degrees*,
  arXiv:1807.01551).

All statements are for the products of positive weights `a v` of the vertices, with `∑_v a v` in
place of `N`. As in the other files faces are counted by their number of vertices `n = k + 1`.

The proof is as follows. By `sqNorm_add_sqNorm` the quadratic form of the Laplacian is
`N ‖φ‖² - Q(φ)`, where `Q(φ)` is the sum of `(δφ)(t)²` over the nonfaces `t`. For the localizations
`φ_u(τ) = ± φ(τ ∪ u)` one has `∑_u Q(φ_u) = ∑_{t ∉ S} #{u ∈ t | t \ u ∉ S} (δφ)(t)²`
(`sum_nonfaceForm_localize`), and `t \ u` is a nonface for all `u ∈ t` outside of a missing face
contained in `t`.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} {S : Set (Finset α)}

/-- Every set that is not in `S` contains a set with at most `m` elements that is not in `S`. For a
complex `S` this says that the missing faces, the minimal nonfaces, have at most `m` vertices. -/
def MissingFacesLE (S : Set (Finset α)) (m : ℕ) : Prop := ∀ t ∉ S, ∃ f ⊆ t, f ∉ S ∧ #f ≤ m

/-- `MissingFacesLE S m` holds if and only if every minimal nonface has at most `m` elements. -/
theorem missingFacesLE_iff {m : ℕ} :
    MissingFacesLE S m ↔ ∀ f, f ∉ S → (∀ s ⊂ f, s ∈ S) → #f ≤ m := by
  constructor
  · intro h f hf hmin
    obtain ⟨s, hs, hsS, hsm⟩ := h f hf
    rcases hs.eq_or_ssubset with rfl | hss
    · exact hsm
    · exact absurd (hmin s hss) hsS
  · intro h t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro ht
      by_cases hmin : ∀ s ⊂ t, s ∈ S
      · exact ⟨t, subset_rfl, ht, h t ht hmin⟩
      · push Not at hmin
        obtain ⟨s, hs, hsS⟩ := hmin
        obtain ⟨f, hf, hfS, hfm⟩ := ih s hs hsS
        exact ⟨f, hf.trans hs.1, hfS, hfm⟩

theorem MissingFacesLE.mono {m m' : ℕ} (h : MissingFacesLE S m) (hm : m ≤ m') :
    MissingFacesLE S m' := fun t ht =>
  let ⟨f, h1, h2, h3⟩ := h t ht
  ⟨f, h1, h2, h3.trans hm⟩

variable [LinearOrder α] [Fintype α] {W : FaceWeight S} {a : α → ℝ} {n m : ℕ}

/-! ### Localizations -/

omit [Fintype α] in
/-- The localization `φ_u(τ) = ± φ(τ ∪ u)` of a cochain at a vertex `u`. -/
def localize (φ : Cochain W (n + 1)) (u : α) : Cochain W n :=
  Cochain.mk (fun τ => if u ∈ τ then 0 else sgn ℝ (insert u τ) u * φ (insert u τ)) fun τ hτ => by
    dsimp only
    split_ifs with hu
    · rfl
    · rw [φ.mem (insert u τ), mul_zero]
      rintro ⟨h1, h2⟩
      rw [Finset.card_insert_of_notMem hu] at h2
      exact hτ ⟨W.mem_of_subset h1 (Finset.subset_insert _ _), by omega⟩

omit [Fintype α] in
theorem localize_apply (φ : Cochain W (n + 1)) (u : α) (τ : Finset α) :
    localize φ u τ = if u ∈ τ then 0 else sgn ℝ (insert u τ) u * φ (insert u τ) := rfl

/-- `∑_u a(u) ‖φ_u‖² = (k + 1) ‖φ‖²` for a cochain of degree `k`. -/
theorem sum_sqNorm_localize (hW : W.IsProduct a) (φ : Cochain W (n + 1)) :
    ∑ u, a u * W.sqNorm (localize φ u) = (n + 1) * W.sqNorm φ := by
  have h1 : ∀ u, a u * W.sqNorm (localize φ u) =
      ∑ τ, if u ∈ τᶜ then (∏ v ∈ insert u τ, a v) * φ (insert u τ) ^ 2 else 0 := by
    intro u
    rw [sqNorm_eq_sum_prod hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [localize_apply]
    by_cases hu : u ∈ τ
    · simp [hu]
    · rw [ite_eq_right hu, ite_eq_left (Finset.mem_compl.2 hu), Finset.prod_insert hu, mul_pow,
        sgn_sq_real]
      ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← sum_sum_mem_eq (fun t _ => (∏ v ∈ t, a v) * φ t ^ 2), sqNorm_eq_sum_prod hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases ht : #t = n + 1
  · rw [ht]; push_cast; ring
  · rw [φ.apply_of_card_ne ht]; simp

omit [Fintype α] in
/-- On a nonface `τ` the coboundary of the localization at `u` is `± (δφ)(τ ∪ u)`. -/
theorem cobd_localize_sq (φ : Cochain W (n + 1)) (u : α) {τ : Finset α} (hτ : τ ∉ S) :
    cobd (localize φ u) τ ^ 2 = if u ∈ τ then 0 else cobd φ (insert u τ) ^ 2 := by
  by_cases hu : u ∈ τ
  · rw [ite_eq_left hu, sq_eq_zero_iff]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [localize_apply]
    by_cases huv : u = v
    · subst huv
      rw [Finset.insert_erase hu, φ.apply_of_notMem hτ]
      simp
    · rw [ite_eq_left (Finset.mem_erase.2 ⟨huv, hu⟩), mul_zero]
  · rw [ite_eq_right hu]
    have h1 : cobd φ (insert u τ) = ∑ v ∈ τ, sgn ℝ (insert u τ) v * φ ((insert u τ).erase v) := by
      rw [cobd, Finset.sum_insert hu, Finset.erase_insert hu, φ.apply_of_notMem hτ, mul_zero,
        zero_add]
    have h2 : cobd (localize φ u) τ = -(sgn ℝ (insert u τ) u) * cobd φ (insert u τ) := by
      rw [h1, cobd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huv : u ≠ v := fun h => hu (h ▸ hv)
      have h4 : (insert u τ).erase v = insert u (τ.erase v) := Finset.erase_insert_of_ne huv
      have h5 := SetChain.sgn_mul_sgn_erase ℝ (Finset.mem_insert_of_mem hv : v ∈ insert u τ)
        (Finset.mem_insert_self u τ) huv.symm
      rw [Finset.erase_insert hu, h4] at h5
      have h6 := SetChain.sgn_sq ℝ (insert u τ) v
      have h7 := SetChain.sgn_sq ℝ τ v
      rw [localize_apply, ite_eq_right fun h => hu (Finset.mem_of_mem_erase h), h4]
      linear_combination φ (insert u (τ.erase v)) * (sgn ℝ (insert u τ) v * sgn ℝ τ v * h5 -
        sgn ℝ τ v * sgn ℝ (insert u (τ.erase v)) u * h6 - sgn ℝ (insert u τ) u *
          sgn ℝ (insert u τ) v * h7)
    rw [h2, mul_pow, neg_sq, sgn_sq_real, one_mul]

open Classical in
/-- `∑_u a(u) Q(φ_u) = ∑_{t ∉ S} #{u ∈ t | t \ u ∉ S} a(t) (δφ)(t)²`. -/
theorem sum_nonfaceForm_localize (φ : Cochain W (n + 1)) :
    ∑ u, a u * nonfaceForm S a (localize φ u) =
      ∑ t, #(t.filter fun u => t.erase u ∉ S) * ((∏ v ∈ t, a v) * cobd φ t ^ 2) := by
  have h1 : ∀ u, a u * nonfaceForm S a (localize φ u) = ∑ τ, if u ∈ τᶜ then
      (if τ ∉ S then (∏ v ∈ insert u τ, a v) * cobd φ (insert u τ) ^ 2 else 0) else 0 := by
    intro u
    rw [nonfaceForm, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∉ S
    · rw [ite_eq_left hτ, ite_eq_left hτ, cobd_localize_sq φ u hτ]
      by_cases hu : u ∈ τ
      · simp [hu]
      · rw [ite_eq_right hu, ite_eq_left (Finset.mem_compl.2 hu), Finset.prod_insert hu]
        ring
    · rw [ite_eq_right hτ, ite_eq_right hτ, mul_zero, ite_self]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 := sum_sum_mem_eq (fun t u => if t.erase u ∉ S then
    (∏ v ∈ t, a v) * cobd φ t ^ 2 else 0)
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.erase_insert (Finset.mem_compl.1 hu)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The key inequality `(k - d + 1) Q(φ) ≤ ∑_u a(u) Q(φ_u)` for a complex whose missing faces have
at most `m = d + 1` vertices and a cochain of degree `k = n`. -/
theorem mul_nonfaceForm_le (hS : MissingFacesLE S m) (ha : ∀ v, 0 ≤ a v)
    (φ : Cochain W (n + 1)) :
    ((n : ℝ) + 2 - m) * nonfaceForm S a φ ≤ ∑ u, a u * nonfaceForm S a (localize φ u) := by
  classical
  rw [sum_nonfaceForm_localize, nonfaceForm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have h0 : 0 ≤ (∏ v ∈ t, a v) * cobd φ t ^ 2 :=
    mul_nonneg (Finset.prod_nonneg fun v _ => ha v) (sq_nonneg _)
  by_cases ht : t ∉ S
  · rw [ite_eq_left ht]
    by_cases hc : #t = n + 1 + 1
    · refine mul_le_mul_of_nonneg_right ?_ h0
      obtain ⟨f, hft, hf, hfm⟩ := hS t ht
      have h1 : t \ f ⊆ t.filter fun u => t.erase u ∉ S := by
        intro u hu
        obtain ⟨hut, huf⟩ := Finset.mem_sdiff.1 hu
        exact Finset.mem_filter.2 ⟨hut, fun h => hf (W.mem_of_subset h
          (Finset.subset_erase.2 ⟨hft, huf⟩))⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_sdiff_of_subset hft] at h2
      have h3 : n + 2 ≤ #(t.filter fun u => t.erase u ∉ S) + m := by omega
      have h4 : ((n + 2 : ℕ) : ℝ) ≤ ((#(t.filter fun u => t.erase u ∉ S) + m : ℕ) : ℝ) :=
        Nat.cast_le.2 h3
      push_cast at h4
      linarith
    · rw [Cochain.cobd_eq_zero_of_card_ne φ hc]
      simp
  · rw [ite_eq_right ht, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h0

/-! ### The inequality between the spectral gaps -/

/-- The inequality between the spectral gaps in consecutive degrees, for the quadratic forms. -/
theorem quadratic_bound_succ (hW : W.IsProduct a) (hS : MissingFacesLE S m) {μ : ℝ}
    (h : HasSpectralBound W n μ) (φ : Cochain W (n + 1)) :
    (((n : ℝ) + 1) * μ - (m - 1) * ∑ v, a v) * W.sqNorm φ ≤
      ((n : ℝ) + 2 - m) * (W.sqNorm (W.adj φ) + W.sqNorm (cobd φ)) := by
  have h1 := mul_nonfaceForm_le hS hW.nonneg φ
  have h2 : ∑ u, a u * (μ * W.sqNorm (localize φ u)) ≤
      ∑ u, a u * ((∑ v, a v) * W.sqNorm (localize φ u) - nonfaceForm S a (localize φ u)) :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
      rw [← sqNorm_add_sqNorm hW]
      exact hasSpectralBound_iff.1 h (localize φ u)) (hW.nonneg u)
  have h3 := sum_sqNorm_localize hW φ
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (a _), ← Finset.mul_sum, h3] at h2
  rw [sqNorm_add_sqNorm hW]
  linarith

/-- **Theorem of Aharoni, Berger and Meshulam, and of Lew.** Let the missing faces of `S` have at
most `d + 1` vertices, and let `A = ∑_v a v` (the number of vertices for the weight `1`). If all
eigenvalues of the Laplacian in degree `k - 1` are at least `μ`, then every eigenvalue `ν` of the
Laplacian in degree `k` satisfies `(k - d + 1) ν ≥ (k + 1) μ - d A`. (The faces of dimension `k`
have `k + 1` vertices.) For flag complexes, `d = 1`, this is Theorem 1.1 of arXiv:math/0312482. -/
theorem HasSpectralBound.succ {k d : ℕ} (hW : W.IsProduct a) (hS : MissingFacesLE S (d + 1))
    {μ : ℝ} (h : HasSpectralBound W k μ) {ν : ℝ}
    (hν : End.HasEigenvalue (laplacian W (k + 1)) ν) :
    (k + 1) * μ - d * ∑ v, a v ≤ (k - d + 1) * ν := by
  obtain ⟨φ, hφ⟩ := hν.exists_hasEigenvector
  have h1 := quadratic_bound_succ hW hS h φ
  have h2 := inner_laplacian_self φ
  rw [hφ.apply_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq, Cochain.norm_sq_eq,
    conj_trivial] at h2
  have h3 : 0 < W.sqNorm φ := by
    rw [← Cochain.norm_sq_eq]; have := norm_pos_iff.2 hφ.2; positivity
  rw [← h2] at h1
  push_cast at h1
  refine le_of_mul_le_mul_right ?_ h3
  linarith

/-- Iteration of the inequality: if all eigenvalues of the Laplacian in degree `d - 1` are at least
`μ`, then those in degree `k ≥ d - 1` are at least `C(k + 1, d) μ - (C(k + 1, d) - 1) A`. Here
`n = k + 1`. -/
theorem HasSpectralBound.choose {d : ℕ} (hW : W.IsProduct a) (hS : MissingFacesLE S (d + 1))
    {μ : ℝ} (h : HasSpectralBound W d μ) {n : ℕ} (hn : d ≤ n) :
    HasSpectralBound W n (n.choose d * μ - (n.choose d - 1) * ∑ v, a v) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    intro ν hν
    have h1 := ih.succ hW hS hν
    have h2 := Nat.choose_mul_succ_eq n d
    have h3 : ((n.choose d : ℝ)) * (n + 1) = (n + 1).choose d * (n - d + 1) := by
      have h4 : n + 1 - d = (n - d) + 1 := by omega
      rw [h4] at h2
      have h5 := congrArg (Nat.cast : ℕ → ℝ) h2
      push_cast [Nat.cast_sub hn] at h5
      exact h5
    have h6 : (0 : ℝ) < n - d + 1 := by
      have : (d : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    refine le_of_mul_le_mul_left ?_ h6
    refine le_trans (le_of_eq ?_) h1
    linear_combination (∑ v, a v - μ) * h3

/-- **Vanishing of cohomology for complexes without large missing faces** (A. Lew,
arXiv:1706.00358): let the missing faces of `S` have at most `d + 1` vertices and suppose that all
eigenvalues of the Laplacian in degree `d - 1` are at least `μ > (1 - C(k + 1, d)⁻¹) A`, where
`A = ∑_v a v` is the number of vertices for the weight `1`. Then `H̃_j(S; ℝ) = 0` for
`d - 1 ≤ j ≤ k`. -/
theorem hZero_of_spectralBound {d k j : ℕ} (hW : W.IsProduct a) (hS : MissingFacesLE S (d + 1))
    {μ : ℝ} (h : HasSpectralBound W d μ)
    (hμ : (1 - ((k + 1).choose d : ℝ)⁻¹) * ∑ v, a v < μ) (hj : d ≤ j + 1) (hjk : j ≤ k) :
    HZero ℝ S j := by
  refine HasSpectralBound.hZero ?_ (h.choose hW hS hj)
  have hA : 0 ≤ ∑ v, a v := Finset.sum_nonneg fun v _ => hW.nonneg v
  have h1 : (0 : ℝ) < (j + 1).choose d := Nat.cast_pos.2 (Nat.choose_pos hj)
  have h2 : ((j + 1).choose d : ℝ) ≤ (k + 1).choose d :=
    Nat.cast_le.2 (Nat.choose_le_choose d (by omega))
  have h3 := inv_anti₀ h1 h2
  have h4 : (1 - ((j + 1).choose d : ℝ)⁻¹) * ∑ v, a v < μ :=
    (mul_le_mul_of_nonneg_right (by linarith) hA).trans_lt hμ
  have h5 := mul_lt_mul_of_pos_left h4 h1
  have h6 : ((j + 1).choose d : ℝ) * ((j + 1).choose d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  linear_combination h5 + (∑ v, a v) * h6

/-! ### Minimal degrees -/

open Classical in
/-- The coboundary on nonfaces is bounded by the number of vertices of the missing faces. -/
theorem nonfaceForm_le (hS : MissingFacesLE S m) (hW : W.IsProduct a) (φ : Cochain W n) :
    nonfaceForm S a φ ≤
      m * ∑ s, W s * φ s ^ 2 * ∑ v ∈ sᶜ.filter (fun v => insert v s ∉ S), a v := by
  have h1 : nonfaceForm S a φ ≤ ∑ t, ∑ v ∈ t, if t ∉ S then
      m * ((∏ v ∈ t, a v) * φ (t.erase v) ^ 2) else 0 := by
    rw [nonfaceForm, Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : t ∉ S
    · simp only [ite_eq_left ht]
      obtain ⟨f, hft, hf, hfm⟩ := hS t ht
      have h2 : cobd φ t = ∑ v ∈ f, sgn ℝ t v * φ (t.erase v) := by
        refine (Finset.sum_subset hft fun v _ hvf => ?_).symm
        rw [φ.apply_of_notMem fun h => hf (W.mem_of_subset h (Finset.subset_erase.2 ⟨hft, hvf⟩)),
          mul_zero]
      have h3 : cobd φ t ^ 2 ≤ m * ∑ v ∈ t, φ (t.erase v) ^ 2 := by
        rw [h2]
        calc (∑ v ∈ f, sgn ℝ t v * φ (t.erase v)) ^ 2
            ≤ #f * ∑ v ∈ f, (sgn ℝ t v * φ (t.erase v)) ^ 2 := sq_sum_le_card_mul_sum_sq
          _ = #f * ∑ v ∈ f, φ (t.erase v) ^ 2 := by simp only [mul_pow, sgn_sq_real, one_mul]
          _ ≤ m * ∑ v ∈ t, φ (t.erase v) ^ 2 :=
              mul_le_mul (Nat.cast_le.2 hfm) (Finset.sum_le_sum_of_subset_of_nonneg hft
                fun v _ _ => sq_nonneg _) (Finset.sum_nonneg fun v _ => sq_nonneg _)
                (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun v _ => hW.nonneg v)).trans
        (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    · simp only [ite_eq_right ht, Finset.sum_const_zero, le_refl]
  refine h1.trans (le_of_eq ?_)
  rw [sum_sum_mem_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases h : insert v s ∉ S
  · rw [ite_eq_left h, ite_eq_left h, Finset.erase_insert (Finset.mem_compl.1 hv),
      Finset.prod_insert (Finset.mem_compl.1 hv)]
    by_cases hs : s ∈ S
    · rw [hW.eq_prod s hs]; ring
    · rw [φ.apply_of_notMem hs]; simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- **Spectral gaps and minimal degrees** (A. Lew, arXiv:1807.01551): let the missing faces of `S`
have at most `d + 1` vertices, and let every face with `n = k + 1` vertices lie in at least `δ`
faces with one more vertex. Then all eigenvalues of the Laplacian in degree `k` are at least
`(d + 1) (δ + k + 1) - d N`, where `N` is the number of elements of `α`. -/
theorem hasSpectralBound_of_degree {d δ : ℕ} (hW : W.IsProduct fun _ => 1)
    (hS : MissingFacesLE S (d + 1))
    (hδ : ∀ s ∈ S, #s = n → ∃ B : Finset α, δ ≤ #B ∧ ∀ v ∈ B, v ∉ s ∧ insert v s ∈ S) :
    HasSpectralBound W n ((d + 1) * (δ + n) - d * Fintype.card α) := by
  classical
  refine hasSpectralBound_iff.2 fun φ => ?_
  have h1 := nonfaceForm_le hS hW φ
  rw [sqNorm_add_sqNorm hW]
  have h2 : ∑ s, W s * φ s ^ 2 * ∑ v ∈ sᶜ.filter (fun v => insert v s ∉ S), (1 : ℝ) ≤
      ((Fintype.card α : ℝ) - n - δ) * W.sqNorm φ := by
    rw [FaceWeight.sqNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s ∈ S ∧ #s = n
    · rw [mul_comm ((Fintype.card α : ℝ) - n - δ)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (W.nonneg s) (sq_nonneg _))
      obtain ⟨B, hB, hBs⟩ := hδ s hs.1 hs.2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : Disjoint (sᶜ.filter (fun v => insert v s ∉ S)) B :=
        Finset.disjoint_left.2 fun v hv hvB => (Finset.mem_filter.1 hv).2 (hBs v hvB).2
      have h4 : sᶜ.filter (fun v => insert v s ∉ S) ∪ B ⊆ sᶜ :=
        Finset.union_subset (Finset.filter_subset _ _) fun v hv => Finset.mem_compl.2 (hBs v hv).1
      have h5 := Finset.card_le_card h4
      rw [Finset.card_union_of_disjoint h3, Finset.card_compl, hs.2] at h5
      have h6 : #s ≤ Fintype.card α := Finset.card_le_univ s
      have h7 : #(sᶜ.filter (fun v => insert v s ∉ S)) + δ + n ≤ Fintype.card α := by omega
      have h8 := (Nat.cast_le (α := ℝ)).2 h7
      push_cast at h8
      linarith
    · rw [φ.mem s hs]; simp
  have h3 : (∑ _v : α, (1 : ℝ)) = Fintype.card α := by simp
  have h4 : ((d + 1 : ℕ) : ℝ) *
      ∑ s, W s * φ s ^ 2 * ∑ v ∈ sᶜ.filter (fun v => insert v s ∉ S), (1 : ℝ) ≤
        ((d + 1 : ℕ) : ℝ) * (((Fintype.card α : ℝ) - n - δ) * W.sqNorm φ) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  rw [h3]
  push_cast at h1 h4
  linarith

end TopComb.Laplacian
