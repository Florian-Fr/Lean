module

public import TopComb.Laplacian.MissingFaces
public import TopComb.Laplacian.WeightedGraph
public import TopComb.Leray.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Weighted links and the localization of cochains

Let `W` be a positive weight on the faces of a finite complex `S`. The *link graph* of a face `σ`
is the weighted graph `linkWeight W σ` on the vertices, in which `u`, `v` have the weight
`W (σ ∪ {u, v})`. The weight is *balanced* on the faces with `n` vertices if
`W s = ∑_{v ∉ s} W (s ∪ {v})` for these faces (`IsBalanced W n`). Any positive weights on the facets
of a pure complex extend to a weight on all faces that is balanced below the top dimension
(`topWeight`, `isBalanced_topWeight`):
`W s = (N - |s|)! ∑_{t ⊇ s, |t| = N} w₀ t`, where the facets have `N` vertices.

A cochain `φ` on the faces with `k + 1` vertices has the localizations `φ_σ(v) = ± φ(σ ∪ {v})`, for
the faces `σ` with `k` vertices. Then

* `sum_energy_localize`: `∑_σ energy(φ_σ) = k ‖φ‖² + ‖δ φ‖²`;
* `sum_normSq_localize`: `∑_σ ‖φ_σ‖² = (k + 1) ‖φ‖²`;
* `sum_mean_localize`: `∑_σ (∑_v deg v φ_σ(v))² / ∑_v deg v = ‖δ* φ‖²`

for balanced weights. These are the identities of Garland's method.

## References

* H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic groups*,
  Ann. of Math. 97 (1973).
* I. Oppenheim, *Local spectral expansion approach to high dimensional expanders part I: Descent of
  spectral gaps* (arXiv:1709.04431), for the balanced weights.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-- The weighted link graph of `σ`: the pair `u`, `v` of distinct vertices outside `σ` has the
weight `W (σ ∪ {u, v})`. -/
def linkWeight (W : FaceWeight S) (σ : Finset α) (u v : α) : ℝ :=
  if u ≠ v ∧ u ∉ σ ∧ v ∉ σ then W (insert u (insert v σ)) else 0

theorem linkWeight_nonneg (W : FaceWeight S) (σ : Finset α) (u v : α) :
    0 ≤ linkWeight W σ u v := by
  rw [linkWeight]; split_ifs
  · exact W.nonneg _
  · exact le_rfl

theorem linkWeight_comm (W : FaceWeight S) (σ : Finset α) (u v : α) :
    linkWeight W σ u v = linkWeight W σ v u := by
  simp only [linkWeight, ne_comm (a := u), Finset.insert_comm u, and_comm (a := u ∉ σ)]

/-- Two vertices have positive weight in the weighted link graph if and only if they are adjacent
in the link graph. -/
theorem linkWeight_ne_zero_iff {W : FaceWeight S} {σ : Finset α} {u v : α} :
    linkWeight W σ u v ≠ 0 ↔ (linkGraph S σ).Adj u v := by
  rw [linkWeight]
  simp only [linkGraph, ne_eq, ite_eq_right_iff, Classical.not_imp, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => W.ne_zero_iff

variable [Fintype α]

/-- The sum of the weights of the faces that contain `s` and have one more vertex. -/
def upDegree (W : FaceWeight S) (s : Finset α) : ℝ := ∑ v ∈ sᶜ, W (insert v s)

/-- The weight is balanced on the faces with `n` vertices: the weight of such a face is the sum of
the weights of the faces that contain it and have one more vertex. -/
def IsBalanced (W : FaceWeight S) (n : ℕ) : Prop := ∀ s ∈ S, #s = n → upDegree W s = W s

theorem IsBalanced.upDegree_eq {W : FaceWeight S} {n : ℕ} (h : IsBalanced W n) {s : Finset α}
    (hs : #s = n) : upDegree W s = W s := by
  by_cases h1 : s ∈ S
  · exact h s h1 hs
  · rw [W.eq_zero h1]
    exact Finset.sum_eq_zero fun v _ => W.eq_zero fun h2 =>
      h1 (W.mem_of_subset h2 (Finset.subset_insert _ _))

theorem deg_linkWeight (W : FaceWeight S) (σ : Finset α) (v : α) :
    WeightedGraph.deg (linkWeight W σ) v = if v ∈ σ then 0 else upDegree W (insert v σ) := by
  by_cases hv : v ∈ σ
  · rw [ite_eq_left hv]
    exact Finset.sum_eq_zero fun u _ => by simp [linkWeight, hv]
  · rw [ite_eq_right hv, upDegree, WeightedGraph.deg, ← Finset.sum_filter_add_sum_filter_not univ
      (· ∈ (insert v σ)ᶜ), Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun u hu => show linkWeight W σ v u = W (insert u (insert v σ)) by
      have h1 := Finset.mem_compl.1 hu
      rw [Finset.mem_insert, not_or] at h1
      rw [linkWeight, ite_eq_left ⟨Ne.symm h1.1, hv, h1.2⟩, Finset.insert_comm]]
    refine add_eq_left.2 (Finset.sum_eq_zero fun u hu => ?_)
    rw [linkWeight, ite_eq_right]
    rintro ⟨h1, -, h2⟩
    exact (Finset.mem_filter.1 hu).2 (Finset.mem_compl.2 (by
      rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm h1, h2⟩))

/-! ### Sums over flags of two vertices -/

omit [LinearOrder α] in
/-- Sums over a set and two of its elements, reorganized by removing the two elements. -/
theorem sum_sum_erase_eq [DecidableEq α] (F : Finset α → α → α → ℝ) :
    ∑ t, ∑ u ∈ t, ∑ v ∈ t.erase u, F ((t.erase u).erase v) v u =
      ∑ σ : Finset α, ∑ v ∈ σᶜ, ∑ u ∈ (insert v σ)ᶜ, F σ v u := by
  rw [sum_sum_mem_eq (fun t u => ∑ v ∈ t.erase u, F ((t.erase u).erase v) v u)]
  have h1 : ∀ s : Finset α, ∑ u ∈ sᶜ, ∑ v ∈ (insert u s).erase u,
      F (((insert u s).erase u).erase v) v u = ∑ v ∈ s, ∑ u ∈ sᶜ, F (s.erase v) v u := by
    intro s
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.erase_insert (Finset.mem_compl.1 hu)]
  simp_rw [h1]
  rw [sum_sum_mem_eq (fun s v => ∑ u ∈ sᶜ, F (s.erase v) v u)]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.erase_insert (Finset.mem_compl.1 hv)]

omit [LinearOrder α] [Fintype α] in
/-- `∑_{u ≠ v} (a u + a v)² = 2 (|t| - 2) ∑ a² + 2 (∑ a)²`. -/
theorem sum_sum_erase_add_sq [DecidableEq α] (t : Finset α) (a : α → ℝ) :
    ∑ u ∈ t, ∑ v ∈ t.erase u, (a v + a u) ^ 2 =
      2 * ((#t : ℝ) - 2) * ∑ x ∈ t, a x ^ 2 + 2 * (∑ x ∈ t, a x) ^ 2 := by
  have h1 : ∀ u ∈ t, ∑ v ∈ t.erase u, (a v + a u) ^ 2 =
      (∑ v ∈ t, a v ^ 2) + 2 * a u * (∑ v ∈ t, a v) + #t * a u ^ 2 - 4 * a u ^ 2 := by
    intro u hu
    rw [Finset.sum_erase_eq_sub hu]
    have e : ∀ v, (a v + a u) ^ 2 = a v ^ 2 + (2 * a u) * a v + a u ^ 2 := fun v => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The energy of a function on the link graph, as a sum over the vertices outside of `σ`. -/
theorem energy_linkWeight (W : FaceWeight S) (σ : Finset α) (f : α → ℝ) :
    WeightedGraph.energy (linkWeight W σ) f =
      (∑ v ∈ σᶜ, ∑ u ∈ (insert v σ)ᶜ, W (insert u (insert v σ)) * (f v - f u) ^ 2) / 2 := by
  rw [WeightedGraph.energy]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ σᶜ)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (insert v σ)ᶜ)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have h1 := Finset.mem_compl.1 hu
      rw [Finset.mem_insert, not_or] at h1
      rw [linkWeight, ite_eq_left ⟨Ne.symm h1.1, Finset.mem_compl.1 hv, h1.2⟩, Finset.insert_comm]
    · intro u _ hu
      rw [linkWeight, ite_eq_right, zero_mul]
      rintro ⟨h1, -, h2⟩
      exact hu (Finset.mem_compl.2 (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm h1, h2⟩))
  · intro v _ hv
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [linkWeight, ite_eq_right, zero_mul]
    rintro ⟨-, h1, -⟩
    exact hv (Finset.mem_compl.2 h1)

/-- `∑_v deg v g(v)` for the link graph, as a sum over the vertices outside of `σ`. -/
theorem sum_deg_linkWeight (W : FaceWeight S) (σ : Finset α) (g : α → ℝ) :
    ∑ v, WeightedGraph.deg (linkWeight W σ) v * g v =
      ∑ v ∈ σᶜ, upDegree W (insert v σ) * g v := by
  rw [← Finset.sum_subset (Finset.subset_univ σᶜ)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [deg_linkWeight, ite_eq_right (Finset.mem_compl.1 hv)]
  · intro v _ hv
    rw [Finset.mem_compl, not_not] at hv
    rw [deg_linkWeight, ite_eq_left hv, zero_mul]

/-! ### The identities of Garland's method -/

variable {W : FaceWeight S} {k : ℕ}

omit [Fintype α] in
theorem localize_eq_zero (φ : Cochain W (k + 1)) {σ : Finset α} (hσ : ¬ (σ ∈ S ∧ #σ = k)) (v : α) :
    localize φ v σ = 0 := by
  by_cases h : σ ∈ S
  · exact (localize φ v).apply_of_card_ne fun h1 => hσ ⟨h, h1⟩
  · exact (localize φ v).apply_of_notMem h

omit [Fintype α] in
/-- An identity of signs. -/
private theorem localize_sub_sq (φ : Cochain W (k + 1)) {t : Finset α} {u v : α} (hu : u ∈ t)
    (hv : v ∈ t.erase u) :
    (localize φ v ((t.erase u).erase v) - localize φ u ((t.erase u).erase v)) ^ 2 =
      (sgn ℝ t v * φ (t.erase v) + sgn ℝ t u * φ (t.erase u)) ^ 2 := by
  obtain ⟨hvu, hvt⟩ := Finset.mem_erase.1 hv
  have h1 : insert u ((t.erase u).erase v) = t.erase v := by
    rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hvu, hu⟩)]
  have h2 : insert v ((t.erase u).erase v) = t.erase u := Finset.insert_erase hv
  rw [localize_apply, localize_apply, ite_eq_right (by simp), ite_eq_right (by simp), h1, h2]
  have h3 := sgn_mul_sgn_erase ℝ hu hvt (Ne.symm hvu)
  have hA := sgn_sq_real t u
  have hC := sgn_sq_real t v
  have hD := sgn_sq_real (t.erase v) u
  have hB : sgn ℝ (t.erase u) v = -(sgn ℝ t u * sgn ℝ t v * sgn ℝ (t.erase v) u) := by
    linear_combination (-sgn ℝ (t.erase u) v) * hA + sgn ℝ t u * h3
  rw [hB]
  generalize sgn ℝ t u = A at *
  generalize sgn ℝ t v = C at *
  generalize sgn ℝ (t.erase v) u = D at *
  linear_combination (A ^ 2 * C ^ 2 * φ (t.erase u) ^ 2 +
    2 * A * C * φ (t.erase u) * φ (t.erase v) + φ (t.erase v) ^ 2) * hD +
    (A ^ 2 * φ (t.erase u) ^ 2 - φ (t.erase v) ^ 2) * hC

/-- The sum of the energies of the localizations, for arbitrary weights. -/
theorem sum_energy_localize_eq (φ : Cochain W (k + 1)) :
    ∑ σ, WeightedGraph.energy (linkWeight W σ) (fun v => localize φ v σ) =
      k * ∑ s, upDegree W s * φ s ^ 2 + W.sqNorm (cobd φ) := by
  simp_rw [energy_linkWeight]
  rw [← Finset.sum_div, ← sum_sum_erase_eq (fun σ v u =>
    W (insert u (insert v σ)) * (localize φ v σ - localize φ u σ) ^ 2)]
  have h1 : ∀ t : Finset α, ∑ u ∈ t, ∑ v ∈ t.erase u,
      W (insert u (insert v ((t.erase u).erase v))) *
      (localize φ v ((t.erase u).erase v) - localize φ u ((t.erase u).erase v)) ^ 2 =
      2 * (k * ∑ u ∈ t, W t * φ (t.erase u) ^ 2) + 2 * (W t * cobd φ t ^ 2) := by
    intro t
    have h2 : ∀ u ∈ t, ∀ v ∈ t.erase u, W (insert u (insert v ((t.erase u).erase v))) *
        (localize φ v ((t.erase u).erase v) - localize φ u ((t.erase u).erase v)) ^ 2 =
        W t * (sgn ℝ t v * φ (t.erase v) + sgn ℝ t u * φ (t.erase u)) ^ 2 := by
      intro u hu v hv
      rw [localize_sub_sq φ hu hv, Finset.insert_erase hv, Finset.insert_erase hu]
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h2 u hu v hv]
    simp_rw [← Finset.mul_sum]
    rw [sum_sum_erase_add_sq t (fun u => sgn ℝ t u * φ (t.erase u))]
    simp only [mul_pow, sgn_sq_real, one_mul]
    rw [show ∑ x ∈ t, sgn ℝ t x * φ (t.erase x) = cobd φ t from rfl]
    by_cases ht : #t = k + 1 + 1
    · rw [ht]; push_cast; ring
    · have h3 : ∑ x ∈ t, φ (t.erase x) ^ 2 = 0 := Finset.sum_eq_zero fun x hx => by
        rw [φ.apply_of_card_ne, sq, zero_mul]
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.2 ⟨x, hx⟩
        omega
      rw [h3, Cochain.cobd_eq_zero_of_card_ne φ ht]
      simp
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sum_mem_eq (fun t u => W t * φ (t.erase u) ^ 2)]
  have h4 : ∀ s : Finset α, ∑ v ∈ sᶜ, W (insert v s) * φ ((insert v s).erase v) ^ 2 =
      upDegree W s * φ s ^ 2 := by
    intro s
    rw [upDegree, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by rw [Finset.erase_insert (Finset.mem_compl.1 hv)]
  simp_rw [h4]
  rw [FaceWeight.sqNorm]
  ring

theorem sum_upDegree_mul (hW : IsBalanced W (k + 1)) (φ : Cochain W (k + 1)) :
    ∑ s, upDegree W s * φ s ^ 2 = W.sqNorm φ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : #s = k + 1
  · rw [hW.upDegree_eq hs]
  · rw [φ.apply_of_card_ne hs]; simp

/-- `∑_σ energy(φ_σ) = k ‖φ‖² + ‖δ φ‖²` for balanced weights. -/
theorem sum_energy_localize (hW : IsBalanced W (k + 1)) (φ : Cochain W (k + 1)) :
    ∑ σ, WeightedGraph.energy (linkWeight W σ) (fun v => localize φ v σ) =
      k * W.sqNorm φ + W.sqNorm (cobd φ) := by
  rw [sum_energy_localize_eq, sum_upDegree_mul hW]

/-- `∑_σ ‖φ_σ‖² = (k + 1) ‖φ‖²` for balanced weights. -/
theorem sum_normSq_localize (hW : IsBalanced W (k + 1)) (φ : Cochain W (k + 1)) :
    ∑ σ, WeightedGraph.normSq (linkWeight W σ) (fun v => localize φ v σ) =
      (k + 1) * W.sqNorm φ := by
  have h1 : ∀ σ : Finset α, WeightedGraph.normSq (linkWeight W σ) (fun v => localize φ v σ) =
      ∑ v ∈ σᶜ, upDegree W (insert v σ) * φ (insert v σ) ^ 2 := by
    intro σ
    rw [WeightedGraph.normSq, sum_deg_linkWeight]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [localize_apply, ite_eq_right (Finset.mem_compl.1 hv), mul_pow, sgn_sq_real, one_mul]
  simp_rw [h1]
  rw [← sum_sum_mem_eq (fun s _ => upDegree W s * φ s ^ 2), ← sum_upDegree_mul hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hs : #s = k + 1
  · rw [hs]; push_cast; ring
  · rw [φ.apply_of_card_ne hs]; simp

/-- The sum `∑_v deg v φ_σ(v)` is `W σ (δ* φ)(σ)` for balanced weights. -/
theorem sum_deg_mul_localize (hW : IsBalanced W (k + 1)) (φ : Cochain W (k + 1)) (σ : Finset α) :
    ∑ v, WeightedGraph.deg (linkWeight W σ) v * localize φ v σ = W σ * W.adj φ σ := by
  rw [W.weight_mul_adj, sum_deg_linkWeight]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [localize_apply, ite_eq_right (Finset.mem_compl.1 hv)]
  by_cases hs : #(insert v σ) = k + 1
  · rw [hW.upDegree_eq hs]; ring
  · rw [φ.apply_of_card_ne hs]; simp

/-- The total degree of the link graph of a face with `k` vertices is the weight of the face. -/
theorem sum_deg_linkWeight_eq (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1)) {σ : Finset α}
    (hσ : #σ = k) : ∑ v, WeightedGraph.deg (linkWeight W σ) v = W σ := by
  have h1 := sum_deg_linkWeight W σ fun _ => 1
  simp only [mul_one] at h1
  rw [h1, ← hW.upDegree_eq hσ, upDegree]
  refine Finset.sum_congr rfl fun v hv => hW'.upDegree_eq ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), hσ]

/-- `∑_σ (∑_v deg v φ_σ(v))² / ∑_v deg v = ‖δ* φ‖²` for balanced weights. -/
theorem sum_mean_localize (hW : IsBalanced W k) (hW' : IsBalanced W (k + 1))
    (φ : Cochain W (k + 1)) :
    ∑ σ, (∑ v, WeightedGraph.deg (linkWeight W σ) v * localize φ v σ) ^ 2 /
      ∑ v, WeightedGraph.deg (linkWeight W σ) v = W.sqNorm (W.adj φ) := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_deg_mul_localize hW' φ σ]
  by_cases hσ : σ ∈ S ∧ #σ = k
  · rw [sum_deg_linkWeight_eq hW hW' hσ.2]
    have := (W.pos hσ.1).ne'
    field_simp
  · have h1 : W σ * W.adj φ σ = 0 := by
      rw [← sum_deg_mul_localize hW' φ σ]
      exact Finset.sum_eq_zero fun v _ => by rw [localize_eq_zero φ hσ, mul_zero]
    rw [h1]
    rcases mul_eq_zero.1 h1 with h | h <;> simp [h]

/-! ### Balanced weights from the facets of a pure complex -/

open Classical in
/-- The balanced weight `W s = (N - |s|)! ∑_{t ⊇ s, |t| = N} w₀ t` given by positive weights `w₀` of
the facets of a pure complex whose facets have `N` vertices. -/
def topWeight (hS : IsLowerSet S) {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N)
    (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t) : FaceWeight S where
  toFun s := (N - #s).factorial * ∑ t ∈ univ.filter (fun t => t ∈ S ∧ #t = N ∧ s ⊆ t), w₀ t
  isLowerSet' := hS
  pos' s hs := by
    obtain ⟨t, ht, hst, hc⟩ := hN s hs
    exact mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (Finset.sum_pos (fun t _ => hw t)
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, hc, hst⟩⟩)
  zero' s hs := by
    rw [Finset.sum_eq_zero, mul_zero]
    intro t ht
    exact absurd (hS (Finset.mem_filter.1 ht).2.2.2 (Finset.mem_filter.1 ht).2.1) hs

open Classical in
theorem topWeight_apply (hS : IsLowerSet S) {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N)
    (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t) (s : Finset α) : topWeight hS hN w₀ hw s =
      (N - #s).factorial * ∑ t ∈ univ.filter (fun t => t ∈ S ∧ #t = N ∧ s ⊆ t), w₀ t := rfl

/-- The weight of a facet is the given one. -/
theorem topWeight_of_card (hS : IsLowerSet S) {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N)
    (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t) {s : Finset α} (hs : s ∈ S) (hc : #s = N) :
    topWeight hS hN w₀ hw s = w₀ s := by
  classical
  rw [topWeight_apply, hc, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
    show univ.filter (fun t => t ∈ S ∧ #t = N ∧ s ⊆ t) = {s} from ?_, Finset.sum_singleton]
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
  · rintro rfl
    exact ⟨hs, hc, subset_rfl⟩

/-- The weight given by the weights of the facets is balanced below the top dimension. -/
theorem isBalanced_topWeight (hS : IsLowerSet S) {N : ℕ}
    (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t) {n : ℕ}
    (hn : n < N) : IsBalanced (topWeight hS hN w₀ hw) n := by
  classical
  intro s _ hs
  have h0 : ∀ v ∈ sᶜ, topWeight hS hN w₀ hw (insert v s) = (N - (n + 1)).factorial *
      ∑ t, if t ∈ S ∧ #t = N ∧ insert v s ⊆ t then w₀ t else 0 := fun v hv => by
    rw [topWeight_apply, Finset.sum_filter,
      Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), hs]
  rw [upDegree, Finset.sum_congr rfl h0, topWeight_apply, Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_comm, hs, show N - n = N - (n + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
    mul_comm ((N - (n + 1) + 1 : ℕ) : ℝ), mul_assoc, Finset.mul_sum univ _
    ((N - (n + 1) + 1 : ℕ) : ℝ)]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  by_cases ht : t ∈ S ∧ #t = N ∧ s ⊆ t
  · rw [ite_eq_left ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have h1 : sᶜ.filter (fun v => t ∈ S ∧ #t = N ∧ insert v s ⊆ t) = t \ s := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.insert_subset_iff]
      tauto
    rw [h1, Finset.card_sdiff_of_subset ht.2.2, hs, ht.2.1]
    omega
  · rw [ite_eq_right ht, mul_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right]
    exact fun h => ht ⟨h.1, h.2.1, (Finset.subset_insert _ _).trans h.2.2⟩

end TopComb.Laplacian
