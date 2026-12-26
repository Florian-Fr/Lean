module

public import TopComb.Laplacian.Garland
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Trickling down

In a complex with balanced weights and connected links, a spectral gap of the graphs of the
links of codimension two gives spectral gaps of the graphs of all links, and of the graph of the
complex itself. This is the theorem of I. Oppenheim, *Local spectral expansion approach to high
dimensional expanders part I: Descent of spectral gaps*, Discrete Comput. Geom. 59 (2018)
(arXiv:1709.04431).

* `WeightedGraph.hasGap_of_local`: the step for weighted graphs. If a connected weighted graph `w`
  is the sum `∑_v w_v` of weighted graphs with `deg w_v x = w v x`, and all `w_v` have spectral gap
  at least `μ > 0`, then `w` has spectral gap at least `2 - 1/μ`;
* `hasGap_linkWeight_of_insert`: the step for links;
* `hasGap_linkWeight_of_codim`: if the links of the faces with `m` vertices have gap at least `μ`,
  where `m μ > m - 1`, then the links of the faces with `m - i` vertices have gap at least
  `((i + 1) μ - i) / (i μ - (i - 1))`;
* `hZero_of_codimTwo_gap`: if the facets have `m + 2` vertices, all links of dimension at least one
  are connected, and the graphs of the links of the faces with `m` vertices have gap at least
  `μ > m / (m + 1)`, then `H̃_k(S; ℝ) = 0` for all `k ≤ m`.

The proof of the step applies the inequalities of the gaps of the `w_v` to an eigenfunction of the
normalized Laplacian `normalizedLaplacian w` of `w`.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

/-- If all nonzero eigenvalues of a symmetric operator `T` on a finite-dimensional real inner
product space are at least `μ`, then `μ ‖x‖² ≤ ⟨T x, x⟩` for all `x` orthogonal to the kernel of
`T`. -/
theorem mul_norm_sq_le_of_orthogonal_ker {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) {μ : ℝ}
    (h : ∀ ν, ν ≠ 0 → End.HasEigenvalue T ν → μ ≤ ν) {x : V}
    (hx : ∀ y, T y = 0 → inner ℝ y x = 0) : μ * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
  have h1 : inner ℝ (T x) x =
      ∑ i, hT.eigenvalues rfl i * (inner ℝ (hT.eigenvectorBasis rfl i) x) ^ 2 := by
    rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, hT.apply_eigenvectorBasis, inner_smul_right, real_inner_comm]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have h2 : ‖x‖ ^ 2 = ∑ i, (inner ℝ (hT.eigenvectorBasis rfl i) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis rfl).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, sq]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h0 : hT.eigenvalues rfl i = 0
  · have h3 := hT.apply_eigenvectorBasis rfl i
    rw [h0, RCLike.ofReal_zero, zero_smul] at h3
    rw [hx _ h3, sq, zero_mul, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h _ h0 (hT.hasEigenvalue_eigenvalues rfl i)) (sq_nonneg _)

namespace WeightedGraph

variable {V : Type*} [Fintype V] {w : V → V → ℝ}

/-- The normalized Laplacian `g ↦ (√(deg v) ∑_u w v u (f v - f u) / deg v)_v` with
`f = g / √deg` of a weighted graph; on the vertices of degree `0` it is `0`. -/
def normalizedLaplacian (w : V → V → ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun g := WithLp.toLp 2 fun v => (√(deg w v))⁻¹ *
    ∑ u, w v u * ((√(deg w v))⁻¹ * g v - (√(deg w u))⁻¹ * g u)
  map_add' g h := by
    ext v
    simp only [PiLp.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  map_smul' c g := by
    ext v
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

theorem normalizedLaplacian_apply (g : EuclideanSpace ℝ V) (v : V) :
    normalizedLaplacian w g v = (√(deg w v))⁻¹ *
      ∑ u, w v u * ((√(deg w v))⁻¹ * g v - (√(deg w u))⁻¹ * g u) := rfl

theorem inner_normalizedLaplacian (hs : ∀ u v, w u v = w v u) (g h : EuclideanSpace ℝ V) :
    inner ℝ (normalizedLaplacian w g) h = (∑ u, ∑ v, w u v *
      (((√(deg w u))⁻¹ * g u - (√(deg w v))⁻¹ * g v) *
        ((√(deg w u))⁻¹ * h u - (√(deg w v))⁻¹ * h v))) / 2 := by
  have h1 : inner ℝ (normalizedLaplacian w g) h = ∑ u, ∑ v, w u v *
      (((√(deg w u))⁻¹ * g u - (√(deg w v))⁻¹ * g v) * ((√(deg w u))⁻¹ * h u)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [RCLike.inner_apply, conj_trivial, normalizedLaplacian_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : inner ℝ (normalizedLaplacian w g) h = ∑ u, ∑ v, w u v *
      (((√(deg w u))⁻¹ * g u - (√(deg w v))⁻¹ * g v) * (-((√(deg w v))⁻¹ * h v))) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hs v u]; ring
  rw [eq_div_iff two_ne_zero, mul_two]
  nth_rewrite 1 [h1]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem isSymmetric_normalizedLaplacian (hs : ∀ u v, w u v = w v u) :
    (normalizedLaplacian w).IsSymmetric := by
  intro g h
  rw [inner_normalizedLaplacian hs, real_inner_comm, inner_normalizedLaplacian hs]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem inner_normalizedLaplacian_self (hs : ∀ u v, w u v = w v u) (g : EuclideanSpace ℝ V) :
    inner ℝ (normalizedLaplacian w g) g = energy w fun v => (√(deg w v))⁻¹ * g v := by
  rw [inner_normalizedLaplacian hs, energy]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem normalizedLaplacian_eq_zero_of_deg {v : V} (hv : deg w v = 0) (g : EuclideanSpace ℝ V) :
    normalizedLaplacian w g v = 0 := by
  rw [normalizedLaplacian_apply, hv, Real.sqrt_zero, inv_zero, zero_mul]

/-- An eigenvector `g` of the normalized Laplacian with eigenvalue `ν` gives a function
`f = g / √deg` with `∑_u w v u f(u) = (1 - ν) deg v f(v)`. -/
theorem sum_mul_eq_of_hasEigenvector (h0 : ∀ u v, 0 ≤ w u v) {ν : ℝ} {g : EuclideanSpace ℝ V}
    (hg : normalizedLaplacian w g = ν • g) (v : V) :
    ∑ u, w v u * ((√(deg w u))⁻¹ * g u) = (1 - ν) * deg w v * ((√(deg w v))⁻¹ * g v) := by
  rcases eq_or_ne (deg w v) 0 with hv | hv
  · have h1 : ∀ u, w v u = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => h0 v u).1 hv u (Finset.mem_univ u)
    simp [h1, hv]
  · have h1 := congrArg (fun x : EuclideanSpace ℝ V => x v) hg
    simp only [normalizedLaplacian_apply, PiLp.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    rw [show ∑ u, w v u = deg w v from rfl] at h1
    have h2 : 0 < √(deg w v) := Real.sqrt_pos.2 ((deg_nonneg h0 v).lt_of_ne hv.symm)
    have h3 : √(deg w v) ^ 2 = deg w v := Real.sq_sqrt (deg_nonneg h0 v)
    generalize ∑ u, w v u * ((√(deg w u))⁻¹ * g u) = X at *
    generalize √(deg w v) = r at *
    rw [← h3] at h1 ⊢
    field_simp at h1 ⊢
    linarith

/-- For a connected weighted graph, lower bounds for the nonzero eigenvalues of the normalized
Laplacian are spectral gaps. Connected means here that the functions of energy zero are constant on
the vertices of positive degree. -/
theorem hasGap_of_eigenvalues (h0 : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u)
    (hconn : ∀ f : V → ℝ, energy w f = 0 → ∃ c, ∀ v, deg w v ≠ 0 → f v = c) {μ : ℝ}
    (h : ∀ ν, ν ≠ 0 → End.HasEigenvalue (normalizedLaplacian w) ν → μ ≤ ν) : HasGap w μ := by
  intro f hf
  let g : EuclideanSpace ℝ V := WithLp.toLp 2 fun v => √(deg w v) * f v
  have hg : ∀ v, deg w v ≠ 0 → (√(deg w v))⁻¹ * g v = f v := fun v hv => by
    have h2 : 0 < √(deg w v) := Real.sqrt_pos.2 ((deg_nonneg h0 v).lt_of_ne hv.symm)
    exact inv_mul_cancel_left₀ h2.ne' _
  have h1 := mul_norm_sq_le_of_orthogonal_ker (isSymmetric_normalizedLaplacian hs) h
    (x := g) fun y hy => by
      have h2 := inner_normalizedLaplacian_self hs y
      rw [hy, inner_zero_left] at h2
      obtain ⟨c, hc⟩ := hconn _ h2.symm
      rw [PiLp.inner_apply]
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        ((Finset.mul_sum univ (fun v => deg w v * f v) c).symm.trans (by rw [hf, mul_zero]))
      rw [RCLike.inner_apply, conj_trivial]
      change √(deg w v) * f v * y v = _
      rcases eq_or_ne (deg w v) 0 with hv | hv
      · simp [hv]
      · have h2 : 0 < √(deg w v) := Real.sqrt_pos.2 ((deg_nonneg h0 v).lt_of_ne hv.symm)
        have h3 : √(deg w v) ^ 2 = deg w v := Real.sq_sqrt (deg_nonneg h0 v)
        rw [← hc v hv]
        generalize √(deg w v) = r at *
        rw [← h3]
        field_simp
  have h2 : ‖g‖ ^ 2 = normSq w f := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ‖√(deg w v) * f v‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (deg_nonneg h0 v)]
  have h3 : energy w (fun v => (√(deg w v))⁻¹ * g v) = energy w f := by
    rw [energy, energy]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rcases eq_or_ne (w u v) 0 with huv | huv
    · rw [huv, zero_mul, zero_mul]
    · have h4 : ∀ x y, w x y ≠ 0 → deg w x ≠ 0 := fun x y hxy h =>
        hxy ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => h0 x u).1 h y (Finset.mem_univ y))
      rw [hg u (h4 u v huv), hg v (h4 v u (by rwa [hs]))]
  rw [inner_normalizedLaplacian_self hs, h2, h3] at h1
  exact h1

/-- **Trickling down**, the step for weighted graphs: let the connected weighted graph `w` be the
sum of weighted graphs `w' v`, indexed by its vertices, with `deg (w' v) x = w v x`. If all `w' v`
have spectral gap at least `μ > 0`, then `w` has spectral gap at least `2 - 1 / μ`. -/
theorem hasGap_of_local (h0 : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u)
    (hconn : ∀ f : V → ℝ, energy w f = 0 → ∃ c, ∀ v, deg w v ≠ 0 → f v = c)
    {w' : V → V → V → ℝ} (h0' : ∀ v x y, 0 ≤ w' v x y) (hsum : ∀ x y, ∑ v, w' v x y = w x y)
    (hdeg : ∀ v x, deg (w' v) x = w v x) {μ : ℝ} (hμ : 0 < μ) (hgap : ∀ v, HasGap (w' v) μ) :
    HasGap w (2 - 1 / μ) := by
  refine hasGap_of_eigenvalues h0 hs hconn fun ν hν0 hν => ?_
  obtain ⟨g, hg⟩ := hν.exists_hasEigenvector
  have hg1 := hg.apply_eq_smul
  set f : V → ℝ := fun v => (√(deg w v))⁻¹ * g v with hf
  have h1 := sum_mul_eq_of_hasEigenvector h0 hg1
  have h2 : energy w f = ν * ‖g‖ ^ 2 := by
    rw [← inner_normalizedLaplacian_self hs, hg1, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial]
  have h3 : ‖g‖ ^ 2 = normSq w f := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hf]
    rcases eq_or_ne (deg w v) 0 with hv | hv
    · have h4 := congrArg (fun x : EuclideanSpace ℝ V => x v) hg1
      simp only [normalizedLaplacian_eq_zero_of_deg hv, PiLp.smul_apply, smul_eq_mul] at h4
      rw [(mul_eq_zero.1 h4.symm).resolve_left hν0, hv]
      simp
    · have h4 : √(deg w v) ≠ 0 :=
        (Real.sqrt_pos.2 ((deg_nonneg h0 v).lt_of_ne hv.symm)).ne'
      have h5 : √(deg w v) ^ 2 = deg w v := Real.sq_sqrt (deg_nonneg h0 v)
      dsimp only
      rw [mul_pow, inv_pow, h5]
      field_simp
  have hpos : 0 < normSq w f := by
    rw [← h3]; have := norm_pos_iff.2 hg.2; positivity
  -- the sum of the inequalities of the gaps
  have h4 : ∑ v, energy (w' v) f = energy w f := by
    simp only [energy, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hsum]
  have h5 : ∑ v, normSq (w' v) f = normSq w f := by
    simp only [normSq, hdeg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, deg]
    exact congrArg (· * _) (Finset.sum_congr rfl fun v _ => hs v x)
  have h6 : ∑ v, (∑ x, deg (w' v) x * f x) ^ 2 / ∑ x, deg (w' v) x =
      (1 - ν) ^ 2 * normSq w f := by
    rw [normSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hdeg]
    rw [h1 v, show ∑ x, w v x = deg w v from rfl]
    rcases eq_or_ne (deg w v) 0 with hv | hv
    · simp [hv]
    · rw [hf]; field_simp
  have h7 := Finset.sum_le_sum fun v (_ : v ∈ univ) => (hgap v).centered (h0' v) f
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, h4, h5, h6, h2, h3] at h7
  have hν1 : 0 < ν := by
    refine lt_of_le_of_ne ?_ hν0.symm
    have := energy_nonneg h0 f
    rw [h2, h3] at this
    exact nonneg_of_mul_nonneg_left this hpos
  have h8 : μ * (2 - ν) * (ν * normSq w f) ≤ 1 * (ν * normSq w f) := by linarith
  have h9 := le_of_mul_le_mul_right h8 (mul_pos hν1 hpos)
  have h10 : 2 - ν ≤ 1 / μ := (le_div_iff₀ hμ).2 (by linarith)
  linarith

end WeightedGraph

/-! ### Links -/

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)} {W : FaceWeight S} {μ : ℝ}

/-- The functions of energy zero on a connected link graph are constant on the link. -/
theorem exists_const_of_energy_eq_zero {σ : Finset α} {n : ℕ} (hσ : #σ = n)
    (hW : IsBalanced W (n + 1))
    (hconn : ∀ u v, u ∉ σ → v ∉ σ → insert u σ ∈ S → insert v σ ∈ S →
      (linkGraph S σ).Reachable u v) (f : α → ℝ)
    (hf : WeightedGraph.energy (linkWeight W σ) f = 0) :
    ∃ c, ∀ v, WeightedGraph.deg (linkWeight W σ) v ≠ 0 → f v = c := by
  have h1 : ∀ v, WeightedGraph.deg (linkWeight W σ) v ≠ 0 → v ∉ σ ∧ insert v σ ∈ S := by
    intro v hv
    rw [deg_linkWeight] at hv
    by_cases h : v ∈ σ
    · exact absurd (ite_eq_left h) hv
    · rw [ite_eq_right h, hW.upDegree_eq (by rw [Finset.card_insert_of_notMem h, hσ])] at hv
      exact ⟨h, W.ne_zero_iff.1 hv⟩
  by_cases h2 : ∃ v, WeightedGraph.deg (linkWeight W σ) v ≠ 0
  · obtain ⟨u, hu⟩ := h2
    refine ⟨f u, fun v hv => ?_⟩
    obtain ⟨p⟩ := hconn v u (h1 v hv).1 (h1 u hu).1 (h1 v hv).2 (h1 u hu).2
    induction p with
    | nil => rfl
    | cons h _ ih =>
      rw [WeightedGraph.eq_of_energy_eq_zero (linkWeight_nonneg W σ) hf
        (linkWeight_ne_zero_iff.2 h)]
      refine ih hu ?_
      intro h3
      refine (linkWeight_ne_zero_iff (W := W)).2 h.symm ?_
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => linkWeight_nonneg W σ _ u).1 h3 _
        (Finset.mem_univ _)
  · push Not at h2
    exact ⟨0, fun v hv => absurd (h2 v) hv⟩

/-- **Trickling down**, the step for links: let `σ` be a face with a connected link graph. If the
link graphs of the faces `σ ∪ {v}` have spectral gap at least `μ > 0`, then the link graph of `σ`
has spectral gap at least `2 - 1 / μ`. -/
theorem hasGap_linkWeight_of_insert {σ : Finset α} {n : ℕ} (hσ : #σ = n)
    (hW : IsBalanced W (n + 1)) (hW' : IsBalanced W (n + 2))
    (hconn : ∀ u v, u ∉ σ → v ∉ σ → insert u σ ∈ S → insert v σ ∈ S →
      (linkGraph S σ).Reachable u v) (hμ : 0 < μ)
    (hgap : ∀ v ∉ σ, insert v σ ∈ S → WeightedGraph.HasGap (linkWeight W (insert v σ)) μ) :
    WeightedGraph.HasGap (linkWeight W σ) (2 - 1 / μ) := by
  let w' : α → α → α → ℝ := fun v x y => if v ∈ σ then 0 else linkWeight W (insert v σ) x y
  have hw'1 : ∀ v, v ∈ σ → w' v = fun _ _ => 0 := fun v hv => by
    funext x y; exact ite_eq_left hv
  have hw'2 : ∀ v, v ∉ σ → w' v = linkWeight W (insert v σ) := fun v hv => by
    funext x y; exact ite_eq_right hv
  have hzero : WeightedGraph.HasGap (fun _ _ : α => (0 : ℝ)) μ := fun f _ => by
    simp [WeightedGraph.normSq, WeightedGraph.energy, WeightedGraph.deg]
  refine WeightedGraph.hasGap_of_local (linkWeight_nonneg W σ) (linkWeight_comm W σ)
    (exists_const_of_energy_eq_zero hσ hW hconn) (w' := w') ?_ ?_ ?_ hμ ?_
  · intro v x y
    by_cases hv : v ∈ σ
    · rw [hw'1 v hv]
    · rw [hw'2 v hv]; exact linkWeight_nonneg _ _ _ _
  · intro x y
    by_cases hxy : x ≠ y ∧ x ∉ σ ∧ y ∉ σ
    · rw [linkWeight, ite_eq_left hxy, ← hW'.upDegree_eq (s := insert x (insert y σ)), upDegree,
        ← Finset.sum_subset (Finset.subset_univ (insert x (insert y σ))ᶜ)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have h1 : ¬ v = x ∧ ¬ v = y ∧ v ∉ σ := by
          simpa [Finset.mem_compl, Finset.mem_insert, not_or] using hv
        rw [hw'2 v h1.2.2, linkWeight, ite_eq_left]
        · congr 1
          ext z; simp only [Finset.mem_insert]; tauto
        · refine ⟨hxy.1, ?_, ?_⟩ <;> rw [Finset.mem_insert, not_or]
          · exact ⟨Ne.symm h1.1, hxy.2.1⟩
          · exact ⟨Ne.symm h1.2.1, hxy.2.2⟩
      · intro v _ hv
        rw [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_insert] at hv
        by_cases h1 : v ∈ σ
        · rw [hw'1 v h1]
        · rw [hw'2 v h1, linkWeight, ite_eq_right]
          rintro ⟨-, h2, h3⟩
          rw [Finset.mem_insert, not_or] at h2 h3
          rcases hv with h | h | h
          · exact h2.1 h.symm
          · exact h3.1 h.symm
          · exact h1 h
      · rw [Finset.card_insert_of_notMem (by simp [hxy.1, hxy.2.1]),
          Finset.card_insert_of_notMem hxy.2.2, hσ]
    · rw [linkWeight, ite_eq_right hxy]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : v ∈ σ
      · rw [hw'1 v h1]
      · rw [hw'2 v h1, linkWeight, ite_eq_right]
        rintro ⟨h2, h3, h4⟩
        rw [Finset.mem_insert, not_or] at h3 h4
        exact hxy ⟨h2, h3.2, h4.2⟩
  · intro v x
    by_cases hv : v ∈ σ
    · rw [hw'1 v hv, linkWeight, ite_eq_right fun h => h.2.1 hv]
      simp [WeightedGraph.deg]
    · rw [hw'2 v hv, deg_linkWeight, linkWeight]
      by_cases hx : x ∈ insert v σ
      · rw [ite_eq_left hx, ite_eq_right]
        rintro ⟨h1, -, h2⟩
        rcases Finset.mem_insert.1 hx with h | h
        · exact h1 h.symm
        · exact h2 h
      · have hx' := hx
        rw [Finset.mem_insert, not_or] at hx'
        rw [ite_eq_right hx, ite_eq_left ⟨Ne.symm hx'.1, hv, hx'.2⟩, hW'.upDegree_eq,
          Finset.insert_comm]
        rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hv, hσ]
  · intro v
    by_cases hv : v ∈ σ
    · rw [hw'1 v hv]; exact hzero
    · rw [hw'2 v hv]
      by_cases h1 : insert v σ ∈ S
      · exact hgap v hv h1
      · have h2 : linkWeight W (insert v σ) = fun _ _ => 0 := by
          funext x y
          by_contra h3
          exact h1 (W.mem_of_subset (linkWeight_ne_zero_iff.1 h3).2.2.2
            ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
        rw [h2]; exact hzero

/-- **Oppenheim's trickling down theorem**: let the weight `W` be balanced on the faces with `n`
vertices, `1 ≤ n ≤ m + 1`, and let the link graphs of the faces with fewer than `m` vertices be
connected. If the link graphs of the faces with `m` vertices have spectral gap at least `μ`, where
`m μ > m - 1`, then the link graphs of the faces with `m - i` vertices have spectral gap at least
`((i + 1) μ - i) / (i μ - (i - 1))`. In a complex of dimension `m + 1` the hypothesis is about the
one-dimensional links, and for `i = m` the conclusion is about the graph of the complex. -/
theorem hasGap_linkWeight_of_codim {m : ℕ} (hW : ∀ n, 1 ≤ n → n ≤ m + 1 → IsBalanced W n)
    (hconn : ∀ σ ∈ S, #σ < m → ∀ u v, u ∉ σ → v ∉ σ → insert u σ ∈ S → insert v σ ∈ S →
      (linkGraph S σ).Reachable u v)
    (hμ : (m : ℝ) - 1 < m * μ)
    (hgap : ∀ σ ∈ S, #σ = m → WeightedGraph.HasGap (linkWeight W σ) μ) (i : ℕ) (hi : i ≤ m) :
    ∀ σ ∈ S, #σ + i = m →
      WeightedGraph.HasGap (linkWeight W σ) (((i + 1) * μ - i) / (i * μ - (i - 1))) := by
  induction i with
  | zero =>
    intro σ hσ hc
    simpa using hgap σ hσ hc
  | succ i ih =>
    intro σ hσ hc
    -- `(j + 1) μ > j` for `j < m`
    have h1 : ∀ j : ℕ, j ≤ m → 0 < (j : ℝ) * μ - (j - 1) := by
      intro j hj
      rcases le_or_gt μ 1 with h | h
      · have h2 : (j : ℝ) ≤ m := Nat.cast_le.2 hj
        nlinarith
      · have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
    have h2 := h1 i (by omega)
    have h3 := h1 (i + 1) hi
    push_cast at h3 ⊢
    have h4 : 0 < ((i : ℝ) + 1) * μ - i := by linarith
    have h5 := hasGap_linkWeight_of_insert (n := #σ) rfl (hW _ (by omega) (by omega))
      (hW _ (by omega) (by omega)) (hconn σ hσ (by omega)) (div_pos h4 h2) fun v hv hvS =>
        ih (by omega) _ hvS (by rw [Finset.card_insert_of_notMem hv]; omega)
    have h6 : 2 - 1 / ((((i : ℝ) + 1) * μ - i) / (i * μ - (i - 1))) =
        ((i + 1 + 1) * μ - (i + 1)) / ((i + 1) * μ - (i + 1 - 1)) := by
      rw [one_div_div, eq_div_iff h3.ne', sub_mul, div_mul_eq_mul_div, add_sub_cancel_right,
        mul_div_cancel_right₀ _ h4.ne']
      ring
    rwa [h6] at h5

/-- **Vanishing from the links of codimension two**: let `S` be a pure complex whose facets have
`m + 2` vertices, with positive weights of the facets, such that the link graphs of the faces with
fewer than `m` vertices are connected. If the link graphs of the faces with `m` vertices have
spectral gap at least `μ > m / (m + 1)`, then `H̃_k(S; ℝ) = 0` for all `k ≤ m`. This combines the
theorems of Garland and Oppenheim. -/
theorem hZero_of_codimTwo_gap (hS : IsLowerSet S) {m k : ℕ}
    (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = m + 2) (w₀ : Finset α → ℝ) (hw : ∀ t, 0 < w₀ t)
    (hconn : ∀ σ ∈ S, #σ < m → ∀ u v, u ∉ σ → v ∉ σ → insert u σ ∈ S → insert v σ ∈ S →
      (linkGraph S σ).Reachable u v)
    (hμ : (m : ℝ) / (m + 1) < μ)
    (hgap : ∀ σ ∈ S, #σ = m → WeightedGraph.HasGap (linkWeight (topWeight hS hN w₀ hw) σ) μ)
    (hk : k ≤ m) : HZero ℝ S k := by
  have hB : ∀ n, n ≤ m + 1 → IsBalanced (topWeight hS hN w₀ hw) n := fun n hn =>
    isBalanced_topWeight hS hN w₀ hw (by omega)
  have h0 : (0 : ℝ) < m + 1 := by positivity
  rw [div_lt_iff₀ h0] at hμ
  have h1 : (m : ℝ) - 1 < m * μ := by
    rcases le_or_gt μ 1 with h | h
    · linarith
    · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  obtain ⟨i, rfl⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
  refine hZero_of_linkGap (hB k (by omega)) (hB (k + 1) (by omega)) (fun σ hσ hc =>
    hasGap_linkWeight_of_codim (fun n _ hn => hB n hn) hconn h1 hgap i (by omega) σ hσ
      (by omega)) ?_
  push_cast at hμ h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h2 : 0 < (i : ℝ) * μ - (i - 1) := by
    rcases le_or_gt μ 1 with h | h <;> nlinarith
  rw [div_lt_div_iff₀ (by positivity) h2]
  nlinarith

end TopComb.Laplacian
