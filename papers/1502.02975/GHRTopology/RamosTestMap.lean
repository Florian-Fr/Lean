module

public import TopComb.MassPartition.Bisector

@[expose] public section

/-!
# Section 7 of arXiv:1502.02975: the configuration space and the test map of Ramos

Section 7 of the paper describes the configuration space and the test map of Ramos's paper on
equipartitions of mass distributions by hyperplanes. Given masses `μ_1, …, μ_j` on `ℝ^d`, `d ≥ 1`,
for which `μ_1` has a unique bisecting hyperplane in every direction, and `n_1, …, n_k ≤ d - 1`,
a point `x = (x_1, …, x_k)` of `B^{n_1} × ⋯ × B^{n_k}` gives the hyperplanes `H(x_i)` with normal
`x_i`, read in `S^{d-1}` through `B^{n_i} ⊆ B^{d-1}` and the upper hemisphere, that bisect `μ_1`.
The test map `Φ = π ∘ U^{⊕j} ∘ ψ` records the masses of their closed orthants (`ψ`), applies the
coordinate transformation `U` with entries `(-1)^{⟨i, α⟩}` and drops the coordinates `i = 0`.

* `ballProd n = B^{n_1} × ⋯ × B^{n_k}`, the inclusion `hemi d : B^m ⊆ B^{d-1} → S^{d-1} ⊂ ℝ^d`,
  the normals `ramosNormal d x`, the closed orthants `closedOrthant`, and the maps `ramosPsi`
  (`ψ`), `walshU` (`U`), `ramosPsiU` (`U^{⊕j} ∘ ψ`) and `ramosTestMap` (`Φ`); the bisector of
  `μ_1` with normal `u` is `TopComb.MassPartition.bisector (μ 0) u`;
* Proposition 7.1: `proposition_7_1` (zeros of `Φ` are equipartitions and conversely) and
  `proposition_7_1_massDelta` (if `Φ` has a zero for all such masses, then `Δ(j, k) ≤ d`);
* Definition 7.2: `IsAntipodalIn`, `IsAntipodal`, `IsAntipodalityMatrix`;
* Proposition 7.3: `proposition_7_3`, with the antipodality matrices `ramosMatrix` (of
  `U^{⊕j} ∘ ψ`) and `ramosMatrixU` (of `Φ`).

Indices start at `0` in Lean: the masses are `μ 0, …, μ (j-1)`, the first one being `μ 0`.
-/

noncomputable section

open MeasureTheory Set Finset TopComb.MassPartition TopComb.Products

namespace GHRTopology

variable {d j k : ℕ}

/-! ## The configuration space `B^{n_1} × ⋯ × B^{n_k}` -/

/-- Points of `ℝ^{n_1} × ⋯ × ℝ^{n_k}`. -/
abbrev BallPt (n : Fin k → ℕ) := ∀ i, EuclideanSpace ℝ (Fin (n i))

/-- `B^{n_1} × ⋯ × B^{n_k}`, the product of closed unit balls. -/
def ballProd (n : Fin k → ℕ) : Set (BallPt n) :=
  {x | ∀ i, ‖x i‖ ≤ 1}

/-- The ball `B^m ⊆ B^{d-1}` (the first `m` coordinates), regarded as the upper hemisphere of
`S^{d-1} ⊂ ℝ^d`: `x ↦ (x, 0, …, 0, √(1 - ‖x‖²))`. -/
def hemi (d : ℕ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : E d :=
  WithLp.toLp 2 fun r => if h : (r : ℕ) < m then x ⟨r, h⟩
    else if (r : ℕ) = d - 1 then √(1 - ‖x‖ ^ 2) else 0

theorem continuous_hemi (d m : ℕ) : Continuous (hemi d (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => ?_)
  split_ifs
  · exact (EuclideanSpace.proj _).continuous
  · fun_prop
  · fun_prop

/-- On the boundary sphere `S^{m-1}`, the inclusion is odd. -/
theorem hemi_neg {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    hemi d (-x) = -hemi d x := by
  ext r
  simp only [hemi, norm_neg, hx, PiLp.neg_apply]
  split_ifs <;> simp

theorem hemi_ne_zero {m : ℕ} (hm : m < d) {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1) :
    hemi d x ≠ 0 := by
  intro h0
  rcases hx.lt_or_eq with hlt | heq
  · have := congrArg (fun v : E d => v ⟨d - 1, by omega⟩) h0
    simp [hemi, show ¬ (d - 1 < m) by omega, Real.sqrt_eq_zero'] at this
    nlinarith [norm_nonneg x]
  · have hx0 : x ≠ 0 := fun h => by simp [h] at heq
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ 0 := by
      by_contra! h'
      exact hx0 (by ext r; simp [h' r])
    have := congrArg (fun v : E d => v ⟨r, by omega⟩) h0
    simp [hemi, r.2] at this
    exact hr this

/-- The normal vectors `x_1, …, x_k ∈ S^{d-1}` of a point of `B^{n_1} × ⋯ × B^{n_k}`. -/
def ramosNormal (d : ℕ) {n : Fin k → ℕ} (x : BallPt n) (i : Fin k) : E d :=
  hemi d (x i)

theorem ramosNormal_ne_zero {n : Fin k → ℕ} (hd : 1 ≤ d) (hn : ∀ i, n i ≤ d - 1) {x : BallPt n}
    (hx : x ∈ ballProd n) (i : Fin k) : ramosNormal d x i ≠ 0 :=
  hemi_ne_zero (by have := hn i; omega) (hx i)

/-! ## The test map -/

/-- The closed orthant `H_1^{α_1} ∩ ⋯ ∩ H_k^{α_k}` of the hyperplanes `⟪u_i, y⟫ = a_i`, where
`H^0 = {⟪u, y⟫ ≥ a}` and `H^1 = {⟪u, y⟫ ≤ a}`. -/
def closedOrthant (u : Fin k → E d) (a : Fin k → ℝ) (α : Fin k → ZMod 2) : Set (E d) :=
  {y | ∀ i, 0 ≤ walshSign (α i) * (inner ℝ (u i) y - a i)}

/-- The map `ψ`: the masses `μ_l(H^{α_1}(x_1) ∩ ⋯ ∩ H^{α_k}(x_k))`, where `H(x_i)` is the
hyperplane with normal `x_i` that bisects the first mass `μ 0`. -/
def ramosPsi [NeZero j] (μ : Fin j → Measure (E d)) (n : Fin k → ℕ) (x : BallPt n) :
    Fin j → (Fin k → ZMod 2) → ℝ :=
  fun l α => (μ l).real
    (closedOrthant (ramosNormal d x) (fun i => bisector (μ 0) (ramosNormal d x i)) α)

/-- The coordinate transformation `U = ((-1)^{⟨i, α⟩})_{i, α}` of `ℝ^{(ℤ/2)^k}`, with
`⟨i, α⟩ = i_1 α_1 + ⋯ + i_k α_k`. -/
def walshU (v : (Fin k → ZMod 2) → ℝ) (i : Fin k → ZMod 2) : ℝ :=
  ∑ α, walshSign (∑ q, i q * α q) * v α

/-- `U^{⊕j} ∘ ψ`, with components indexed by `[j] × (ℤ/2)^k`. -/
def ramosPsiU [NeZero j] (μ : Fin j → Measure (E d)) (n : Fin k → ℕ) (x : BallPt n) :
    Fin j × (Fin k → ZMod 2) → ℝ :=
  fun p => walshU (ramosPsi μ n x p.1) p.2

/-- **The test map** `Φ = π ∘ U^{⊕j} ∘ ψ : B^{n_1} × ⋯ × B^{n_k} → U_k^{⊕j}` of Ramos (Section 7
of arXiv:1502.02975): the coordinates of `U^{⊕j} ∘ ψ` with index `i ≠ 0`. -/
def ramosTestMap [NeZero j] (μ : Fin j → Measure (E d)) (n : Fin k → ℕ) (x : BallPt n) :
    Fin j × {i : Fin k → ZMod 2 // i ≠ 0} → ℝ :=
  fun p => ramosPsiU μ n x (p.1, p.2.1)

/-! ## The transformation `U` and the Walsh coefficients of the library -/

/-- `(U v)_i` is the Walsh coefficient `TopComb.Products.walsh v S` of `v` at the support
`S = {q | i_q = 1}` of `i`. -/
theorem walshU_eq_walsh (v : (Fin k → ZMod 2) → ℝ) (i : Fin k → ZMod 2) :
    walshU v i = walsh v (Finset.univ.filter fun q => i q = 1) := by
  unfold walshU walsh
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases zmod2_cases (i q) with h | h <;> simp [h]

/-- `U v` vanishes at every `i ≠ 0` exactly when `v` is constant. -/
theorem walshU_eq_zero_iff (v : (Fin k → ZMod 2) → ℝ) :
    (∀ i, i ≠ 0 → walshU v i = 0) ↔ ∀ α β, v α = v β := by
  constructor
  · intro h
    have hS : ∀ S : Finset (Fin k), S ≠ ∅ → walsh v S = 0 := fun S hS => by
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hS
      have hi : (fun r => if r ∈ S then (1 : ZMod 2) else 0) ≠ 0 := fun h0 => by
        have := congrFun h0 q
        simp [hq] at this
      have hsupp : (Finset.univ.filter fun r =>
          (fun r => if r ∈ S then (1 : ZMod 2) else 0) r = 1) = S := by
        ext r
        by_cases hr : r ∈ S <;> simp [hr]
      have := h _ hi
      rwa [walshU_eq_walsh, hsupp] at this
    have hv : ∀ γ, 2 ^ k * v γ = walsh v ∅ := fun γ => by
      rw [← sum_walshSign_mul_walsh, Finset.sum_eq_single ∅ (fun S _ h' => by
        rw [hS S h', mul_zero]) (by simp)]
      simp [walshSign_zero]
    intro α β
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 ((hv α).trans (hv β).symm)
  · intro h i hi
    obtain ⟨q, hq⟩ : ∃ q, i q ≠ 0 := by
      by_contra! h'
      exact hi (funext h')
    have hq1 : i q = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hq
    have hmem : q ∈ Finset.univ.filter fun r => i r = 1 := by simp [hq1]
    have ht := walsh_translate v q (Finset.univ.filter fun r => i r = 1)
    have hconst : (fun β => v (β + Pi.single q 1)) = v := funext fun β => h _ _
    simp only [hmem, ↓reduceIte, hconst] at ht
    rw [walshU_eq_walsh]
    linarith

/-- Translating `v` by `e_q` multiplies `(U v)_i` by `(-1)^{i_q}`. -/
theorem walshU_translate (v : (Fin k → ZMod 2) → ℝ) (q : Fin k) (i : Fin k → ZMod 2) :
    walshU (fun α => v (α + Pi.single q 1)) i = (-1) ^ (i q).val * walshU v i := by
  rw [walshU_eq_walsh, walshU_eq_walsh, walsh_translate]
  congr 1
  rcases zmod2_cases (i q) with h | h
  · simp [h]
  · simp [h, show (1 : ZMod 2).val = 1 from rfl]

/-! ## Proposition 7.1 -/

/-- For a mass, a closed orthant has the mass of the open orthant. -/
theorem measure_closedOrthant {μ : Measure (E d)} (hμ : IsMass μ) {u : Fin k → E d}
    (hu : ∀ i, u i ≠ 0) (a : Fin k → ℝ) (α : Fin k → ZMod 2) :
    μ (closedOrthant u a α) = μ (affineOrthant u a α) := by
  refine le_antisymm ?_ (measure_mono fun y hy i => (hy i).le)
  have hsub : closedOrthant u a α ⊆
      affineOrthant u a α ∪ ⋃ i, {y | inner ℝ (u i) y = a i} := by
    intro y hy
    by_cases h : ∀ i, inner ℝ (u i) y ≠ a i
    · refine Or.inl fun i => lt_of_le_of_ne (hy i) (Ne.symm (mul_ne_zero ?_ (sub_ne_zero.2 (h i))))
      unfold walshSign
      split_ifs <;> norm_num
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
  calc μ (closedOrthant u a α)
      ≤ μ (affineOrthant u a α ∪ ⋃ i, {y | inner ℝ (u i) y = a i}) := measure_mono hsub
    _ ≤ μ (affineOrthant u a α) + μ (⋃ i, {y | inner ℝ (u i) y = a i}) := measure_union_le _ _
    _ = μ (affineOrthant u a α) := by
      rw [measure_iUnion_null fun i => hμ.2 _ (hu i) _, add_zero]

/-- **Proposition 7.1** of arXiv:1502.02975 (Property 4.4 of Ramos): for `d ≥ 1`,
`n_1, …, n_k ≤ d - 1`, masses `μ_1, …, μ_j` and `x ∈ B^{n_1} × ⋯ × B^{n_k}`, `Φ(x) = 0` exactly
when the hyperplanes `H(x_i)` with normal vectors `x_i` that bisect the first mass form an
equipartition of the masses. -/
theorem proposition_7_1 [NeZero j] (hd : 1 ≤ d) {n : Fin k → ℕ} (hn : ∀ i, n i ≤ d - 1)
    {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) {x : BallPt n} (hx : x ∈ ballProd n) :
    ramosTestMap μ n x = 0 ↔
      ∀ l, IsEquipartitionK (μ l) (ramosNormal d x)
        fun i => bisector (μ 0) (ramosNormal d x i) := by
  have hu := ramosNormal_ne_zero hd hn hx
  have := fun l => (hμ l).1
  have hψ : ∀ l α, ramosPsi μ n x l α = (μ l).real (affineOrthant (ramosNormal d x)
      (fun i => bisector (μ 0) (ramosNormal d x i)) α) := fun l α => by
    rw [ramosPsi, measureReal_def, measure_closedOrthant (hμ l) hu, measureReal_def]
  have h0 : ramosTestMap μ n x = 0 ↔ ∀ l, ∀ i, i ≠ 0 → walshU (ramosPsi μ n x l) i = 0 := by
    simp only [funext_iff, Pi.zero_apply, Prod.forall, Subtype.forall]
    rfl
  rw [h0]
  refine forall_congr' fun l => ?_
  rw [walshU_eq_zero_iff, IsEquipartitionK, and_iff_right hu]
  refine forall₂_congr fun α β => ?_
  rw [hψ, hψ, measureReal_def, measureReal_def]
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)

/-- **Proposition 7.1** of arXiv:1502.02975, second part: for `d ≥ 1`, `j ≥ 1` and
`n_1, …, n_k ≤ d - 1`, if the test map `Φ` of any `j` masses on `ℝ^d` whose first mass has a
unique bisecting hyperplane in every direction has a zero in `B^{n_1} × ⋯ × B^{n_k}`, then
`Δ(j, k) ≤ d`. -/
theorem proposition_7_1_massDelta [NeZero j] (hd : 1 ≤ d) {n : Fin k → ℕ}
    (hn : ∀ i, n i ≤ d - 1)
    (h : ∀ μ : Fin j → Measure (E d), (∀ l, IsMass (μ l)) → HasUniqueBisectors (μ 0) →
      ∃ x ∈ ballProd n, ramosTestMap μ n x = 0) :
    massDelta j k ≤ d := by
  refine (massEquipartPropK_iff_massDelta_le NeZero.one_le).1
    (massEquipartPropK_of_hasUniqueBisectors hd fun μ hμ hμ0 => ?_)
  obtain ⟨x, hx, hx0⟩ := h μ hμ hμ0
  exact ⟨_, _, (proposition_7_1 hd hn hμ hx).1 hx0⟩

/-! ## Definition 7.2 -/

section Antipodal

variable {n : Fin k → ℕ} {ι : Type*}

/-- **Definition 7.2** of arXiv:1502.02975 (Ramos, p. 151): a continuous map
`f : B^{n_1} × ⋯ × B^{n_k} → ℝ^ι` is *antipodal in the `p`-th component with respect to the
`q`-th ball with antipodality `a ∈ ℤ/2`* if `f_p(x_1, …, -x_q, …, x_k) = (-1)^a f_p(x)` for all
`x ∈ B^{n_1} × ⋯ × S^{n_q - 1} × ⋯ × B^{n_k}`. The paper's target is `ℝ^{(2^k - 1)j}`, that is
`ι = Fin ((2^k - 1) * j)`. -/
def IsAntipodalIn (f : BallPt n → ι → ℝ) (p : ι) (q : Fin k) (a : ZMod 2) : Prop :=
  ContinuousOn f (ballProd n) ∧ ∀ x ∈ ballProd n, ‖x q‖ = 1 →
    f (Function.update x q (-x q)) p = (-1) ^ a.val * f x p

/-- `f` is *antipodal* (Definition 7.2): antipodal in all components with respect to all balls. -/
def IsAntipodal (f : BallPt n → ι → ℝ) : Prop :=
  ∀ p q, ∃ a, IsAntipodalIn f p q a

/-- `A = (a_{pq})` is an *antipodality matrix* of `f` (Definition 7.2): `f` is antipodal in the
`p`-th component with respect to the `q`-th ball with antipodality `a_{pq}`, for all `p`, `q`. -/
def IsAntipodalityMatrix (f : BallPt n → ι → ℝ) (A : ι → Fin k → ZMod 2) : Prop :=
  ∀ p q, IsAntipodalIn f p q (A p q)

/-- A map is antipodal exactly when it has an antipodality matrix. -/
theorem isAntipodal_iff_exists_isAntipodalityMatrix (f : BallPt n → ι → ℝ) :
    IsAntipodal f ↔ ∃ A, IsAntipodalityMatrix f A :=
  ⟨fun h => ⟨fun p q => (h p q).choose, fun p q => (h p q).choose_spec⟩,
    fun ⟨A, hA⟩ p q => ⟨A p q, hA p q⟩⟩

end Antipodal

/-! ## Proposition 7.3 -/

/-- The antipodality matrix of `U^{⊕j} ∘ ψ`: the row of the component `(l, i)` is `i`. -/
def ramosMatrix (p : Fin j × (Fin k → ZMod 2)) : Fin k → ZMod 2 :=
  p.2

/-- The antipodality matrix of `Φ`: the row of the component `(l, i)`, `i ≠ 0`, is `i`. -/
def ramosMatrixU (p : Fin j × {i : Fin k → ZMod 2 // i ≠ 0}) : Fin k → ZMod 2 :=
  p.2.1

/-- Flipping the `q`-th hyperplane exchanges the closed orthants `α` and `α + e_q`. -/
theorem closedOrthant_update_neg (u : Fin k → E d) (a : Fin k → ℝ) (α : Fin k → ZMod 2)
    (q : Fin k) :
    closedOrthant (Function.update u q (-u q)) (Function.update a q (-a q)) α =
      closedOrthant u a (α + Pi.single q 1) := by
  ext y
  simp only [closedOrthant, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rcases eq_or_ne i q with rfl | h
  · simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same, walshSign_add,
      walshSign_one, inner_neg_left]
    rw [show walshSign (α i) * (-inner ℝ (u i) y - -a i) =
      walshSign (α i) * -1 * (inner ℝ (u i) y - a i) by ring]
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

variable {n : Fin k → ℕ}

theorem continuousOn_ramosPsi [NeZero j] (hd : 1 ≤ d) (hn : ∀ i, n i ≤ d - 1)
    {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) (hu : HasUniqueBisectors (μ 0)) :
    ContinuousOn (ramosPsi μ n) (ballProd n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi fun l => continuous_pi fun α => ?_
  have := (hμ l).1
  have hN : ∀ i, Continuous fun p : ballProd n => ramosNormal d p.1 i := fun i =>
    (continuous_hemi d (n i)).comp ((continuous_apply i).comp continuous_subtype_val)
  have hB : ∀ i, Continuous fun p : ballProd n => bisector (μ 0) (ramosNormal d p.1 i) :=
    fun i => (hu.continuousOn_bisector (hμ 0)).comp_continuous (hN i)
      fun p => ramosNormal_ne_zero hd hn p.2 i
  have hc := continuous_measureReal_setOf_forall_nonneg (μ l)
    (fun i (p : ballProd n) y => walshSign (α i) *
      (inner ℝ (ramosNormal d p.1 i) y - bisector (μ 0) (ramosNormal d p.1 i)))
    (fun i => by
      change Continuous fun q : ballProd n × E d => walshSign (α i) *
        (inner ℝ (ramosNormal d q.1.1 i) q.2 - bisector (μ 0) (ramosNormal d q.1.1 i))
      exact continuous_const.mul ((((hN i).comp continuous_fst).inner continuous_snd).sub
        ((hB i).comp continuous_fst)))
    (fun p i => by
      refine measure_mono_null (fun y hy => ?_)
        ((hμ l).2 _ (ramosNormal_ne_zero hd hn p.2 i) (bisector (μ 0) (ramosNormal d p.1 i)))
      simp only [mem_ofPred_eq, mul_eq_zero, sub_eq_zero] at hy ⊢
      rcases hy with hy | hy
      · exact absurd hy (by unfold walshSign; split_ifs <;> norm_num)
      · exact hy)
  exact hc

/-- **Proposition 7.3** of arXiv:1502.02975 (Property 4.3 of Ramos): for `d ≥ 1`,
`n_1, …, n_k ≤ d - 1` and masses `μ_1, …, μ_j` of which the first has a unique bisecting
hyperplane in every direction, the test map `Φ` is antipodal. The antipodality of `U^{⊕j} ∘ ψ`
in the component with index `(i_1, …, i_k)` (for any mass) with respect to the `q`-th ball is
`i_q`, so the rows of its antipodality matrix `ramosMatrix` are all vectors of `(ℤ/2)^k`, each
repeated `j` times; for `Φ`, with values in `U_k^{⊕j}`, the rows of `ramosMatrixU` are all vectors
of `(ℤ/2)^k` except `0`, each repeated `j` times. -/
theorem proposition_7_3 [NeZero j] (hd : 1 ≤ d) (hn : ∀ i, n i ≤ d - 1)
    {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) (hu : HasUniqueBisectors (μ 0)) :
    IsAntipodal (ramosTestMap μ n) ∧ IsAntipodalityMatrix (ramosTestMap μ n) ramosMatrixU ∧
      IsAntipodalityMatrix (ramosPsiU μ n) ramosMatrix ∧
      (∀ v : Fin k → ZMod 2,
        (Finset.univ.filter fun p : Fin j × (Fin k → ZMod 2) => ramosMatrix p = v).card = j) ∧
      ∀ v : Fin k → ZMod 2,
        (Finset.univ.filter fun p : Fin j × {i : Fin k → ZMod 2 // i ≠ 0} =>
          ramosMatrixU p = v).card = if v = 0 then 0 else j := by
  -- continuity
  have hψ := continuousOn_ramosPsi hd hn hμ hu
  have hcU : ContinuousOn (ramosPsiU μ n) (ballProd n) := by
    refine continuousOn_pi.2 fun p => ?_
    refine continuousOn_finsetSum _ fun α _ => continuousOn_const.mul ?_
    exact continuousOn_pi.1 (continuousOn_pi.1 hψ p.1) α
  have hcΦ : ContinuousOn (ramosTestMap μ n) (ballProd n) :=
    continuousOn_pi.2 fun p => continuousOn_pi.1 hcU (p.1, p.2.1)
  -- `ψ` at the flipped point
  have hflip : ∀ x ∈ ballProd n, ∀ q, ‖x q‖ = 1 → ∀ l α,
      ramosPsi μ n (Function.update x q (-x q)) l α =
        ramosPsi μ n x l (α + Pi.single q 1) := by
    intro x hx q hq l α
    have hN : ramosNormal d (Function.update x q (-x q)) =
        Function.update (ramosNormal d x) q (-ramosNormal d x q) := by
      funext i
      rcases eq_or_ne i q with rfl | h
      · simp [ramosNormal, hemi_neg hq]
      · simp [ramosNormal, Function.update_of_ne h]
    have hB : (fun i => bisector (μ 0) (ramosNormal d (Function.update x q (-x q)) i)) =
        Function.update (fun i => bisector (μ 0) (ramosNormal d x i)) q
          (-bisector (μ 0) (ramosNormal d x q)) := by
      funext i
      rw [hN]
      rcases eq_or_ne i q with rfl | h
      · simp [hu.bisector_neg (hμ 0) (ramosNormal_ne_zero hd hn hx i)]
      · simp [Function.update_of_ne h]
    simp only [ramosPsi]
    rw [hB, hN, closedOrthant_update_neg]
  have hU : IsAntipodalityMatrix (ramosPsiU μ n) ramosMatrix := by
    intro p q
    refine ⟨hcU, fun x hx hq => ?_⟩
    simp only [ramosPsiU, ramosMatrix]
    rw [show ramosPsi μ n (Function.update x q (-x q)) p.1 =
      fun α => ramosPsi μ n x p.1 (α + Pi.single q 1) from funext (hflip x hx q hq p.1),
      walshU_translate]
  have hΦ : IsAntipodalityMatrix (ramosTestMap μ n) ramosMatrixU := fun p q =>
    ⟨hcΦ, fun x hx hq => (hU (p.1, p.2.1) q).2 x hx hq⟩
  refine ⟨(isAntipodal_iff_exists_isAntipodalityMatrix _).2 ⟨_, hΦ⟩, hΦ, hU, fun v => ?_,
    fun v => ?_⟩
  · have : (Finset.univ.filter fun p : Fin j × (Fin k → ZMod 2) => ramosMatrix p = v) =
        Finset.univ ×ˢ {v} := by
      ext ⟨a, b⟩
      simp [ramosMatrix, eq_comm]
    rw [this, card_product, Finset.card_singleton, card_univ, Fintype.card_fin, mul_one]
  · split_ifs with hv
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hp
      exact p.2.2 (hp.trans hv)
    · have : (Finset.univ.filter fun p : Fin j × {i : Fin k → ZMod 2 // i ≠ 0} =>
          ramosMatrixU p = v) =
          Finset.univ ×ˢ {⟨v, hv⟩} := by
        ext ⟨a, b⟩
        simp [ramosMatrixU, Subtype.ext_iff, eq_comm]
      rw [this, card_product, Finset.card_singleton, card_univ, Fintype.card_fin, mul_one]

end GHRTopology
