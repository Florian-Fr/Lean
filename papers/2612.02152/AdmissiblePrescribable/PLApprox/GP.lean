module

public import AdmissiblePrescribable.PLApprox.Generic

@[expose] public section

/-!
# Generic interpolations are in general position (PLApproxInput, step 5)

For `Y ∈ Gen N d r m` (`InjD` for all admissible tuples), `interp m Y` is a general-position PL
map for `Π_r^{d₁,…,d_r}(K)` (`isGP_interp`).

Let `x` be an `r`-fold coincidence on a cell `σ₁ × ⋯ × σ_r`, and let `Dₐ` be the carrier of `xₐ`
(the lattice points of positive weight). The `Dₐ` are pairwise disjoint, `#Dₐ ≤ #σₐ`
(`card_carrierL_le`: the points `pt b`, `b ∈ Dₐ`, are linearly independent in `ℝ^{σₐ}`), and the
weights `ψ b xₐ` solve `∑_{b ∈ Dₐ} ψ b xₐ • Ŷ b = (y, 1)`. Genericity then gives:
* no coincidences if `∑ #Dₐ ≤ (r - 1)(d + 1)` (`not_coin`), in particular on cells of dimension
  `< (r - 1) d`;
* on cells of dimension `(r - 1) d`, `#Dₐ = #σₐ`, so `xₐ` lies in the open face (`openFace`), the
  solutions of the linear system are unique up to scaling (`eq_smul_of_full`), so coincidences
  are finite, `interp` is affine near `xₐ` in `σₐ` (the carrier is locally constant), and the
  intersection matrix is invertible (`localSign ≠ 0`).
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace PLApprox

variable {N d r : ℕ}

/-! ### Vertex values -/

theorem ψ_pt {m : ℕ} (hm : 0 < m) (b b' : Fin N → ℤ) :
    ψ m b' (pt m b) = if b' = b then 1 else 0 := by
  rw [ψ, uc_pt hm]
  split_ifs with h
  · subst h
    have e : ((fun i => (b' i : ℝ)) - fun i => (b' i : ℝ)) = 0 := sub_self _
    rw [e]
    have h0 : Kuhn.spread (0 : Fin N → ℝ) ≤ 0 :=
      Kuhn.spread_le fun o o' => by cases o <;> cases o' <;> simp
    exact le_antisymm (Kuhn.hat_le_one _) (le_max_of_le_right (by linarith))
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine le_antisymm (not_lt.1 fun hpos => hi ?_) (Kuhn.hat_nonneg _)
    have h1 := Kuhn.abs_lt_one_of_hat_pos hpos i
    simp only [Pi.sub_apply] at h1
    rw [← Int.cast_sub, ← Int.cast_abs] at h1
    have h2 : |b i - b' i| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega

theorem interp_pt {m : ℕ} (hm : 0 < m) (Y : (Fin N → ℤ) → Fin d → ℝ) {b : Fin N → ℤ}
    (hb : b ∈ Lat N m) : interp m Y (pt m b) = Y b := by
  simp [interp, ψ_pt hm, ite_smul, sum_ite_eq', hb]

/-! ### Carriers are linearly independent -/

theorem carrierL_eq_image (m : ℕ) (x : Fin (N + 1) → ℝ) :
    carrierL m x = (univ.filter fun j : Fin (N + 1) => kv m x j ∈ carrierL m x).image
      fun j : Fin (N + 1) => kv m x j := by
  ext b
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hb
    obtain ⟨j, hj, rfl, -⟩ := exists_kv_of_ψ_pos (mem_filter.1 hb).2
    exact ⟨⟨j, by omega⟩, hb, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact hj

theorem carrierL_affInd {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) (g : (Fin N → ℤ) → ℝ)
    (h0 : ∑ b ∈ carrierL m x, g b = 0) (h1 : ∑ b ∈ carrierL m x, g b • pt m b = 0) :
    ∀ b ∈ carrierL m x, g b = 0 := by
  have hinj : Set.InjOn (fun j : Fin (N + 1) => kv m x j)
      ↑(univ.filter fun j : Fin (N + 1) => kv m x j ∈ carrierL m x) :=
    fun j _ j' _ h => Fin.ext (kv_injective m x (Nat.lt_succ_iff.1 j.2)
      (Nat.lt_succ_iff.1 j'.2) h)
  rw [carrierL_eq_image, sum_image hinj] at h0 h1
  have := affineIndependent_iff.1 (affineIndependent_kv hm x) _ (fun j => g (kv m x j)) h0 h1
  intro b hb
  rw [carrierL_eq_image, mem_image] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  exact this j hj

/-- The restriction to the coordinates in `σ`. -/
def restr (σ : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (↥σ → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

theorem restr_apply (σ : Finset (Fin (N + 1))) (y : Fin (N + 1) → ℝ) (v : ↥σ) :
    restr σ y v = y v := rfl

theorem eq_zero_of_mem_face {σ : Finset (Fin (N + 1))} {y : Fin (N + 1) → ℝ} (hy : y ∈ face σ)
    {v : Fin (N + 1)} (hv : v ∉ σ) : y v = 0 :=
  notMem_supp.1 fun h => hv (hy.2 h)

section Carrier

variable {m : ℕ} {σ : Finset (Fin (N + 1))} {D : Finset (Fin N → ℤ)}

theorem linearIndependent_restr (hface : ∀ b ∈ D, pt m b ∈ face σ)
    (haff : ∀ g : (Fin N → ℤ) → ℝ, ∑ b ∈ D, g b = 0 → ∑ b ∈ D, g b • pt m b = 0 →
      ∀ b ∈ D, g b = 0) :
    LinearIndependent ℝ fun b : ↥D => restr σ (pt m b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  let g' : (Fin N → ℤ) → ℝ := fun b => if h : b ∈ D then g ⟨b, h⟩ else 0
  have hsum : ∀ F : (Fin N → ℤ) → ℝ, ∑ b : ↥D, g b * F b = ∑ b ∈ D, g' b * F b := by
    intro F
    rw [← sum_coe_sort D]
    refine sum_congr rfl fun b _ => ?_
    simp [g', b.2]
  have h1 : ∑ b ∈ D, g' b • pt m b = 0 := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hv : v ∈ σ
    · have := congrFun hg ⟨v, hv⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restr_apply, Pi.zero_apply] at this
      rw [← hsum fun b => pt m b v]
      exact this
    · exact sum_eq_zero fun b hb => by rw [eq_zero_of_mem_face (hface b hb) hv, mul_zero]
  have h0 : ∑ b ∈ D, g' b = 0 := by
    have e : ∀ b ∈ D, g' b = ∑ v, g' b * pt m b v := fun b hb => by
      rw [← mul_sum, (hface b hb).1.2, mul_one]
    rw [sum_congr rfl e, sum_comm]
    refine sum_eq_zero fun v _ => ?_
    have := congrFun h1 v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  have := haff g' h0 h1 b b.2
  simpa [g', b.2] using this

theorem card_le_of_face (hface : ∀ b ∈ D, pt m b ∈ face σ)
    (haff : ∀ g : (Fin N → ℤ) → ℝ, ∑ b ∈ D, g b = 0 → ∑ b ∈ D, g b • pt m b = 0 →
      ∀ b ∈ D, g b = 0) : #D ≤ #σ := by
  have := (linearIndependent_restr hface haff).fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem exists_coeffs (hface : ∀ b ∈ D, pt m b ∈ face σ)
    (haff : ∀ g : (Fin N → ℤ) → ℝ, ∑ b ∈ D, g b = 0 → ∑ b ∈ D, g b • pt m b = 0 →
      ∀ b ∈ D, g b = 0) (hcard : #D = #σ) (hne : D.Nonempty) (t : Fin (N + 1) → ℝ)
    (ht : ∀ v ∉ σ, t v = 0) : ∃ c : (Fin N → ℤ) → ℝ, t = ∑ b ∈ D, c b • pt m b := by
  classical
  have hli := linearIndependent_restr hface haff
  have : Nonempty ↥D := hne.to_subtype
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (by simp [Module.finrank_fintype_fun_eq_card, hcard])
  refine ⟨fun b => if h : b ∈ D then B.repr (restr σ t) ⟨b, h⟩ else 0, ?_⟩
  have hrep := B.sum_repr (restr σ t)
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hrep
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v ∈ σ
  · have h1 := congrFun hrep ⟨v, hv⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restr_apply] at h1
    rw [← h1, ← sum_coe_sort D]
    refine sum_congr rfl fun b _ => ?_
    simp [b.2]
  · rw [ht v hv]
    exact (sum_eq_zero fun b hb => by rw [eq_zero_of_mem_face (hface b hb) hv, mul_zero]).symm

end Carrier

theorem pt_mem_face_of_carrierL {m : ℕ} (hm : 0 < m) {σ : Finset (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) {b : Fin N → ℤ} (hb : b ∈ carrierL m x) :
    pt m b ∈ face σ := by
  obtain ⟨hbL, hψ⟩ := mem_filter.1 hb
  have h := pt_mem_face hm hx.1 hbL hψ
  exact ⟨h.1, h.2.trans hx.2⟩

theorem card_carrierL_le {m : ℕ} (hm : 0 < m) {σ : Finset (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) : #(carrierL m x) ≤ #σ :=
  card_le_of_face (fun _ hb => pt_mem_face_of_carrierL hm hx hb) (carrierL_affInd hm x)

/-! ### Lifted sums -/

/-- `(y, s) ∈ ℝ^{d+1}`. -/
def liftw (y : Fin d → ℝ) (s : ℝ) : Fin (d + 1) → ℝ :=
  fun k => if h : (k : ℕ) < d then y ⟨k, h⟩ else s

theorem sum_smul_hatY (Y : (Fin N → ℤ) → Fin d → ℝ) (S : Finset (Fin N → ℤ))
    (w : (Fin N → ℤ) → ℝ) :
    ∑ b ∈ S, w b • hatY Y b = liftw (∑ b ∈ S, w b • Y b) (∑ b ∈ S, w b) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hatY, liftw]
  split_ifs <;> simp

theorem sum_carrierL_ψ {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    ∑ b ∈ carrierL m x, ψ m b x = 1 := by
  have := sum_carrierL m x fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at this
  rw [this, sum_ψ hx]

theorem sum_carrierL_hatY {m : ℕ} (Y : (Fin N → ℤ) → Fin d → ℝ) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ Simplex N) :
    ∑ b ∈ carrierL m x, ψ m b x • hatY Y b = liftw (interp m Y x) 1 := by
  rw [sum_smul_hatY, sum_carrierL_ψ hx, interp, sum_carrierL]

/-! ### Uniqueness of solutions -/

/-- **Uniqueness up to scaling.** For a disjoint tuple with `∑ #Dᵢ = (r - 1)(d + 1) + 1`, the
solutions of `∑_{b ∈ Dᵢ} cᵢ b • Ŷ b = v'` (for all `i`) are multiples of any solution `λ` with
`λ a₀ b₀ ≠ 0`. -/
theorem eq_smul_of_full {m : ℕ} {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r m)
    {D : Fin r → Finset (Fin N → ℤ)} (hDL : ∀ i, D i ⊆ Lat N m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hcard : ∀ i, #(D i) ≤ d + 1)
    (hsum : ∑ i, #(D i) = (r - 1) * (d + 1) + 1)
    {lam : Fin r → (Fin N → ℤ) → ℝ} {v : Fin (d + 1) → ℝ}
    (hlam : ∀ i, ∑ b ∈ D i, lam i b • hatY Y b = v) {a₀ : Fin r} {b₀ : Fin N → ℤ}
    (hb₀ : b₀ ∈ D a₀) (hlam₀ : lam a₀ b₀ ≠ 0)
    {c : Fin r → (Fin N → ℤ) → ℝ} {v' : Fin (d + 1) → ℝ}
    (hc : ∀ i, ∑ b ∈ D i, c i b • hatY Y b = v') :
    ∀ i, ∀ b ∈ D i, c i b = (c a₀ b₀ / lam a₀ b₀) * lam i b := by
  classical
  set s := c a₀ b₀ / lam a₀ b₀ with hs
  let D' : Fin r → Finset (Fin N → ℤ) := Function.update D a₀ ((D a₀).erase b₀)
  have hsub : ∀ i, D' i ⊆ D i := by
    intro i
    by_cases hi : i = a₀
    · subst hi
      simp only [D', Function.update_self]
      exact erase_subset _ _
    · simp only [D', Function.update_of_ne hi]
      exact subset_rfl
  have hadm : Adm d m D' := by
    refine ⟨fun i => (hsub i).trans (hDL i), fun i j hij => (hdisj i j hij).mono (hsub i)
      (hsub j), fun i => (card_le_card (hsub i)).trans (hcard i), ?_⟩
    have e1 : ∑ i, #(D' i) = #((D a₀).erase b₀) + ∑ i ∈ univ.erase a₀, #(D i) := by
      rw [← add_sum_erase _ _ (mem_univ a₀)]
      congr 1
      · simp [D']
      · exact sum_congr rfl fun i hi => by simp [D', Function.update_of_ne (ne_of_mem_erase hi)]
    have e2 : ∑ i, #(D i) = #(D a₀) + ∑ i ∈ univ.erase a₀, #(D i) :=
      (add_sum_erase _ _ (mem_univ a₀)).symm
    rw [card_erase_of_mem hb₀] at e1
    have := card_pos.2 ⟨b₀, hb₀⟩
    omega
  let c' : Fin r → (Fin N → ℤ) → ℝ := fun i b => c i b - s * lam i b
  have hc'0 : c' a₀ b₀ = 0 := by
    simp only [c', hs]
    field_simp
    ring
  have hc' : ∀ i, ∑ b ∈ D' i, c' i b • hatY Y b = v' - s • v := by
    intro i
    have e : ∑ b ∈ D' i, c' i b • hatY Y b = ∑ b ∈ D i, c' i b • hatY Y b := by
      by_cases hi : i = a₀
      · subst hi
        simp only [D', Function.update_self]
        exact sum_erase _ (by rw [hc'0, zero_smul])
      · simp only [D', Function.update_of_ne hi]
    rw [e, ← hc i, ← hlam i, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [c', sub_smul, smul_smul]
  have h0 := InjD.eq_zero (hY D' hadm) c' _ hc'
  intro i b hb
  by_cases hib : i = a₀ ∧ b = b₀
  · obtain ⟨rfl, rfl⟩ := hib
    simp only [hs]
    field_simp
  · have hb' : b ∈ D' i := by
      by_cases hi : i = a₀
      · subst hi
        simp only [D', Function.update_self]
        exact mem_erase.2 ⟨fun h => hib ⟨rfl, h⟩, hb⟩
      · simpa only [D', Function.update_of_ne hi] using hb
    have := h0 i b hb'
    simp only [c'] at this
    linarith

/-! ### Coincidences -/

section Coin

variable {m : ℕ} {Y : (Fin N → ℤ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))}
  {x : Fin r → Fin (N + 1) → ℝ}

theorem coin_disjoint (hm : 0 < m) (hσd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hx : ∀ i, x i ∈ face (σ i)) :
    ∀ i j, i ≠ j → Disjoint (carrierL m (x i)) (carrierL m (x j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro b hbi hbj
  have h1 := pt_mem_face_of_carrierL hm (hx i) hbi
  have h2 := pt_mem_face_of_carrierL hm (hx j) hbj
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex h1.1
  exact Finset.disjoint_left.1 (hσd i j hij) (h1.2 hv) (h2.2 hv)

theorem coin_eq (hx : x ∈ interPts (interp m Y) σ) (i i₀ : Fin r) :
    ∑ b ∈ carrierL m (x i), ψ m b (x i) • hatY Y b = liftw (interp m Y (x i₀)) 1 := by
  rw [sum_carrierL_hatY Y (hx.1 i).1, hx.2 i i₀]

/-- **No coincidences on small carriers.** -/
theorem not_coin (hm : 0 < m) (hr : 1 ≤ r) (hY : Y ∈ Gen N d r m)
    (hσd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hcard : ∀ i, #(σ i) ≤ d + 1)
    (hx : x ∈ interPts (interp m Y) σ)
    (hsum : ∑ i, #(carrierL m (x i)) ≤ (r - 1) * (d + 1)) : False := by
  let i₀ : Fin r := ⟨0, hr⟩
  have h0 := InjD.eq_zero (hY _ ⟨fun i => filter_subset _ _, coin_disjoint hm hσd hx.1,
    fun i => (card_carrierL_le hm (hx.1 i)).trans (hcard i), hsum⟩) (fun i b => ψ m b (x i))
    (liftw (interp m Y (x i₀)) 1) fun i => coin_eq hx i i₀
  have := sum_carrierL_ψ (m := m) (hx.1 i₀).1
  have h2 : ∑ b ∈ carrierL m (x i₀), ψ m b (x i₀) = 0 := sum_eq_zero (h0 i₀)
  rw [h2] at this
  exact zero_ne_one this

/-- `interp` is affine near a point with a full carrier. -/
theorem exists_affine_near (hm : 0 < m) (Y : (Fin N → ℤ) → Fin d → ℝ) {τ : Finset (Fin (N + 1))}
    {y : Fin (N + 1) → ℝ} (hfull : #(carrierL m y) = #τ) :
    ∃ A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      (∃ ε > 0, ∀ z ∈ face τ, dist z y < ε → interp m Y z = A z) ∧
        ∀ b ∈ carrierL m y, A (pt m b) = Y b := by
  obtain ⟨A, hA⟩ := exists_affine_interp_KS m Y (kfl m y) (kperm m y)
  have hU : IsOpen (⋂ b ∈ carrierL m y, {z : Fin (N + 1) → ℝ | 0 < ψ m b z}) :=
    isOpen_biInter_finset fun b _ => isOpen_lt continuous_const (continuous_ψ m b)
  have hyU : y ∈ ⋂ b ∈ carrierL m y, {z : Fin (N + 1) → ℝ | 0 < ψ m b z} :=
    Set.mem_iInter₂.2 fun b hb => (mem_filter.1 hb).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hyU
  refine ⟨A, ⟨ε, hε, fun z hz hdz => ?_⟩, fun b hb => ?_⟩
  · have hzU := Set.mem_iInter₂.1 (hball (Metric.mem_ball.2 hdz))
    have hsub : carrierL m y ⊆ carrierL m z := fun b hb =>
      mem_filter.2 ⟨(mem_filter.1 hb).1, hzU b hb⟩
    have heq : carrierL m z = carrierL m y :=
      (eq_of_subset_of_card_le hsub ((card_carrierL_le hm hz).trans hfull.ge)).symm
    have hconv : z ∈ convexHull ℝ (↑(carrier m y) : Set (Fin (N + 1) → ℝ)) := by
      have := mem_convexHull_carrier (m := m) hm hz.1
      rwa [carrier, heq] at this
    exact hA z (convexHull_min (carrier_subset_KS hm y) (convex_KS _ _ _) hconv)
  · rw [← interp_pt hm Y (mem_filter.1 hb).1]
    exact (hA _ (carrier_subset_KS hm y (mem_coe.2 (mem_image_of_mem _ hb)))).symm

end Coin

/-! ### The intersection matrix -/

theorem minV_mem' {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : minV s ∈ s := by
  unfold minV
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact min'_mem _ _

theorem sum_colSet {M : Type*} [AddCommMonoid M] (σ : Fin r → Finset (Fin (N + 1)))
    (F : ColIdx r → M) :
    ∑ c ∈ colSet d σ, F c = ∑ j : Fin r, ∑ v ∈ (σ j).erase (minV (σ j)),
        F (toLex ((j : WithTop (Fin r)), (v : ℕ))) +
      ∑ k : Fin d, F (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
  have hdisj : Disjoint (univ.biUnion fun j : Fin r =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)))
      ((univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
    rw [disjoint_left]
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
    simp at hk
  have hpd : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun j =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    exact hij h.1.symm
  rw [colSet, sum_union hdisj, sum_biUnion hpd,
    sum_image (fun k _ k' _ h => by simpa [Fin.val_inj] using h)]
  congr 1
  exact sum_congr rfl fun j _ => sum_image fun v _ w _ h => by simpa [Fin.val_inj] using h

theorem colVec_blk (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) (j : Fin r) (v : ℕ) (a : Fin r × Fin d) :
    colVec f σ x (toLex ((j : WithTop (Fin r)), v)) a =
      if j = a.1 then lineDeriv ℝ f (x a.1) (vertVec v - vertVec (minV (σ a.1) : ℕ)) a.2
      else 0 := by
  simp [colVec]

theorem colVec_top (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) (k : ℕ) (a : Fin r × Fin d) :
    colVec f σ x (toLex ((⊤ : WithTop (Fin r)), k)) a = if (a.2 : ℕ) = k then 1 else 0 := by
  unfold colVec
  split_ifs <;> simp_all

theorem sum_vertVec (v : Fin (N + 1)) : ∑ u : Fin (N + 1), vertVec (N := N) (v : ℕ) u = 1 := by
  simp [vertVec, Fin.val_inj]

/-- **The local sign is nonzero** at a coincidence with full carriers. -/
theorem localSign_ne_zero {m : ℕ} (hm : 0 < m) (hr : 1 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) {σ : Fin r → Finset (Fin (N + 1))} (hne : ∀ i, (σ i).Nonempty)
    (hσd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hcardσ : ∀ i, #(σ i) ≤ d + 1)
    (hdim : prodDim σ = (r - 1) * d) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts (interp m Y) σ) (hfull : ∀ i, #(carrierL m (x i)) = #(σ i))
    (hopen : ∀ i, x i ∈ openFace (σ i)) (A : Fin r → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hA1 : ∀ i, ∃ ε > 0, ∀ z ∈ face (σ i), dist z (x i) < ε → interp m Y z = A i z)
    (hA2 : ∀ i, ∀ b ∈ carrierL m (x i), A i (pt m b) = Y b) :
    localSign (interp m Y) σ x ≠ 0 := by
  classical
  have hsumσ : ∑ i, #(σ i) = prodDim σ + r := by
    calc ∑ i, #(σ i) = ∑ i, ((#(σ i) - 1) + 1) :=
          sum_congr rfl fun i _ => (Nat.sub_add_cancel (card_pos.2 (hne i))).symm
      _ = prodDim σ + r := by rw [sum_add_distrib, prodDim]; simp [dims]
  have hcol : #(colSet d σ) = r * d := by
    rw [card_colSet, hdim]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [localSign, dite_eq_left_of_eq_true (eq_true hcol)]
  have hdet : (interMatrix (interp m Y) σ x hcol).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let ι : Fin r × Fin d → ColIdx r :=
      fun b => (colSet d σ).orderEmbOfFin hcol (finProdFinEquiv b)
    have hιinj : Function.Injective ι := fun b b' h =>
      finProdFinEquiv.injective (((colSet d σ).orderEmbOfFin hcol).injective h)
    have hιmem : ∀ b, ι b ∈ colSet d σ := fun b => orderEmbOfFin_mem _ _ _
    let W : ColIdx r → ℝ := fun c => ∑ b, if ι b = c then w b else 0
    have hWι : ∀ b, W (ι b) = w b := fun b => by
      simp only [W]
      rw [Fintype.sum_eq_single b fun b' hb' => by
        rw [ite_eq_right_iff]
        exact fun h => absurd (hιinj h) hb']
      simp
    have hW : ∀ a, ∑ c ∈ colSet d σ, W c * colVec (interp m Y) σ x c a = 0 := by
      intro a
      have := congrFun hMw a
      simp only [Matrix.mulVec, dotProduct, interMatrix, Matrix.of_apply, Pi.zero_apply] at this
      simp only [W, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine (sum_congr rfl fun b _ => ?_).trans this
      rw [sum_ite_eq]
      simp only [hιmem b, ↓reduceIte]
      exact mul_comm _ _
    have hcoord : ∀ j k, ∑ v ∈ (σ j).erase (minV (σ j)),
        W (toLex ((j : WithTop (Fin r)), (v : ℕ))) *
          lineDeriv ℝ (interp m Y) (x j) (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) k +
        W (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) = 0 := by
      intro j k
      have := hW (j, k)
      rw [sum_colSet] at this
      simp only [colVec_blk, colVec_top] at this
      rw [Fintype.sum_eq_single j (fun j' hj' => sum_eq_zero fun v _ => by simp [hj']),
        Fintype.sum_eq_single k (fun k' hk' => by simp [Fin.val_inj, Ne.symm hk'])] at this
      simpa using this
    have hlin : ∀ j, ∀ v ∈ σ j, lineDeriv ℝ (interp m Y) (x j)
        (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) =
        (A j).linear (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) := by
      intro j v hv
      obtain ⟨ε, hε, hA⟩ := hA1 j
      exact lineDeriv_eq_of_isAffineNear (hopen j) hε hA (minV_mem' (hne j)) hv
    let t : Fin r → Fin (N + 1) → ℝ := fun j => ∑ v ∈ (σ j).erase (minV (σ j)),
      W (toLex ((j : WithTop (Fin r)), (v : ℕ))) • (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ))
    let ω : Fin d → ℝ := fun k => W (toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))
    have htω : ∀ j, (A j).linear (t j) = -ω := by
      intro j
      funext k
      have := hcoord j k
      simp only [t, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, ω]
      rw [← eq_neg_iff_add_eq_zero.2 this]
      refine sum_congr rfl fun v hv => ?_
      rw [hlin j v (mem_of_mem_erase hv)]
    have ht0 : ∀ j, ∀ u ∉ σ j, t j u = 0 := by
      intro j u hu
      simp only [t, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      refine sum_eq_zero fun v hv => ?_
      have h1 : (u : ℕ) ≠ (v : ℕ) := fun h => hu (by rw [Fin.ext h]; exact mem_of_mem_erase hv)
      have h2 : (u : ℕ) ≠ (minV (σ j) : ℕ) := fun h => hu (by rw [Fin.ext h]; exact minV_mem' (hne j))
      simp [vertVec, h1, h2]
    have hcoef : ∀ j, ∃ c : (Fin N → ℤ) → ℝ, t j = ∑ b ∈ carrierL m (x j), c b • pt m b :=
      fun j => exists_coeffs (fun _ hb => pt_mem_face_of_carrierL hm (hx.1 j) hb)
        (carrierL_affInd hm (x j)) (hfull j)
        (card_pos.1 (by rw [hfull j]; exact card_pos.2 (hne j))) (t j) (ht0 j)
    choose c hc using hcoef
    have hcsum : ∀ j, ∑ b ∈ carrierL m (x j), c j b = 0 := by
      intro j
      have h1 : ∑ u, t j u = 0 := by
        simp only [t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [sum_comm]
        refine sum_eq_zero fun v _ => ?_
        rw [← mul_sum, sum_sub_distrib, sum_vertVec, sum_vertVec, sub_self, mul_zero]
      have h2 : ∑ u, t j u = ∑ b ∈ carrierL m (x j), c j b := by
        rw [hc j]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_comm]
        refine sum_congr rfl fun b hb => ?_
        rw [← mul_sum, (pt_mem_face_of_carrierL hm (hx.1 j) hb).1.2, mul_one]
      rw [← h2, h1]
    have hAlin : ∀ j, (A j).linear (t j) = ∑ b ∈ carrierL m (x j), c j b • Y b := by
      intro j
      rw [hc j, map_sum]
      have e : ∀ b, (A j).linear (pt m b) = A j (pt m b) - A j 0 := fun b => by
        have := (A j).linear_apply_vsub (pt m b) 0
        rwa [vsub_eq_sub, vsub_eq_sub, sub_zero] at this
      simp only [map_smul, e, smul_sub, sum_sub_distrib, ← sum_smul, hcsum j, zero_smul, sub_zero]
      exact sum_congr rfl fun b hb => by rw [hA2 j b hb]
    have hhat : ∀ j, ∑ b ∈ carrierL m (x j), c j b • hatY Y b = liftw (-ω) 0 := by
      intro j
      rw [sum_smul_hatY, ← hAlin j, htω j, hcsum j]
    let i₀ : Fin r := ⟨0, hr⟩
    obtain ⟨b₀, hb₀⟩ := card_pos.1 (by rw [hfull i₀]; exact card_pos.2 (hne i₀))
    have hψ₀ : ψ m b₀ (x i₀) ≠ 0 := (mem_filter.1 hb₀).2.ne'
    have hsum : ∑ i, #(carrierL m (x i)) = (r - 1) * (d + 1) + 1 := by
      rw [sum_congr rfl fun i _ => hfull i, hsumσ, hdim]
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hsc := eq_smul_of_full hY (fun i => filter_subset _ _) (coin_disjoint hm hσd hx.1)
      (fun i => (card_carrierL_le hm (hx.1 i)).trans (hcardσ i)) hsum
      (fun i => coin_eq hx i i₀) hb₀ hψ₀ hhat
    have hs0 : c i₀ b₀ / ψ m b₀ (x i₀) = 0 := by
      have h1 := hcsum i₀
      have h2 : ∑ b ∈ carrierL m (x i₀), c i₀ b = ∑ b ∈ carrierL m (x i₀),
          (c i₀ b₀ / ψ m b₀ (x i₀)) * ψ m b (x i₀) := sum_congr rfl (hsc i₀)
      rw [h2, ← mul_sum, sum_carrierL_ψ (hx.1 i₀).1, mul_one] at h1
      exact h1
    have hc0 : ∀ j, ∀ b ∈ carrierL m (x j), c j b = 0 := fun j b hb => by
      rw [hsc j b hb, hs0, zero_mul]
    have ht : ∀ j, t j = 0 := fun j => by
      rw [hc j]
      exact sum_eq_zero fun b hb => by rw [hc0 j b hb, zero_smul]
    have hω : ω = 0 := by
      have := htω i₀
      rw [ht i₀, map_zero] at this
      exact neg_eq_zero.1 this.symm
    have hWc : ∀ c ∈ colSet d σ, W c = 0 := by
      intro c hcm
      rcases mem_colSet.1 hcm with ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
      · have h1 := congrFun (ht j) v
        simp only [t, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Pi.zero_apply] at h1
        have hvmin : v ≠ minV (σ j) := ne_of_mem_erase hv
        rw [Finset.sum_eq_single v (fun v' _ hv' => by
            simp [vertVec, Fin.val_inj, Ne.symm hv', hvmin])
          (fun h => absurd hv h)] at h1
        simpa [vertVec, Fin.val_inj, hvmin] using h1
      · exact congrFun hω k
    exact hw (funext fun b => by rw [← hWι b, hWc _ (hιmem b)]; rfl)
  intro h0
  apply hdet
  rcases hs : SignType.sign (interMatrix (interp m Y) σ x hcol).det with _ | _ | _
  · exact sign_eq_zero_iff.1 hs
  · rw [hs] at h0
    simp at h0
  · rw [hs] at h0
    simp at h0

/-! ### General position -/

/-- **Generic interpolations are in general position.** -/
theorem isGP_interp {m : ℕ} (hm : 0 < m) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hdd : ∀ i, dd i ≤ d)
    (K : Cx N) {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r m) :
    IsGP K dd (interp m Y) := by
  classical
  have hcardσ : ∀ σ : Fin r → Finset (Fin (N + 1)), IsPiCell K dd σ → ∀ i, #(σ i) ≤ d + 1 := by
    intro σ hσ i
    obtain ⟨π, hπ⟩ := hσ.2.2
    exact (hπ i).trans (by have := hdd (π i); omega)
  have hsumσ : ∀ σ : Fin r → Finset (Fin (N + 1)), IsPiCell K dd σ →
      ∑ i, #(σ i) = prodDim σ + r := by
    intro σ hσ
    calc ∑ i, #(σ i) = ∑ i, ((#(σ i) - 1) + 1) :=
          sum_congr rfl fun i _ => (Nat.sub_add_cancel (card_pos.2 (hσ.nonempty i))).symm
      _ = prodDim σ + r := by rw [sum_add_distrib, prodDim]; simp [dims]
  have hrd : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := by ring
  refine ⟨isPLOn_interp hm K Y, (continuous_interp m Y).continuousOn, fun σ hσ hlt => ?_,
    fun σ hσ => ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    refine not_coin hm (by omega) hY hσ.2.1 (hcardσ σ hσ) hx ?_
    have h1 : ∑ i, #(carrierL m (x i)) ≤ ∑ i, #(σ i) :=
      sum_le_sum fun i _ => card_carrierL_le hm (hx.1 i)
    have h2 := hsumσ σ hσ
    omega
  · obtain ⟨hσ, hdim⟩ := hσ
    have hfull : ∀ x ∈ interPts (interp m Y) σ, ∀ i, #(carrierL m (x i)) = #(σ i) := by
      intro x hx
      by_contra hne
      simp only [not_forall] at hne
      obtain ⟨i, hi⟩ := hne
      have hlt : ∑ i, #(carrierL m (x i)) < ∑ i, #(σ i) :=
        sum_lt_sum (fun j _ => card_carrierL_le hm (hx.1 j))
          ⟨i, mem_univ _, lt_of_le_of_ne (card_carrierL_le hm (hx.1 i)) hi⟩
      refine not_coin hm (by omega) hY hσ.2.1 (hcardσ σ hσ) hx ?_
      have h2 := hsumσ σ hσ
      omega
    have hopen : ∀ x ∈ interPts (interp m Y) σ, ∀ i, x i ∈ openFace (σ i) := by
      intro x hx i
      refine ⟨(hx.1 i).1, eq_of_subset_of_card_le (hx.1 i).2 ?_⟩
      rw [← hfull x hx i]
      exact card_carrierL_le hm (mem_face_supp (hx.1 i).1)
    have hnear : ∀ x ∈ interPts (interp m Y) σ, ∀ i, ∃ A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
        (∃ ε > 0, ∀ z ∈ face (σ i), dist z (x i) < ε → interp m Y z = A z) ∧
          ∀ b ∈ carrierL m (x i), A (pt m b) = Y b :=
      fun x hx i => exists_affine_near hm Y (hfull x hx i)
    refine ⟨?_, fun x hx => ⟨fun i => ⟨hopen x hx i, ?_⟩, ?_⟩⟩
    · let F : (Fin r → Fin (N + 1) → ℝ) → (Fin r → Finset (Fin N → ℤ)) :=
        fun x i => carrierL m (x i)
      refine Set.Finite.of_finite_image (f := F) ?_ fun x hx x' hx' hxx' => ?_
      · refine (Finset.finite_toSet (Fintype.piFinset fun _ => (Lat N m).powerset)).subset ?_
        rintro _ ⟨x, -, rfl⟩
        exact Fintype.mem_piFinset.2 fun i => mem_powerset.2 (filter_subset _ _)
      · have hD : ∀ i, carrierL m (x' i) = carrierL m (x i) := fun i => (congrFun hxx' i).symm
        let i₀ : Fin r := ⟨0, by omega⟩
        obtain ⟨b₀, hb₀⟩ := card_pos.1 (by rw [hfull x hx i₀]; exact card_pos.2 (hσ.nonempty i₀))
        have hψ₀ : ψ m b₀ (x i₀) ≠ 0 := (mem_filter.1 hb₀).2.ne'
        have hsum : ∑ i, #(carrierL m (x i)) = (r - 1) * (d + 1) + 1 := by
          rw [sum_congr rfl fun i _ => hfull x hx i, hsumσ σ hσ, hdim]
          omega
        have hc : ∀ i, ∑ b ∈ carrierL m (x i), ψ m b (x' i) • hatY Y b =
            liftw (interp m Y (x' i₀)) 1 := fun i => by
          rw [← hD i]
          exact coin_eq hx' i i₀
        have hsc := eq_smul_of_full hY (fun i => filter_subset _ _) (coin_disjoint hm hσ.2.1 hx.1)
          (fun i => (card_carrierL_le hm (hx.1 i)).trans (hcardσ σ hσ i)) hsum
          (fun i => coin_eq hx i i₀) hb₀ hψ₀ hc
        have hs1 : ψ m b₀ (x' i₀) / ψ m b₀ (x i₀) = 1 := by
          have h1 := sum_carrierL_ψ (m := m) (hx'.1 i₀).1
          rw [hD i₀] at h1
          have h2 : ∑ b ∈ carrierL m (x i₀), ψ m b (x' i₀) = ∑ b ∈ carrierL m (x i₀),
              (ψ m b₀ (x' i₀) / ψ m b₀ (x i₀)) * ψ m b (x i₀) := sum_congr rfl (hsc i₀)
          rw [h2, ← mul_sum, sum_carrierL_ψ (hx.1 i₀).1, mul_one] at h1
          exact h1
        funext i
        have e1 := sum_ψ_smul_pt (m := m) hm (hx.1 i).1
        have e2 := sum_ψ_smul_pt (m := m) hm (hx'.1 i).1
        rw [← sum_carrierL] at e1 e2
        rw [← e1, ← e2, hD i]
        exact sum_congr rfl fun b hb => by rw [hsc i b hb, hs1, one_mul]
    · obtain ⟨A, ⟨ε, hε, hA⟩, -⟩ := hnear x hx i
      exact ⟨ε, hε, A, hA⟩
    · choose A hA using hnear x hx
      exact localSign_ne_zero hm (by omega) hY hσ.nonempty hσ.2.1 (hcardσ σ hσ) hdim hx
        (hfull x hx) (hopen x hx) A (fun i => (hA i).1) fun i => (hA i).2

end PLApprox

end AdmissiblePrescribable

end
