module

public import TopComb.Index.Dihedral.Action
public import TopComb.Index.Dihedral.Avoid

@[expose] public section

/-!
# The homotopy from a reference map to a test map

The `D₄`-action on the ambient space `Amb n` of the join and on the target `Tgt m e`
(`dihedralAct`), and an explicit equivariant homotopy between the joined maps of two `D₄`-maps.

The **standard map** `stdF` has Walsh coordinate `⟨x₀, x₁⟩` at the character `(1, 1)` and all
other Walsh coordinates zero (`walsh11_stdF`); it is a shielded `D₄`-map. The homotopy runs along
the piecewise linear path `(φ, ψ) → (stdF, 0) → (F, G)` (`pathF`, `pathG`) and joins it
(`homotopy`). For shielded `φ`, `F` every map on the path is shielded, and for `t ∈ (0, 1)` the
path has positive `(1, 1)`-coordinates on the diagonal `x₁ = x₀`. So if `(φ, ψ)` and `(F, G)` have
no zeros on the diagonal, the homotopy has no zeros on the non-free part
`{x = 0} ∪ {y = 0} ∪ {x = y} ∪ {x = −y}` of the join for `t ∈ [0, 1]`
(`homotopy_ne_zero_of_not_free`). This replaces the equivariant extension of the homotopy from
the non-free part used in arXiv:1509.02959.
-/

noncomputable section

open Set Finset

namespace TopComb.Dihedral

open Products

variable {n m e : ℕ}

/-- The antipodal map of factor `i` on `Amb n`. -/
def ambNeg (n : ℕ) (i : Fin 2) : Amb n →L[ℝ] Amb n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Function.update z i (-z i)
      map_add' := fun v w => by
        ext1 j; by_cases hj : j = i
        · subst hj; simp [add_comm]
        · simp [hj]
      map_smul' := fun c w => by
        ext1 j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }

/-- The swap on `Amb n`. -/
def ambSwap (n : ℕ) : Amb n →L[ℝ] Amb n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z ∘ Equiv.swap 0 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem ambNeg_apply (i : Fin 2) (z : Amb n) : ambNeg n i z = Function.update z i (-z i) := rfl

theorem ambSwap_apply (z : Amb n) : ambSwap n z = z ∘ Equiv.swap 0 1 := rfl

/-- The `D₄`-action on the join and on the target. -/
def dihedralAct (n m e : ℕ) : D4Act (Amb n) (Tgt m e) where
  A₀ := ambNeg n 0
  A₁ := ambNeg n 1
  Aτ := ambSwap n
  T₀ := tgtNeg m e 0
  T₁ := tgtNeg m e 1
  Tτ := tgtSwap m e
  A₀_A₀ z := by ext1 j; fin_cases j <;> simp [ambNeg_apply]
  A₁_A₁ z := by ext1 j; fin_cases j <;> simp [ambNeg_apply]
  Aτ_Aτ z := by ext1 j; fin_cases j <;> simp [ambSwap_apply]
  A₀_A₁ z := by ext1 j; fin_cases j <;> simp [ambNeg_apply]
  Aτ_A₀ z := by ext1 j; fin_cases j <;> simp [ambNeg_apply, ambSwap_apply]
  T₀_T₀ y := by
    simp only [ContinuousLinearEquiv.coe_coe, tgtNeg_apply, crdNeg_apply]
    ext <;> simp <;> split_ifs <;> simp
  T₁_T₁ y := by
    simp only [ContinuousLinearEquiv.coe_coe, tgtNeg_apply, crdNeg_apply]
    ext <;> simp <;> split_ifs <;> simp
  Tτ_Tτ y := by
    simp only [ContinuousLinearEquiv.coe_coe, tgtSwap_apply, crdSwap_apply]
    ext <;> simp [swap3]
  T₀_T₁ y := by
    simp only [ContinuousLinearEquiv.coe_coe, tgtNeg_apply, crdNeg_apply]
    ext <;> simp <;> split_ifs <;> ring
  Tτ_T₀ y := by
    simp only [ContinuousLinearEquiv.coe_coe, tgtNeg_apply, tgtSwap_apply, crdNeg_apply,
      crdSwap_apply]
    ext l k
    · simp
    · fin_cases k <;> simp [swap3, walshSet, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases l <;> simp

/-- The joined map of a `D₄`-map is equivariant. -/
theorem joinMap_equivariant {F : ℝ → Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : ℝ → Pt n → Fin 2 → Fin e → ℝ} (h : ∀ t, IsD4Map (F t) (G t)) :
    (dihedralAct n m e).Equivariant fun p => joinMap (F p.1) (G p.1) p.2 where
  map_A₀ t z := joinMap_update_neg (h t) z 0
  map_A₁ t z := joinMap_update_neg (h t) z 1
  map_Aτ t z := joinMap_comp_swap (h t) z

/-- Points of the join off the non-free part are free. -/
theorem free_of_ne {z : Amb n} (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) (hd : z 1 ≠ z 0)
    (ha : z 1 ≠ -z 0) : (dihedralAct n m e).Free z := by
  have hn (v : EuclideanSpace ℝ (Fin (n + 1))) (h : -v = v) : v = 0 := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  refine ⟨fun h => h0 ?_, fun h => h1 ?_, fun h => h0 ?_, fun h => hd ?_, fun h => h0 ?_,
    fun h => h0 ?_, fun h => ha ?_⟩ <;>
    (have c0 := congrFun h 0
     have c1 := congrFun h 1
     simp [dihedralAct, ambNeg_apply, ambSwap_apply] at c0 c1)
  · exact hn _ c0
  · exact hn _ c1
  · exact hn _ c0
  · exact c0
  · rw [c1] at c0; rw [c1]; exact hn _ c0
  · rw [← c0] at c1; rw [← c0]; exact hn _ c1
  · rw [← c0]; simp

/-! ### The standard map -/

/-- The standard map: Walsh coordinate `⟨x₀, x₁⟩` at the character `(1, 1)`, zero elsewhere. -/
def stdF (n m : ℕ) (x : Pt n) : Fin m → (Fin 2 → ZMod 2) → ℝ :=
  fun _ β => inner ℝ (x 0 : EuclideanSpace ℝ (Fin (n + 1))) (x 1) * walshSign (β 0 + β 1) / 4

/-- The zero map to `(ℝ^e)²`. -/
def zeroG (n e : ℕ) (_x : Pt n) : Fin 2 → Fin e → ℝ := 0

theorem walshSign_add_one (a : ZMod 2) : walshSign (a + 1) = -walshSign a :=
  Products.walshSign_add_one a

theorem sum_walshSign_add : ∑ β : Fin 2 → ZMod 2, walshSign (β 0 + β 1) = 0 := by
  have h := walsh_translate (fun _ : Fin 2 → ZMod 2 => (1 : ℝ)) (0 : Fin 2) Finset.univ
  simp only [Finset.mem_univ, ite_true, neg_one_mul] at h
  have h' : walsh (fun _ : Fin 2 → ZMod 2 => (1 : ℝ)) Finset.univ = 0 := by linarith
  simpa [walsh, Fin.sum_univ_two] using h'

theorem walsh11_stdF (x : Pt n) (l : Fin m) :
    walsh11 (stdF n m x l) = inner ℝ (x 0 : EuclideanSpace ℝ (Fin (n + 1))) (x 1) := by
  have h (a : ZMod 2) : walshSign a * walshSign a = 1 := by
    rw [← walshSign_add, (by decide : ∀ a : ZMod 2, a + a = 0) a, walshSign_zero]
  simp only [walsh11, walsh, stdF, Fin.sum_univ_two]
  calc ∑ β : Fin 2 → ZMod 2, walshSign (β 0 + β 1) *
        (inner ℝ (x 0 : EuclideanSpace ℝ (Fin (n + 1))) (x 1) * walshSign (β 0 + β 1) / 4)
      = ∑ β : Fin 2 → ZMod 2, inner ℝ (x 0 : EuclideanSpace ℝ (Fin (n + 1))) (x 1) / 4 := by
        refine Finset.sum_congr rfl fun β _ => ?_
        linear_combination (inner ℝ (x 0 : EuclideanSpace ℝ (Fin (n + 1))) (x 1) / 4) *
          h (β 0 + β 1)
    _ = _ := by simp; ring

theorem isD4Map_stdF : IsD4Map (stdF n m) (zeroG n e) where
  continuous_F := by
    unfold stdF
    refine continuous_pi fun l => continuous_pi fun β => ?_
    exact ((continuous_subtype_val.comp (continuous_apply 0)).inner
      (continuous_subtype_val.comp (continuous_apply 1))).mul continuous_const |>.div_const _
  continuous_G := continuous_const
  sum_eq_zero x l := by
    simp only [stdF, ← Finset.mul_sum, ← Finset.sum_div, sum_walshSign_add]
    simp
  F_negAt x i l β := by
    fin_cases i <;> simp [stdF, coe_neg_sphere, inner_neg_left, inner_neg_right] <;>
      first
      | rw [show β 0 + 1 + β 1 = β 0 + β 1 + 1 by ring, walshSign_add_one]; ring
      | rw [show β 0 + (β 1 + 1) = β 0 + β 1 + 1 by ring, walshSign_add_one]; ring
  G_negAt x i i' k := by simp [zeroG]
  F_swap x l β := by
    simp only [stdF, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [real_inner_comm, add_comm (β 1)]
  G_swap x i k := by simp [zeroG]

theorem isShielded_stdF : IsShielded (stdF n m) := fun x hx l => by
  rw [walsh11_stdF, hx, real_inner_self_eq_norm_sq]; positivity

/-! ### The path and the homotopy -/

/-- The weight of the reference map: `max 0 (1 − 2t)`. -/
def wt₀ (t : ℝ) : ℝ := max 0 (1 - 2 * t)

/-- The weight of the test map: `max 0 (2t − 1)`. -/
def wt₂ (t : ℝ) : ℝ := max 0 (2 * t - 1)

/-- The weight of the standard map: `1 − |1 − 2t|`. -/
def wt₁ (t : ℝ) : ℝ := 1 - wt₀ t - wt₂ t

theorem continuous_wt₀ : Continuous wt₀ := by unfold wt₀; fun_prop
theorem continuous_wt₁ : Continuous wt₁ := by unfold wt₁ wt₀ wt₂; fun_prop
theorem continuous_wt₂ : Continuous wt₂ := by unfold wt₂; fun_prop

/-- The path `(φ, ψ) → (stdF, 0) → (F, G)`: first component. -/
def pathF (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) (t : ℝ) (x : Pt n) :
    Fin m → (Fin 2 → ZMod 2) → ℝ :=
  fun l β => wt₀ t * φ x l β + wt₁ t * stdF n m x l β + wt₂ t * F x l β

/-- The path `(φ, ψ) → (stdF, 0) → (F, G)`: second component. -/
def pathG (ψ G : Pt n → Fin 2 → Fin e → ℝ) (t : ℝ) (x : Pt n) : Fin 2 → Fin e → ℝ :=
  fun i k => wt₀ t * ψ x i k + wt₂ t * G x i k

theorem isD4Map_path {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (h₀ : IsD4Map φ ψ) (h₁ : IsD4Map F G) (t : ℝ) :
    IsD4Map (pathF φ F t) (pathG ψ G t) where
  continuous_F := by
    unfold pathF
    have hs := (isD4Map_stdF (n := n) (m := m) (e := e)).continuous_F
    refine continuous_pi fun l => continuous_pi fun β => ?_
    exact ((continuous_const.mul ((continuous_apply β).comp ((continuous_apply l).comp
      h₀.continuous_F))).add (continuous_const.mul ((continuous_apply β).comp
        ((continuous_apply l).comp hs)))).add (continuous_const.mul ((continuous_apply β).comp
          ((continuous_apply l).comp h₁.continuous_F)))
  continuous_G := by
    unfold pathG
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact (continuous_const.mul ((continuous_apply k).comp ((continuous_apply i).comp
      h₀.continuous_G))).add (continuous_const.mul ((continuous_apply k).comp
        ((continuous_apply i).comp h₁.continuous_G)))
  sum_eq_zero x l := by
    simp only [pathF, Finset.sum_add_distrib, ← Finset.mul_sum, h₀.sum_eq_zero, h₁.sum_eq_zero,
      (isD4Map_stdF (n := n) (m := m) (e := e)).sum_eq_zero]
    ring
  F_negAt x i l β := by
    simp only [pathF, h₀.F_negAt, h₁.F_negAt, (isD4Map_stdF (n := n) (m := m) (e := e)).F_negAt]
  G_negAt x i i' k := by
    simp only [pathG, h₀.G_negAt, h₁.G_negAt]; ring
  F_swap x l β := by
    simp only [pathF, h₀.F_swap, h₁.F_swap, (isD4Map_stdF (n := n) (m := m) (e := e)).F_swap]
  G_swap x i k := by
    simp only [pathG, h₀.G_swap, h₁.G_swap]

theorem pathF_zero (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) : pathF φ F 0 = φ := by
  ext x l β; simp [pathF, wt₀, wt₁, wt₂]

theorem pathG_zero (ψ G : Pt n → Fin 2 → Fin e → ℝ) : pathG ψ G 0 = ψ := by
  ext x i k; simp [pathG, wt₀, wt₂]

theorem pathF_one (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) : pathF φ F 1 = F := by
  ext x l β; norm_num [pathF, wt₀, wt₁, wt₂]

theorem pathG_one (ψ G : Pt n → Fin 2 → Fin e → ℝ) : pathG ψ G 1 = G := by
  ext x i k; norm_num [pathG, wt₀, wt₂]

/-- The homotopy `(t, z) ↦ J(pathF t, pathG t)(z)`. -/
def homotopy (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) (ψ G : Pt n → Fin 2 → Fin e → ℝ)
    (p : ℝ × Amb n) : Tgt m e :=
  joinMap (pathF φ F p.1) (pathG ψ G p.1) p.2

theorem walsh_lincomb (a b c : ℝ) (y₀ y₁ y₂ : (Fin 2 → ZMod 2) → ℝ) (S : Finset (Fin 2)) :
    walsh (fun β => a * y₀ β + b * y₁ β + c * y₂ β) S =
      a * walsh y₀ S + b * walsh y₁ S + c * walsh y₂ S := by
  simp only [walsh, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

theorem homotopy_eq (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ G : Pt n → Fin 2 → Fin e → ℝ) (p : ℝ × Amb n) :
    homotopy φ F ψ G p = (‖p.2 0‖ ^ 2 - ‖p.2 1‖ ^ 2,
      wt₀ p.1 • (joinMap φ ψ p.2).2 + wt₁ p.1 • (joinMap (stdF n m) (zeroG n e) p.2).2 +
        wt₂ p.1 • (joinMap F G p.2).2) := by
  have hw (x : Pt n) (l : Fin m) (S : Finset (Fin 2)) : walsh (pathF φ F p.1 x l) S =
      wt₀ p.1 * walsh (φ x l) S + wt₁ p.1 * walsh (stdF n m x l) S + wt₂ p.1 * walsh (F x l) S :=
    walsh_lincomb _ _ _ _ _ _ _
  simp only [homotopy, joinMap, coordMap, smul_smul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext l k
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw]
    ring
  · ext i k
    simp [zeroG, pathG]; ring

theorem continuous_homotopy {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (h₀ : IsD4Map φ ψ) (h₁ : IsD4Map F G) :
    Continuous (homotopy φ F ψ G) := by
  have hs := (isD4Map_stdF (n := n) (m := m) (e := e))
  have j₀ := continuous_joinMap h₀.continuous_F h₀.continuous_G
  have j₁ := continuous_joinMap hs.continuous_F hs.continuous_G
  have j₂ := continuous_joinMap h₁.continuous_F h₁.continuous_G
  rw [show homotopy φ F ψ G = _ from funext (homotopy_eq φ F ψ G)]
  refine Continuous.prodMk (by fun_prop) ?_
  exact (((continuous_wt₀.comp continuous_fst).smul (continuous_snd.comp
    (j₀.comp continuous_snd))).add ((continuous_wt₁.comp continuous_fst).smul
      (continuous_snd.comp (j₁.comp continuous_snd)))).add
    ((continuous_wt₂.comp continuous_fst).smul (continuous_snd.comp (j₂.comp continuous_snd)))

theorem homotopy_equivariant {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (h₀ : IsD4Map φ ψ) (h₁ : IsD4Map F G) :
    (dihedralAct n m e).Equivariant (homotopy φ F ψ G) :=
  joinMap_equivariant fun t => isD4Map_path h₀ h₁ t

theorem homotopy_zero (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ G : Pt n → Fin 2 → Fin e → ℝ) (z : Amb n) : homotopy φ F ψ G (0, z) = joinMap φ ψ z := by
  simp [homotopy, pathF_zero, pathG_zero]

theorem homotopy_one (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ G : Pt n → Fin 2 → Fin e → ℝ) (z : Amb n) : homotopy φ F ψ G (1, z) = joinMap F G z := by
  simp [homotopy, pathF_one, pathG_one]

/-- The zero set of a `D₄`-map is invariant under the antipodal maps. -/
theorem update_neg_mem_zeroSet {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) {x : Pt n} (hx : x ∈ zeroSet F G)
    (i : Fin 2) : Function.update x i (-x i) ∈ zeroSet F G := by
  refine ⟨funext fun l => funext fun β => ?_, funext fun i' => funext fun k => ?_⟩
  · rw [h.F_negAt, hx.1]; rfl
  · rw [h.G_negAt, hx.2]; simp

/-- On the diagonal, the path has no zeros for `t ∈ [0, 1]`. -/
theorem path_notMem_zeroSet_diag {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (hm : 0 < m) (hφ : IsShielded φ) (hF : IsShielded F)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hF0 : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Pt n} (hx : x 1 = x 0) :
    x ∉ zeroSet (pathF φ F t) (pathG ψ G t) := by
  rintro ⟨hFx, hGx⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [pathF_zero, pathG_zero] at *
    exact hφd x hx ⟨hFx, hGx⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [pathF_one, pathG_one] at *
    exact hF0 x hx ⟨hFx, hGx⟩
  let l : Fin m := ⟨0, hm⟩
  have hw : walsh11 (pathF φ F t x l) = walsh11 ((0 : Fin m → (Fin 2 → ZMod 2) → ℝ) l) := by
    rw [hFx]
  have hlin : walsh11 (pathF φ F t x l) =
      wt₀ t * walsh11 (φ x l) + wt₁ t * walsh11 (stdF n m x l) + wt₂ t * walsh11 (F x l) :=
    walsh_lincomb _ _ _ _ _ _ _
  rw [hlin, walsh11_stdF, hx, real_inner_self_eq_norm_sq] at hw
  have hn : ‖(x 0 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have h1 : 0 < wt₁ t := by
    unfold wt₁ wt₀ wt₂
    rcases le_total (1 - 2 * t) 0 with h | h <;> rcases le_total (2 * t - 1) 0 with h' | h' <;>
      simp [h, h'] <;> linarith
  have h0 : 0 ≤ wt₀ t := le_max_left _ _
  have h2 : 0 ≤ wt₂ t := le_max_left _ _
  have a := hφ x hx l
  have b := hF x hx l
  simp only [hn, one_pow, mul_one, Pi.zero_apply] at hw
  have : walsh11 (0 : (Fin 2 → ZMod 2) → ℝ) = 0 := by simp [walsh]
  rw [this] at hw
  nlinarith [mul_nonneg h0 a, mul_nonneg h2 b]

/-- **The homotopy has no zeros on the non-free part** of the join for `t ∈ [0, 1]`. -/
theorem homotopy_ne_zero_of_not_free {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (hm : 0 < m) (h₀ : IsD4Map φ ψ) (h₁ : IsD4Map F G)
    (hφ : IsShielded φ) (hF : IsShielded F)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hF0 : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Amb n} (hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1)
    (hnf : z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0) : homotopy φ F ψ G (t, z) ≠ 0 := by
  have hp := isD4Map_path h₀ h₁ t
  intro h0
  rw [homotopy, joinMap_eq_zero_iff hp.sum_eq_zero hz] at h0
  obtain ⟨hnorm, hzero⟩ := h0
  have hz0 : z 0 ≠ 0 := fun h => by
    rw [h, norm_zero] at hnorm; rw [← hnorm, h] at hz; norm_num at hz
  have hz1 : z 1 ≠ 0 := fun h => hz0 (norm_eq_zero.1 (hnorm.trans (by rw [h, norm_zero])))
  have hdiag : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet (pathF φ F t) (pathG ψ G t) :=
    fun x hx => path_notMem_zeroSet_diag hm hφ hF hφd hF0 ht hx
  rcases hnf with h | h | h | h
  · exact hz0 h
  · exact hz1 h
  · exact hdiag (ptOf z) (by simp [ptOf, h]) hzero
  · have hx := update_neg_mem_zeroSet hp hzero 1
    refine hdiag _ ?_ hx
    simp [ptOf, h, normalize_neg _ hz0]

end TopComb.Dihedral
