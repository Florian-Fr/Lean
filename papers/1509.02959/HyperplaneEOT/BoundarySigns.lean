module

public import HyperplaneEOT.BoundaryCells
public import TopComb.Index.Hyperoctahedral.TargetSigns

@[expose] public section

/-!
# arXiv:1509.02959, Example 3.12: the action of `W_k` on the walls of `θ`

* `wkLin`: the linear action of `W_k` on `ℝ^{(d+1)×k}`, which permutes the cones of `𝒞` and
  preserves the cones of `X^{>1}_{d,k}` (`isCellAction_wkLin`); it acts on the cellular chains.
* `span_γ…`: the listed facets of `θ` on the wall `r` span the subspace `V_r = wallV hℓ r`.
* `det_…`: the determinants of `ε_1`, `ε_2`, `τ_{r−1,r}` and `τ_{1,2} ε_1` on the subspaces `V_r`
  they preserve: `(−1)^{d−ℓ}` for `ε_1` on `V_1`, `(−1)^d` for `ε_2` on `V_2` (`ℓ ≥ 1`) and for
  `τ_{r−1,r}` on `V_r`, and `1` for `τ_{1,2} ε_1` on `V_2` (`ℓ = 1`). They come from the
  determinants `(−1)^{d+1}` of `ε_i` and `τ_{r−1,r}` on `ℝ^{(d+1)×k}` (`det_wkLin_flip`,
  `det_wkLin_swap`) by restricting to the slice `S` and to the hyperplanes `V_r`
  (`TopComb.CW.ConeChains.det_restrict_eq_mul`).
-/

noncomputable section

open Set Module Submodule TopComb.MassPartition TopComb.CW TopComb.CW.ConeChains
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT.Strata

variable {d k ℓ : ℕ}

/-! ### The linear action -/

/-- `g ∈ W_k` acting linearly on `ℝ^{(d+1)×k}`. -/
def wkLinEquiv (g : Wk k) : Amb d k ≃ₗ[ℝ] Amb d k :=
  { TopComb.Hyperoctahedral.ambAct g with
    invFun := wkAct g⁻¹
    left_inv := wkAct_inv_wkAct g
    right_inv := wkAct_wkAct_inv g }

theorem wkLinEquiv_apply (g : Wk k) (x : Amb d k) : wkLinEquiv g x = wkAct g x := rfl

/-- The linear action of `W_k` on `ℝ^{(d+1)×k}` as a homomorphism. -/
def wkLin (d k : ℕ) : Wk k →* (Amb d k ≃ₗ[ℝ] Amb d k) where
  toFun := wkLinEquiv
  map_one' := LinearEquiv.ext isGroupAct_wkAct.one
  map_mul' g h := LinearEquiv.ext (isGroupAct_wkAct.mul g h)

theorem wkLin_apply (g : Wk k) (x : Amb d k) : wkLin d k g x = wkAct g x := rfl

theorem image_cone_mem_nonFreeCones {g : Wk k} {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ}
    {S : Fin k → ZMod 2} (h : cone σ I S ∈ nonFreeCones d k) :
    wkAct g '' cone σ I S ∈ nonFreeCones d k := by
  obtain ⟨σ', I', S', hI', ht', he⟩ := h
  rw [he, wkAct_image_cone]
  exact ⟨_, I', _, hI', ht', rfl⟩

/-- **`W_k` acts on the cellular chains of `(X_{d,k}, X^{>1}_{d,k})`.** -/
theorem isCellAction_wkLin : IsCellAction (wkLin d k) (coneFamily d k) (nonFreeCones d k) where
  mem g c hc := by
    obtain ⟨σ, I, S, hI, rfl⟩ := hc
    change wkAct g '' cone σ I S ∈ coneFamily d k
    rw [wkAct_image_cone]
    exact cone_mem_coneFamily _ _ hI
  mem_iff g c hc := by
    obtain ⟨σ, I, S, hI, rfl⟩ := hc
    change wkAct g '' cone σ I S ∈ nonFreeCones d k ↔ cone σ I S ∈ nonFreeCones d k
    refine ⟨fun h => ?_, image_cone_mem_nonFreeCones⟩
    rw [wkAct_image_cone] at h
    have := image_cone_mem_nonFreeCones (g := g⁻¹) h
    rwa [← wkAct_image_cone, image_wkAct_image, inv_mul_cancel, image_congr
      (fun x _ => isGroupAct_wkAct.one x), image_id'] at this

/-! ### Determinants on `ℝ^{(d+1)×k}` -/

/-- `g ∈ W_k` acting on the columns of one row. -/
def colLin (g : Wk k) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := wkAct g
  map_add' y y' := by
    funext t
    simp only [wkAct, Pi.add_apply, signFlip]
    split_ifs <;> ring
  map_smul' c y := by
    funext t
    simp only [wkAct, Pi.smul_apply, smul_eq_mul, signFlip, RingHom.id_apply]
    split_ifs <;> ring

/-- Rows first: `ℝ^{(d+1)×k} ≅ (ℝ^k)^{d+1}`. -/
def rowsEquiv (d k : ℕ) : Amb d k ≃ₗ[ℝ] (Fin (d + 1) → Fin k → ℝ) where
  toFun x j t := x t j
  invFun y t := WithLp.toLp 2 fun j => y j t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowsEquiv_symm_apply (y : Fin (d + 1) → Fin k → ℝ) (s : Fin k) (j : Fin (d + 1)) :
    (rowsEquiv d k).symm y s j = y j s := rfl

theorem det_wkLin (g : Wk k) :
    LinearMap.det (wkLin d k g : Amb d k →ₗ[ℝ] Amb d k) = LinearMap.det (colLin g) ^ (d + 1) := by
  have h : ((rowsEquiv d k).toLinearMap ∘ₗ (wkLin d k g : Amb d k →ₗ[ℝ] Amb d k) ∘ₗ
      (rowsEquiv d k).symm.toLinearMap) =
      LinearMap.pi fun j => (colLin g).comp (LinearMap.proj j) := by
    refine LinearMap.ext fun y => ?_
    funext j t
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply,
      LinearMap.coe_proj, Function.eval, LinearEquiv.coe_coe]
    change (wkAct g ((rowsEquiv d k).symm y) t) j = wkAct g (y j) t
    simp only [wkAct, ofLp_signFlip, signFlip_apply]
    rw [rowsEquiv_symm_apply]
  rw [← LinearMap.det_conj _ (rowsEquiv d k), h, LinearMap.det_pi]
  simp

theorem det_colLin_flip (i : Fin k) : LinearMap.det (colLin (Wk.flip i)) = -1 := by
  rw [← LinearMap.det_toMatrix']
  have : LinearMap.toMatrix' (colLin (Wk.flip i)) =
      Matrix.diagonal fun t => if t = i then (-1 : ℝ) else 1 := by
    ext a b
    simp only [LinearMap.toMatrix'_apply, colLin, LinearMap.coe_mk, AddHom.coe_mk, wkAct_flip,
      Function.update_apply, Pi.single_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  rw [this, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

theorem det_colLin_perm (σ : Equiv.Perm (Fin k)) :
    LinearMap.det (colLin (Wk.perm σ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have : colLin (Wk.perm σ) = LinearMap.funLeft ℝ ℝ σ.symm := by
    ext y t
    simp [colLin, wkAct_perm, LinearMap.funLeft_apply]
  rw [this, TopComb.Hyperoctahedral.det_funLeft_perm, Equiv.Perm.sign_symm]

theorem det_wkLin_flip (i : Fin k) :
    LinearMap.det (wkLin d k (Wk.flip i) : Amb d k →ₗ[ℝ] Amb d k) = (-1) ^ (d + 1) := by
  rw [det_wkLin, det_colLin_flip]

theorem det_wkLin_swap {a b : Fin k} (hab : a ≠ b) :
    LinearMap.det (wkLin d k (Wk.perm (Equiv.swap a b)) : Amb d k →ₗ[ℝ] Amb d k) =
      (-1) ^ (d + 1) := by
  rw [det_wkLin, det_colLin_perm, Equiv.Perm.sign_swap hab]
  simp

/-! ### Dimensions -/

theorem finrank_amb : finrank ℝ (Amb d k) = (d + 1) * k := by
  rw [Module.finrank_pi_fintype]; simp [mul_comm]

variable [NeZero k]

theorem finrank_sliceS (hℓ : ℓ < d) : finrank ℝ (sliceS d k ℓ) + ℓ = (d + 1) * k := by
  have hI := isSymbol_ex312ThetaIdx (d := d) (k := k) (ℓ := ℓ) (by omega)
  have h := coneDim_cone (d := d) 1 (0 : Fin k → ZMod 2) hI
  rw [coneFamily_coneDim (cone_mem_coneFamily 1 0 hI), show cone 1 (ex312ThetaIdx ℓ) 0 = θC d k ℓ
    from rfl, span_θC hℓ, sum_ex312ThetaIdx] at h
  rw [h, show (d + 2) * k = (d + 1) * k + k by ring]
  have : ℓ ≤ d * k := le_trans hℓ.le (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero (NeZero.ne k)))
  have : (d + 1) * k = d * k + k := by ring
  omega

theorem finrank_wallV (hℓ : ℓ < d) (r : Fin k) :
    finrank ℝ (wallV (d := d) hℓ r) + 1 = finrank ℝ (sliceS d k ℓ) :=
  finrank_inf_ker_add_one _ _ ⟨dualV ℓ r, dualV_mem r, by rw [gapL_dualV]; simp⟩

/-! ### The listed facets span the walls -/

omit [NeZero k] in
theorem cone_subset_of_cell_subset {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ}
    {S : Fin k → ZMod 2} (V : Submodule ℝ (Amb d k))
    (h : cell (d := d) σ I S ⊆ (V : Set (Amb d k))) :
    cone (d := d) σ I S ⊆ (V : Set (Amb d k)) := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact V.zero_mem
  have hpos : 0 < jnK x := jnK_pos hx0
  set c := Real.sqrt (jnK x)
  have hc : 0 < c := Real.sqrt_pos.2 hpos
  have hy : c⁻¹ • x ∈ cell σ I S := by
    refine ⟨smul_mem_cone hx (inv_pos.2 hc), ?_⟩
    change jnK (c⁻¹ • x) = 1
    rw [jnK_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have := V.smul_mem c (h hy)
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this

theorem ex312V₁_eq (hℓ : ℓ < d) : ex312V₁ d k ℓ = wallV hℓ 0 := by
  ext x
  simp only [ex312V₁, wallV, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    mem_ofPred_eq, Submodule.mem_inf, LinearMap.mem_ker, gapL_zero]
  constructor
  · intro h
    exact ⟨fun j hj => h j hj.le, h _ (by simp [jℓ])⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases hj.lt_or_eq with hj | hj
    · exact h1 j hj
    · rw [show j = jℓ hℓ from Fin.ext hj]; exact h2

theorem ex312V_eq (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) : ex312V d k ℓ r = wallV hℓ r := by
  ext x
  simp only [ex312V, wallV, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    mem_ofPred_eq, Submodule.mem_inf, LinearMap.mem_ker, gapL_ne hℓ hr, sub_eq_zero]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

variable {n : ℕ}

theorem span_eq_wallV (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (c : FCell d k n) (r : Fin k)
    (h : c.1.1 ⊆ wallV hℓ r) : span ℝ c.1.1 = wallV hℓ r := by
  refine Submodule.eq_of_le_of_finrank_eq (span_le.2 h) ?_
  have h1 := finrank_wallV (d := d) (k := k) hℓ r
  have h2 := finrank_sliceS (d := d) (k := k) hℓ
  rw [c.1.2.2.2]
  omega

theorem span_γ₁F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    span ℝ (γ₁F hℓ hn).1.1 = wallV hℓ 0 := by
  have := cone_subset_of_cell_subset _ (ex312γ₁_subset (k := k) d ℓ 0)
  rw [ex312V₁_eq hℓ] at this
  exact span_eq_wallV hℓ hn _ 0 this

theorem span_γ₂F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    span ℝ (γ₂F hℓ hn).1.1 = wallV hℓ 0 := by
  have := cone_subset_of_cell_subset _ (ex312γ₁_subset (k := k) d ℓ (Pi.single 0 1))
  rw [ex312V₁_eq hℓ] at this
  exact span_eq_wallV hℓ hn _ 0 this

theorem span_γOddF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0) :
    span ℝ (γOddF hℓ hn r hr).1.1 = wallV hℓ r := by
  have := cone_subset_of_cell_subset _ (ex312γOdd_subset d ℓ 0 (fin_ne_zero_iff.1 hr) rfl)
  rw [ex312V_eq hℓ hr] at this
  exact span_eq_wallV hℓ hn _ r this

theorem span_γEvenF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hgen : ℓ ≤ 1 ∨ 2 ≤ (r : ℕ)) : span ℝ (γEvenF hℓ hn r hr).1.1 = wallV hℓ r := by
  have := cone_subset_of_cell_subset _ (ex312γEven_subset d ℓ (fin_ne_zero_iff.1 hr) hgen)
  rw [ex312V_eq hℓ hr] at this
  exact span_eq_wallV hℓ hn _ r this

theorem span_γSignF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hr1 : (r : ℕ) = 1) (hℓ1 : 1 ≤ ℓ) : span ℝ (γSignF hℓ hn r hr).1.1 = wallV hℓ r := by
  have := cone_subset_of_cell_subset _ (ex312γSign_subset d ℓ hr1 hℓ1)
  rw [ex312V_eq hℓ hr] at this
  exact span_eq_wallV hℓ hn _ r this

theorem span_γ33F (hℓ : ℓ < d) (hℓ1 : ℓ = 1) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k}
    (hr : r ≠ 0) (hr1 : (r : ℕ) = 1) : span ℝ (γ33F hℓ hn r hr).1.1 = wallV hℓ r := by
  subst hℓ1
  have := cone_subset_of_cell_subset _ (ex312γ₃₃_subset d hr1)
  rw [ex312V_eq hℓ hr] at this
  exact span_eq_wallV hℓ hn _ r this

/-! ### Determinants on the slice and on the walls -/

/-- `ρ g` for `g ∈ W_k` as a linear map of `ℝ^{(d+1)×k}`. -/
abbrev ρL (d : ℕ) (g : Wk k) : Amb d k →ₗ[ℝ] Amb d k := (wkLin d k g : Amb d k →ₗ[ℝ] Amb d k)

omit [NeZero k] in
theorem ρL_apply (g : Wk k) (x : Amb d k) : ρL d g x = wkAct g x := rfl

theorem neg_one_pow_mul_self (m : ℕ) : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- If `g` preserves `S` and moves every vector by a vector of `S`, its determinant on `S` is its
determinant. -/
theorem det_S_of_sub_mem (g : Wk k) (hS : ∀ x ∈ sliceS d k ℓ, ρL d g x ∈ sliceS d k ℓ)
    (hq : ∀ x, ρL d g x - x ∈ sliceS d k ℓ) :
    LinearMap.det ((ρL d g).restrict hS) = LinearMap.det (ρL d g) := by
  rw [det_eq_det_restrict_mul_pow (sliceS d k ℓ) (ρL d g) hS 1 (by simpa using hq), one_pow,
    mul_one]

/-- **`ε_1` on the slice**: `det = (−1)^{d+1} (−1)^ℓ`. -/
theorem det_S_flip0 (hℓ : ℓ < d) (hS : ∀ x ∈ sliceS d k ℓ, ρL d (Wk.flip 0) x ∈ sliceS d k ℓ) :
    LinearMap.det ((ρL d (Wk.flip (0 : Fin k))).restrict hS) = (-1) ^ (d + 1) * (-1) ^ ℓ := by
  have hq : ∀ x, ρL d (Wk.flip (0 : Fin k)) x - (-1 : ℝ) • x ∈ sliceS d k ℓ := fun x j hj => by
    simp [ρL_apply, wkAct_flip_self]
  have h := det_eq_det_restrict_mul_pow (sliceS d k ℓ) (ρL d (Wk.flip (0 : Fin k))) hS (-1) hq
  rw [show finrank ℝ (Amb d k) - finrank ℝ (sliceS d k ℓ) = ℓ by
    have := finrank_sliceS (d := d) (k := k) hℓ; rw [finrank_amb]; omega,
    det_wkLin_flip] at h
  have := congrArg (· * (-1 : ℝ) ^ ℓ) h
  simp only [mul_assoc, neg_one_pow_mul_self, mul_one] at this
  exact this.symm

/-- **Restriction to a wall** (`TopComb.CW.ConeChains.det_restrict_eq_mul`): if `g` preserves `S`
and `V_r`, and `g_r ∘ g = a g_r` on `S`, then `det (g|S) = det (g|V_r) · a`. -/
theorem det_S_eq_det_wallV_mul (hℓ : ℓ < d) (g : Wk k) (r : Fin k)
    (hS : ∀ x ∈ sliceS d k ℓ, ρL d g x ∈ sliceS d k ℓ)
    (hV : ∀ x ∈ wallV hℓ r, ρL d g x ∈ wallV hℓ r) (a : ℝ)
    (ha : ∀ x ∈ sliceS d k ℓ, gapL hℓ r (ρL d g x) = a * gapL hℓ r x) :
    LinearMap.det ((ρL d g).restrict hS) = LinearMap.det ((ρL d g).restrict hV) * a :=
  det_restrict_eq_mul _ _ (gapL hℓ r) (fun x => by simp [wallV]) ⟨dualV ℓ r, dualV_mem r,
    by rw [gapL_dualV]; simp⟩ _ hS hV a ha

theorem mapsTo_wallV (hℓ : ℓ < d) (g : Wk k) (r : Fin k)
    (hS : ∀ x ∈ sliceS d k ℓ, ρL d g x ∈ sliceS d k ℓ) (a : ℝ)
    (ha : ∀ x ∈ sliceS d k ℓ, gapL hℓ r (ρL d g x) = a * gapL hℓ r x) :
    ∀ x ∈ wallV hℓ r, ρL d g x ∈ wallV hℓ r := fun x hx =>
  ⟨hS x hx.1, by simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢; rw [ha x hx.1, hx.2,
    mul_zero]⟩

theorem mapsTo_S_flip0 : ∀ x ∈ sliceS d k ℓ, ρL d (Wk.flip (0 : Fin k)) x ∈ sliceS d k ℓ :=
  fun x hx j hj => by rw [ρL_apply, wkAct_flip_self, PiLp.neg_apply, hx j hj, neg_zero]

theorem mapsTo_S_flip {i : Fin k} (hi : i ≠ 0) :
    ∀ x ∈ sliceS d k ℓ, ρL d (Wk.flip i) x ∈ sliceS d k ℓ :=
  fun x hx j hj => by rw [ρL_apply, wkAct_flip_ne (Ne.symm hi)]; exact hx j hj

theorem gapL_flip0_zero (hℓ : ℓ < d) (x : Amb d k) :
    gapL hℓ 0 (ρL d (Wk.flip (0 : Fin k)) x) = -1 * gapL hℓ 0 x := by
  rw [gapL_zero, gapL_zero, ρL_apply, wkAct_flip_self, PiLp.neg_apply]; ring

/-- **`ε_1` on `V_1`**: `det = (−1)^{d+ℓ}` (the sign `(−1)^{d−ℓ}` of formulas (3.5)–(3.7)). -/
theorem det_V0_flip0 (hℓ : ℓ < d)
    (hV : ∀ x ∈ wallV hℓ 0, ρL d (Wk.flip (0 : Fin k)) x ∈ wallV hℓ 0) :
    LinearMap.det ((ρL d (Wk.flip (0 : Fin k))).restrict hV) = (-1) ^ (d + ℓ) := by
  have h := det_S_eq_det_wallV_mul hℓ (Wk.flip 0) 0 mapsTo_S_flip0 hV (-1)
    (fun x _ => gapL_flip0_zero hℓ x)
  rw [det_S_flip0 hℓ] at h
  have := congrArg (· * (-1 : ℝ)) h
  simp only [mul_assoc, show ((-1 : ℝ) * -1) = 1 by norm_num, mul_one] at this
  rw [← this, pow_add, pow_succ]; ring

theorem wallV_mem_iff (hℓ : ℓ < d) (r : Fin k) (x : Amb d k) :
    x ∈ wallV hℓ r ↔ x ∈ sliceS d k ℓ ∧ gapL hℓ r x = 0 := by
  simp [wallV]

/-- `ε_2` on `V_2` (`ℓ ≥ 1`): `det = (−1)^d`. -/
theorem det_V1_flip1 (hℓ : ℓ < d) (hℓ1 : 1 ≤ ℓ) {r : Fin k} (hr : (r : ℕ) = 1)
    (hV : ∀ x ∈ wallV hℓ r, ρL d (Wk.flip r) x ∈ wallV hℓ r) :
    LinearMap.det ((ρL d (Wk.flip r)).restrict hV) = (-1) ^ d := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  have hS := mapsTo_S_flip (d := d) (ℓ := ℓ) hr0
  have hdS : LinearMap.det ((ρL d (Wk.flip r)).restrict hS) = (-1) ^ (d + 1) := by
    rw [det_S_of_sub_mem _ hS (fun x j hj => by
      rw [Pi.sub_apply, PiLp.sub_apply, ρL_apply, wkAct_flip_ne (Ne.symm hr0), sub_self]),
      det_wkLin_flip]
  have h := det_S_eq_det_wallV_mul hℓ (Wk.flip r) r hS hV (-1) (fun x hx => by
    have hx0 : x 0 0 = 0 := hx 0 (by simp; omega)
    rw [gapL_ne hℓ hr0, gapL_ne hℓ hr0, ρL_apply, wkAct_flip_self, hp0,
      wkAct_flip_ne (Ne.symm hr0), PiLp.neg_apply, hx0]; ring)
  rw [hdS] at h
  have := congrArg (· * (-1 : ℝ)) h
  simp only [mul_assoc, show ((-1 : ℝ) * -1) = 1 by norm_num, mul_one] at this
  rw [← this, pow_succ]; ring

theorem mapsTo_S_swap {r : Fin k} (hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ)) :
    ∀ x ∈ sliceS d k ℓ, ρL d (Wk.perm (Equiv.swap (prevCol r) r)) x ∈ sliceS d k ℓ := by
  intro x hx j hj
  rcases hgen with hl | hl
  · omega
  · rw [ρL_apply, wkAct_swap_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; simp [prevCol_val] at this; omega)
      (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    exact hx j hj

theorem gapL_swap (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (x : Amb d k) :
    gapL hℓ r (ρL d (Wk.perm (Equiv.swap (prevCol r) r)) x) = -1 * gapL hℓ r x := by
  rw [gapL_ne hℓ hr, gapL_ne hℓ hr, ρL_apply, wkAct_swap_apply, wkAct_swap_apply,
    Equiv.swap_apply_right, Equiv.swap_apply_left]; ring

/-- **`τ_{r−1,r}` on `V_r`** (`ℓ = 0` or `r ≥ 2`): `det = (−1)^d`. -/
theorem det_V_swap (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ))
    (hV : ∀ x ∈ wallV hℓ r, ρL d (Wk.perm (Equiv.swap (prevCol r) r)) x ∈ wallV hℓ r) :
    LinearMap.det ((ρL d (Wk.perm (Equiv.swap (prevCol r) r))).restrict hV) = (-1) ^ d := by
  have hS := mapsTo_S_swap (d := d) hgen
  have hpr : prevCol r ≠ r := fun h => by
    have := congrArg Fin.val h; simp [prevCol_val] at this; have := fin_ne_zero_iff.1 hr; omega
  have hdS : LinearMap.det ((ρL d (Wk.perm (Equiv.swap (prevCol r) r))).restrict hS) =
      (-1) ^ (d + 1) := by
    rw [det_S_of_sub_mem _ hS (fun x j hj => by
      rcases hgen with hl | hl
      · omega
      · rw [Pi.sub_apply, PiLp.sub_apply, ρL_apply, wkAct_swap_apply, Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val h; simp [prevCol_val] at this; omega)
          (fun h => by have := congrArg Fin.val h; simp at this; omega), sub_self]),
      det_wkLin_swap hpr]
  have h := det_S_eq_det_wallV_mul hℓ _ r hS hV (-1) (fun x _ => gapL_swap hℓ hr x)
  rw [hdS] at h
  have := congrArg (· * (-1 : ℝ)) h
  simp only [mul_assoc, show ((-1 : ℝ) * -1) = 1 by norm_num, mul_one] at this
  rw [← this, pow_succ]; ring

/-! ### The wall `V_2` for `ℓ = 1` -/

section LOne

variable (hℓ : ℓ < d) (hℓ1 : ℓ = 1) {r : Fin k} (hr : (r : ℕ) = 1)
include hℓ1 hr

theorem wallV_one_iff (x : Amb d k) : x ∈ wallV hℓ r ↔ x 0 0 = 0 ∧ x r 0 = 0 := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  rw [wallV_mem_iff, gapL_ne hℓ hr0, hp0]
  constructor
  · rintro ⟨hS, h⟩
    have h0 : x 0 0 = 0 := hS 0 (by simp; omega)
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun j hj => ?_, by rw [h0, h1, sub_self]⟩
    rw [eq_zero_of_val_eq_zero (by omega : (j : ℕ) = 0)]
    exact h0

theorem mapsTo_V1_swap :
    ∀ x ∈ wallV hℓ r, ρL d (Wk.perm (Equiv.swap 0 r)) x ∈ wallV hℓ r := by
  intro x hx
  rw [wallV_one_iff hℓ hℓ1 hr] at hx ⊢
  rw [ρL_apply, wkAct_swap_apply, wkAct_swap_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact ⟨hx.2, hx.1⟩

theorem mapsTo_V1_flip0 : ∀ x ∈ wallV hℓ r, ρL d (Wk.flip (0 : Fin k)) x ∈ wallV hℓ r := by
  intro x hx
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  rw [wallV_one_iff hℓ hℓ1 hr] at hx ⊢
  rw [ρL_apply, wkAct_flip_self, wkAct_flip_ne hr0, PiLp.neg_apply, hx.1, neg_zero]
  exact ⟨rfl, hx.2⟩

theorem mapsTo_V1_swap_flip0 :
    ∀ x ∈ wallV hℓ r, ρL d (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) x ∈ wallV hℓ r := by
  intro x hx
  rw [ρL_apply, isGroupAct_wkAct.mul]
  exact mapsTo_V1_swap hℓ hℓ1 hr _ (mapsTo_V1_flip0 hℓ hℓ1 hr x hx)

/-- `τ_{1,2}` on `V_2` for `ℓ = 1`: `det = (−1)^d`. -/
theorem det_V1_swap (hV : ∀ x ∈ wallV hℓ r, ρL d (Wk.perm (Equiv.swap 0 r)) x ∈ wallV hℓ r) :
    LinearMap.det ((ρL d (Wk.perm (Equiv.swap 0 r))).restrict hV) = (-1) ^ d := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  set φ : Amb d k →ₗ[ℝ] ℝ := coordL 0 0 - coordL r 0
  set U : Submodule ℝ (Amb d k) := ⊤ ⊓ LinearMap.ker φ
  have hUmem : ∀ x, x ∈ U ↔ x 0 0 = x r 0 := fun x => by
    simp [U, φ, sub_eq_zero]
  have hU : ∀ x ∈ U, ρL d (Wk.perm (Equiv.swap 0 r)) x ∈ U := fun x hx => by
    rw [hUmem] at hx ⊢
    rw [ρL_apply, wkAct_swap_apply, wkAct_swap_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hx]
  have hq : ∀ x, ρL d (Wk.perm (Equiv.swap 0 r)) x - (-1 : ℝ) • x ∈ U := fun x => by
    rw [hUmem]
    simp only [neg_one_smul, sub_neg_eq_add, Pi.add_apply, PiLp.add_apply, ρL_apply,
      wkAct_swap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hrank : finrank ℝ (Amb d k) - finrank ℝ U = 1 := by
    have := finrank_inf_ker_add_one (⊤ : Submodule ℝ (Amb d k)) φ
      ⟨unitV 0 0, trivial, by simp [φ, unitV_apply, hr]⟩
    rw [finrank_top] at this
    change finrank ℝ U + 1 = finrank ℝ (Amb d k) at this
    omega
  have h1 := det_eq_det_restrict_mul_pow U _ hU (-1) hq
  rw [hrank, det_wkLin_swap (Ne.symm hr0), pow_one] at h1
  have h2 := det_restrict_eq_mul U (wallV hℓ r) (coordL 0 0)
    (fun x => by rw [wallV_one_iff hℓ hℓ1 hr, hUmem]; simp only [coordL_apply]
                 constructor
                 · rintro ⟨h0, h1⟩; exact ⟨by rw [h0, h1], h0⟩
                 · rintro ⟨h0, h1⟩; exact ⟨h1, by rw [← h0, h1]⟩)
    ⟨unitV 0 0 + unitV r 0, by rw [hUmem]; simp [unitV_apply, hr],
      by simp [unitV_apply, hr]⟩
    _ hU hV 1 (fun x hx => by
      rw [hUmem] at hx
      simp only [coordL_apply, ρL_apply, wkAct_swap_apply, Equiv.swap_apply_left, one_mul, hx])
  rw [h2, mul_one] at h1
  have := congrArg (· * (-1 : ℝ)) h1
  simp only [mul_assoc, show ((-1 : ℝ) * -1) = 1 by norm_num, mul_one] at this
  rw [← this, pow_succ]; ring

/-- `ε_1` on `V_2` for `ℓ = 1`: `det = (−1)^d`. -/
theorem det_V1_flip0 (hV : ∀ x ∈ wallV hℓ r, ρL d (Wk.flip (0 : Fin k)) x ∈ wallV hℓ r) :
    LinearMap.det ((ρL d (Wk.flip (0 : Fin k))).restrict hV) = (-1) ^ d := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  have h := det_S_eq_det_wallV_mul hℓ (Wk.flip 0) r mapsTo_S_flip0 hV 1 (fun x hx => by
    have hx0 : x 0 0 = 0 := hx 0 (by simp; omega)
    rw [gapL_ne hℓ hr0, gapL_ne hℓ hr0, ρL_apply, hp0, wkAct_flip_self,
      wkAct_flip_ne hr0, PiLp.neg_apply, hx0]; ring)
  rw [det_S_flip0 hℓ, mul_one] at h
  rw [← h, show ((-1 : ℝ) ^ ℓ) = -1 by rw [hℓ1]; norm_num, pow_succ]; ring

/-- `τ_{1,2} ε_1` on `V_2` for `ℓ = 1` (the paper's `ε_1 τ_{1,2}`, see Example 3.12):
`det = 1 = (−1)^{d+d}`. -/
theorem det_V1_swap_flip0
    (hV : ∀ x ∈ wallV hℓ r, ρL d (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) x ∈ wallV hℓ r) :
    LinearMap.det ((ρL d (Wk.perm (Equiv.swap 0 r) * Wk.flip 0)).restrict hV) =
      (-1) ^ (d + d) := by
  have hc : (ρL d (Wk.perm (Equiv.swap 0 r) * Wk.flip 0)).restrict hV =
      (ρL d (Wk.perm (Equiv.swap 0 r))).restrict (mapsTo_V1_swap hℓ hℓ1 hr) ∘ₗ
        (ρL d (Wk.flip 0)).restrict (mapsTo_V1_flip0 hℓ hℓ1 hr) := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrict_apply,
      ρL_apply, isGroupAct_wkAct.mul]
  rw [hc, LinearMap.det_comp, det_V1_swap hℓ hℓ1 hr, det_V1_flip0 hℓ hℓ1 hr, pow_add]

end LOne

end HyperplaneEOT.Strata
