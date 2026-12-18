module

public import HyperplaneEOT.Boundary
public import TopComb.CW.ConeObstruction

@[expose] public section

/-!
# arXiv:1509.02959, Section 2.6: the obstruction cocycle

For a `W_k`-map `F : Y_{d,k} → U_k^{⊕j}` (for instance the test map `φ_M` of masses), the join
map `ψ = joinMapK F` takes values in `V = W_k ⊕ U_k^{⊕j}` on the join `X_{d,k}` (`ψV`). With an
orientation of `V` fixed by a basis `bV`, its **obstruction cochain** `𝔬 = obstr F bV` on the
chains `C_{N₂+1}(X_{d,k}, X^{>1}_{d,k})` is `TopComb.CW.ConeChains.obsCochain`: its value on an
oriented cell is the degree of `ψ` on the cell, the sum of the local degrees at its zeros.

* `section_2_6_N1_gt_N2_iff`: `N₁ > N₂` iff `d ≥ (2^k − 1) j / k`.
* `section_2_6_twisted`: `𝔬` is an equivariant cochain with coefficients in `ℤ` twisted by
  `g ↦ sign det (g | V)`; `section_2_6_coefficients`: `ε_i` acts trivially (`k ≥ 2`), `τ_{i,t}` by
  `−1` (`k ≥ 3`) and by `(−1)^{j+1}` (`k = 2`) (Remark 4.3).
* `section_2_6_value`, `section_2_6_zeros`: `𝔬(e_θ)` is the sum of the local indices at the zeros
  of `ψ` on the open cell `θ`; `section_2_6_odd`: it is odd if these are `±1` and odd in number;
  `section_2_6_extends`: it is `0` if `ψ` has no zero on `θ`.
* `section_2_6_coboundary_even`: for every cochain `b` with coefficients twisted by a sign
  character, `(δb)(e_θ)` is even (the boundary formulas (3.5)–(3.7)); hence a cochain with odd
  value on `e_θ`, such as `𝔬` with an odd number of zeros of local index `±1` on `θ`, is not a
  coboundary (`section_2_6_not_coboundary`), the argument of the proofs in Section 4.
-/

noncomputable section

open Set Module Submodule TauCeti TopComb.MassPartition TopComb.CW TopComb.CW.ConeChains
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinMapK joinTgtSub jtAct jtActSub JTgt
  isLinearGroupAct_jtAct joinMapK_wkAct joinTgtSub_le_comap_jtAct jnK_wkAct)

namespace HyperplaneEOT.Strata

variable {d j k : ℕ}

/-! ### The target and the join map -/

/-- `V = W_k ⊕ U_k^{⊕j}`. -/
abbrev JV (j k : ℕ) := joinTgtSub j k

theorem jtActSub_apply (g : Wk k) (v : JV j k) : (jtActSub g v : JTgt j k) = jtAct g v := rfl

theorem jtActSub_mul (g h : Wk k) (v : JV j k) :
    jtActSub g (jtActSub h v) = jtActSub (g * h) v :=
  Subtype.ext (by rw [jtActSub_apply, jtActSub_apply, jtActSub_apply,
    isLinearGroupAct_jtAct.mul])

theorem jtActSub_one (v : JV j k) : jtActSub (1 : Wk k) v = v :=
  Subtype.ext (by rw [jtActSub_apply, isLinearGroupAct_jtAct.one])

/-- `g ∈ W_k` acting on `V` as a linear automorphism. -/
def jtEquiv (g : Wk k) : JV j k ≃ₗ[ℝ] JV j k :=
  { jtActSub g with
    invFun := jtActSub g⁻¹
    left_inv := fun v => by
      change jtActSub g⁻¹ (jtActSub g v) = v
      rw [jtActSub_mul, inv_mul_cancel, jtActSub_one]
    right_inv := fun v => by
      change jtActSub g (jtActSub g⁻¹ v) = v
      rw [jtActSub_mul, mul_inv_cancel, jtActSub_one] }

/-- The linear action of `W_k` on `V`. -/
def τJ (j k : ℕ) : Wk k →* (JV j k ≃L[ℝ] JV j k) where
  toFun g := (jtEquiv g).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext fun v => jtActSub_one v)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun v => (jtActSub_mul g h v).symm)

theorem τJ_apply (g : Wk k) (v : JV j k) : τJ j k g v = jtActSub g v := rfl

theorem coe_τJ (g : Wk k) :
    (((τJ j k g : JV j k ≃L[ℝ] JV j k) : JV j k →L[ℝ] JV j k) : JV j k →ₗ[ℝ] JV j k) =
      jtActSub g := rfl

/-- The join map `ψ`, with values in `V` where it takes values in `V` (on the join), and `0`
elsewhere. -/
def ψV (F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k) (z : Amb d k) : JV j k :=
  open Classical in
  if h : joinMapK F z ∈ joinTgtSub j k then ⟨joinMapK F z, h⟩ else 0

theorem ψV_wkAct {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k}
    (hF : ∀ g x, F (wkAct g x) = tgtAct g (F x)) (g : Wk k) (z : Amb d k) :
    ψV F (wkAct g z) = τJ j k g (ψV F z) := by
  have hmem : joinMapK F (wkAct g z) ∈ joinTgtSub j k ↔ joinMapK F z ∈ joinTgtSub j k := by
    rw [joinMapK_wkAct hF]
    refine ⟨fun h => ?_, fun h => joinTgtSub_le_comap_jtAct g h⟩
    have := joinTgtSub_le_comap_jtAct (j := j) g⁻¹ h
    simp only [Submodule.mem_comap] at this
    rwa [← isLinearGroupAct_jtAct.mul, inv_mul_cancel, isLinearGroupAct_jtAct.one] at this
  by_cases h : joinMapK F z ∈ joinTgtSub j k
  · rw [ψV, dite_eq_left (hmem.2 h), ψV, dite_eq_left h]
    rw [τJ_apply]
    exact Subtype.ext (joinMapK_wkAct hF g z)
  · rw [ψV, dite_eq_right (mt hmem.1 h), ψV, dite_eq_right h, map_zero]

theorem ψV_val {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k}
    (hsum : ∀ x l, ∑ β, F x l β = 0) (hk : k ≠ 0) {z : Amb d k} (hz : joinNorm z = 1) :
    (ψV F z : JTgt j k) = joinMapK F z := by
  have hz' : z ∈ joinSphere d k := (mem_joinSphere_iff z).2 hz
  rw [ψV, dite_eq_left (TopComb.Hyperoctahedral.joinMapK_mem_joinTgtSub hsum hk hz')]

theorem continuousOn_ψV {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k}
    (hFc : Continuous F) (hsum : ∀ x l, ∑ β, F x l β = 0) (hk : k ≠ 0) :
    ContinuousOn (ψV F) {z : Amb d k | joinNorm z = 1} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ((TopComb.Hyperoctahedral.continuous_joinMapK hFc).continuousOn).congr
    fun z hz => ψV_val hsum hk hz

/-- **The obstruction cochain** `𝔬 ∈ C^m(X_{d,k}, X^{>1}_{d,k}; ℤ)` of the join map of `F`, for
an orientation of `V` given by a basis `bV`. -/
def obstr {m : ℕ} (F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k)
    (bV : Basis (Fin m) ℝ (JV j k)) : Ch d k m →ₗ[ℤ] ℤ :=
  obsCochain joinNorm (ψV F) bV

theorem joinNorm_wkAct (g : Wk k) (z : Amb d k) : joinNorm (wkAct g z) = joinNorm z := by
  rw [joinNorm, joinNorm, jnK_wkAct]

end HyperplaneEOT.Strata

namespace HyperplaneEOT

open Strata
open TopComb (brouwerLocalIndex odd_sum_iff_of_eq_one_or_eq_neg_one)

variable {d j k ℓ : ℕ} {n : ℕ}

/-- **Section 2.6, the case distinction**: `N₁ = (d + 1) k − 1 > N₂ = (2^k − 1) j + k − 2` iff
`(2^k − 1) j ≤ d k`, the Ramos lower bound. -/
theorem section_2_6_N1_gt_N2_iff :
    ((2 : ℤ) ^ k - 1) * j + k - 2 < (d + 1) * k - 1 ↔ ((2 : ℤ) ^ k - 1) * j ≤ d * k := by
  constructor <;> intro h <;> linarith

/-- **Section 2.6: the obstruction cochain has twisted coefficients.** For a `W_k`-map `F`, the
obstruction cochain of its join map is `W_k`-equivariant with coefficients `ℤ` twisted by
`g ↦ sign det (g | W_k ⊕ U_k^{⊕j})`, the action on `π_{N₂}(S(W_k ⊕ U_k^{⊕j})) ≅ ℤ`. -/
theorem section_2_6_twisted {m : ℕ} {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k}
    (hF : IsWkMapOn univ F) (bV : Basis (Fin m) ℝ (JV j k)) :
    IsTwisted isCellAction_wkLin (TopComb.TopObstruction.chiDet (τJ j k)) (obstr F bV) :=
  isTwisted_obsCochain isCellAction_wkLin (ψV F) bV (τJ j k)
    (fun g x => joinNorm_wkAct g x)
    (fun g x => ψV_wkAct (fun g x => hF.equivariant g x (mem_univ x)) g x)

/-- **The coefficients** (Remark 4.3): `ε_i` acts trivially for `k ≥ 2`, `τ_{i,t}` by `−1` for
`k ≥ 3`. -/
theorem section_2_6_coefficients :
    (2 ≤ k → ∀ i : Fin k, ((TopComb.TopObstruction.chiDet (τJ j k) (Wk.flip i) : ℤˣ) : ℤ) = 1) ∧
    (3 ≤ k → ∀ i t : Fin k, i ≠ t →
      ((TopComb.TopObstruction.chiDet (τJ j k) (Wk.perm (Equiv.swap i t)) : ℤˣ) : ℤ) = -1) := by
  refine ⟨fun hk i => ?_, fun hk i t hit => ?_⟩
  · rw [TopComb.TopObstruction.coe_chiDet]
    rw [coe_τJ]
    rw [TopComb.Hyperoctahedral.det_jtActSub_flip hk]
    simp
  · rw [TopComb.TopObstruction.coe_chiDet]
    rw [coe_τJ]
    rw [TopComb.Hyperoctahedral.det_jtActSub_swap hk hit]
    simp

/-- **The coefficients for `k = 2`** (Remark 4.3): `τ_{1,2}` acts by `(−1)^{j+1}`. -/
theorem section_2_6_coefficients_two {i t : Fin 2} (hit : i ≠ t) :
    ((TopComb.TopObstruction.chiDet (τJ j 2) (Wk.perm (Equiv.swap i t)) : ℤˣ) : ℤ) =
      (-1) ^ (j + 1) := by
  rw [TopComb.TopObstruction.coe_chiDet]
  rw [coe_τJ]
  rw [TopComb.Hyperoctahedral.det_jtActSub_swap_two hit]
  rcases Nat.even_or_odd (j + 1) with h | h
  · rw [h.neg_one_pow, h.neg_one_pow]; simp
  · rw [h.neg_one_pow, h.neg_one_pow]; simp

/-! ### The value on `e_θ` -/

section Value

variable [NeZero k] {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k}

theorem obstr_eθ (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (bV : Basis (Fin (n + 1)) ℝ (JV j k))
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    obstr F bV (eθ hℓ hn o) = obsVal joinNorm (ψV F) bV (θC d k ℓ) o :=
  obsCochain_cellChain _ _ _ _ _ _

theorem zero_notMem_θC (hℓ : ℓ < d) : (0 : Amb d k) ∉ θC d k ℓ := fun h => by
  have := ((mem_thetaCone_iff (k := k) hℓ).1 h).2 0
  simp at this

/-- **The zeros on the cell `θ`**: in the coordinates of a basis of `S`, the zeros of the map
whose degree is `𝔬(e_θ)` are the points `x ∈ θ` of the join with `ψ(x) = 0`. -/
theorem section_2_6_zeros (hF : IsWkMapOn univ F) (bV : Basis (Fin (n + 1)) ℝ (JV j k))
    (b : Basis (Fin (n + 2)) ℝ (sliceS d k ℓ)) (u : Fin (n + 2) → ℝ) :
    (frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ ∧
      coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)) u = 0) ↔
    (frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ ∧
      joinNorm (frameMap (fun i => (b i : Amb d k)) u) = 1 ∧
      joinMapK F (frameMap (fun i => (b i : Amb d k)) u) = 0) := by
  rw [coneMap_eq_zero_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  rw [← ψV_val (fun x l => hF.sum_eq_zero x (mem_univ x) l) (NeZero.ne k) h1]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- **Section 2.6, the value of the obstruction cocycle on `e_θ`**: for a basis `b` of `S` with the
orientation `o` of `θ` and finitely many zeros of `ψ` on `θ`, `𝔬(e_θ)` is the sum of the local
indices (local degrees) of `ψ` at its zeros on `θ`, `𝔬(e_θ) = ∑ deg(ν ∘ β|S_i)`. -/
theorem section_2_6_value (hF : IsWkMapOn univ F) (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (bV : Basis (Fin (n + 1)) ℝ (JV j k)) (b : Basis (Fin (n + 2)) ℝ (sliceS d k ℓ))
    (hfin : {u | u ∈ {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ} ∧
      coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)) u = 0}.Finite) :
    ∃ (hΩ : IsOpen {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ})
      (hc : ContinuousOn (coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)))
        {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ}),
      obstr F bV (eθ hℓ hn b.orientation) = ∑ u ∈ hfin.toFinset, brouwerLocalIndex hΩ hc u := by
  have hΩ : IsOpen {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ} :=
    isOpen_frameMap_preimage (isOpen_preimage_span isConePartition_coneFamily
      (θF hℓ hn).1.2.1) (span_θC hℓ) b
  have hc : ContinuousOn (coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)))
      {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ} :=
    (continuousOn_coneMap isRadial_joinNorm (ψV F)
      (continuousOn_ψV (continuousOn_univ.1 hF.continuousOn)
        (fun x l => hF.sum_eq_zero x (mem_univ x) l) (NeZero.ne k)) bV _).mono
      fun u hu h0 => zero_notMem_θC hℓ (by rw [← h0]; exact hu)
  refine ⟨hΩ, hc, ?_⟩
  rw [obstr_eθ, obsVal_eq]
  exact obsValF_eq_sum_localIndex _ _ _ _ hΩ hc hfin

/-- **Section 2.6, parity**: if `ψ` has finitely many zeros on `θ`, of local index `±1` and odd in
number, then `𝔬(e_θ)` is odd. -/
theorem section_2_6_odd (hF : IsWkMapOn univ F) (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (bV : Basis (Fin (n + 1)) ℝ (JV j k)) (b : Basis (Fin (n + 2)) ℝ (sliceS d k ℓ))
    (hfin : {u | u ∈ {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ} ∧
      coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)) u = 0}.Finite)
    (hloc : ∀ (hΩ : IsOpen {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ})
      (hc : ContinuousOn (coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)))
        {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ}),
      ∀ u ∈ hfin.toFinset, brouwerLocalIndex hΩ hc u = 1 ∨ brouwerLocalIndex hΩ hc u = -1)
    (hodd : Odd hfin.toFinset.card) : Odd (obstr F bV (eθ hℓ hn b.orientation)) := by
  obtain ⟨hΩ, hc, h⟩ := section_2_6_value hF hℓ hn bV b hfin
  rw [h, odd_sum_iff_of_eq_one_or_eq_neg_one _ _ (hloc hΩ hc)]
  exact hodd

/-- **Section 2.6, extension over `θ`**: if `ψ` has no zero on the open cell `θ`, then
`𝔬(e_θ) = 0`. -/
theorem section_2_6_extends (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (bV : Basis (Fin (n + 1)) ℝ (JV j k)) (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2)))
    (h : ∀ x ∈ θC d k ℓ, joinNorm x = 1 → ψV F x ≠ 0) : obstr F bV (eθ hℓ hn o) = 0 := by
  rw [obstr_eθ]
  exact obsVal_eq_zero _ _ _ _ h

end Value

/-! ### The coboundary argument -/

section Coboundary

variable [NeZero k]

theorem units_int_cases (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

omit [NeZero k] in
theorem even_pair_of_twisted {χ : Wk k →* ℤˣ} {b : Ch d k n →ₗ[ℤ] ℤ}
    (hb : IsTwisted isCellAction_wkLin χ b) (g : Wk k) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (x : Ch d k n) : Even (b (x + s • act d k n g x)) := by
  rw [map_add, map_zsmul, hb, smul_eq_mul]
  rcases units_int_cases (χ g) with h | h <;> rcases hs with rfl | rfl <;> rw [h] <;>
    simp [← two_mul]

omit [NeZero k] in
theorem even_quad_of_twisted {χ : Wk k →* ℤˣ} {b : Ch d k n →ₗ[ℤ] ℤ}
    (hb : IsTwisted isCellAction_wkLin χ b) (g₁ g₂ g₃ : Wk k) {s₁ s₂ s₃ : ℤ}
    (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) (h₃ : s₃ = 1 ∨ s₃ = -1) (x : Ch d k n) :
    Even (b (x + s₁ • act d k n g₁ x + s₂ • act d k n g₂ x + s₃ • act d k n g₃ x)) := by
  simp only [map_add, map_zsmul, smul_eq_mul]
  rw [hb g₁, hb g₂, hb g₃]
  have key : ∀ a₁ a₂ a₃ : ℤ, (a₁ = 1 ∨ a₁ = -1) → (a₂ = 1 ∨ a₂ = -1) → (a₃ = 1 ∨ a₃ = -1) →
      Even (b x + a₁ * b x + a₂ * b x + a₃ * b x) := by
    intro a₁ a₂ a₃ h₁ h₂ h₃
    have : b x + a₁ * b x + a₂ * b x + a₃ * b x = (1 + a₁ + a₂ + a₃) * b x := by ring
    rw [this]
    refine Even.mul_right ?_ _
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> decide
  have hm : ∀ (s : ℤ) (g : Wk k), (s = 1 ∨ s = -1) → (s * (χ g : ℤ) = 1 ∨ s * (χ g : ℤ) = -1) :=
    fun s g hs => by
      rcases units_int_cases (χ g) with h | h <;> rcases hs with rfl | rfl <;> simp [h]
  have := key _ _ _ (hm s₁ g₁ h₁) (hm s₂ g₂ h₂) (hm s₃ g₃ h₃)
  convert this using 1
  ring

omit [NeZero k] in
theorem even_finsum {P : Fin k → Prop} (b : Ch d k n →ₗ[ℤ] ℤ) (T : ∀ r, P r → Ch d k n)
    (h : ∀ r hr, Even (b (T r hr))) : Even (b (∑ᶠ (r : Fin k) (hr : P r), T r hr)) := by
  classical
  simp only [finsum_eq_dif, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.even_sum _ fun r _ => ?_
  split_ifs with hr
  · exact h r hr
  · simp

/-- **The coboundary argument** (proofs of Theorems 1.4, 1.5 and 1.6, Section 4): for every
cochain `b ∈ C^{N₂}(X_{d,k}, X^{>1}_{d,k}; ℤ)` with coefficients twisted by a sign character `χ`
of `W_k`, `(δb)(e_θ) = b(∂e_θ)` is even, by the boundary formulas (3.5)–(3.7). -/
theorem section_2_6_coboundary_even (hk : 2 ≤ k) (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (χ : Wk k →* ℤˣ) (b : Ch d k n →ₗ[ℤ] ℤ) (hb : IsTwisted isCellAction_wkLin χ b)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) :
    Even (cobdry (coneFamily d k) (nonFreeCones d k) b (eθ hℓ hn o)) := by
  change Even (b (bd d k n (eθ hℓ hn o)))
  have hgen : ∀ (r : Fin k) (hr : 2 ≤ (r : ℕ)), Even (b (_ + (-1 : ℤ) ^ d • act d k n
      (Wk.perm (Equiv.swap (prevCol r) r)) (cellChain (γOddF hℓ hn r
        (fin_ne_zero_iff.2 (by omega))) (span_γOddF hℓ hn _) (wallOr hℓ hn o r)))) :=
    fun r _ => even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ d) _
  rcases Nat.lt_or_ge ℓ 1 with h0 | h1
  · rw [example_3_12_rel_1 hℓ (by omega) hn, map_add]
    refine Even.add (even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ _) _) ?_
    exact even_finsum b _ fun r _ => even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ d) _
  · rcases Nat.lt_or_ge ℓ 2 with h1' | h2
    · rw [example_3_12_rel_2 hℓ (by omega) hk hn, map_add, map_add]
      refine Even.add (Even.add (even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ _) _)
        (even_quad_of_twisted hb _ _ _ (neg_one_pow_eq_or ℤ _) (neg_one_pow_eq_or ℤ _)
          (neg_one_pow_eq_or ℤ _) _)) ?_
      exact even_finsum b _ fun r hr => hgen r hr
    · rw [example_3_12_rel_3 hℓ h2 hk hn, map_add, map_add]
      refine Even.add (Even.add (even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ _) _)
        (even_pair_of_twisted hb _ (neg_one_pow_eq_or ℤ _) _)) ?_
      exact even_finsum b _ fun r hr => hgen r hr

/-- **A cochain with odd value on `e_θ` is not a coboundary** (of a cochain with coefficients
twisted by `χ`). -/
theorem section_2_6_not_coboundary (hk : 2 ≤ k) (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k)
    (χ : Wk k →* ℤˣ) (c : Ch d k (n + 1) →ₗ[ℤ] ℤ)
    (o : Orientation ℝ (sliceS d k ℓ) (Fin (n + 2))) (hodd : Odd (c (eθ hℓ hn o))) :
    ¬∃ b : Ch d k n →ₗ[ℤ] ℤ, IsTwisted isCellAction_wkLin χ b ∧
      c = cobdry (coneFamily d k) (nonFreeCones d k) b := by
  rintro ⟨b, hb, rfl⟩
  exact (Int.not_even_iff_odd.2 hodd) (section_2_6_coboundary_even hk hℓ hn χ b hb o)

/-- **The obstruction cocycle is not a coboundary** if `ψ` has finitely many zeros on `θ`, of local
index `±1` and odd in number (the conclusion of Section 2.6 used in the proofs of Section 4). -/
theorem section_2_6_obstruction_not_coboundary (hk : 2 ≤ k)
    {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k} (hF : IsWkMapOn univ F)
    (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (bV : Basis (Fin (n + 1)) ℝ (JV j k))
    (b : Basis (Fin (n + 2)) ℝ (sliceS d k ℓ))
    (hfin : {u | u ∈ {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ} ∧
      coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)) u = 0}.Finite)
    (hloc : ∀ (hΩ : IsOpen {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ})
      (hc : ContinuousOn (coneMap joinNorm (ψV F) bV (fun i => (b i : Amb d k)))
        {u | frameMap (fun i => (b i : Amb d k)) u ∈ θC d k ℓ}),
      ∀ u ∈ hfin.toFinset, brouwerLocalIndex hΩ hc u = 1 ∨ brouwerLocalIndex hΩ hc u = -1)
    (hodd : Odd hfin.toFinset.card) :
    ¬∃ c : Ch d k n →ₗ[ℤ] ℤ, IsTwisted isCellAction_wkLin
      (TopComb.TopObstruction.chiDet (τJ j k)) c ∧
      obstr F bV = cobdry (coneFamily d k) (nonFreeCones d k) c :=
  section_2_6_not_coboundary hk hℓ hn _ _ b.orientation
    (section_2_6_odd hF hℓ hn bV b hfin hloc hodd)

end Coboundary

end HyperplaneEOT
