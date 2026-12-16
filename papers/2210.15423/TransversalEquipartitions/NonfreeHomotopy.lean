module

public import TopComb.Index.Dihedral.UnshieldedHomotopy
public import TopComb.Index.Dihedral.Count0
public import TopComb.Index.Dihedral.NonfreePart

/-!
# Equivariant homotopies on the non-free part

Proposition 5.3 and Remark 5.4, Proposition 6.2(b) and Remark 6.3 of arXiv:2210.15423, for
`D₄`-maps `(Sᴺ)² → U₂^{⊕m} ⊕ (ℝ^e)²` defined on the whole product and nonvanishing on its
non-free part `{x₁ = ±x₀}`, with `c = ⌈3m/2⌉` and `e = d + 1` (`e = 0` for `d = −1`, the module
`V₂` omitted). Proposition 5.3, Remark 5.4 and Proposition 6.2(a) for `D₄`-maps defined on the
non-free part only (`TopComb.Dihedral.IsD4MapOn`) come from the same homotopies applied to the
equivariant extensions `TopComb.Dihedral.nonFreeExt` of such maps to the whole product. The
homotopies come from the library's `TopComb.Dihedral.exists_joinHomotopy_unshielded`, which needs `N + 1 < 2m + e`: an equivariant
homotopy of the diagonal restrictions in the punctured swap-fixed part of the target, of
dimension `2m + e`, extended to the join. On the middle level
`‖z₀‖ = ‖z₁‖` of the join the homotopy is a homotopy of the product maps themselves
(`exists_nonfree_homotopy`). Values are in the Walsh coordinates `TopComb.Dihedral.Crd m e` of
`U₂^{⊕m} ⊕ (ℝ^e)²` (`TopComb.Dihedral.coordMap`).
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {N m e : ℕ}

/-- The non-free part `{x₁ = x₀} ∪ {x₁ = −x₀}` of the `D₄`-action on `(Sᴺ)²`. -/
def NonFree (x : Pt N) : Prop := x 1 = x 0 ∨ x 1 = -x 0

/-- The point `(x₀, x₁)/√2` of the middle level of the join. -/
private def midPt (x : Pt N) : Amb N := fun i => (Real.sqrt 2)⁻¹ • (x i : EuclideanSpace ℝ _)

private theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private theorem norm_midPt (x : Pt N) (i : Fin 2) : ‖midPt x i‖ = (Real.sqrt 2)⁻¹ := by
  simp [midPt, norm_smul]

private theorem ptOf_midPt (x : Pt N) : ptOf (midPt x) = x := by
  funext i
  simp only [ptOf, midPt]
  rw [normalize_smul (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)), normalize_of_norm_eq_one]

private theorem joinMap_midPt {F : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt N → Fin 2 → Fin e → ℝ} (x : Pt N) :
    (2 : ℝ) • (joinMap F G (midPt x)).2 = coordMap F G x := by
  simp only [joinMap, norm_midPt, ptOf_midPt, smul_smul, sqrt_two_inv_sq]
  norm_num

private theorem midPt_negAt (x : Pt N) (i : Fin 2) :
    midPt (Function.update x i (-x i)) = ambNeg N i (midPt x) := by
  funext j
  rw [ambNeg_apply]
  by_cases hj : j = i
  · subst hj
    simp [midPt]
  · simp [midPt, Function.update_of_ne hj]

private theorem midPt_swap (x : Pt N) : midPt (x ∘ Equiv.swap 0 1) = ambSwap N (midPt x) := rfl

/-- `D₄`-maps on `(Sᴺ)²` that are nonzero on the non-free part are equivariantly homotopic
through maps nonzero on the non-free part, when `N + 1 < 2m + e`. The homotopy `K` is defined and
`D₄`-equivariant on the whole product. -/
theorem exists_nonfree_homotopy
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂) (hdim : N + 1 < 2 * m + e)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, Continuous K ∧
      (∀ x, K (0, x) = coordMap f₁ g₁ x) ∧ (∀ x, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t x i, K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t x, K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, NonFree x → K (t, x) ≠ 0 := by
  obtain ⟨H, hH, hfst⟩ := exists_joinHomotopy_unshielded_fst h₁ h₂ hdim
    (fun x hx => h₁n x (Or.inl hx)) (fun x hx => h₂n x (Or.inl hx))
  have hmid : Continuous (midPt (N := N)) :=
    continuous_pi fun i => by
      simp only [midPt]
      fun_prop
  refine ⟨fun p => (2 : ℝ) • (H (p.1, midPt p.2)).2, ?_, fun x => ?_, fun x => ?_,
    fun t x i => ?_, fun t x => ?_, fun t ht x hx => ?_⟩
  · have hHc := hH.continuous
    fun_prop
  · simp only [hH.at_zero, joinMap_midPt]
  · simp only [hH.at_one, joinMap_midPt]
  · simp only
    rw [midPt_negAt]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [show ambNeg N 0 = (dihedralAct N m e).A₀ from rfl, hH.equivariant.map_A₀]
      simp [dihedralAct, tgtNeg_apply]
    · rw [show ambNeg N 1 = (dihedralAct N m e).A₁ from rfl, hH.equivariant.map_A₁]
      simp [dihedralAct, tgtNeg_apply]
  · simp only
    rw [midPt_swap, show ambSwap N = (dihedralAct N m e).Aτ from rfl, hH.equivariant.map_Aτ]
    simp [dihedralAct, tgtSwap_apply]
  · have hnorm : ‖midPt x 0‖ ^ 2 + ‖midPt x 1‖ ^ 2 = 1 := by
      rw [norm_midPt, norm_midPt, sq, sqrt_two_inv_sq]
      norm_num
    have hnf : midPt x 0 = 0 ∨ midPt x 1 = 0 ∨ midPt x 1 = midPt x 0 ∨
        midPt x 1 = -midPt x 0 := by
      rcases hx with h | h
      · exact Or.inr (Or.inr (Or.inl (by simp [midPt, h])))
      · exact Or.inr (Or.inr (Or.inr (by simp [midPt, h])))
    have hne := hH.nonfree ht hnorm hnf
    intro hK
    apply hne
    have h2 : (H (t, midPt x)).2 = 0 := by
      have := smul_eq_zero.mp hK
      exact this.resolve_left two_ne_zero
    refine Prod.ext ?_ h2
    rw [hfst, norm_midPt, norm_midPt, sub_self]
    rfl

/-- **Proposition 5.3** of arXiv:2210.15423, for maps on the whole product and `m ≥ 2`: with
`c = ⌈3m/2⌉` and `n = c + e` (`e = d + 1`), two `D₄`-maps `(Sⁿ⁻¹)² → U₂^{⊕m} ⊕ (ℝ^e)²` that are
nonzero on the non-free part are `D₄`-equivariantly homotopic through maps nonzero on the
non-free part. -/
theorem proposition_5_3 (hm : 2 ≤ m) (hN : N + 1 = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, Continuous K ∧
      (∀ x, K (0, x) = coordMap f₁ g₁ x) ∧ (∀ x, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t x i, K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t x, K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, NonFree x → K (t, x) ≠ 0 :=
  exists_nonfree_homotopy h₁ h₂ (by omega) h₁n h₂n

/-- **Remark 5.4** of arXiv:2210.15423, for maps on the whole product and `m ≥ 4`:
Proposition 5.3 with the domain `(Sⁿ)²`, `n = c + e`. -/
theorem remark_5_4 (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, Continuous K ∧
      (∀ x, K (0, x) = coordMap f₁ g₁ x) ∧ (∀ x, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t x i, K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t x, K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, NonFree x → K (t, x) ≠ 0 :=
  exists_nonfree_homotopy h₁ h₂ (by omega) h₁n h₂n

/-- `D₄`-maps on the non-free part of `(Sᴺ)²`, nonzero there, are equivariantly homotopic on the
non-free part through maps nonzero there, when `N + 1 < 2m + e`: the homotopy of
`exists_nonfree_homotopy` for their extensions `TopComb.Dihedral.nonFreeExt`. -/
theorem exists_nonfree_homotopy_on (hdim : N + 1 < 2 * m + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4MapOn f₁ g₁) (h₂ : IsD4MapOn f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, ContinuousOn K (Icc 0 1 ×ˢ nonFreePart N) ∧
      (∀ x ∈ nonFreePart N, K (0, x) = coordMap f₁ g₁ x) ∧
      (∀ x ∈ nonFreePart N, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, ∀ i,
        K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N,
        K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, K (t, x) ≠ 0 := by
  obtain ⟨K, hc, h0, h1, hneg, hswap, hn⟩ := exists_nonfree_homotopy (isD4Map_nonFreeExt h₁)
    (isD4Map_nonFreeExt h₂) hdim
    (fun x hx => (mem_zeroSet_nonFreeExt_iff hx).not.2 (h₁n x hx))
    (fun x hx => (mem_zeroSet_nonFreeExt_iff hx).not.2 (h₂n x hx))
  exact ⟨K, hc.continuousOn, fun x hx => by rw [h0, coordMap_nonFreeExt _ _ hx],
    fun x hx => by rw [h1, coordMap_nonFreeExt _ _ hx], fun t _ x _ i => hneg t x i,
    fun t _ x _ => hswap t x, fun t ht x hx => hn t ht x hx⟩

/-- **Proposition 5.3** of arXiv:2210.15423, for `m ≥ 2`: with `c = ⌈3m/2⌉` and `n = c + e`
(`e = d + 1`), two `D₄`-maps `(Sⁿ⁻¹)²_{>1} → (U₂^{⊕m} ⊕ (ℝ^e)²) ∖ {0}` on the non-free part are
`D₄`-equivariantly homotopic there: `K` is continuous, equivariant and nonzero on
`[0, 1] × (Sⁿ⁻¹)²_{>1}`, with `K(0, ·) = f₁` and `K(1, ·) = f₂` there (in Walsh coordinates). -/
theorem proposition_5_3_a (hm : 2 ≤ m) (hN : N + 1 = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4MapOn f₁ g₁) (h₂ : IsD4MapOn f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, ContinuousOn K (Icc 0 1 ×ˢ nonFreePart N) ∧
      (∀ x ∈ nonFreePart N, K (0, x) = coordMap f₁ g₁ x) ∧
      (∀ x ∈ nonFreePart N, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, ∀ i,
        K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N,
        K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, K (t, x) ≠ 0 :=
  exists_nonfree_homotopy_on (by omega) h₁ h₂ h₁n h₂n

/-- **Remark 5.4** of arXiv:2210.15423 for maps on the non-free part, for `m ≥ 4`:
`proposition_5_3_a` with the domain `(Sⁿ)²`, `n = c + e`. -/
theorem remark_5_4_a (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4MapOn f₁ g₁) (h₂ : IsD4MapOn f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ K : ℝ × Pt N → Crd m e, ContinuousOn K (Icc 0 1 ×ˢ nonFreePart N) ∧
      (∀ x ∈ nonFreePart N, K (0, x) = coordMap f₁ g₁ x) ∧
      (∀ x ∈ nonFreePart N, K (1, x) = coordMap f₂ g₂ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, ∀ i,
        K (t, Function.update x i (-x i)) = crdNeg m e i (K (t, x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N,
        K (t, x ∘ Equiv.swap 0 1) = crdSwap m e (K (t, x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ nonFreePart N, K (t, x) ≠ 0 :=
  exists_nonfree_homotopy_on (by omega) h₁ h₂ h₁n h₂n

/-- **Proposition 6.2(b)** of arXiv:2210.15423, for `m ≥ 4`: with `c = ⌈3m/2⌉` and `n = c + e`
(`e = d + 1`), for two `D₄`-maps `(Sⁿ)² → U₂^{⊕m} ⊕ (ℝ^e)²` that are nonzero on the non-free
part there is a `D₄`-equivariant homotopy between their joins `(Sⁿ)^{*2} → W₂ ⊕ U₂^{⊕m} ⊕ (ℝ^e)²`
that is nonzero on the non-free part of the join. -/
theorem proposition_6_2_b (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ H : ℝ × Amb N → Tgt m e, IsJoinHomotopy f₁ f₂ g₁ g₂ H :=
  exists_joinHomotopy_unshielded h₁ h₂ (by omega) (fun x hx => h₁n x (Or.inl hx))
    (fun x hx => h₂n x (Or.inl hx))

/-- **Remark 6.3** of arXiv:2210.15423, for `m ≥ 4`: Proposition 6.2(b) with the module `V₂`
omitted (`d = −1`, `e = 0`, `n = c`). -/
theorem remark_6_3 (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin 0 → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ H : ℝ × Amb N → Tgt m 0, IsJoinHomotopy f₁ f₂ g₁ g₂ H :=
  proposition_6_2_b hm hN h₁ h₂ h₁n h₂n

/-- **Proposition 6.2(a)** of arXiv:2210.15423, for `m ≥ 4`: with `c = ⌈3m/2⌉` and `n = c + e`
(`e = d + 1`), for two `D₄`-maps `(Sⁿ)²_{>1} → (U₂^{⊕m} ⊕ (ℝ^e)²) ∖ {0}` on the non-free part,
the joins `J(f₁), J(f₂) : (Sⁿ)^{*2}_{>1} → (W₂ ⊕ U₂^{⊕m} ⊕ (ℝ^e)²) ∖ {0}` are
`D₄`-equivariantly homotopic: `H` is continuous, `D₄`-equivariant and nonzero on
`[0, 1] × (Sⁿ)^{*2}_{>1}`, with `H(0, ·) = J(f₁)` and `H(1, ·) = J(f₂)` there. -/
theorem proposition_6_2_a (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4MapOn f₁ g₁) (h₂ : IsD4MapOn f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ H : ℝ × Amb N → Tgt m e, ContinuousOn H (Icc 0 1 ×ˢ joinNonFreePart N) ∧
      (∀ z ∈ joinNonFreePart N, H (0, z) = joinMap f₁ g₁ z) ∧
      (∀ z ∈ joinNonFreePart N, H (1, z) = joinMap f₂ g₂ z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, ∀ i,
        H (t, Function.update z i (-z i)) = tgtNeg m e i (H (t, z))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N,
        H (t, z ∘ Equiv.swap 0 1) = tgtSwap m e (H (t, z))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, H (t, z) ≠ 0 := by
  obtain ⟨H, hc, he, h0, h1, hn⟩ := exists_joinHomotopy_nonFreePart h₁ h₂ (by omega)
    (fun x hx => h₁n x (Or.inl hx)) (fun x hx => h₂n x (Or.inl hx))
  refine ⟨H, hc.continuousOn, h0, h1, fun t _ z _ i => ?_, fun t _ z _ => he.map_Aτ t z, hn⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact he.map_A₀ t z
  · exact he.map_A₁ t z

/-- **Remark 6.3** of arXiv:2210.15423 for Proposition 6.2(a), for `m ≥ 4`: Proposition 6.2(a)
with the module `V₂` omitted (`d = −1`, `e = 0`, `n = c`). -/
theorem remark_6_3_a (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2)
    {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin 0 → ℝ}
    (h₁ : IsD4MapOn f₁ g₁) (h₂ : IsD4MapOn f₂ g₂)
    (h₁n : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂n : ∀ x, NonFree x → x ∉ zeroSet f₂ g₂) :
    ∃ H : ℝ × Amb N → Tgt m 0, ContinuousOn H (Icc 0 1 ×ˢ joinNonFreePart N) ∧
      (∀ z ∈ joinNonFreePart N, H (0, z) = joinMap f₁ g₁ z) ∧
      (∀ z ∈ joinNonFreePart N, H (1, z) = joinMap f₂ g₂ z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, ∀ i,
        H (t, Function.update z i (-z i)) = tgtNeg m 0 i (H (t, z))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N,
        H (t, z ∘ Equiv.swap 0 1) = tgtSwap m 0 (H (t, z))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, H (t, z) ≠ 0 :=
  proposition_6_2_a hm hN h₁ h₂ h₁n h₂n

/-- **Proposition 6.2** of arXiv:2210.15423, for `m ≥ 4`: parts (a) (`proposition_6_2_a`) and
(b) (`proposition_6_2_b`) together. -/
theorem proposition_6_2 (hm : 4 ≤ m) (hN : N = (3 * m + 1) / 2 + e) :
    (∀ {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ},
      IsD4MapOn f₁ g₁ → IsD4MapOn f₂ g₂ →
      (∀ x, NonFree x → x ∉ zeroSet f₁ g₁) → (∀ x, NonFree x → x ∉ zeroSet f₂ g₂) →
      ∃ H : ℝ × Amb N → Tgt m e, ContinuousOn H (Icc 0 1 ×ˢ joinNonFreePart N) ∧
        (∀ z ∈ joinNonFreePart N, H (0, z) = joinMap f₁ g₁ z) ∧
        (∀ z ∈ joinNonFreePart N, H (1, z) = joinMap f₂ g₂ z) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, ∀ i,
          H (t, Function.update z i (-z i)) = tgtNeg m e i (H (t, z))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N,
          H (t, z ∘ Equiv.swap 0 1) = tgtSwap m e (H (t, z))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart N, H (t, z) ≠ 0) ∧
    (∀ {f₁ f₂ : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ} {g₁ g₂ : Pt N → Fin 2 → Fin e → ℝ},
      IsD4Map f₁ g₁ → IsD4Map f₂ g₂ →
      (∀ x, NonFree x → x ∉ zeroSet f₁ g₁) → (∀ x, NonFree x → x ∉ zeroSet f₂ g₂) →
      ∃ H : ℝ × Amb N → Tgt m e, IsJoinHomotopy f₁ f₂ g₁ g₂ H) :=
  ⟨fun h₁ h₂ h₁n h₂n => proposition_6_2_a hm hN h₁ h₂ h₁n h₂n,
    fun h₁ h₂ h₁n h₂n => proposition_6_2_b hm hN h₁ h₂ h₁n h₂n⟩

end TransversalEquipartitions
