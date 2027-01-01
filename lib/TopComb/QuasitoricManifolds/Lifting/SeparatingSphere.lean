module

public import TopComb.LinAlg.ComplementaryMinors
public import TopComb.Polytope.CyclicBoundary
public import TopComb.QuasitoricManifolds.Lifting.RelativeSubdivision
public import TopComb.QuasitoricManifolds.Lifting.RepeatedColumns

/-!
# A polytopal sphere with characteristic functions over `𝔽₂` but not over `𝔽₃`

There is a polytopal simplicial sphere that has a characteristic function over `𝔽₂`, and that has no
characteristic function over `𝔽₃`. Therefore it has no characteristic function over `ℤ`, and none of
its characteristic functions over `𝔽₂` is the reduction of an integral one. This answers the toric
lifting problem of Z. Lü in the negative.

The columns of a basis of the kernel of the matrix `B` (`repeatedColumns`) are labels in `𝔽₂^n` for
the vertices of the cyclic polytope of dimension `n` with `n + 4` vertices. The complements of the
sets in `𝒪` (`alternatingBases`) are facets of this polytope whose labels form a basis. Stellar
subdivisions that do not change these facets give a polytopal sphere with a characteristic function
over `𝔽₂`. A characteristic function over `𝔽₃` would give a matrix with nonzero minors on `𝒪`.

## Main results

* `TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem`: the sphere;
  Proposition 3.2 of arXiv:2610.07631.
* `TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three`: the first
  sentence of Theorem 1.1 of arXiv:2610.07631.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Matrix Finset TopComb.FaceRing TopComb.Matrix TopComb.Polytope PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- The matrix `B` has rank four if there are at least four blocks. -/
theorem rank_repeatedColumns (b : Fin 15 ≃ BinaryLabel) {m : ℕ} (hm : 120 ≤ m) :
    (repeatedColumns b m).rank = 4 := by
  obtain ⟨σ, hσ, -, hdet⟩ := alternatingBases_nonempty b hm
  exact rank_eq_of_det_ne_zero (e := σ.orderEmbOfFin hσ) (by rw [hdet]; exact one_ne_zero)

/-- Every column of a kernel basis of `B` is nonzero, since every column of `B` is repeated. -/
theorem col_ne_zero_of_isKernelBasis {b : Fin 15 ≃ BinaryLabel} {m : ℕ} (hm : 60 ≤ m)
    {μ : Type*} [Fintype μ] {H : Matrix μ (Fin m) (ZMod 2)}
    (hH : IsKernelBasis (repeatedColumns b m) H) (j : Fin m) : H.col j ≠ 0 := by
  intro h₀
  obtain ⟨k, hkj, hk⟩ : ∃ k : Fin m, k ≠ j ∧
      (repeatedColumns b m).col k = (repeatedColumns b m).col j := by
    obtain ⟨k, hkj, hk⟩ : ∃ k : Fin m, k ≠ j ∧ k.val % 30 = j.val % 30 := by
      have := j.isLt
      by_cases h : 30 ≤ j.val
      · exact ⟨⟨j.val - 30, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          by dsimp only; omega⟩
      · exact ⟨⟨j.val + 30, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          by dsimp only; omega⟩
    refine ⟨k, hkj, funext fun r => ?_⟩
    change (b ⟨k.val % 30 / 2, _⟩).1 r = (b ⟨j.val % 30 / 2, _⟩).1 r
    simp only [hk]
  have h₁ : repeatedColumns b m *ᵥ (Pi.single j 1 - Pi.single k 1) = 0 := by
    rw [mulVec_sub, mulVec_single_one, mulVec_single_one, hk, sub_self]
  obtain ⟨y, hy⟩ := hH.mulVec_eq_zero_iff.mp h₁
  have h₂ := congrFun hy j
  have h₃ : (y ᵥ* H) j = 0 := by
    change y ⬝ᵥ H.col j = 0
    rw [h₀, dotProduct_zero]
  rw [h₃, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm, sub_zero] at h₂
  exact zero_ne_one h₂

/-- **Proposition 3.2 of arXiv:2610.07631.** Let `n + 5` be the number of columns of the matrix `B`,
with at least four blocks. There is a polytopal sphere `K` of dimension `n` on the vertex set `[m]`,
where `m ≥ n + 5`, such that for every `σ ∈ 𝒪` the set `[n + 5] ∖ σ` is a facet of `K`, and such
that `K` has a characteristic function over `𝔽₂`. In the notation of the article the dimension is
`n - 1`, and `m₀ = n + 4` is the number of columns. -/
theorem exists_isPolytopal_compl_alternatingBases_mem (b : Fin 15 ≃ BinaryLabel) {n : ℕ}
    (hn : 120 ≤ n + 5) :
    ∃ (m : ℕ) (hm : n + 5 ≤ m) (K : PreAbstractSimplicialComplex (Fin m)),
      (IsPolytopal K ∧ K.IsPure n ∧ K.IsCombinatorialSphere n ∧ ∀ v, {v} ∈ K) ∧
        (∀ σ ∈ alternatingBases b (n + 5), σᶜ.map (Fin.castLEEmb hm) ∈ K) ∧
        ∃ Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 2), IsCharacteristic K Λ := by
  obtain ⟨H, hH⟩ := exists_isKernelBasis (s := n + 1) (repeatedColumns b (n + 5)) (by
    rw [rank_repeatedColumns b hn, Fintype.card_fin]
    omega)
  let t : Fin (n + 4 + 1) → ℝ := fun v => (v.val : ℝ) + 1
  have ht : StrictMono t := fun v w h => by
    have : v.val < w.val := h
    simp only [t]
    exact_mod_cast Nat.succ_lt_succ this
  have hL := isPure_cyclicBoundary (D := n + 1) ht (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hL
  have hv := singleton_mem_cyclicBoundary (D := n + 1) ht (by omega) (by omega)
  obtain ⟨m, hm, K, Λ, hK, ⟨-, hΛ⟩, hF, hpoly, hold, hnew⟩ :=
    exists_relative_subdivision hL H (col_ne_zero_of_isKernelBasis (by omega) hH)
  have hP := hpoly (isPolytopal_cyclicBoundary ht (by omega) (by omega))
  have hvK : ∀ v, {v} ∈ K := fun v => by
    by_cases h : v.val < n + 5
    · exact hold ⟨v, h⟩ (hv _)
    · exact hnew v (not_lt.mp h)
  refine ⟨m, hm, K, ⟨hP, hK, isCombinatorialSphere_of_isPolytopal hP hK
    ⟨_, hvK ⟨0, by omega⟩⟩ hvK, hvK⟩, fun σ hσ => ?_, Λ, hΛ⟩
  obtain ⟨hc, hpar, hdet⟩ := hσ
  have hc' : σᶜ.card = n + 1 := by
    rw [card_compl, hc, Fintype.card_fin]
    omega
  have h₂ : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact hF _ (compl_mem_cyclicBoundary_of_alternating ht (by omega) (by omega) hc hc'
    fun k hk => hpar ⟨k, by omega⟩) hc' (h₂ _ ((hH.det_ne_zero_iff hc hc').mp (by
      rw [hdet]
      exact one_ne_zero)))

/-- If all sets `[m₀] ∖ σ`, `σ ∈ 𝒪`, are facets of a complex on `[m]`, and there are more than
`3 · 41³⁰` blocks of columns, then the complex has no characteristic function over `𝔽₃`. -/
theorem not_isCharacteristic_three_of_compl_mem (b : Fin 15 ≃ BinaryLabel) {n m : ℕ}
    (hn : 30 * (3 * 41 ^ 30 + 1) ≤ n + 5) (hm : n + 5 ≤ m)
    {K : PreAbstractSimplicialComplex (Fin m)}
    (hK : ∀ σ ∈ alternatingBases b (n + 5), σᶜ.map (Fin.castLEEmb hm) ∈ K)
    (Ω : Matrix (Fin (n + 1)) (Fin m) (ZMod 3)) : ¬ IsCharacteristic K Ω := by
  intro hΩ
  have hn' : 120 ≤ n + 5 := le_trans (by norm_num) hn
  let D : Matrix (Fin (n + 1)) (Fin (n + 5)) (ZMod 3) := Ω.submatrix id (Fin.castLE hm)
  have hc : ∀ σ ∈ alternatingBases b (n + 5), σᶜ.card = n + 1 := fun σ hσ => by
    rw [card_compl, card_of_mem_alternatingBases hσ, Fintype.card_fin]
    omega
  have hD : ∀ σ (hσ : σ ∈ alternatingBases b (n + 5)),
      (D.submatrix id (σᶜ.orderEmbOfFin (hc σ hσ))).det ≠ 0 := fun σ hσ => by
    have h₁ : σᶜ.map (Fin.castLEEmb hm) =
        univ.image (Fin.castLE hm ∘ σᶜ.orderEmbOfFin (hc σ hσ)) := by
      rw [← image_image, image_orderEmbOfFin_univ, map_eq_image]
      rfl
    have h₂ := hΩ _ (hK σ hσ)
    rw [h₁, spansFace_image_iff ((Fin.castLE_injective hm).comp
      (σᶜ.orderEmbOfFin (hc σ hσ)).injective)] at h₂
    exact h₂.ne_zero
  obtain ⟨σ₀, hσ₀⟩ := alternatingBases_nonempty b hn'
  obtain ⟨A, hA⟩ := exists_isKernelBasis (s := 4) D (by
    rw [rank_eq_of_det_ne_zero (hD σ₀ hσ₀), Fintype.card_fin])
  refine not_exists_det_ne_zero_of_alternatingBases b hn ⟨A, fun σ hσ => ?_⟩
  have key : ∀ (τ : Finset (Fin (n + 5))) (hτ : τ.card = 4), τ = σᶜᶜ →
      (A.submatrix id (τ.orderEmbOfFin hτ)).det ≠ 0 := by
    rintro _ hτ rfl
    exact (hA.det_ne_zero_iff (hc σ hσ) hτ).mp (hD σ hσ)
  exact key σ _ (compl_compl σ).symm

/-- **The first sentence of Theorem 1.1 of arXiv:2610.07631, combinatorial form.** There is a
polytopal simplicial sphere `K` of some dimension `n` with the vertex set `[m]` that has a
characteristic function with values in `𝔽₂^(n+1)`, but no characteristic function with values in
`𝔽₃^(n+1)`, and therefore none with values in `ℤ^(n+1)`. -/
theorem exists_isPolytopal_isCharacteristic_two_not_three :
    ∃ (m n : ℕ) (K : PreAbstractSimplicialComplex (Fin m)),
      (IsPolytopal K ∧ K.IsPure n ∧ K.IsCombinatorialSphere n ∧ ∀ v, {v} ∈ K) ∧
        (∃ Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 2), IsCharacteristic K Λ) ∧
        (¬ ∃ Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 3), IsCharacteristic K Λ) ∧
        ¬ ∃ Λ : Matrix (Fin (n + 1)) (Fin m) ℤ, IsCharacteristic K Λ := by
  let b : Fin 15 ≃ BinaryLabel := (Fintype.equivFinOfCardEq card_binaryLabel).symm
  obtain ⟨n, hn⟩ : ∃ n, n + 5 = 30 * (3 * 41 ^ 30 + 1) :=
    ⟨_, Nat.sub_add_cancel (by norm_num)⟩
  obtain ⟨m, hm, K, hK, hσ, hΛ⟩ := exists_isPolytopal_compl_alternatingBases_mem b (n := n)
    (hn ▸ by norm_num)
  have h₃ := not_isCharacteristic_three_of_compl_mem b hn.ge hm hσ
  exact ⟨m, n, K, hK, hΛ, fun ⟨Λ, hΛ⟩ => h₃ Λ hΛ,
    fun ⟨Λ, hΛ⟩ => h₃ _ (hΛ.map (Int.castRingHom (ZMod 3)))⟩

end TopComb.QuasitoricManifolds
