module

public import TopComb.TransformationGroups.InvolutionOrder.OddTheorem

@[expose] public section

/-!
# Involutions of finite order as ends of involutions of `ℝⁿ⁺¹`

Let `B` be a smooth involution of a homotopy sphere of dimension `n = 2m + 1`, `m ≥ 2`, with a
positive pairing (`TopComb.IsPositivePairing`) of the halves `{Re γ ≥ 0}` and `{Re γ ≤ 0}` of a
smooth odd function `γ`. If `r [B] = 0` in the group `Θ_dⁿ` for some `r ≥ 1`, the `r`-fold connected
sum of `B` is the end of a smooth involution of `ℝⁿ⁺¹`, and it has a real function with the same
properties (`TopComb.HomotopySphereInvolution.exists_end_of_addOrderOf_ne_zero`). The dimension
`d ≥ 1` of the fixed set is any number less than `n`.
-/

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

/-- **Ends with a positive pairing.** Let `T` be a smooth involution of a compact manifold `S`. The
statement is that `T` is the end of a smooth involution `J` of `ℝⁿ⁺¹`, that is,
`J(r h(s)) = r h(T s)` for a diffeomorphism `h : S ≅ Sⁿ` and large `r`, and that there is a smooth
real function `f` on `S` with `f ∘ T = -f` that is regular at its zeros such that for a linear form
`ev` on `Ȟ²ᵐ⁺¹(S; ℚ)` one has `ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in `Ȟᵐ({f ≤ 0}; ℚ)`, and this
space is not zero. -/
def IsPositiveEnd {n : ℕ} (m : ℕ) {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc n) S] (T : C(S, S)) (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n)
    (J : Euc (n + 1) → Euc (n + 1)) (f : S → ℝ) : Prop :=
  ContDiff ℝ ∞ J ∧ Involutive J ∧
    (∃ R : ℝ, ∀ s, ∀ r > R, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1))) ∧
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) ∧
    (∀ s, f (T s) = -f s) ∧
    ∃ ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ,
      IsPositivePairing m T {s | f s ≤ 0} {s | 0 ≤ f s} ev

namespace HomotopySphereInvolution

variable {n d : ℕ}

/-- **Involutions of finite order.** Let `B` be a smooth involution `T` of a homotopy sphere `S` of
dimension `n = 2m + 1`, `m ≥ 2`, with a fixed set of dimension `1 ≤ d < n`. Let `γ : S → ℂ` be a
smooth function with `γ T = -γ` whose differential is onto at a fixed point and such that `Re γ` is
regular at its zeros. Suppose that `Ȟᵐ({Re γ ≥ 0}; ℚ) ≠ 0` and `ev(δ(x ∪ T^* x)) > 0` for all
`x ≠ 0` in this space, for a linear form `ev`. If the class of `B` in `Θ_dⁿ` has finite order, then
there is an involution of a homotopy sphere, with a fixed set of dimension `d`, that is the end of
an involution of `ℝⁿ⁺¹` and has a positive pairing. -/
theorem exists_end_of_addOrderOf_ne_zero {m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    (hd0 : d ≠ 0) (hd : d < n) (B : HomotopySphereInvolution n d) {γ : C(B.Carrier, ℂ)}
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ) (hγT : ∀ x, γ (B.involution x) = -γ x)
    (hγr : ∀ x, IsRealRegularAt (n := n) γ x) {x : B.Carrier} (hx : B.involution x = x)
    (hs : Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x))
    {ev : FieldCohomology ℚ (m + m + 1) B.Carrier →ₗ[ℚ] ℚ}
    (D : IsPositivePairing m B.involution.toMap {x | 0 ≤ (γ x).re} {x | (γ x).re ≤ 0} ev)
    [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) (h0 : addOrderOf (Theta.mk B) ≠ 0) :
    ∃ (C : HomotopySphereInvolution n d) (h : C.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n)
      (J : Euc (n + 1) → Euc (n + 1)) (f : C.Carrier → ℝ),
      IsPositiveEnd m C.involution.toMap h J f := by
  obtain ⟨ℓ, hℓ, hℓk, φ, hφ, hφγ⟩ := B.involution.exists_adapted_chart hd hx hγ hγT hs
  obtain ⟨c, hc1, hc, hc0⟩ := exists_norm_eq_one_of_odd hd0 hd.le hℓk
  obtain ⟨ν, H⟩ := HasPositivePairing.of_chart (T := B.involution.toMap) hγT hγr D hφγ hc0
  have hr := Nat.pos_of_ne_zero h0
  obtain ⟨C, hC, ψ, -, γ', hγT', hγ', ev', D', -⟩ := exists_iterated_hasPositivePairing hm hn hd0
    hd hℓ (apply_reflectFirst_of_odd hd0 hℓk) hℓk B (hφ.comp_ballParam hd.le hc one_pos)
    (hφ.comp_ballParam hd.le (by rw [map_neg, hc]) one_pos)
    (disjoint_range_ballParam hφ.injective hc1.ge).symm H
    (Q := fun r C => Theta.mk C = r • Theta.mk B) (one_nsmul _).symm
    (fun r A C hA hs => by rw [hadd _ _ _ hs, hA, succ_nsmul]) _ hr
  obtain ⟨h, J, R, hJ, hi, hJT⟩ :=
    exists_end_of_mk_eq_zero (by omega) hd0 hd hadd (hC.trans (addOrderOf_nsmul_eq_zero _))
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun s => (γ' s).re := fun s => (hγ' s).contMDiffAt_re
  refine ⟨C, h, J, fun s => -(γ' s).re, hJ, hi, ⟨R, hJT⟩, contDiff_neg.contMDiff.comp h1,
    fun s hs hd => (hγ' s).2 (neg_eq_zero.1 hs) ?_, fun s => ?_, ev', ?_⟩
  · have h2 := ((h1 s).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
    have h3 := h2.symm.trans hd
    exact neg_eq_zero.1 h3
  · exact congrArg (fun z : ℂ => -z.re) (hγT' s)
  · have e₁ : {s | -(γ' s).re ≤ 0} = {s | 0 ≤ (γ' s).re} := Set.ext fun s => neg_nonpos
    have e₂ : {s | 0 ≤ -(γ' s).re} = {s | (γ' s).re ≤ 0} := Set.ext fun s => neg_nonneg
    rw [e₁, e₂]
    exact D'

end HomotopySphereInvolution

end TopComb
