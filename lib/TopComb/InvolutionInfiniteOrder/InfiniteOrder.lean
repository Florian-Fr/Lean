module

public import TopComb.InvolutionInfiniteOrder.EndPieces
public import TopComb.InvolutionInfiniteOrder.PositiveEnds

@[expose] public section

/-!
# Involutions of Brieskorn spheres of infinite order, in all codimensions but one

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem VI.8.6
(p. 346). Let `W_a` be the Brieskorn manifold with the exponents `(3, 5, 2, …, 2)`, `m + 2` entries,
`m ≥ 3` odd. It is homeomorphic to `S^{2m+1}`. Let `T` be the involution that changes the signs of
the coordinates in a nonempty set `s` with `a_i = 2` for `i ∈ s`, and let `d = 2m + 1 - 2|s| ≥ 1` be
the dimension of the fixed set. If `d ≠ m`, then the class of `T` in the group `Θ_d^{2m+1}` has
infinite order.

* `TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing_of_lt`: an involution
  of a homotopy sphere of dimension `2m + 1` with a positive pairing and a fixed set of odd
  dimension `d > m` has infinite order.
* `TopComb.Brieskorn.addOrderOf_signsInvolution_of_ne`: the theorem for `W_a`.
-/

noncomputable section

open Set Topology Module Function
open TopComb.InvolutionInfiniteOrder

open scoped Manifold ContDiff

namespace TopComb

namespace HomotopySphereInvolution

variable {n d : ℕ}

/-- **Involutions with a positive pairing and a fixed set of large dimension have infinite order.**
Let `B` be a smooth involution `T` of a homotopy sphere `S` of dimension `n = 2m + 1`, `m ≥ 3` odd,
with a fixed set of odd dimension `m < d < n`. Let `γ : S → ℂ` be a smooth function with `γ T = -γ`
whose differential is onto at a fixed point and such that `Re γ` is regular at its zeros. If
`Ȟᵐ({Re γ ≥ 0}; ℚ) ≠ 0` and `ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in this space, for a linear form
`ev`, then the class of `B` in `Θ_dⁿ` has infinite order. -/
theorem addOrderOf_eq_zero_of_isPositivePairing_of_lt {m : ℕ} (hm : 2 ≤ m) (hmo : Odd m)
    (hn : n = 2 * m + 1) (hdo : Odd d) (hmd : m < d) (hd : d < n) (B : HomotopySphereInvolution n d)
    {γ : C(B.Carrier, ℂ)} (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ)
    (hγT : ∀ x, γ (B.involution x) = -γ x) (hγr : ∀ x, IsRealRegularAt (n := n) γ x)
    {x : B.Carrier} (hx : B.involution x = x) (hs : Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x))
    {ev : FieldCohomology ℚ (m + m + 1) B.Carrier →ₗ[ℚ] ℚ}
    (D : IsPositivePairing m B.involution.toMap {x | 0 ≤ (γ x).re} {x | (γ x).re ≤ 0} ev)
    [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) :
    addOrderOf (Theta.mk B) = 0 := by
  by_contra h0
  obtain ⟨C, h, J, f, H⟩ :=
    exists_end_of_addOrderOf_ne_zero hm hn (by omega) hd B hγ hγT hγr hx hs D hadd h0
  obtain ⟨hJ, hi, ⟨R, hJT⟩, -⟩ := id H
  obtain ⟨y, hy⟩ := C.involution.exists_apply_eq
  obtain ⟨b, hb⟩ := C.involution.fixedOrientation.exists_positive hy
  exact not_isPositiveEnd hmo (by omega) hdo hmd hd (fun z hz => finrank_fixedSpace_eq_of_end h
    C.involution.contMDiff hJ hi hJT hy hb.isFixedFrame hz) H

end HomotopySphereInvolution

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-- **Involutions of infinite order on Brieskorn spheres** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.6 (p. 346)): let `n = 2m + 1`, `m ≥ 3` odd, `a_u = 3`,
`a_v = 5`, and `a_j = 2` for the other `j`. Let `T` change the signs of the coordinates in the
nonempty set `s`, and let the dimension `d = n - 2|s|` of its fixed set satisfy `d ≥ 1` and `d ≠ m`.
Then the class of `(W_a, T)` in `Θ_dⁿ` has infinite order, for all orientations of `W_a` and of the
fixed set. -/
theorem addOrderOf_signsInvolution_of_ne {n d : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)] {m : ℕ}
    (hm : 2 ≤ m) (hodd : Odd m) (hnm : n = 2 * m + 1) (hd0 : d ≠ 0) (hdn : d < n) (hdm : d ≠ m)
    {u v : ι} (huv : u ≠ v) (h3 : a u = 3) (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2)
    {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) (hds : d + 2 * s.card = n)
    (hS : Nonempty (Brieskorn a ≃ₜ USph n)) (hF : ∃ z : Brieskorn a, signsChange hs z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signsChange hs) d)
    [AddCommGroup (HomotopySphereInvolution.Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B) :
    addOrderOf (HomotopySphereInvolution.Theta.mk (signsInvolution hs hS hF o oF)) = 0 := by
  rcases hdm.lt_or_gt with hdm | hdm
  · exact addOrderOf_signsInvolution hm hodd hnm hd0 hdm huv h3 h5 h2 hs hds hS hF o oF hadd
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  obtain ⟨z, hz⟩ := hF
  have hz0 : coord k z = 0 := (signsChange_eq_iff hs).1 hz k hk
  obtain ⟨ev, D⟩ := exists_isPositivePairing (fun i => (ha i).pos) huv h3 h5 h2 hm hodd
    (by have := hn.out; omega) hs hk
  exact HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing_of_lt hm hodd hnm
    ⟨m - s.card, by omega⟩ hdm hdn (signsInvolution hs hS ⟨z, hz⟩ o oF)
    (γ := ⟨coord k, (contMDiff_coord (n := n) k).continuous⟩) (contMDiff_coord k)
    (coord_signsChange hs hk) (isRealRegularAt_coord (hs k hk)) (x := z) hz
    (surjective_mfderiv_coord (hs k hk) hz0) D hadd

end Brieskorn

end TopComb
