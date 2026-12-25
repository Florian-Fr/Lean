module

public import TopComb.TransformationGroups.InvolutionOrder.OddBrieskornForm
public import TopComb.TransformationGroups.InvolutionOrder.OddChart

/-!
# Involutions of Brieskorn spheres with fixed sets of high codimension

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem VI.8.6
(p. 346). Let `W_a` be the Brieskorn manifold with the exponents `(3, 5, 2, …, 2)`, `m + 2` entries,
`m ≥ 3` odd. It is homeomorphic to `S^{2m+1}`. Let `T` be the involution that changes the signs of
the coordinates in a set `s` with `a_i = 2` for `i ∈ s`. If the dimension `d = 2m + 1 - 2|s|` of the
fixed set satisfies `1 ≤ d < m`, then the class of `T` in the group `Θ_d^{2m+1}` has infinite order.

* `TopComb.Brieskorn.signsInvolution`: the involution `T` with given orientations.
* `TopComb.HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing`: an involution of a
  homotopy sphere with a positive pairing has infinite order.
* `TopComb.Brieskorn.addOrderOf_signsInvolution`: the theorem for `W_a`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

namespace HomotopySphereInvolution

variable {n d : ℕ}

/-- An involution that represents zero in `Θ_dⁿ` is the end of an involution of `ℝⁿ⁺¹`: there are a
diffeomorphism `h` onto the unit sphere and a smooth involution `J` of `ℝⁿ⁺¹` with
`J(r h(x)) = r h(T x)` for large `r`. The group structure is any one in which connected sums
represent the sums of the classes. -/
theorem exists_end_of_mk_eq_zero (h5 : 5 ≤ n) (hd0 : d ≠ 0) (hd : d < n)
    [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B)
    {C : HomotopySphereInvolution n d} (hC : Theta.mk C = 0) :
    ∃ (h : C.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)) (R : ℝ),
      ContDiff ℝ ∞ J ∧ Involutive J ∧ ∀ x, ∀ r > R,
        J (r • (h x : Euc (n + 1))) = r • (h (C.involution x) : Euc (n + 1)) := by
  have h0 : Theta.mk (linear hd0 hd.le) = 0 :=
    left_eq_add.1 (hadd _ _ _ (isConnectedSum_linear hd0 hd C))
  exact (Theta.mk_eq_zero_iff_exists_involution h5 hd0 hd).1
    ((Theta.mk_eq_zero_iff h5 hd0 hd).2 (Theta.mk_eq_mk.1 (hC.trans h0.symm)))

/-- **Involutions with a positive pairing have infinite order.** Let `B` be a smooth involution `T`
of a homotopy sphere `S` of dimension `n = 2m + 1`, `m ≥ 2`, with a fixed set of dimension
`1 ≤ d < m`. Let `γ : S → ℂ` be a smooth function with `γ T = -γ` whose differential is onto at a
fixed point and such that `Re γ` is regular at its zeros. If `Ȟᵐ({Re γ ≥ 0}; ℚ) ≠ 0` and
`ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in this space, for a linear form `ev`, then the class of `B`
in `Θ_dⁿ` has infinite order. -/
theorem addOrderOf_eq_zero_of_isPositivePairing {m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    (hd0 : d ≠ 0) (hd : d < m) (B : HomotopySphereInvolution n d) {γ : C(B.Carrier, ℂ)}
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ) (hγT : ∀ x, γ (B.involution x) = -γ x)
    (hγr : ∀ x, IsRealRegularAt (n := n) γ x) {x : B.Carrier} (hx : B.involution x = x)
    (hs : Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x))
    {ev : FieldCohomology ℚ (m + m + 1) B.Carrier →ₗ[ℚ] ℚ}
    (D : IsPositivePairing m B.involution.toMap {x | 0 ≤ (γ x).re} {x | (γ x).re ≤ 0} ev)
    [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) :
    addOrderOf (Theta.mk B) = 0 := by
  have hdn : d < n := by omega
  obtain ⟨ℓ, hℓ, hℓk, φ, hφ, hφγ⟩ := B.involution.exists_adapted_chart hdn hx hγ hγT hs
  obtain ⟨c, hc1, hc, hc0⟩ := exists_norm_eq_one_of_odd hd0 hdn.le hℓk
  obtain ⟨ν, H⟩ := HasPositivePairing.of_chart (T := B.involution.toMap) hγT hγr D hφγ hc0
  rw [addOrderOf_eq_zero_iff']
  intro r hr hr0
  obtain ⟨C, hC, ψ, -, HC⟩ := exists_iterated_hasPositivePairing hm hn hd0 hdn hℓ
    (apply_reflectFirst_of_odd hd0 hℓk) hℓk B (hφ.comp_ballParam hdn.le hc one_pos)
    (hφ.comp_ballParam hdn.le (by rw [map_neg, hc]) one_pos)
    (disjoint_range_ballParam hφ.injective hc1.ge).symm H
    (Q := fun r C => Theta.mk C = r • Theta.mk B) (one_nsmul _).symm
    (fun r A C hA hs => by rw [hadd _ _ _ hs, hA, succ_nsmul]) r hr
  obtain ⟨h, J, R, hJ, hi, hJT⟩ :=
    exists_end_of_mk_eq_zero (by omega) hd0 hdn hadd (hC.trans hr0)
  obtain ⟨y, hy⟩ := C.involution.exists_apply_eq
  obtain ⟨b, hb⟩ := C.involution.fixedOrientation.exists_positive hy
  exact HC.not_end hn C.involution.contMDiff hy hd hb.isFixedFrame
    h hJ hi ⟨R, hJT⟩

end HomotopySphereInvolution

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-- **The involution of a Brieskorn sphere that changes several signs** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem VI.8.6 (p. 346)): the change of the signs of the coordinates
in `s`, where `a_i = 2` for `i ∈ s`, on a Brieskorn manifold `W_a` that is homeomorphic to `Sⁿ`,
with orientations of the manifold and of the fixed set. -/
def signsInvolution {n d : ℕ} [Fact (2 * Fintype.card ι = n + 3)] {s : Finset ι}
    (hs : ∀ i ∈ s, a i = 2) (hS : Nonempty (Brieskorn a ≃ₜ USph n))
    (hF : ∃ z : Brieskorn a, signsChange hs z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signsChange hs) d) : HomotopySphereInvolution n d where
  Carrier := Brieskorn a
  nonempty_homotopyEquiv := hS.map (·.toHomotopyEquiv)
  involution :=
    { toFun := signsChange hs
      contMDiff := contMDiff_signsChange hs
      involutive := signsChange_signsChange hs
      exists_apply_eq := hF
      orientation := o
      fixedOrientation := oF }

/-- **Fixed sets of high codimension** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.8.6 (p. 346)): let `n = 2m + 1`, `m ≥ 3` odd, `a_u = 3`, `a_v = 5`, and `a_j = 2` for the
other `j`. Let `T` change the signs of the coordinates in `s`, and let the dimension
`d = n - 2|s|` of its fixed set satisfy `1 ≤ d < m`. Then the class of `(W_a, T)` in `Θ_dⁿ` has
infinite order, for all orientations of `W_a` and of the fixed set. -/
theorem addOrderOf_signsInvolution {n d : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)] {m : ℕ}
    (hm : 2 ≤ m) (hodd : Odd m) (hnm : n = 2 * m + 1) (hd0 : d ≠ 0) (hdm : d < m) {u v : ι}
    (huv : u ≠ v) (h3 : a u = 3) (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {s : Finset ι}
    (hs : ∀ i ∈ s, a i = 2) (hds : d + 2 * s.card = n) (hS : Nonempty (Brieskorn a ≃ₜ USph n))
    (hF : ∃ z : Brieskorn a, signsChange hs z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signsChange hs) d)
    [AddCommGroup (HomotopySphereInvolution.Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B) :
    addOrderOf (HomotopySphereInvolution.Theta.mk (signsInvolution hs hS hF o oF)) = 0 := by
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  obtain ⟨z, hz⟩ := hF
  have hz0 : coord k z = 0 := (signsChange_eq_iff hs).1 hz k hk
  obtain ⟨ev, D⟩ := exists_isPositivePairing (fun i => (ha i).pos) huv h3 h5 h2 hm hodd
    (by have := hn.out; omega) hs hk
  exact HomotopySphereInvolution.addOrderOf_eq_zero_of_isPositivePairing hm hnm hd0 hdm
    (signsInvolution hs hS ⟨z, hz⟩ o oF)
    (γ := ⟨coord k, (contMDiff_coord (n := n) k).continuous⟩) (contMDiff_coord k)
    (coord_signsChange hs hk) (isRealRegularAt_coord (hs k hk)) (x := z) hz
    (surjective_mfderiv_coord (hs k hk) hz0) D hadd

end Brieskorn

end TopComb
