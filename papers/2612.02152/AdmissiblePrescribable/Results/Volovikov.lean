module

public import AdmissiblePrescribable.Results.NonShellable
public import AdmissiblePrescribable.Volovikov.Assembly
public import AdmissiblePrescribable.Results.Balanced
public import AdmissiblePrescribable.Main

@[expose] public section

/-!
# Consequences of Volovikov's theorem: Theorems 1.3, 8.1, 1.2 (i) and 8.4 for prime powers

`VolovikovInput` is proved for all `r` and `D` (`Volovikov.volovikovInput`, `Volovikov/`). It
implies Özaydin's input `OzaydinInput r D` (`ozaydinInput`): the join `|[r]^{*(n+1)}|` is
`(n-1)`-connected with an `𝔖_r`-action, and `not_isNConnected_of_map_Wne` restricts to the regular
`(ℤ/p)^α ≤ 𝔖_r`. This file records the resulting unconditional forms.

* `ozaydinInput`: (OZ_{r,D}) for every `r` and `D`.
* `theorem_1_3_primePow`: Theorem 1.3 for `r` a prime power, unconditional (AKS is vacuous).
* `theorem_1_3'`: Theorem 1.3 with `AKSInput r` only.
* `theorem_8_1'`, `theorem_8_1_of_le'`, `theorem_1_2_i'`: unconditional for prime powers.

* `theorem_8_4'`: Theorem 8.4 for `r` a prime power, given only the counterexample.
* `theorem_8_4_unbalanced'`: Theorem 8.4 for every unbalanced tuple, `r` a prime power, with no
  hypothesis at all.
* `theorem_8_4_codim3'`: the codimension-3 route, with `MWInput` only.
-/

noncomputable section

namespace AdmissiblePrescribable

/-- **Theorem 8.4** [paper] for `r` a prime power, with Volovikov's theorem proved
(`Volovikov.volovikovInput`): the only hypothesis is the counterexample.

Superseded by `Final.theorem_8_4` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4' {r d : ℕ} (hr : IsPrimePow r) {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ TopPrescribable r d dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4 hr (Volovikov.volovikovInput r (d + 1)) hsum h N

/-- **Theorem 8.4 for every unbalanced tuple**, `r` a prime power: no hypothesis at all.

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_unbalanced' {r d : ℕ} (hr : IsPrimePow r) {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4_unbalanced hr (Volovikov.volovikovInput r (d + 1)) hsum hunb N

/-- **Theorem 8.4 in the codimension-3 range**, `r` a prime power (`MWInput` only).

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_codim3' {r d : ℕ} (mw : MWInput r d) (hr : IsPrimePow r) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4_codim3 mw hr (Volovikov.volovikovInput r (d + 1)) hd hdd hsum hunb N

/-- **(OZ_{r,D})** (Özaydin, Volovikov) for every `r` and `D`: for `r` a prime power there is no
`𝔖_r`-map `J_{(r-1)(D+1)} → S(W_r^{⊕(D+1)})`. The join `|[r]^{*(n+1)}|`, `n = (r-1)(D+1)`, is
`(n-1)`-connected (`isConnBelow_joinCx`) and maps equivariantly to `J_n` (`joinToJ`), so this is
`not_isNConnected_of_map_Wne` with `Volovikov.volovikovInput r (D + 1)`. -/
theorem ozaydinInput (r D : ℕ) : OzaydinInput r D := by
  rintro hr ⟨f, hfc, hfm, hfe⟩
  let n := (r - 1) * (D + 1)
  let _ : MulAction (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).continuousConstSMul_realization _
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := hr.two_le; omega) (by omega))
  have key : ∀ m, 1 ≤ m → TopologicalSpace.IsNConnected (m - 1) (joinCx r m).Realization := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← isConnBelow_succ_iff_isNConnected]
    exact isConnBelow_joinCx hr.one_lt.le
  have hconn := key n h1
  refine not_isNConnected_of_map_Wne hr (Volovikov.volovikovInput r (D + 1))
    (g := fun x ↦ f (joinToJ x)) (hfc.comp_continuous continuous_joinToJ joinToJ_mem_J)
    (fun x ↦ SW_subset_Wne (hfm (joinToJ_mem_J x))) (fun π x ↦ ?_) hconn
  have hx := joinToJ_eq_tupAct π x (π • x)
    (AbstractSimplicialComplex.realizationMulAction_smul_val _ π x)
  have hπ : MulAction.toPerm π = π := Equiv.ext fun _ ↦ rfl
  rw [hπ] at hx
  change f (joinToJ (π • x)) = tupAct π (f (joinToJ x))
  rw [hx, hfe π _ (joinToJ_mem_J x)]

/-- **Theorem 1.3 for `r` a prime power, unconditional**: (OZ) is `ozaydinInput`, and (AKS) is
vacuous for prime powers.

Superseded by `Final.theorem_1_3` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_primePow {r d N : ℕ} (hr : IsPrimePow r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd) := by
  have h := theorem_1_3 hr.two_le hd dd hmono hle hN (ozaydinInput r (d + 1))
    (fun _ hnpp ↦ absurd hr hnpp)
  rw [h, and_iff_left hr]

/-- **Theorem 1.3** with `AKSInput r` as the only input.

Superseded by `Final.theorem_1_3` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3' {r d N : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) (aks : AKSInput r) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) :=
  theorem_1_3 hr hd dd hmono hle hN (ozaydinInput r (d + 1)) aks

/-- **Theorem 8.1** (balanced AP-conjecture) for every prime power `r`, unconditional.

Superseded by `Final.theorem_8_1` (`Results/Final.lean`), the final form. -/
theorem theorem_8_1' {r d : ℕ} (hpp : IsPrimePow r) {dd : Fin r → ℕ} (hbal : Balanced dd)
    (hsum : ∑ i, dd i = (r - 1) * d) : TopPrescribableAt r d ((r - 1) * (d + 2)) dd :=
  theorem_8_1 hpp (ozaydinInput r (d + 1)) hbal hsum

/-- Theorem 8.1 for balanced tuples with `∑ dᵢ ≥ (r - 1)d`, `r` a prime power, unconditional.

Superseded by `Final.theorem_8_1` (`Results/Final.lean`), the final form. -/
theorem theorem_8_1_of_le' {r d : ℕ} (hpp : IsPrimePow r) {dd : Fin r → ℕ} (hbal : Balanced dd)
    (hsum : (r - 1) * d ≤ ∑ i, dd i) : TopPrescribableAt r d ((r - 1) * (d + 2)) dd :=
  theorem_8_1_of_le hpp (ozaydinInput r (d + 1)) hbal hsum

/-- **Theorem 1.2 (i)** for every prime power `r`, unconditional.

Superseded by `Final.theorem_1_2_i` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_i' {r d : ℕ} {dd : Fin r → ℕ} (hhat : Admissible r d (dhat dd))
    (hpp : IsPrimePow r) : TopPrescribable r d dd :=
  theorem_1_2_i hhat hpp (ozaydinInput r (d + 1))

end AdmissiblePrescribable

end
