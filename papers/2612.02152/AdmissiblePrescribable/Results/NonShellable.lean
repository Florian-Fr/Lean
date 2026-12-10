module

public import AdmissiblePrescribable.Prime.Volovikov
public import AdmissiblePrescribable.Prime.Regular
public import AdmissiblePrescribable.Spaces.Chessboard
public import AdmissiblePrescribable.Results.Codim3
public import AdmissiblePrescribable.If.JoinLift
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet

@[expose] public section

/-!
# Theorem 8.4: unbalanced chessboard complexes are not `m`-connected, hence not shellable

Let `r` be a prime power and `m = (r-1)(d+1) - 1`. If `(d₁, …, d_r)` is **not** continuous
Tverberg prescribable, i.e. for every `N` some `f : Δ_N → ℝ^d` maps no `r` pairwise disjoint faces
of dimensions `≤ dᵢ` to sets with a common point, then [paper, Thm. 8.4]:

* `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not `m`-connected, for every `N`;
* for `N ≥ m + 1` it is pure of dimension `m + 1` (when `∑ dᵢ = (r-1)d`) and not shellable.

The paper's hypotheses (`⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `∑ dᵢ = (r-1)d`, `d_r ≥ 3`, unbalanced)
enter the paper's proof only through the counterexample of Thm. 7.2; `theorem_8_4` takes
`¬ TopPrescribable r d dd` as its hypothesis. The counterexample is not needed:
`theorem_8_4_unbalanced` proves the conclusion for every unbalanced tuple with `∑ dᵢ = (r-1)d`.
Such a tuple has `∑ d̂ᵢ < (r-1)d`, so Theorem 3.1 supplies the `𝔖_r`-map `Π → S(W_r^{⊕d})` that the
counterexample's test map would otherwise give. In the codimension-3 range the counterexample is
Thm. 4.2 (Mabillard–Wagner), which gives `theorem_8_4_codim3`.

Proof [paper, proof of Thm. 8.4]: the test map of `f` is an `𝔖_r`-map `Π → W_r^{⊕d} ∖ 0`
(`isSrMap_testPi`), and Lemma 2.3 (`exists_srMap_Sigma_of_Pi`) turns it into an `𝔖_r`-map
`Σ → W_r^{⊕(d+1)} ∖ 0`. Restricted to the regular `(ℤ/p)^α ≤ 𝔖_r`, which has no fixed point on
the sphere, Volovikov's theorem (`VolovikovInput`; Dold's theorem for `r` prime) rules this out if
`Σ` is `m`-connected (`not_isNConnected_of_map_Wne`). A pure shellable `(k+1)`-dimensional complex
is homotopy equivalent to a bouquet of `(k+1)`-spheres [Kozlov, Thm. 12.3(2)] (PaperLib's
`realizationHomotopyEquivSphereBouquet`), hence `k`-connected (`isNConnected_sphereBouquet`); with
`k + 1 ≥ m + 1` this contradicts the first part.

Both models of `Σ` are covered: the abstract simplicial complex `sigmaCx r N dd` (with TauCeti's
geometric realization), and the concrete subspace `SigmaSet r N dd ⊆ ℝ^{r × (N+1)}`.
-/

noncomputable section

open Finset
open scoped ContinuousMap

namespace AdmissiblePrescribable

variable {r d : ℕ}

/-- A counterexample `f : Δ_N → ℝ^d` gives the paper's `𝔖_r`-map
`Σ_{N+1,r}^{d₁+1,…,d_r+1} → W_r^{⊕(d+1)} ∖ 0` (test map and Lemma 2.3). -/
theorem exists_srMap_SigmaSet_of_not_topPrescribableAt (hr : 1 ≤ r) {N : ℕ} {dd : Fin r → ℕ}
    (h : ¬ TopPrescribableAt r d N dd) :
    ∃ L : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ,
      IsSrMap tupAct tupAct (SigmaSet r N dd) (Wne r (d + 1)) L := by
  simp only [TopPrescribableAt] at h
  push Not at h
  obtain ⟨f, hf, hno⟩ := h
  exact exists_srMap_Sigma_of_Pi hr (isSrMap_testPi hf hno)

/-- `(n+1)`-connectivity below in PaperLib's `IsConnBelow` sense is `n`-connectedness. -/
theorem isConnBelow_succ_iff_isNConnected {n : ℕ} {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsConnBelow (n + 1) X ↔ TopologicalSpace.IsNConnected n X := by
  rw [TopologicalSpace.isConnBelow_iff, TopologicalSpace.isNConnected_iff]
  exact and_congr Iff.rfl ⟨fun h k hk x ↦ h x k (Nat.lt_succ_of_le hk),
    fun h x k hk ↦ h k (Nat.lt_succ_iff.mp hk) x⟩

/-- `n`-connectedness is invariant under homotopy equivalence. -/
theorem isNConnected_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) {n : ℕ} (h : TopologicalSpace.IsNConnected n Y) :
    TopologicalSpace.IsNConnected n X :=
  isConnBelow_succ_iff_isNConnected.1
    ((TopologicalSpace.IsConnBelow.homotopyEquiv_iff e (n + 1)).2
      (isConnBelow_succ_iff_isNConnected.2 h))

/-- **Kozlov** [Thm. 12.3(2)]: the realization of a shellable `(k+1)`-dimensional complex is
homotopy equivalent to a bouquet of `(k+1)`-spheres (PaperLib), hence `k`-connected. -/
theorem isNConnected_of_isShellable {ι : Type} [Nonempty ι] (K : AbstractSimplicialComplex ι)
    {k : ℕ} (h : K.IsShellable (k + 1)) : TopologicalSpace.IsNConnected k K.Realization := by
  obtain ⟨m, F, hF, hK⟩ := AbstractSimplicialComplex.isShellable_iff.1 h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨v⟩ := ‹Nonempty ι›
      have h2 : ({v} : Finset ι) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem v
      rw [hK, PreAbstractSimplicialComplex.mem_ofFacets_iff] at h2
      exact h2.2.choose.elim0
    · exact hm
  have hb := TopCat.isNConnected_sphereBouquet
    (PaperLib.PreAbstractSimplicialComplex.spanningFacetCount F) (d := k + 1) (by omega)
  rw [Nat.add_sub_cancel] at hb
  exact isNConnected_of_homotopyEquiv
    (PaperLib.AbstractSimplicialComplex.realizationHomotopyEquivSphereBouquet K hm hF hK) hb

/-- **Theorem 8.4**, connectivity, from any `𝔖_r`-map `Σ_{N+1,r}^{d₁+1,…,d_r+1} → W_r^{⊕(d+1)} ∖ 0`:
then `Σ` is not `m`-connected, `m = (r-1)(d+1) - 1`, in both models. -/
theorem not_isNConnected_sigma_of_srMap (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1))
    {N : ℕ} {dd : Fin r → ℕ} {L : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ}
    (hL : IsSrMap tupAct tupAct (SigmaSet r N dd) (Wne r (d + 1)) L) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) := by
  obtain ⟨hLc, hLm, hLe⟩ := hL
  constructor
  · exact not_isNConnected_of_map_Wne hr vol (g := fun x => L (sigmaToSet x))
      (hLc.comp_continuous continuous_sigmaToSet sigmaToSet_mem)
      (fun x => hLm (sigmaToSet_mem x))
      (fun π x => by simp only [sigmaToSet_smul]; exact hLe π _ (sigmaToSet_mem x))
  · exact not_isNConnected_of_map_Wne hr vol (g := fun z : SigmaSet r N dd => L z.1)
      (hLc.comp_continuous continuous_subtype_val fun z => z.2)
      (fun z => hLm z.2)
      (fun π z => by rw [sigmaSet_smul_val]; exact hLe π _ z.2)

/-- **Theorem 8.4**, connectivity: if some `f : Δ_N → ℝ^d` has no `r`-fold coincidence of
pairwise disjoint faces of dimensions `≤ dᵢ`, then `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not
`m`-connected, `m = (r-1)(d+1) - 1`, in both models. -/
theorem not_isNConnected_sigma (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1)) {N : ℕ}
    {dd : Fin r → ℕ} (h : ¬ TopPrescribableAt r d N dd) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) := by
  obtain ⟨L, hL⟩ := exists_srMap_SigmaSet_of_not_topPrescribableAt hr.one_lt.le h
  exact not_isNConnected_sigma_of_srMap hr vol hL

/-- `∑ (dᵢ + 1) = ∑ dᵢ + r`. -/
theorem sum_add_one_eq (dd : Fin r → ℕ) : ∑ i, (dd i + 1) = ∑ i, dd i + r := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- `(r-1)d + r = (r-1)(d+1) + 1` for `r ≥ 1`. -/
theorem sub_one_mul_add_eq (hr : 1 ≤ r) : (r - 1) * d + r = (r - 1) * (d + 1) + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- **Theorem 8.4**, purity: if `∑ dᵢ = (r-1)d` and `N ≥ m + 1 = (r-1)(d+1)`, then
`Σ_{N+1,r}^{d₁+1,…,d_r+1}` is pure of dimension `m + 1`. -/
theorem isPure_sigmaCx_of_sum_eq (hr : 1 ≤ r) {N : ℕ} {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) := by
  have hs : ∑ i, (dd i + 1) = (r - 1) * (d + 1) + 1 := by
    rw [sum_add_one_eq, hsum, sub_one_mul_add_eq hr]
  have h := isPure_sigmaCx (N := N) (e := dd) hr (by omega)
  rwa [hs, Nat.add_sub_cancel] at h

/-- **Theorem 8.4**, non-shellability: if `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not `m`-connected,
`∑ dᵢ ≥ (r-1)d` and `N ≥ m + 1`, then it is not shellable (in any dimension). -/
theorem not_isShellable_sigmaCx_of_not_isNConnected (hr2 : 2 ≤ r) {N : ℕ} {dd : Fin r → ℕ}
    (hnc : ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization)
    (hsum : (r - 1) * d ≤ ∑ i, dd i) (hN : (r - 1) * (d + 1) ≤ N) (k : ℕ) :
    ¬ (sigmaCx r N dd).IsShellable k := by
  intro hsh
  have hM : 1 ≤ (r - 1) * (d + 1) := Nat.mul_pos (by omega) (by omega)
  have hs : (r - 1) * (d + 1) + 1 ≤ ∑ i, (dd i + 1) := by
    rw [sum_add_one_eq, ← sub_one_mul_add_eq (by omega : 1 ≤ r)]
    omega
  let w : Σ _ : Fin (N + 1), Fin r := ⟨0, ⟨0, by omega⟩⟩
  have hw : ({w} : Finset (Σ _ : Fin (N + 1), Fin r)) ∈ sigmaCx r N dd :=
    (sigmaCx r N dd).singleton_mem w
  obtain ⟨τ, hτ, -, hτc⟩ := exists_superset_card_eq hw (k := (r - 1) * (d + 1) + 1)
    (by rw [Finset.card_singleton]; omega) (by omega) hs
  obtain ⟨M, F, hF, hK⟩ := AbstractSimplicialComplex.isShellable_iff.1 hsh
  have hτ' : τ ∈ (sigmaCx r N dd).toPreAbstractSimplicialComplex := hτ
  rw [hK, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hτ'
  obtain ⟨-, j, hj⟩ := hτ'
  have hcard := Finset.card_le_card hj
  rw [hτc, ((PreAbstractSimplicialComplex.isShellingOrder_def k F).1 hF).1 j] at hcard
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : Nonempty (Σ _ : Fin (N + 1), Fin r) := ⟨w⟩
  have hconn := isNConnected_of_isShellable _ hsh
  exact hnc (hconn.mono (by omega))

/-- **Theorem 8.4**, non-shellability: under the hypotheses of `not_isNConnected_sigma`, if
`∑ dᵢ ≥ (r-1)d` and `N ≥ m + 1`, then `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not shellable (in any
dimension). -/
theorem not_isShellable_sigmaCx (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1)) {N : ℕ}
    {dd : Fin r → ℕ} (h : ¬ TopPrescribableAt r d N dd) (hsum : (r - 1) * d ≤ ∑ i, dd i)
    (hN : (r - 1) * (d + 1) ≤ N) (k : ℕ) : ¬ (sigmaCx r N dd).IsShellable k :=
  not_isShellable_sigmaCx_of_not_isNConnected hr.two_le (not_isNConnected_sigma hr vol h).1 hsum
    hN k

/-- **Theorem 8.4** [paper]: let `r` be a prime power, `∑ dᵢ = (r-1)d`, `m = (r-1)(d+1) - 1`, and
suppose `(d₁, …, d_r)` is not continuous Tverberg prescribable (by Thm. 7.2 this holds under the
paper's hypotheses: `d ≥ 2`, `⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `d_r ≥ 3`, unbalanced). Then for
every `N` the complex `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not `m`-connected, and for `N ≥ m + 1` it is
pure `(m+1)`-dimensional and not shellable.

Superseded by `Final.theorem_8_4` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4 (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1)) {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ TopPrescribable r d dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  have hat : ¬ TopPrescribableAt r d N dd := fun hN => h ⟨N, hN⟩
  exact ⟨(not_isNConnected_sigma hr vol hat).1, (not_isNConnected_sigma hr vol hat).2,
    fun hN => ⟨isPure_sigmaCx_of_sum_eq hr.one_lt.le hsum hN,
      not_isShellable_sigmaCx hr vol hat hsum.ge hN⟩⟩

/-- **Theorem 8.4 for `r` prime**, with Volovikov's theorem replaced by Dold's
(`volovikovInput_prime`). Besides `∑ dᵢ = (r-1)d`, the only hypothesis is the counterexample
`¬ TopPrescribable r d dd`.

Superseded by `Final.theorem_8_4` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_prime (hr : r.Prime) {dd : Fin r → ℕ} (hsum : ∑ i, dd i = (r - 1) * d)
    (h : ¬ TopPrescribable r d dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  exact theorem_8_4 hr.isPrimePow (volovikovInput_prime hr (d + 1)) hsum h N

/-- If `∑ d̂ᵢ < (r-1)d`, Theorem 3.1 and Lemma 2.3 give an `𝔖_r`-map
`Σ_{N+1,r}^{d₁+1,…,d_r+1} → W_r^{⊕(d+1)} ∖ 0`, for every `N`, without any counterexample. -/
theorem exists_srMap_SigmaSet_of_sum_dhat_lt (hr : 2 ≤ r) {N : ℕ} {dd : Fin r → ℕ}
    (hlt : ∑ i, dhat dd i < (r - 1) * d) :
    ∃ L : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ,
      IsSrMap tupAct tupAct (SigmaSet r N dd) (Wne r (d + 1)) L := by
  obtain ⟨f, hf⟩ := theorem_3_1 (N := N) (d := d) hr hlt
  exact exists_srMap_Sigma_of_Pi (by omega) (hf.mono subset_rfl SW_subset_Wne)

/-- **Theorem 8.4** [paper] for every unbalanced tuple with `∑ dᵢ = (r-1)d`, `r` a prime power:
for every `N` the complex `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is not `m`-connected, `m = (r-1)(d+1) - 1`,
and for `N ≥ m + 1` it is pure `(m+1)`-dimensional and not shellable.

This needs neither a counterexample to prescribability (so not Theorem 7.2 and the
codimension-2 theory of §§5–7) nor the paper's range `⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `d_r ≥ 3`.
An unbalanced tuple has `∑ d̂ᵢ < ∑ dᵢ = (r-1)d` (`sum_dhat_lt_of_not_balanced`), so Theorem 3.1
gives an `𝔖_r`-map `Π → S(W_r^{⊕d})`; the paper's proof then goes through unchanged.

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_unbalanced (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1))
    {dd : Fin r → ℕ} (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  have hhat : ∑ i, dhat dd i < (r - 1) * d := hsum ▸ sum_dhat_lt_of_not_balanced hunb
  obtain ⟨L, hL⟩ := exists_srMap_SigmaSet_of_sum_dhat_lt (N := N) hr.two_le hhat
  have hnc := not_isNConnected_sigma_of_srMap hr vol hL
  exact ⟨hnc.1, hnc.2, fun hN => ⟨isPure_sigmaCx_of_sum_eq hr.one_lt.le hsum hN,
    not_isShellable_sigmaCx_of_not_isNConnected hr.two_le hnc.1 hsum.ge hN⟩⟩

/-- **Theorem 8.4 for every unbalanced tuple, `r` prime**, without `VolovikovInput`: Volovikov's
theorem is replaced by Dold's (`volovikovInput_prime`).

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_unbalanced_prime (hr : r.Prime) {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4_unbalanced hr.isPrimePow (volovikovInput_prime hr (d + 1)) hsum hunb N

/-- **Theorem 8.4 in the codimension-3 range**: the counterexample comes from Thm. 4.2
(Mabillard–Wagner, `MWInput`), for `r` a prime power, `d ≥ 2`, `2 ≤ dᵢ ≤ (rd-3)/(r+1)`,
`∑ dᵢ = (r-1)d` and `(d₁, …, d_r)` unbalanced. Subsumed by `theorem_8_4_unbalanced`, which needs
no `MWInput`; kept as a check that the paper's route via the counterexample also works.

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_codim3 (mw : MWInput r d) (hr : IsPrimePow r) (vol : VolovikovInput r (d + 1))
    (hd : 2 ≤ d) {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  have hhat : ∑ i, dhat dd i < (r - 1) * d := hsum ▸ sum_dhat_lt_of_not_balanced hunb
  refine theorem_8_4 hr vol hsum ?_ N
  rintro ⟨M, hM⟩
  obtain ⟨f, hf, hno⟩ := theorem_4_2 mw hr.two_le hd hdd hhat M
  obtain ⟨σ, hσ, hm⟩ := hM f hf
  exact hno σ hσ hm

/-- **Theorem 8.4 in the codimension-3 range, `r` prime** (`MWInput` only).

Superseded by `Final.theorem_8_4_unbalanced` (`Results/Final.lean`), the final form. -/
theorem theorem_8_4_codim3_prime (mw : MWInput r d) (hr : r.Prime) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  exact theorem_8_4_codim3 mw hr.isPrimePow (volovikovInput_prime hr (d + 1)) hd hdd hsum hunb N

end AdmissiblePrescribable

end
