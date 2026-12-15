module

public import AdmissiblePrescribable.Results.Final
public import AdmissiblePrescribable.Results.ElementaryAbelian
public import TopComb.Por.Theorem
public import TopComb.Prescribable.Exact
public import TopComb.Tverberg.Constraints.Dimensions
public import TopComb.Tverberg.Constraints.Sarkaria
public import TopComb.Spaces.JoinLift
public import TopComb.AKS.General
public import TopComb.AKS.DeletedProduct
public import TopComb.Spaces.CycleJoin

@[expose] public section

/-!
# Section 9: Pór's theorem, Problem 9.3 and orbit collapsing

The final forms, in the namespace `AdmissiblePrescribable.Final`, of the results of §9 that are
not in `Results/Final.lean`:

* `theorem_9_1`: Pór's theorem, both halves (`TopComb.por_occurs`, `TopComb.por_not_occurs`);
* `Problem_9_3`: the question of Problem 9.3 for one tuple, as a definition, with its answer for
  balanced tuples and `r` a prime power (`problem_9_3_of_balanced`, `problem_9_3_iff_of_balanced`)
  and for `r = 2` (`problem_9_3_two`);
* `problem_9_3_optimal`, `problem_9_3_balanced_optimal`: the remark before Problem 9.3 that
  `(r-1)(d+2)+1` points are optimal for balanced tuples, from Sarkaria's configuration
  (`TopComb.exists_sarkaria_config_two`), for tuples with all `dᵢ < d`;
* `theorem_9_7_elementaryAbelian`: the remark after Theorem 9.7, orbit collapsing for the
  elementary abelian group `(ℤ/p)^α` acting regularly on `[r]`, `r = p^α`;
* `theorem_9_7_cycleJoin`: the remark after Theorem 9.7 on `C_{2r}^{*k} ⊆ [r]^{*2k}`, for `r`
  prime, with the library's `TopComb.CycleJoin` and its connectivity
  (`TopComb.isConnBelow_poly_cycPre`);
* `theorem_9_8_basuGhosh`: the remark after Theorem 9.8 (Basu–Ghosh), for `r` not a prime power
  and `d ≥ 3`, the range of Theorem 9.8: an `𝔖_r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})` for every `n`,
  from the library's `𝔖_r`-maps on deleted products (Avvakumov–Karasev–Skopenkov,
  `TopComb.AKS.exists_srMap_X_Wne_of_not_isPrimePow`, target dimension `d − 1 ≥ 2`) and the
  deleted-join lift (`TopComb.exists_srMap_Sigma_of_Pi`), and hence a continuous map that
  collapses no `ℤ/r`-orbit.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

/-- **Problem 9.3** (arXiv:2612.02152), for one tuple: every sequence of `(r-1)(d+2)+1` points
of `ℝ^d` has pairwise disjoint index sets `Xᵢ` with `|Xᵢ| = dᵢ + 1` whose convex hulls share a
point. The paper asks whether this holds for every admissible tuple. Points may repeat
(`affPrescribableEqAt_iff_points` gives the point-set form). -/
def Problem_9_3 (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  AffPrescribableEqAt r d ((r - 1) * (d + 2)) dd

namespace Final

variable {r d : ℕ}

/-! ### Theorem 9.1 -/

/-- **Theorem 9.1** (Pór, Theorem 1.6 of arXiv:1805.07197; cited in arXiv:2612.02152): a
colorful partition of `{0, …, (r-1)(d+1)}` into `r` classes occurs as a Tverberg partition in
every sufficiently long sequence of generic points of `ℝ^d`; for every other partition there are
arbitrarily long generic sequences in which it does not occur. A sequence `x` is generic if its
lift `(1, xᵢ)` is in general position. -/
theorem theorem_9_1 (hr : 2 ≤ r) (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) :
    (Colorful r d c → ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ,
        (∀ p ≤ d + 1, GP p (lift x)) → Occurs c x) ∧
      (¬ Colorful r d c → ∀ M, ∃ N ≥ M, ∃ x : Fin N → Fin d → ℝ,
        (∀ p ≤ d + 1, GP p (lift x)) ∧ ¬ Occurs c x) :=
  ⟨por_occurs hr, fun hc M => por_not_occurs hc M⟩

/-! ### Problem 9.3 -/

/-- **Problem 9.3** for balanced tuples and `r` a prime power (from Theorem 8.1): if
`∑ dᵢ ≥ (r-1)d` and the faces fit, `∑ (dᵢ + 1) ≤ (r-1)(d+2)+1`, every sequence of
`(r-1)(d+2)+1` points has the required partition. -/
theorem problem_9_3_of_balanced (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : (r - 1) * d ≤ ∑ i, dd i)
    (hfit : ∑ i, (dd i + 1) ≤ (r - 1) * (d + 2) + 1) : Problem_9_3 r d dd :=
  (theorem_8_1 hpp hbal hsum).affPrescribableAt.affPrescribableEqAt hfit

/-- **Problem 9.3** for balanced tuples with `∑ dᵢ ≥ (r-1)d` and `r` a prime power: the answer is
yes exactly when the faces fit, `∑ (dᵢ + 1) ≤ (r-1)(d+2)+1`. -/
theorem problem_9_3_iff_of_balanced (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : (r - 1) * d ≤ ∑ i, dd i) :
    Problem_9_3 r d dd ↔ ∑ i, (dd i + 1) ≤ (r - 1) * (d + 2) + 1 := by
  refine ⟨fun h => ?_, problem_9_3_of_balanced hpp hbal hsum⟩
  obtain ⟨σ, hσ, -⟩ := h 0
  exact hσ.sum_le

/-- **Problem 9.3** for `r = 2` (from the sharpened van Kampen–Flores theorem
`TopComb.exists_sharp_radon_faces`): for an admissible pair the answer is yes exactly when the
faces fit, `d₁ + d₂ ≤ d + 1`. -/
theorem problem_9_3_two {dd : Fin 2 → ℕ} (hadm : Admissible 2 d dd) :
    Problem_9_3 2 d dd ↔ dd 0 + dd 1 ≤ d + 1 := by
  have hN : (2 - 1) * (d + 2) = d + 2 := by omega
  have hsum2 : ∑ i, (dd i + 1) = dd 0 + dd 1 + 2 := by
    rw [Fin.sum_univ_two]
    ring
  unfold Problem_9_3
  rw [hN]
  refine ⟨fun h => ?_, fun hle => ?_⟩
  · obtain ⟨σ, hσ, -⟩ := h 0
    have := hσ.sum_le
    omega
  · obtain ⟨hmono, hb, hs⟩ := hadm
    rw [Fin.sum_univ_two] at hs
    have h01 : dd 0 ≤ dd 1 := hmono (Fin.zero_le _)
    have h0 := (hb 0).1
    refine AffPrescribableAt.affPrescribableEqAt (fun p => ?_) (by omega)
    obtain ⟨σ, h0c, h1c, hdisj, y, hy⟩ :=
      exists_sharp_radon_faces d (affMap p) (continuous_affMap p).continuousOn
    refine ⟨![σ 1, σ 0], ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hdisj.symm⟩,
        Fin.forall_fin_two.2 ⟨fun _ => hdisj, fun h => absurd rfl h⟩⟩⟩, y,
      Fin.forall_fin_two.2 ⟨hy 1, hy 0⟩⟩
    · show (σ 1).Nonempty ∧ #(σ 1) ≤ dd 0 + 1
      exact ⟨card_pos.1 (by omega), by omega⟩
    · show (σ 0).Nonempty ∧ #(σ 0) ≤ dd 1 + 1
      exact ⟨card_pos.1 (by omega), by omega⟩

/-- **Optimality of `(r-1)(d+2)+1`** (arXiv:2612.02152, remark before Problem 9.3), from
Sarkaria's configuration: if all `dᵢ < d`, then for every `N < (r-1)(d+2)` some sequence of
`N + 1` points of `ℝ^d` has no pairwise disjoint index sets `Xᵢ` with `|Xᵢ| = dᵢ + 1` whose convex
hulls share a point. -/
theorem problem_9_3_optimal {dd : Fin r → ℕ} (hlt : ∀ i, dd i < d) {N : ℕ}
    (hN : N < (r - 1) * (d + 2)) : ¬ AffPrescribableEqAt r d N dd := by
  intro h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · omega
    · exact absurd (hlt ⟨0, hr⟩) (Nat.not_lt_zero _)
  obtain ⟨p, hp⟩ :=
    exists_sarkaria_config_two (r := r) (d := d) (N := N) (k := d - 1) (by omega) (by omega)
  obtain ⟨σ, hσ, hm⟩ := h p
  exact hp σ (fun i => card_pos.1 (by rw [hσ.1 i]; omega)) hσ.2
    (fun i => by rw [hσ.1 i]; have := hlt i; omega) hm

/-- **Balanced tuples: `(r-1)(d+2)+1` points suffice and are optimal** (arXiv:2612.02152, remark
before Problem 9.3): for `r` a prime power and a balanced tuple with `∑ dᵢ = (r-1)d` and all
`dᵢ < d`, every sequence of `(r-1)(d+2)+1` points has the required partition, and some sequence of
`(r-1)(d+2)` points does not. -/
theorem problem_9_3_balanced_optimal (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : ∑ i, dd i = (r - 1) * d) (hlt : ∀ i, dd i < d) :
    Problem_9_3 r d dd ∧ ∀ N < (r - 1) * (d + 2), ¬ AffPrescribableEqAt r d N dd := by
  refine ⟨problem_9_3_of_balanced hpp hbal hsum.ge ?_, fun N hN => problem_9_3_optimal hlt hN⟩
  have h2 := hpp.two_le
  rw [Finset.sum_add_distrib, hsum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : (r - 1) * (d + 2) = (r - 1) * d + 2 * (r - 1) := by ring
  omega

/-! ### Orbit collapsing for `(ℤ/p)^α` -/

/-- **Orbit collapsing for `(ℤ/p)^α`** (arXiv:2612.02152, §9.1, after Theorem 9.7): for
`r = p^α` a prime power, `(ℤ/p)^α` embeds in `𝔖_r` as a subgroup `H` of commuting elements of
order dividing `p` that acts transitively on `[r]`, and for `n ≥ (r-1)d` every continuous map
`[r]^{*(n+1)} → ℝ^d` collapses some `H`-orbit to one point. -/
theorem theorem_9_7_elementaryAbelian (hr : IsPrimePow r) :
    ∃ p, p.Prime ∧ ∃ H : Subgroup (Equiv.Perm (Fin r)),
      (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) ∧ (∀ h ∈ H, h ^ p = 1) ∧
      (∀ i j : Fin r, ∃ h ∈ H, h i = j) ∧
      ∀ n, (r - 1) * d ≤ n → ∀ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ,
        ContinuousOn f (J r n) → ∃ z ∈ J r n, ∀ h ∈ H, f (tupAct h z) = f z :=
  exists_collapsesOrbit_of_isPrimePow hr

/-- **Orbit collapsing on `C_{2r}^{*k}`** (arXiv:2612.02152, §9.1, after Theorem 9.7): for `r`
prime, `n + 1 = 2k` with `n = 2m + 1`, and `n ≥ (r-1)d`, every continuous map
`C_{2r}^{*k} → ℝ^d` collapses some `ℤ/r`-orbit in `C_{2r}^{*k}` to one point. Here
`C_{2r}^{*k} ⊆ [r]^{*(n+1)}` is `TopComb.CycleJoin r n`; it is `(n-1)`-connected
(`TopComb.isConnBelow_poly_cycPre`) and, for `r ≥ 3`, a proper subset
(`TopComb.exists_mem_J_not_mem_CycleJoin`). -/
theorem theorem_9_7_cycleJoin (hr : r.Prime) {m : ℕ} (hn : (r - 1) * d ≤ 2 * m + 1)
    {f : (Fin r → Fin (2 * m + 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (CycleJoin r (2 * m + 1))) :
    ∃ z ∈ CycleJoin r (2 * m + 1), CollapsesOrbit f z := by
  let _ := cycSpaceMulAction (r := r) (2 * m + 1)
  have := continuousConstSMul_cycSpace (r := r) (2 * m + 1)
  have hX : TopologicalSpace.IsNConnected ((r - 1) * d - 1) (CycSpace r (2 * m + 1)) := by
    have h := isConnBelow_poly_cycPre hr.one_lt.le m
    rw [isConnBelow_succ_iff_isNConnected, TopologicalSpace.isNConnected_iff] at h
    rw [TopologicalSpace.isNConnected_iff]
    exact ⟨h.1, fun j hj x => h.2 j (by omega) x⟩
  have he : ∀ (h : Subgroup.zpowers (finRotate r)) (x : CycSpace r (2 * m + 1)),
      joinToJ (h • x).1 = tupAct (h : Equiv.Perm (Fin r)) (joinToJ x.1) := fun h x =>
    joinToJ_eq_tupAct h x.1 (h • x).1
      (AbstractSimplicialComplex.realizationMulAction_smul_val _ h x.1)
  have hcomm : ∀ a ∈ Subgroup.zpowers (finRotate r), ∀ b ∈ Subgroup.zpowers (finRotate r),
      a * b = b * a := by
    rintro a ⟨k, rfl⟩ b ⟨l, rfl⟩
    exact (Commute.zpow_zpow_self (finRotate r) k l).eq
  obtain ⟨x, hx⟩ := exists_collapse_of_map hr hcomm
    (fun h hh => pow_eq_one_of_mem_zpowers_finRotate hr.two_le hh)
    (exists_mem_zpowers_finRotate_apply_eq hr.two_le) hX
    (continuous_joinToJ.comp continuous_subtype_val) he (fun x => joinToJ_mem_CycleJoin x.2)
    (fun h hh z hz => tupAct_mem_CycleJoin hh hz) hf
  exact ⟨_, joinToJ_mem_CycleJoin x.2, fun k => hx _ (Subgroup.npow_mem_zpowers _ k)⟩

/-! ### Orbit collapsing fails for `r` not a prime power -/

/-- The symmetric multiple chessboard complex with all `kᵢ = n + 1` is the whole deleted join. -/
theorem sigmaSet_const_eq_J (n : ℕ) : SigmaSet r n (fun _ => n) = J r n := by
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, 1, fun i => ?_⟩⟩
  simpa using card_le_univ (supp (z i))

/-- A `ℤ/r`-map `[r]^{*(n+1)} → W_r^{⊕d} ∖ 0` gives a continuous map `[r]^{*(n+1)} → ℝ^d` that
collapses no `ℤ/r`-orbit: its first coordinate. -/
theorem exists_not_collapsesOrbit_of_map {n : ℕ} [NeZero r]
    {g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ} (hgc : ContinuousOn g (J r n))
    (hgm : Set.MapsTo g (J r n) (Wne r d))
    (hge : ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z)) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z := by
  refine ⟨fun z => g z 0, (continuous_apply 0).comp_continuousOn hgc, fun z hz hcol => ?_⟩
  rw [collapsesOrbit_iff] at hcol
  have hW := hgm hz
  apply hW.2
  rw [← pr_of_mem_W hW.1, pr_eq_zero_iff]
  have key : ∀ a : Fin r, g z (-a) = g z 0 := by
    intro a
    have h1 : g (tupAct (finRotate r ^ a.val) z) 0 = g z 0 := by
      rw [tupAct_finRotate_pow_val]
      exact hcol a
    rw [tupAct_finRotate_pow_eq (fun z hz => tupAct_mem_J _ hz) hge _ z hz,
      tupAct_finRotate_pow_val] at h1
    simpa using h1
  intro i j
  rw [← neg_neg i, ← neg_neg j, key, key]

/-- **Basu–Ghosh** (arXiv:2612.02152, §9.1, after Theorem 9.8), for `d ≥ 3`: if `r ≥ 2` is not a
prime power, then for every `n` there is an `𝔖_r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})`, and hence a
continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit; so Theorem 9.8 holds for every
`n` in these cases. -/
theorem theorem_9_8_basuGhosh (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hd : 3 ≤ d) (n : ℕ) :
    (∃ g, IsSrMap tupAct tupAct (J r n) (SW r d) g) ∧
      ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
        ∀ z ∈ J r n, ¬ CollapsesOrbit f z := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨g₀, hg₀⟩ := AKS.exists_srMap_X_Wne_of_not_isPrimePow (d := e) hr hnpp (by omega) n n
  rw [X_eq_PiSet] at hg₀
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi (by omega) hg₀
  rw [sigmaSet_const_eq_J] at hL
  have : NeZero r := ⟨by omega⟩
  exact ⟨exists_srMap_SW_iff.2 ⟨L, hL⟩,
    exists_not_collapsesOrbit_of_map hL.1 hL.2.1 fun z hz => hL.2.2 _ z hz⟩

end Final

end AdmissiblePrescribable

end
