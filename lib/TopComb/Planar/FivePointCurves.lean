module

public import TopComb.Planar.Minors
public import TopComb.Tverberg.Tverberg

@[expose] public section

/-!
# Ten curves that join five points of the plane

Let any two of five points of the plane be joined by a curve. Then two of these ten curves that
join disjoint pairs of points have a common point
(`TopComb.exists_disjoint_pairs_curves_meet`). Nothing else is assumed: the curves are
arbitrary continuous curves, they may have self-intersections, may pass through the other points,
and the five points need not be different. This is the case `r = 2`, `k = 1` of the van
Kampen–Flores theorem (`TopComb.van_kampen_flores`), for the map from the complete graph on five
vertices to the plane that is given by the curves.

`TopComb.exists_disjoint_pairs_joinedIn` is the version for sets in which the points are joined.

## References

* E. R. van Kampen, *Komplexe in euklidischen Räumen*, Abh. Math. Sem. Univ. Hamburg 9 (1932),
  72–78.
* A. Flores, *Über n-dimensionale Komplexe, die im R_{2n+1} absolut selbstverschlungen sind*,
  Ergeb. Math. Kolloq. 6 (1935), 4–7.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb

namespace FivePointCurves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function `s • h (t / s)` of `(s, t)` is continuous if `h` is continuous and bounded. -/
theorem continuous_smul_div {h : ℝ → F} (hc : Continuous h) {M : ℝ} (hM : ∀ t, ‖h t‖ ≤ M) :
    Continuous fun p : ℝ × ℝ => p.1 • h (p.2 / p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, t⟩
  by_cases hs : s = 0
  · subst hs
    have h0 : Filter.Tendsto (fun p : ℝ × ℝ => |p.1| * M) (𝓝 (0, t)) (𝓝 0) := by
      have : Continuous fun p : ℝ × ℝ => |p.1| * M := by fun_prop
      simpa using this.tendsto (0, t)
    rw [ContinuousAt, zero_smul]
    refine squeeze_zero_norm (fun p => ?_) h0
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  · exact continuousAt_fst.smul (ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2 / p.1)
      hc.continuousAt (continuousAt_snd.div continuousAt_fst hs))

/-- The difference of a curve and the segment with the same ends, extended by constants. -/
def deviation (γ : C(I, F)) (t : ℝ) : F :=
  γ (projIcc 0 1 zero_le_one t) -
    AffineMap.lineMap (γ 0) (γ 1) (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

theorem continuous_deviation (γ : C(I, F)) : Continuous (deviation γ) := by
  unfold deviation
  simp only [AffineMap.lineMap_apply_module]
  have := continuous_projIcc (h := zero_le_one (α := ℝ))
  fun_prop

theorem deviation_zero (γ : C(I, F)) : deviation γ 0 = 0 := by
  simp [deviation]

theorem deviation_one (γ : C(I, F)) : deviation γ 1 = 0 := by
  simp [deviation]

theorem deviation_coe (γ : C(I, F)) (t : I) :
    deviation γ t = γ t - AffineMap.lineMap (γ 0) (γ 1) (t : ℝ) := by
  simp [deviation]

theorem exists_norm_deviation_le (γ : C(I, F)) : ∃ M, ∀ t, ‖deviation γ t‖ ≤ M := by
  have h1 : Continuous fun t : I => ‖deviation γ t‖ :=
    ((continuous_deviation γ).comp continuous_subtype_val).norm
  obtain ⟨M, hM⟩ := (isCompact_range h1).bddAbove
  refine ⟨M, fun t => ?_⟩
  have h2 : deviation γ t = deviation γ (projIcc (0 : ℝ) 1 zero_le_one t) := by
    rw [deviation_coe]
    rfl
  rw [h2]
  exact hM ⟨_, rfl⟩

variable {n : ℕ} (q : Fin n → F) (γ : Fin n → Fin n → C(I, F))

/-- A continuous extension to `ℝⁿ` of the map from the complete graph with the vertices `0, …, n-1`
that sends the vertices to the points `q i` and the edge `i j`, `i < j`, to the curve `γ i j`. -/
def extend (x : Fin n → ℝ) : F :=
  ∑ i, x i • q i + ∑ p : Fin n × Fin n, if p.1 < p.2 then
    (x p.1 + x p.2) • deviation (γ p.1 p.2) (x p.2 / (x p.1 + x p.2)) else 0

theorem continuous_extend : Continuous (extend q γ) := by
  unfold extend
  refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun p _ => ?_)
  split_ifs
  · obtain ⟨M, hM⟩ := exists_norm_deviation_le (γ p.1 p.2)
    exact (continuous_smul_div (continuous_deviation _) hM).comp
      (f := fun x : Fin n → ℝ => (x p.1 + x p.2, x p.2)) (by fun_prop)
  · exact continuous_const

variable {q γ}

/-- The value of the extension on the edge `i j`. -/
theorem extend_eq {i j : Fin n} (hij : i < j) (h0 : γ i j 0 = q i) (h1 : γ i j 1 = q j)
    {x : Fin n → ℝ} (hx : ∀ k, k ≠ i → k ≠ j → x k = 0) (hs : x i + x j = 1) {t : I}
    (ht : x j = t) : extend q γ x = γ i j t := by
  have h2 : ∑ k, x k • q k = x i • q i + x j • q j := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun k _ hk => ?_,
      Finset.sum_pair hij.ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hx k hk.1 hk.2, zero_smul]
  have h3 : (∑ p : Fin n × Fin n, if p.1 < p.2 then
      (x p.1 + x p.2) • deviation (γ p.1 p.2) (x p.2 / (x p.1 + x p.2)) else 0) =
        deviation (γ i j) t := by
    rw [Finset.sum_eq_single (i, j)]
    · rw [ite_eq_left (c := i < j) hij, hs, one_smul, div_one, ht]
    · rintro ⟨k, l⟩ - hkl
      split_ifs with hlt
      · by_cases hk : x k = 0
        · by_cases hl : x l = 0
          · simp [hk, hl]
          · simp [hk, div_self hl, deviation_one]
        · by_cases hl : x l = 0
          · simp [hl, deviation_zero]
          · refine absurd ?_ hkl
            have hk' : k = i ∨ k = j := by
              by_contra! h
              exact hk (hx k h.1 h.2)
            have hl' : l = i ∨ l = j := by
              by_contra! h
              exact hl (hx l h.1 h.2)
            have hlt : k < l := hlt
            rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
            · exact absurd hlt (lt_irrefl _)
            · rfl
            · exact absurd hlt hij.not_gt
            · exact absurd hlt (lt_irrefl _)
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  have h4 : x i = 1 - t := by rw [← ht]; linarith
  rw [extend, h2, h3, deviation_coe, h0, h1, AffineMap.lineMap_apply_module, h4, ht]
  abel

end FivePointCurves

open FivePointCurves

variable {X : Type*} [TopologicalSpace X]

/-- **Five points of the plane that are joined by curves.** Let `q 0, …, q 4` be points of a plane
and let `γ i j`, `i < j`, be a continuous curve from `q i` to `q j`. Then two of the curves that
join disjoint pairs of points have a common point. The plane is any space homeomorphic to `ℂ`. -/
theorem exists_disjoint_pairs_curves_meet (h : X ≃ₜ ℂ) (q : Fin 5 → X)
    (γ : Fin 5 → Fin 5 → C(I, X)) (h0 : ∀ i j, i < j → γ i j 0 = q i)
    (h1 : ∀ i j, i < j → γ i j 1 = q j) :
    ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      (range (γ i j) ∩ range (γ k l)).Nonempty := by
  classical
  -- the plane as `ℝ²`
  let φ : X ≃ₜ (Fin (1 * 2) → ℝ) := h.trans (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.finTwoArrow (X := ℝ)).symm)
  let q' : Fin 5 → Fin (1 * 2) → ℝ := fun i => φ (q i)
  let γ' : Fin 5 → Fin 5 → C(I, Fin (1 * 2) → ℝ) := fun i j => (φ : C(X, _)).comp (γ i j)
  obtain ⟨τ, ⟨hτ, hd⟩, y, hy⟩ := van_kampen_flores (r := 2) (k := 1) Nat.prime_two.isPrimePow
    (extend q' γ') (continuous_extend q' γ').continuousOn
  change ∀ i : Fin 2, (τ i : Finset (Fin 5)).Nonempty ∧ (τ i).card ≤ 2 at hτ
  -- the two faces lie in disjoint edges
  obtain ⟨A, hA, hAτ, hAc⟩ := Finset.exists_subsuperset_card_eq (s := τ 0) (t := (τ 1)ᶜ) (n := 2)
    (Finset.subset_compl_iff_disjoint_right.2 (hd 0 1 (by decide))) (hτ 0).2 (by
      rw [Finset.card_compl]
      have := (hτ 1).2
      change 2 ≤ 5 - _
      omega)
  obtain ⟨B, hB, hBA, hBc⟩ := Finset.exists_subsuperset_card_eq (s := τ 1) (t := Aᶜ) (n := 2)
    (Finset.subset_compl_comm.1 hAτ) (hτ 1).2 (by
      rw [Finset.card_compl, hAc]
      decide)
  have key {A : Finset (Fin 5)} (hA : A.card = 2) {m : Fin 2} (hm : τ m ⊆ A) :
      ∃ i j, i < j ∧ A = {i, j} ∧ y ∈ range (γ' i j) := by
    obtain ⟨i, j, hij, rfl⟩ : ∃ i j : Fin 5, i < j ∧ A = {i, j} := by
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hA
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, rfl⟩
      · exact ⟨j, i, h, Finset.pair_comm i j⟩
    refine ⟨i, j, hij, rfl, ?_⟩
    obtain ⟨x, ⟨⟨hx0, hx1⟩, hxs⟩, rfl⟩ := hy m
    have hx (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) : x k = 0 := by
      by_contra hk
      have := hm (hxs (mem_supp.2 hk))
      simp [hki, hkj] at this
    have hs : x i + x j = 1 := by
      rw [← hx1, ← Finset.sum_pair hij.ne]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hx k hk.1 hk.2
    refine ⟨⟨x j, hx0 j, by have := hx0 i; linarith⟩, ?_⟩
    exact (extend_eq (q := q') (γ := γ') hij (congrArg φ (h0 i j hij))
      (congrArg φ (h1 i j hij)) hx hs rfl).symm
  obtain ⟨i, j, hij, rfl, s, hs⟩ := key hAc hA
  obtain ⟨k, l, hkl, rfl, t, ht⟩ := key hBc hB
  have hdis : Disjoint ({k, l} : Finset (Fin 5)) {i, j} :=
    Finset.subset_compl_iff_disjoint_right.1 hBA
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hdis
  exact ⟨i, j, k, l, hij, hkl, fun h => hdis.1.1 h.symm, fun h => hdis.2.1 h.symm,
    fun h => hdis.1.2 h.symm, fun h => hdis.2.2 h.symm, γ i j s, ⟨s, rfl⟩, t,
    φ.injective (ht.trans hs.symm)⟩

/-- **Five points of the plane that are joined in given sets.** If `q i` and `q j` are joined by a
curve in the set `Z i j` for all `i < j`, then two of the sets for disjoint pairs have a common
point. -/
theorem exists_disjoint_pairs_joinedIn (h : X ≃ₜ ℂ) (q : Fin 5 → X) (Z : Fin 5 → Fin 5 → Set X)
    (hZ : ∀ i j, i < j → JoinedIn (Z i j) (q i) (q j)) :
    ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ (Z i j ∩ Z k l).Nonempty := by
  classical
  obtain ⟨i, j, k, l, hij, hkl, h1, h2, h3, h4, x, ⟨s, hs⟩, t, ht⟩ :=
    exists_disjoint_pairs_curves_meet h q
      (fun i j => if hij : i < j then (hZ i j hij).somePath.toContinuousMap else .const _ (q i))
      (fun i j hij => by simp [hij]) (fun i j hij => by simp [hij])
  refine ⟨i, j, k, l, hij, hkl, h1, h2, h3, h4, x, ?_, ?_⟩
  · rw [← hs, dite_eq_left hij]
    exact (hZ i j hij).somePath_mem s
  · rw [← ht, dite_eq_left hkl]
    exact (hZ k l hkl).somePath_mem t

end TopComb
