module

public import TopComb.GroupTheory.AlternatingTripleCover
public import TopComb.GroupTheory.CentralExtensionHomologyCard
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientLowHomology

/-!
# The second integral homology of the simplex rotation quotient

Let `n ≥ 2`. The second integral homology of `SO(n+1)/A_{n+2}` is

* zero for `n = 2`, `n = 3` and `n ≥ 6` (`isZero_rotationQuotientSecondHomology`),
* `ℤ/3` for `n = 4` and `n = 5` (`nonempty_rotationQuotientSecondHomology_addEquiv`).

It is the second homology of the inverse image of the rotation group of a regular `(n+1)`-simplex in
`Spin(n+1)`, which is a binary cover of the alternating group on `n + 2` letters. The central
extensions of this group by groups of exponent three split for `n = 3` and `n ≥ 6`. For `n = 4` and
`n = 5` the commutator of lifts of two disjoint 3-cycles detects the extensions, and the triple
covers of `A₆` and `A₇` show that it can be non-zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Equiv Equiv.Perm

namespace TopComb.CriticalSphere

open RegularFrame StarCycle

/-- The second homology of the binary simplex group modulo three vanishes for `n = 3` and
`n ≥ 6`. -/
theorem isZero_groupHomologyTwo_spinSimplex_modThree (n : ℕ) [NeZero (n + 1)]
    (hn : n = 3 ∨ 6 ≤ n) :
    IsZero (groupHomology (Rep.trivial (ZMod 3) (SpinSimplexGroup n) (ZMod 3)) 2) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  refine isZero_groupHomologyTwo_zmod_of_split_central_extensions 3 _ fun q hq hc hk =>
    (isBinaryCover_spinSimplex n (by omega)).exists_section_three hc hk ?_ hq
  rw [Fintype.card_fin]
  omega

/-- The second homology of the binary simplex group modulo three has order three for `n = 4` and
`n = 5`. -/
theorem card_groupHomologyTwo_spinSimplex_modThree (n : ℕ) [NeZero (n + 1)] (hn : n = 4 ∨ n = 5) :
    Nat.card (groupHomology (Rep.trivial (ZMod 3) (SpinSimplexGroup n) (ZMod 3)) 2) = 3 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  have hπ := isBinaryCover_spinSimplex n (by omega)
  have h3 : (cycle (⟨0, by omega⟩ : Vertices n) ⟨1, by omega⟩ ⟨2, by omega⟩).IsThreeCycle :=
    isThreeCycle_cycle (by simp) (by simp) (by simp)
  have h3' : (cycle (⟨3, by omega⟩ : Vertices n) ⟨4, by omega⟩ ⟨5, by omega⟩).IsThreeCycle :=
    isThreeCycle_cycle (by simp) (by simp) (by simp)
  obtain ⟨u, ⟨hu, hu3⟩, huu⟩ := hπ.existsUnique_lift h3
  obtain ⟨v, ⟨hv, -⟩, -⟩ := hπ.existsUnique_lift h3'
  have hcom : v * u * v⁻¹ = u := by
    refine huu _ ⟨?_, by rw [conj_pow, hu3, mul_one, mul_inv_cancel]⟩
    rw [map_mul, map_mul, map_inv, hu, hv, conj_cycle]
    congr 1
  obtain ⟨E, _, q, hq, hc, hcard, a, b, ha, hb, hab⟩ :=
    TripleCover.exists_extension (by omega) (by omega) hπ hu hv
  have h := card_groupCohomologyTwo_of_commutator (SpinSimplexGroup n) 3
    (mul_inv_eq_iff_eq_mul.1 hcom).symm (fun p hp hc hk ⟨a, b, ha, hb, hab⟩ =>
      hπ.exists_section_of_commute hc hk hp (by simp) (by simp) (by simp)
        (by rw [Fintype.card_fin]; omega) (d := ⟨3, by omega⟩) (e := ⟨4, by omega⟩)
        (f := ⟨5, by omega⟩) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (ha ▸ hu) (hb ▸ hv) hab.symm) q hq hc hcard ha hb hab
  have : Finite (groupCohomology (Rep.trivial (ZMod 3) (SpinSimplexGroup n) (ZMod 3)) 2) :=
    Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [card_groupHomology_zmod, h]

/-- **The second integral homology of `SO(n+1)/A_{n+2}` vanishes** for `n = 2`, `n = 3` and
`n ≥ 6`. -/
theorem isZero_rotationQuotientSecondHomology (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ 6 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  rcases hn with rfl | hn
  · exact isZero_rotationQuotientCodimensionOneHomology 2 le_rfl
  have hn2 : 2 ≤ n := by omega
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0
    (eq_zero_of_nsmul_of_divisible (n + 2).factorial_ne_zero (fun q hq _ => ?_) fun x => ?_))
  · have : Fact q.Prime := ⟨hq⟩
    refine exists_nsmul_eq_of_isZero_zmod q ?_
    by_cases h : q = 3
    · subst h
      exact (isZero_groupHomologyTwo_spinSimplex_modThree n hn).of_iso
        (rotationQuotientLowHomologyIso (ZMod 3) n 2 hn2 le_rfl)
    · exact isZero_rotationQuotientSecondHomology_zmod n q hn2 h
  · exact congrArg (fun f => f.hom x)
      (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn2)

/-- **The second integral homology of `SO(n+1)/A_{n+2}` is `ℤ/3`** for `n = 4` and `n = 5`. -/
theorem nonempty_rotationQuotientSecondHomology_addEquiv (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2 ≃+
      ZMod 3) := by
  have hn2 : 2 ≤ n := by omega
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  have h24 : ∀ x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2,
      24 • x = 0 := by
    intro x
    rcases hn with rfl | rfl
    · exact congrArg (fun f => f.hom x) nsmul24_id_rotationQuotientFourSecondHomology_eq_zero
    · exact congrArg (fun f => f.hom x) nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero
  -- the homology is divisible by two, and so three annihilates it
  have h3 : ∀ x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2,
      3 • x = 0 := by
    intro x
    have h2 := exists_nsmul_eq_of_isZero_zmod 2
      (isZero_rotationQuotientSecondHomology_zmod n 2 hn2 (by decide))
    obtain ⟨y, rfl⟩ := h2 x
    obtain ⟨z, rfl⟩ := h2 y
    obtain ⟨w, rfl⟩ := h2 z
    rw [smul_smul, smul_smul, smul_smul]
    exact h24 w
  obtain ⟨e⟩ := nonempty_homology_addEquiv_zmod 3
    (isZero_rotationQuotientFirstHomology n (by omega)) h3
  have hcard : Nat.card (((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient n))).homology 2) = 3 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr
      (rotationQuotientLowHomologyIso (ZMod 3) n 2 hn2 le_rfl).toLinearEquiv.toEquiv]
    exact card_groupHomologyTwo_spinSimplex_modThree n hn
  exact ⟨addEquivOfPrimeCardEq hcard (Nat.card_zmod 3)⟩

end TopComb.CriticalSphere
