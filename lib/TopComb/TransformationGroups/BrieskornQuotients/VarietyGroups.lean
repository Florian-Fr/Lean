module

public import TopComb.CechBorel.ProjectiveCohomologyRing
public import TopComb.TransformationGroups.BrieskornManifolds.SimplyConnected
public import TopComb.TransformationGroups.BrieskornManifolds.SmoothStructure
public import TopComb.TransformationGroups.BrieskornQuotients.RotationAction
public import TopComb.TransformationGroups.BrieskornQuotients.VarietyCohomology

/-!
# The cohomology of `W_{p,q}^{4n+1}` and `W_q^{4n-1}`

For distinct primes `p`, `q` and `n ≥ 1` the variety `W_{p,q}^{4n+1}` is a closed manifold and an
integral cohomology sphere, also if one of the primes is `2`; the integral cohomology of
`W_q^{4n-1}` is `ℤ`, `ℤ_q`, `ℤ` in the degrees `0`, `2n`, `4n - 1` (Bredon, *Introduction to Compact
Transformation Groups*, pp. 391-392).
-/

@[expose] public section

noncomputable section

open TopComb.Cech

namespace TopComb

/-- A Brieskorn variety with all exponents but one equal to `2` is `W_k^{2m-1}`. -/
theorem nonempty_homeomorph_brieskorn_cons {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    {u : ι} (h2 : ∀ j, j ≠ u → a j = 2) {m : ℕ} (hm : Fintype.card ι = m + 1) :
    Nonempty (Brieskorn a ≃ₜ Brieskorn (Fin.cons (a u) (fun _ => 2) : Fin (m + 1) → ℕ)) := by
  let e₀ : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let e : ι ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ u) 0)
  have hu : e.symm 0 = u := by
    rw [Equiv.symm_apply_eq]
    exact (Equiv.swap_apply_left _ _).symm
  have h : a ∘ e.symm = Fin.cons (a u) (fun _ => 2) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg a hu
    · exact h2 _ fun h => Fin.succ_ne_zero i (e.symm.injective (h.trans hu.symm))
  exact ⟨h ▸ Brieskorn.reindex e.symm a⟩

namespace RotVariety

variable {p q n : ℕ}

theorem isLocallyEuclidean (hp : p ≠ 0) (hq : q ≠ 0) :
    IsLocallyEuclidean (4 * n + 1) (RotVariety ![p, q] n) := by
  have : ∀ i, NeZero ((Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2) i) := fun i => ⟨by
    rcases i with i | i
    · fin_cases i
      exacts [hp, hq]
    · exact two_ne_zero⟩
  have : Fact (2 * Fintype.card (Fin 2 ⊕ Fin n × Fin 2) = 4 * n + 1 + 3) := ⟨by simp; ring⟩
  exact isLocallyEuclidean_of_chartedSpace
    (X := Brieskorn (Sum.elim ![p, q] fun _ : Fin n × Fin 2 => 2))

/-- **`W_{p,q}^{4n+1}` is an integral cohomology sphere** for distinct primes `p`, `q` and `n ≥ 1`
(Bredon, *Introduction to Compact Transformation Groups*, p. 391; Corollaries V.9.3, V.9.5). -/
theorem isIntCohomologySphere (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : 0 < n) :
    IsIntCohomologySphere (RotVariety ![p, q] n) (4 * n + 1) := by
  let a : Fin 2 ⊕ Fin n × Fin 2 → ℕ := Sum.elim ![p, q] fun _ => 2
  have hc : Fintype.card (Fin 2 ⊕ Fin n × Fin 2) = (2 * n + 1) + 1 := by simp; ring
  -- one of the primes is `2`
  have h2 : ∀ u, Odd (a u) → (∀ j, j ≠ u → a j = 2) →
      IsIntCohomologySphere (RotVariety ![p, q] n) (4 * n + 1) := fun u hu h => by
    obtain ⟨e⟩ := nonempty_homeomorph_brieskorn_cons h hc
    have := isIntCohomologySphere_brieskorn_of_odd (m := 2 * n + 1) (by omega) (by simp) hu
    rw [show 2 * (2 * n + 1) - 1 = 4 * n + 1 by omega] at this
    exact this.of_homeomorph e.symm
  rcases hp.eq_two_or_odd' with rfl | hp'
  · refine h2 (Sum.inl 1) (hq.odd_of_ne_two hpq.symm) ?_
    rintro (j | j) hj
    · fin_cases j
      exacts [rfl, absurd rfl hj]
    · rfl
  rcases hq.eq_two_or_odd' with rfl | hq'
  · refine h2 (Sum.inl 0) hp' ?_
    rintro (j | j) hj
    · fin_cases j
      exacts [absurd rfl hj, rfl]
    · rfl
  have hcop := (Nat.coprime_primes hp hq).2 hpq
  have := Brieskorn.isIntCohomologySphere (a := a) (k := Sum.inl 0) (l := Sum.inl 1)
    (by
      rintro (j | j)
      · fin_cases j
        exacts [hp.pos, hq.pos]
      · exact two_pos) (by simp)
    (by
      rintro (j | j) hj
      · fin_cases j
        exacts [absurd rfl hj, hcop]
      · exact hp'.coprime_two_right)
    (by
      rintro (j | j) hj
      · fin_cases j
        exacts [hcop.symm, absurd rfl hj]
      · exact hq'.coprime_two_right) (by omega)
  rwa [hc, show 2 * (2 * n + 1 + 1 - 1) - 1 = 4 * n + 1 by omega] at this

/-- **The integral cohomology of `W_q^{4n-1}`**, `n ≥ 1`, `q ≥ 1`: `Ȟ²ⁿ ≅ ℤ_q`, `Ȟ⁴ⁿ⁻¹ ≅ ℤ`, and the
other groups of positive degree vanish. -/
theorem cohomology_groups (hq : 1 ≤ q) (hn : 0 < n) :
    Nonempty (CohomologyGroup ℤ (RotVariety (fun _ : Unit => q) n) (2 * n) ≃+ ZMod q) ∧
    Nonempty (CohomologyGroup ℤ (RotVariety (fun _ : Unit => q) n) (4 * n - 1) ≃+ ℤ) ∧
    ∀ i, i ≠ 0 → i ≠ 2 * n → i ≠ 4 * n - 1 →
      Subsingleton (CohomologyGroup ℤ (RotVariety (fun _ : Unit => q) n) i) := by
  obtain ⟨e⟩ := nonempty_homeomorph_brieskorn_cons (u := Sum.inl ())
    (a := Sum.elim (fun _ : Unit => q) fun _ : Fin n × Fin 2 => 2) (m := 2 * n)
    (by rintro (j | j) hj; exacts [absurd rfl hj, rfl]) (by simp; ring)
  have h := cohomology_brieskorn_of_even (m := 2 * n) (by omega) (even_two_mul n) hq e
  rwa [show 2 * (2 * n) - 1 = 4 * n - 1 by omega] at h

/-- `W_q^{4n-1}` is connected. -/
theorem connectedSpace (hq : 1 ≤ q) (hn : 0 < n) :
    ConnectedSpace (RotVariety (fun _ : Unit => q) n) := by
  obtain ⟨e⟩ := nonempty_homeomorph_brieskorn_cons (u := Sum.inl ())
    (a := Sum.elim (fun _ : Unit => q) fun _ : Fin n × Fin 2 => 2) (m := 2 * n)
    (by rintro (j | j) hj; exacts [absurd rfl hj, rfl]) (by simp; ring)
  obtain ⟨f⟩ := nonempty_homeomorph_sigmaSpace (m := 2 * n) (by omega) hq
  have := SigmaSpace.pathConnectedSpace (n := 2 * n) (by omega) (q : ℤ)
  exact (e.trans f).symm.surjective.connectedSpace (e.trans f).symm.continuous

end RotVariety

end TopComb
