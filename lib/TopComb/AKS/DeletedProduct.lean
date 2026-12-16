module

public import TopComb.AKS.General
public import TopComb.Spaces.Staircase
public import TopComb.Basic.Rep

@[expose] public section

/-!
# The Avvakumov–Karasev–Skopenkov theorem for deleted products

If `r ≥ 2` is not a prime power, every deleted product `X r N k = (sk_k Δ_N)^{×r}_Δ` admits an
`𝔖_r`-map to `(ℝ²)^r` minus the diagonal, and hence, for `d ≥ 2`, an `𝔖_r`-map to the sphere
`S(W_r^{⊕d})`.

The staircase coordinates `Θ` (`TopComb.Staircase`) map the deleted product equivariantly into
the realization of the deleted staircase complex, a finite simplicial complex with a free
`𝔖_r`-action, to which `AKS.exists_srMap_offDiag_of_not_isPrimePow` applies. Subtracting the
mean gives a nonzero vector of `W_r^{⊕2}`, which sits in `W_r^{⊕d}` through the first two
coordinates.

* `exists_srMap_X_of_staircase`: maps on the deleted staircase complex give maps on `X r N k`;
* `exists_srMap_X_offDiag_of_not_isPrimePow`: the map to `(ℝ²)^r ∖ Δ`;
* `exists_srMap_X_Wne_of_not_isPrimePow`, `exists_srMap_X_SW_of_not_isPrimePow`: the maps to
  `W_r^{⊕d} ∖ 0` and to `S(W_r^{⊕d})` for `d ≥ 2`.
-/

noncomputable section

namespace TopComb.AKS

variable {r : ℕ}

/-- **Maps through the staircase coordinates.** An `𝔖_r`-map from the realization of the
deleted staircase complex of `(Δ_N)^r` to `Y` gives an `𝔖_r`-map from the deleted product
`X r N k` to `Y`: compose with the staircase coordinates `Θ`. -/
theorem exists_srMap_X_of_staircase {n N : ℕ} (hr : 0 < r) (k : ℕ)
    {Y : Set (Fin r → Fin n → ℝ)} {a : ((Fin r → Fin (N + 1)) → ℝ) → Fin r → Fin n → ℝ}
    (hac : ContinuousOn a (Realization (Staircase.faces r N)))
    (haY : ∀ p ∈ Realization (Staircase.faces r N), a p ∈ Y)
    (hae : ∀ (π : Equiv.Perm (Fin r)), ∀ p ∈ Realization (Staircase.faces r N),
      a (fun w => p (tupAct π⁻¹ w)) = tupAct π (a p)) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin n → ℝ,
      IsSrMap tupAct tupAct (X r N k) Y f := by
  have hreal : ∀ x ∈ X r N k, (fun w => Staircase.Theta x w) ∈ Realization (Staircase.faces r N) :=
    fun x hx => Staircase.Theta_mem_realization hr hx
  refine ⟨fun x => a fun w => Staircase.Theta x w, ?_, fun x hx => haY _ (hreal x hx), ?_⟩
  · exact hac.comp (continuous_pi fun w => Staircase.continuous_Theta w).continuousOn hreal
  · intro π x hx
    have h2 : (fun w => Staircase.Theta (tupAct π x) w) =
        fun w => Staircase.Theta x (tupAct π⁻¹ w) :=
      funext fun w => Staircase.Theta_tupAct_apply π x w
    change a (fun w => Staircase.Theta (tupAct π x) w) = _
    rw [h2]
    exact hae π _ (hreal x hx)

/-- **AKS for deleted products.** If `r ≥ 2` is not a prime power, there is an `𝔖_r`-map from
the deleted product `X r N k` to `(ℝ²)^r` minus the diagonal. -/
theorem exists_srMap_X_offDiag_of_not_isPrimePow (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r)
    (N k : ℕ) : ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin 2 → ℝ,
      IsSrMap tupAct tupAct (X r N k) {y | ¬ ∀ i j, y i = y j} f := by
  classical
  let _ : MulAction (Equiv.Perm (Fin r)) (Fin r → Fin (N + 1)) := tupMulAction
  obtain ⟨a, ha⟩ := exists_srMap_offDiag_of_not_isPrimePow r hr hnp (Fin r → Fin (N + 1))
    (Staircase.faces r N) (fun c hc => hc.1) (fun c hc c' h hne => Staircase.IsFace.mono hc h hne)
    (fun π c hc => Staircase.IsFace.map hc π)
    (fun π c hc h => Staircase.IsFace.eq_one_of_map_eq hc h)
  exact exists_srMap_X_of_staircase (by omega) k ha.1 (fun p hp => ha.2.1 hp)
    fun π p hp => ha.2.2 π p hp

/-- If `r ≥ 2` is not a prime power and `d ≥ 2`, there is an `𝔖_r`-map from the deleted product
`X r N k` to `W_r^{⊕d} ∖ 0`. -/
theorem exists_srMap_X_Wne_of_not_isPrimePow {d : ℕ} (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r)
    (hd : 2 ≤ d) (N k : ℕ) : ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (X r N k) (Wne r d) f := by
  obtain ⟨a, ha⟩ := exists_srMap_X_offDiag_of_not_isPrimePow hr hnp N k
  let e : Fin 2 ↪ Fin d := Fin.castLEEmb hd
  refine ⟨fun x => blockEmbed e (pr (a x)), ?_, fun x hx => ?_, fun π x hx => ?_⟩
  · exact (continuous_blockEmbed e).comp_continuousOn (continuous_pr.comp_continuousOn ha.1)
  · refine ⟨blockEmbed_mem_W e (pr_mem_W _), ?_⟩
    rw [Ne, blockEmbed_eq_zero_iff, pr_eq_zero_iff]
    exact ha.2.1 hx
  · simp only
    rw [ha.2.2 π x hx, pr_tupAct, blockEmbed_tupAct]

/-- If `r ≥ 2` is not a prime power and `d ≥ 2`, there is an `𝔖_r`-map from the deleted product
`X r N k` to the sphere `S(W_r^{⊕d})`. -/
theorem exists_srMap_X_SW_of_not_isPrimePow {d : ℕ} (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r)
    (hd : 2 ≤ d) (N k : ℕ) : ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (X r N k) (SW r d) f :=
  exists_srMap_SW_iff.2 (exists_srMap_X_Wne_of_not_isPrimePow hr hnp hd N k)

end TopComb.AKS

end
