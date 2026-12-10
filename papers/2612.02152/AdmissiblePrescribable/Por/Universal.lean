module

public import AdmissiblePrescribable.Por.Stretch

@[expose] public section

/-!
# Every long generic sequence contains a stretched subsequence

Iterating the stretching stage (`stage`) for `k = 1, …, D - 1` gives Pór's universality theorem
[Pór, Thm 1.3] in the form used here: every long enough sequence in general position has a
subsequence of length `n` that becomes `q`-ordered in its first `D` coordinates after an injective
linear map `T` which fixes all coordinates `≥ D`.
-/

noncomputable section

namespace AdmissiblePrescribable

/-- Universality, by induction on the number `k ≥ 1` of `q`-ordered coordinates. -/
theorem universal_aux {q : ℝ} (hq : 100 ≤ q) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∃ N, ∀ v : Fin N → ℕ → ℝ, (∀ i, 0 < v i 0) → (∀ p, 1 ≤ p → p ≤ k → GP p v) →
      ∃ e : Fin n ↪o Fin N, ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), (∀ p, k ≤ p → PrefInj p T) ∧
        (∀ w t, k ≤ t → T w t = w t) ∧ OrdQ q k (fun i => T (v (e i))) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    refine ⟨n, fun v hv _ => ⟨RelEmbedding.refl _, LinearMap.id, fun p _ => PrefInj.id p,
      fun _ _ _ => rfl, fun i t ht => ?_, fun _ _ _ t ht => absurd ht (by omega)⟩⟩
    obtain rfl : t = 0 := by omega
    exact hv _
  | succ k hk ih =>
    obtain ⟨N₁, hN₁⟩ := stage hk hq n
    obtain ⟨N, hN⟩ := ih N₁
    refine ⟨N, fun v hv hgp => ?_⟩
    obtain ⟨e₁, T₁, hT₁, hT₁id, hord₁⟩ := hN v hv fun p hp hpk => hgp p hp (by omega)
    have hgp' : ∀ p, k ≤ p → p ≤ k + 1 → GP p (fun i => T₁ (v (e₁ i))) := fun p hkp hpk =>
      ((hgp p (by omega) hpk).map (hT₁ p hkp)).comp e₁.injective
    obtain ⟨e₂, T₂, hT₂, hT₂id, hord₂⟩ :=
      hN₁ _ hord₁ (hgp' k le_rfl (by omega)) (hgp' (k + 1) (by omega) le_rfl)
    refine ⟨e₂.trans e₁, T₂ ∘ₗ T₁, fun p hp => (hT₁ p (by omega)).comp (hT₂ p hp),
      fun w t ht => ?_, hord₂⟩
    rw [LinearMap.comp_apply, hT₂id _ _ (by omega), hT₁id _ _ (by omega)]

/-- **Universality** ([Pór, Thm 1.3]). -/
theorem universal {D : ℕ} (hD : 1 ≤ D) {q : ℝ} (hq : 100 ≤ q) (n : ℕ) :
    ∃ N, ∀ v : Fin N → ℕ → ℝ, (∀ i, 0 < v i 0) → (∀ p, 1 ≤ p → p ≤ D → GP p v) →
      ∃ e : Fin n ↪o Fin N, ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), Function.Injective T ∧
        (∀ w t, D ≤ t → T w t = w t) ∧ OrdQ q D (fun i => T (v (e i))) := by
  obtain ⟨N, hN⟩ := universal_aux hq D hD n
  refine ⟨N, fun v hv hgp => ?_⟩
  obtain ⟨e, T, hT, hTid, hord⟩ := hN v hv hgp
  exact ⟨e, T, injective_of_prefInj hT, hTid, hord⟩

end AdmissiblePrescribable
