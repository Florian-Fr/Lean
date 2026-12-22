module

public import TopComb.Index.EquivHopf.ManifoldApprox
public import TopComb.Index.EquivHopf.ManifoldPerturb
public import TopComb.Index.EquivHopf.Orbits

/-!
# Divisibility of local degree on the free locus

The comparison principle of Kushkuley and Balanov, Chapter 2, uses an equivariant
extension across a cylinder. Here the domain can be any connected oriented smooth
manifold. A compact sublevel set in the free locus traps all zeros during approximation.
-/

@[expose] public section

noncomputable section

open Set TauCeti Module unitInterval
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {X E V : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [Fintype G]

/-- A continuous equivariant map between spaces of equal dimension can be approximated
by a smooth equivariant map with only finitely many zeros on a compact free set. -/
theorem exists_equivariant_finite_zeros (hdim : finrank ℝ E = finrank ℝ V)
    (τ : G →* Equiv.Perm X) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (F : C(X, V)) (hF : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set X} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : C(X, V), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧
      (∀ g x, H (τ g x) = ρ g (H x)) ∧ (∀ x, ‖H x - F x‖ < ε) ∧
      {x ∈ C | H x = 0}.Finite := by
  obtain ⟨S, hs, he, hd⟩ := exists_contMDiff_equivariant_approx τ hτ ρ hρ F.continuous hF
    (half_pos hε)
  obtain ⟨H, hH, hHe, hHd, hr⟩ :=
    exists_manifold_regular_approx τ hτ ρ hρ hs he hC hfree (half_pos hε)
  refine ⟨⟨H, hH.continuous⟩, hH, hHe, fun x => ?_,
    finite_regular_zeros_on hdim hH.continuous hC hr⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (H x) (S x) (F x)).trans_lt
    ((add_lt_add (hHd x) (hd x)).trans_eq (add_halves ε))

/-- A compact free sublevel set suffices for divisibility of the local degree at zero by
the group order. No compatibility of the two orientation characters is required. -/
theorem card_dvd_localDegree_of_free_sublevel [ConnectedSpace X] {n : ℕ}
    (o : HomologicalOrientation X E n) (oV : HomologicalOrientation V V n)
    (hE : finrank ℝ E = n) (hV : finrank ℝ V = n)
    (τ : G →* Equiv.Perm X) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (F : C(X, V)) (hF : ∀ g x, F (τ g x) = ρ g (F x))
    {ε : ℝ} (hε : 0 < ε) (hC : IsCompact {x | ‖F x‖ ≤ ε})
    (hfree : ∀ x, ‖F x‖ ≤ ε → ∀ g, τ g x = x → g = 1) :
    (Fintype.card G : ℤ) ∣ o.localDegree oV hE F 0 := by
  obtain ⟨H, -, he, hd, hf⟩ := exists_equivariant_finite_zeros
    (hE.trans hV.symm) τ hτ ρ hρ F hF hC hfree hε
  have hz (x : X) (hx : H x = 0) : ‖F x‖ ≤ ε := by
    simpa only [hx, zero_sub, norm_neg] using (hd x).le
  have hfin : (H ⁻¹' {0}).Finite := hf.subset fun x hx => ⟨hz x hx, hx⟩
  let L : F.Homotopy H :=
    { toFun := fun p => F p.2 + (p.1 : ℝ) • (H p.2 - F p.2)
      continuous_toFun := by fun_prop
      map_zero_left := by simp
      map_one_left := by simp }
  have hK : IsCompact (L ⁻¹' {0}) := by
    refine (isCompact_univ.prod hC).of_isClosed_subset
      (isClosed_singleton.preimage L.continuous) fun p hp => ⟨mem_univ _, ?_⟩
    have heq : F p.2 = -((p.1 : ℝ) • (H p.2 - F p.2)) :=
      eq_neg_of_add_eq_zero_left hp
    change ‖F p.2‖ ≤ ε
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans (hd p.2).le
  rw [o.localDegree_eq_of_homotopy_of_isCompact oV hE hV L hK]
  exact card_dvd_localDegree o oV hE hV τ (fun g => (hτ g).continuous)
    (fun g => ρ g) H he hfin (fun x hx => hfree x (hz x hx))

end TopComb.EquivHopf
