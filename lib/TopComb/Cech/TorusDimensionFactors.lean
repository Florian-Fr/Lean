module

public import TopComb.Cech.TorusDimensionCompact

/-!
# Reading the dimension formula from a factorization

For any irreducible factorization of the polynomial attached to a torus
action, the associated principal ideals detect the strict dimension rises.
The corresponding real representation also transports along any choice
of circle coordinates for an abstract torus.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula
open scoped Classical

variable {k n r : ℕ} {m : Subtorus k →₀ ℕ} {X : Type*} [TopologicalSpace X]

/-- A strict rise in fixed dimension is equivalent to occurrence of the
principal ideal of the weight in any irreducible factorization. The factors
may be rescaled and need not be distinct. -/
theorem Table.factorization [MulAction (Fin k → Circle) X] (h : Table X n r m)
    {ι : Type*} (s : Finset ι) (u : ι → MvPolynomial (Fin k) ℚ) (b : ι → ℕ)
    (hu : ∀ i ∈ s, Irreducible (u i)) (hb : ∀ i ∈ s, b i ≠ 0)
    (he : Associated ((torusForms k).product m) (∏ i ∈ s, u i ^ b i)) (H : Subtorus k) :
    dimension (fixedPoints (Fin k → Circle) X) < dimension (fixedPoints H.val X) ↔
      ∃ i ∈ s, Ideal.span {(torusForms k).s H} = Ideal.span {u i} := by
  have hd : dimension (fixedPoints (Fin k → Circle) X) < dimension (fixedPoints H.val X) ↔
      (torusForms k).s H ∣ (torusForms k).product m := by
    have hh := h.drop H
    have hm := (torusForms k).pow_dvd_product_iff m H 1
    rw [pow_one] at hm
    rw [hm]
    omega
  have hp := (torusForms k).prime H
  rw [hd, he.dvd_iff_dvd_right, hp.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, hf⟩
    exact ⟨i, hi, Ideal.span_singleton_eq_span_singleton.mpr
      (hp.irreducible.associated_of_dvd (hu i hi) (hp.dvd_of_dvd_pow hf))⟩
  rintro ⟨i, hi, heq⟩
  exact ⟨i, hi, (Ideal.span_singleton_eq_span_singleton.mp heq).dvd.trans
    (dvd_pow_self _ (hb i hi))⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Pulling the model back to a torus gives precisely the fixed subspace
of the corresponding image in circle coordinates. -/
theorem model_invariants (e : G ≃ₜ* (Fin k → Circle)) (r : ℕ) (m : Subtorus k →₀ ℕ)
    (A : Subgroup G) :
    (((modelAction r m).restrict e.toMulEquiv.toMonoidHom).restrict A.subtype).invariants =
      ((modelAction r m).restrict (A.map e.toMulEquiv.toMonoidHom).subtype).invariants := by
  apply Submodule.ext
  intro x
  constructor
  · rintro hx ⟨t, g, hg, rfl⟩
    exact hx ⟨g, hg⟩
  exact fun hx g => hx ⟨e g.val, g.val, g.property, rfl⟩

/-- A continuous real representation realizes the dimension function on
connected subgroups of an abstract compact connected commutative Lie group. -/
theorem compact_realization [CompactSpace G] [ConnectedSpace G] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfin : (Set.range fun x : X => stabilizer G x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (d t : ℕ) (b : Subtorus d →₀ ℕ) (π : ContRepresentation ℝ G (Model t b)),
      Continuous π ∧ Module.finrank ℝ (Model t b) = n + 1 ∧
      ∀ A : Subgroup G, IsConnected (A : Set G) →
        ShiftedSphere (fixedPoints A X) (Module.finrank ℝ (π.restrict A.subtype).invariants) := by
  obtain ⟨d, e, t, b, hF, hp, _, hs, hu⟩ := compact hG hfin hS
  refine ⟨d, t, b, (modelAction t b).restrict e.toMulEquiv.toMonoidHom,
    (modelAction_continuous t b).comp e.continuous, ?_, fun A hn => ?_⟩
  · rw [finrank_model]
    simp_rw [dimension_shift hF, fun H => dimension_shift (hp H)] at hs
    have hh (H : Subtorus d) :
        (((t + 2 * b H : ℕ) : ℤ) - 1 - ((t : ℤ) - 1)) = ((2 * b H : ℕ) : ℤ) := by omega
    simp_rw [hh] at hs
    rw [← Nat.cast_sum] at hs
    omega
  rw [model_invariants, finrank_model_fixed]
  simpa only [Subgroup.map_le_iff_le_comap, kernel] using hu A hn

end TopComb.Cech.TorusDimension
