module

public import TopComb.EquivariantHomotopy.ContinuousDimensions
import TopComb.TransformationGroups.FixedSetComponents

/-!
# Finite subgroups suffice for real torus representations

Refinement of tom Dieck II(5.16). For a fixed closed subgroup H,
finitely many characters control any given representation. Torsion
points of H witness every failure of one of these characters to be
trivial on H. Any common multiple of the orders of the witnesses
therefore gives the correct fixed dimension on its torsion subgroup.
-/

@[expose] public section

namespace TopComb.ContinuousDimensions

open TauCeti TorusWeights
open scoped Classical

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG in
/-- A single torsion bound tests triviality on H for a finite list of characters. -/
theorem exists_order {ι : Type*} [Fintype ι] (χ : ι → G →ₜ* Circle)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, N ∣ M → ∀ i,
      torsionByIn H M ≤ (χ i).toMonoidHom.ker ↔ H ≤ (χ i).toMonoidHom.ker := by
  have hw (i : ι) : ∃ n : ℕ, 0 < n ∧
      (torsionByIn H n ≤ (χ i).toMonoidHom.ker → H ≤ (χ i).toMonoidHom.ker) := by
    by_cases hh : H ≤ (χ i).toMonoidHom.ker
    · exact ⟨1, Nat.one_pos, fun _ => hh⟩
    by_contra! hn
    apply hh
    intro g hg
    refine closure_minimal ?_ (χ i).isClosed_ker (subset_closure_torsion hG hc hg)
    rintro x ⟨hx, n, hn', hx'⟩
    exact (hn n hn').1 (show x ∈ torsionByIn H n from ⟨hx, hx'⟩)
  choose n hn hh using hw
  refine ⟨∏ i, n i, Finset.prod_pos (fun i _ => hn i), fun M hm i => ⟨fun ht => ?_, ?_⟩⟩
  · exact hh i ((torsionByIn_mono H
      ((Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hm)).trans ht)
  · exact fun he => (torsionByIn_le H M).trans he

include hG in
/-- Fixed dimensions stabilize on the torsion subgroups ordered by divisibility. -/
theorem exists_fixed_order (V : ContFDRep ℝ G) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) :
    ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, N ∣ M → rank V (torsionByIn H M) = rank V H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨π, hp, -, hd⟩ := exists_model V
  obtain ⟨χ, hχ⟩ := exists_weights π hp
  obtain ⟨N, hn, ht⟩ := exists_order hG χ H hc
  refine ⟨N, hn, fun M hm => ?_⟩
  have hc' : IsClosed (torsionByIn H M : Set G) :=
    hc.inter (isClosed_eq (continuous_id.pow M) continuous_const)
  rw [← hd, ← hd, fixedDim_eq_card π hp χ hχ _ hc', fixedDim_eq_card π hp χ hχ _ hc]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => ht M hm i)

variable [ConnectedSpace G]

include hG in
/-- In II(5.16) for a torus it suffices to compare finite subgroups. -/
theorem iso_of_finite {V W : ContFDRep ℝ G}
    (hd : ∀ H : Subgroup G, Finite H → rank V H = rank W H) :
    Nonempty (CategoryTheory.Iso V W) := by
  have := hG.isTopologicalGroup
  refine iso_of_rank fun H hc => ?_
  obtain ⟨m, hm, he⟩ := exists_fixed_order hG V H hc
  obtain ⟨n, hn, hf⟩ := exists_fixed_order hG W H hc
  have := finite_torsionByIn hG (Nat.mul_pos hm hn)
  have hfin : Finite (torsionByIn H (m * n)) :=
    Finite.of_injective (Subgroup.inclusion
      (show torsionByIn H (m * n) ≤ torsionByIn (⊤ : Subgroup G) (m * n) from
        fun _ hx => ⟨Subgroup.mem_top _, hx.2⟩)) (Subgroup.inclusion_injective _)
  rw [← he (m * n) (dvd_mul_right _ _), ← hf (m * n) (dvd_mul_left _ _)]
  exact hd _ hfin

end TopComb.ContinuousDimensions
