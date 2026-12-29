module

public import TopComb.WeakHedetniemi.LowerBound
public import TopComb.WeakHedetniemi.PoljakRodl
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Colorings of products of generalized Borsuk graphs

Let `S` be the unit sphere of `ℂᵐ` and `z` a complex number of odd prime order `p`. Suppose that
there is a continuous map `F : S × S → S³` such that `F (-x, z y)` is almost antipodal to
`F (x, y)`, namely at distance at least `2 - π / p`. Then for large `p` and small `ε` the product
of the generalized Borsuk graphs of `x ↦ -x` and of `y ↦ z y` maps to a Borsuk graph on `S³`, which
has a proper coloring with `5` colors. For large `m` both factors need more than `n` colors. This
gives finite graphs `G`, `H` of chromatic number more than `n` such that `G × H` has a proper
coloring with `5` colors (`TopComb.WeakHedetniemi.exists_of_forall_exists_map`).

## References

* S. Raanes, *Counterexamples to the weak Hedetniemi conjecture*, arXiv:2608.07818, Section 3, where
  the target of the map is a sphere of dimension `2`.
-/

@[expose] public section

open Metric TopComb.Examples TopComb.KneserProducts

namespace TopComb.WeakHedetniemi

/-- A continuous map `F : A × B → Sᵈ` on a compact space with
`β ≤ dist (F (ν x, ω y)) (F (x, y))` for an isometric involution `ν` gives homomorphisms from
products of generalized Borsuk graphs to Borsuk graphs with parameters less than `β`. -/
theorem exists_tensor_hom_borsukGraph {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [CompactSpace A] [CompactSpace B] {ν : A → A} (hν : Isometry ν) (hν2 : Function.Involutive ν)
    {ω : B → B} {d : ℕ} {β ε : ℝ} (hε : 0 < ε) (hβ : ε < β) (F : C(A × B, Sphere d))
    (hF : ∀ x y, β ≤ dist (F (ν x, ω y)) (F (x, y))) :
    ∃ δ > 0, Nonempty (tensor (generalizedBorsukGraph ν δ) (generalizedBorsukGraph ω δ) →g
      borsukGraph d (β - ε)) := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) ε hε
  exact ⟨δ, hδ, ⟨(generalizedBorsukGraph.toBorsukGraph (ω := Prod.map ν ω) F
    (fun x x' => @h x x') (fun x => hF x.1 x.2) hβ).comp
      (generalizedBorsukGraph.tensorHom hν hν2 ω δ)⟩⟩

/-- For every `n ≠ 0` there is a complex number of absolute value `1` and order `n`. -/
theorem exists_orderOf_eq {n : ℕ} (hn : n ≠ 0) : ∃ z : sphere (0 : ℂ) 1, orderOf z = n := by
  have h := Complex.isPrimitiveRoot_exp n hn
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 (h.norm'_eq_one hn)⟩, ?_⟩
  exact (orderOf_injective (Submonoid.unitSphere ℂ).subtype Subtype.val_injective _).symm.trans
    h.eq_orderOf.symm

/-- **Products with few colors from maps to `S³`.** Suppose that for all odd primes `p`, all `m` and
all complex numbers `z` of order `p` there is a continuous map `F` from the product of two copies of
the unit sphere of `ℂᵐ` to `S³` such that `F (-x, z y)` has distance at least `2 - π / p` from
`F (x, y)`. Then for every `n` there are finite graphs `G`, `H` of chromatic number more than `n`
such that `G × H` has a proper coloring with `5` colors. -/
theorem exists_of_forall_exists_map
    (hF : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (m : ℕ) (z : sphere (0 : ℂ) 1), orderOf z = p →
      ∃ F : C(ComplexSphere m × ComplexSphere m, Sphere 3),
        ∀ x y, 2 - Real.pi / p ≤ dist (F (-x, z • y)) (F (x, y))) (n : ℕ) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      n < G.chromaticNumber ∧ n < H.chromaticNumber ∧ (tensor G H).Colorable 5 := by
  obtain ⟨α₀, hα, hcol⟩ := exists_colorable_borsukGraph 3
  -- the error `ε` of the map and of its modulus of continuity
  obtain ⟨ε, hε, hε1, hεα⟩ : ∃ ε > 0, ε < (1 : ℝ) ∧ α₀ ≤ 2 - ε - ε :=
    ⟨min (1 / 2) ((2 - α₀) / 2), lt_min one_half_pos (by linarith),
      (min_le_left _ _).trans_lt one_half_lt_one,
      by linarith [min_le_right (1 / 2) ((2 - α₀) / 2)]⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max 3 ⌈Real.pi / ε⌉₊)
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hpN
  have hpε : Real.pi / p ≤ ε := by
    have h := (Nat.le_ceil (Real.pi / ε)).trans (Nat.cast_le.2 ((le_max_right 3 _).trans hpN))
    rw [div_le_iff₀ hε] at h
    rw [div_le_iff₀ (Nat.cast_pos.2 hp.pos), mul_comm]
    exact h
  obtain ⟨z, hz⟩ := exists_orderOf_eq hp.ne_zero
  set m := p * n + 1
  have hnm : n < m := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left n hp.pos)
  obtain ⟨F, hF⟩ := hF p hp (by omega) (m + 1) z hz
  obtain ⟨δ, hδ, ⟨f⟩⟩ := exists_tensor_hom_borsukGraph (ν := fun x : ComplexSphere (m + 1) => -x)
    (ω := fun y : ComplexSphere (m + 1) => z • y) (β := 2 - ε) (ε := ε)
    (Isometry.of_dist_eq fun x y => dist_neg_neg x.1 y.1) neg_involutive hε (by linarith) F
    fun x y => (by linarith : 2 - ε ≤ 2 - Real.pi / p).trans (hF x y)
  refine exists_finite_of_not_colorable
    (not_colorable_generalizedBorsukGraph_neg (hnm.trans (Nat.lt_succ_self m)) hδ)
    (not_colorable_generalizedBorsukGraph_smul (z := z) (m := m + 1) (hz ▸ hp) ?_ hδ)
    ((hcol _ hεα).of_hom f)
  rw [hz]
  omega

end TopComb.WeakHedetniemi
