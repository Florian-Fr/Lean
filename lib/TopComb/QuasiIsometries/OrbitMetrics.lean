module

public import TopComb.QuasiIsometries.CocompactActions
public import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Orbit metrics

For a free isometric action of a group `G` on a metric space `X` and a point `x` the formula
`d (g, h) = dist (g • x) (h • x)` defines a left-invariant metric on `G`. It is not a separate
notion here: statements about orbit metrics are formulated with `dist (g • x) (h • x)`.

* The orbits of a cocompact action are separated nets, if every point has a positive distance from
  the other points of its orbit.
* The word metric of a generating set `S` is an orbit metric: the graph distance of the Cayley graph
  of `S`, on which the group acts by left multiplication, between `g • 1` and `h • 1` is the word
  distance.

Both statements are from Section 8.3.2 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).

## Main results

* `isSeparatedNet_orbit`, `isSeparatedNet_orbit_of_properlyDiscontinuousSMul`
* `dist_mulCayley`, `connected_mulCayley`, `wordDist_eq_realDist_mulCayley`
-/

@[expose] public section

open Set Metric Group MulAction
open scoped Pointwise

namespace TopComb.QuasiIsometries

/-! ### Orbits are separated nets -/

section Orbits

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  [BoundedSpace (orbitRel.Quotient G X)]

/-- **The orbits of a cobounded action are separated nets** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 8.3.10), if `x` has a positive distance from the other
points of its orbit. -/
theorem isSeparatedNet_orbit {x : X}
    (hsep : ∃ r : ℝ, 0 < r ∧ ∀ g : G, g • x ≠ x → r ≤ dist x (g • x)) :
    IsSeparatedNet (orbit G x) := by
  obtain ⟨r, hr, h⟩ := hsep
  refine ⟨(isNet_orbit_iff_boundedSpace (G := G) x).2 ‹_›, r, hr, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  change r ≤ dist (a • x) (b • x)
  rw [dist_smul_smul_eq]
  refine h _ fun h' ↦ hab ?_
  rw [mul_smul, inv_smul_eq_iff] at h'
  exact h'.symm

end Orbits

/-- The orbits of a properly discontinuous cocompact action are separated nets. -/
theorem isSeparatedNet_orbit_of_properlyDiscontinuousSMul {G X : Type*} [Group G] [MetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] [ProperlyDiscontinuousSMul G X]
    [CompactSpace (orbitRel.Quotient G X)] (x : X) : IsSeparatedNet (orbit G x) :=
  isSeparatedNet_orbit (exists_pos_forall_le_dist_smul_of_ne x)

/-! ### Cayley graphs -/

section Cayley

variable {G : Type*} [Group G] {S : Set G}

private theorem mem_symmUnit_pow_length {g h : G} (p : (SimpleGraph.mulCayley S).Walk g h) :
    g⁻¹ * h ∈ symmUnit S ^ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ']
    refine ⟨u⁻¹ * v, ?_, v⁻¹ * w, ih, by simp [mul_assoc]⟩
    rcases ((SimpleGraph.mulCayley_adj S u v).1 huv).2 with h | h
    · exact mem_symmUnit_iff.2 (Or.inl h)
    · exact mem_symmUnit_iff.2 (Or.inr (Or.inl (by simpa using h)))

private theorem exists_walk_length_le (n : ℕ) :
    ∀ {g h : G}, g⁻¹ * h ∈ symmUnit S ^ n →
      ∃ p : (SimpleGraph.mulCayley S).Walk g h, p.length ≤ n := by
  induction n with
  | zero =>
    intro g h hgh
    obtain rfl : g = h := by simpa [inv_mul_eq_one] using hgh
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    intro g h hgh
    rw [pow_succ'] at hgh
    obtain ⟨s, hs, k, hk, hsk⟩ := hgh
    have hsk' : s * k = g⁻¹ * h := hsk
    obtain ⟨p, hp⟩ := ih (g := g * s) (h := h) (by
      rw [mul_inv_rev, mul_assoc, ← hsk', inv_mul_cancel_left]
      exact hk)
    by_cases h1 : s = 1
    · subst h1
      exact ⟨p.copy (mul_one g) rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩
    · refine ⟨.cons ((SimpleGraph.mulCayley_adj S g (g * s)).2 ⟨by simpa using h1, ?_⟩) p, by
        rw [SimpleGraph.Walk.length_cons]; omega⟩
      rcases mem_symmUnit_iff.1 hs with h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
      · exact (h1 h).elim

variable (hS : Subgroup.closure S = ⊤)

include hS

/-- The Cayley graph of a generating set is connected. -/
theorem connected_mulCayley : (SimpleGraph.mulCayley S).Connected where
  preconnected g h := (exists_walk_length_le _
    (mem_symmUnit_pow_wordLength hS (g⁻¹ * h))).choose.reachable
  nonempty := ⟨1⟩

/-- The graph distance in the Cayley graph of a generating set is the word length of `g⁻¹ * h`. -/
theorem dist_mulCayley (g h : G) : (SimpleGraph.mulCayley S).dist g h = wordLength S (g⁻¹ * h) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_le _ (mem_symmUnit_pow_wordLength hS (g⁻¹ * h))
    exact (SimpleGraph.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist g h
    rw [← hp]
    exact wordLength_le_of_mem_symmUnit_pow (mem_symmUnit_pow_length p)

omit hS in
/-- Left multiplication preserves the graph distance of the Cayley graph. -/
theorem dist_mulCayley_smul (hS : Subgroup.closure S = ⊤) (a g h : G) :
    (SimpleGraph.mulCayley S).dist (a • g) (a • h) = (SimpleGraph.mulCayley S).dist g h := by
  rw [dist_mulCayley hS, dist_mulCayley hS]
  congr 1
  simp [mul_assoc]

/-- **The word metric is an orbit metric of the Cayley graph** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Example 8.3.11): the word distance of `g` and `h` is the graph
distance of `g • 1` and `h • 1` in the Cayley graph, on which `G` acts by left multiplication. -/
theorem wordDist_eq_realDist_mulCayley (g h : G) :
    wordDist S g h = (SimpleGraph.mulCayley S).realDist (g • (1 : G)) (h • 1) := by
  rw [SimpleGraph.realDist_def, dist_mulCayley hS, wordDist_def, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]

end Cayley

end TopComb.QuasiIsometries
