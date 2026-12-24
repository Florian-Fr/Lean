module

public import CompactTransformationGroups.ChapterVII.OddPrimes
public import TopComb.KTheory.HopfInvariant.SphereProductActions

/-!
# Chapter VII, Section 9: actions of `ℤ_p`, `p` odd, on the product of two unit spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.9.1 (p. 416), last assertion:
for `X = Sⁿ × Sᵐ` the cases (6) and (7) of the theorem, `F ∼₃ (point + S^q)` and `F ∼₃ P²(q)`, are
possible for `n = m = 1`, `3` or `7` only. As in the book this is deduced from the theorem on maps
of Hopf invariant one: a component `Sⁿ × Sⁿ → Sⁿ` of a homeomorphism of order three that acts
nontrivially on `Hⁿ(Sⁿ × Sⁿ; ℤ)` has two odd degrees. The theorem on such maps is proved with the
operations `ψ²` and `ψ³` in complex K-theory (`TopComb.KTheory.finrank_eq_of_odd_sphereDegree`).

The conventions are those of `CompactTransformationGroups.ChapterVII.OddPrimes`. The sphere `Sⁿ` is
the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`.
-/

@[expose] public section

noncomputable section

open Metric MulAction TopComb TopComb.Cech

namespace CompactTransformationGroups

/-- **Theorem VII.9.1** (p. 416), with its last assertion, for the product `X = Sⁿ × Sᵐ` of two unit
spheres, `n ≤ m`, `0 < m`. Let `p` be an odd prime and let `G = ℤ_p` act on `X` by homeomorphisms.
If `F ≠ ∅`, then one of the following holds:

1. `F ∼_p S^q × S^r` with `n − q ≥ 0` even and `m − r ≥ 0` even;
2. `F ∼_p P³(q)` with `n`, `m`, `q` even and `q < n`;
3. `F ∼_p (point + P²(q))` with `n`, `m`, `q` even and `q < n`;
4. `F ∼_p S^q + S^r`, where either `n`, `m`, `q`, `r` are even and `m ≥ q`, `m ≥ r`, or `n` is even,
   `m`, `q`, `r` are odd and `m ≥ q`, `m ≥ r`, or `m` is even, `n`, `q`, `r` are odd and `n ≥ q`,
   `n ≥ r`;
5. `F ∼_p S^q` with `n` even, `m` odd and `q` odd;
6. `F ∼_p (point + S^q)` with `n = m = 1`, `3` or `7`, `q` even, `q < n` and `p = 3`;
7. `F ∼_p P²(q)` with `n = m = 1`, `3` or `7`, `q` even, `q < n` and `p = 3`. -/
theorem theorem_VII_9_1_spheres {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (hp : p ≠ 2) {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)} (hF : F = fixedPoints G _)
    (hne : F.Nonempty) :
    (∃ q ≤ n, ∃ r ≤ m, Even (n - q) ∧ Even (m - r) ∧
      IsCohomologySphereProduct (ZMod p) F q r) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) F 3 q) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧ ∃ D : Set F, IsClopen D ∧
      IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod p) D 2 q) ∨
    (∃ q r, ((Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
        (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n)) ∧
      ∃ D : Set F, IsClopen D ∧ IsModCohomologySphere p D q ∧ IsModCohomologySphere p ↥Dᶜ r) ∨
    (Even n ∧ Odd m ∧ ∃ q, Odd q ∧ IsModCohomologySphere p F q) ∨
    (p = 3 ∧ n = m ∧ (n = 1 ∨ n = 3 ∨ n = 7) ∧ ∃ q < n, Even q ∧ ∃ D : Set F, IsClopen D ∧
      IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsModCohomologySphere p D q) ∨
    (p = 3 ∧ n = m ∧ (n = 1 ∨ n = 3 ∨ n = 7) ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) F 2 q) := by
  subst hF
  rcases theorem_VII_9_1 hG hp finitistic_of_compactSpace hnm hm
    (isCohomologySphereProduct_spheres p n m) hne with h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · obtain ⟨rfl, rfl, hn, q, hq, hq2, D, hD, hD₁, hD₂⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl,
      KTheory.eq_of_fixedPoints_point_add_sphere hG hn hq hq2 hD hD₁ hD₂, q, hq, hq2, D, hD, hD₁,
      hD₂⟩)))))
  · obtain ⟨rfl, rfl, hn, q, hq1, hq, hq2, hP⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl,
      KTheory.eq_of_fixedPoints_projectivePlane hG hn hq1 hq hq2 hP, q, hq1, hq, hq2, hP⟩)))))

end CompactTransformationGroups
