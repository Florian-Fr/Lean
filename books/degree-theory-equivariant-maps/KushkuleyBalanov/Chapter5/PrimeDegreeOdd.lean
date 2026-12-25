module

public import KushkuleyBalanov.Chapter5.PrimeDegree
public import TopComb.Index.FixedSetOrientation.Orientability

/-!
# Chapter 5, Theorem 5.8 for odd primes

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 46 and 122. For an odd prime `p` the connected fixed sets `M^H` of a finite `p`-group acting on
a closed oriented manifold `M` are orientable. So Theorem 5.8 needs an orientation of `M` only.

* `orientable_fixedSet`: the fixed sets of positive dimension are orientable;
* `theorem_5_8_odd`: Theorem 5.8 for odd `p`, without orientations of the fixed sets as data.

The form of the conditions (a), (b) and (c) is that of `theorem_5_8`. The action is assumed to be
locally linear. For `p = 2` the fixed sets need not be orientable, and `theorem_5_8` has the
orientations as data.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

variable {G : Type} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {p : ℕ} [Finite G] [Fact p.Prime]
  (hG : IsPGroup p G) (hM : IsLocallyLinear G M) (hp : p ≠ 2)

include hG hM hp

omit [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- **The fixed sets are orientable** (p. 46). Let a finite `p`-group `G`, `p` odd, act locally
linearly on the closed connected oriented manifold `M`. If the fixed set `M^H` of a subgroup is
connected and has positive dimension `m + 1`, it is an orientable manifold. -/
theorem orientable_fixedSet (r : FixedRow ρ M ⊥) {H : Subgroup G}
    (hc : IsPreconnected (fixedSubMulAction H M : Set M)) {m : ℕ}
    (h : coveringDim (fixedSubMulAction H M) = (m + 1 : ℕ)) :
    Nonempty (OrientedFixedSet M H m) :=
  r.nonempty_orientedFixedSet hp (hG.to_subgroup H) hM hc h

variable [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

include hρ

/-- **Theorem 5.8 for odd `p`** (p. 122). Let a finite `p`-group `G`, `p` odd, act locally linearly
on the closed connected oriented manifold `M`, let all sets `M^H` be connected, and let `V` be an
orthogonal representation whose unit sphere has the same positive dimension as `M`. The following
conditions are equivalent:

(a) `dim M^K ≤ dim S(V^K)` for the isotropy groups `K` of the points of `M`, and there is an
equivariant map `f : M → S(V)` with `deg f ≢ 0 (mod p)`;

(b) for each subgroup `H` with nonempty `M^H`: `dim M^H = dim S(V^H)`, there is a `W(H)`-equivariant
map `f_H : M^H → S(V^H)` with `deg f_H ≢ 0 (mod p)`, and for each point `x` of `M^H` the
representations of `H` on the normal space of `M^H` at `x` and on the orthogonal complement of `V^H`
split into sums of pairwise conjugate irreducible representations;

(c) the condition in (b) holds for each minimal orbit type `(H)` of `M`. -/
theorem theorem_5_8_odd (hc : ∀ H : Subgroup G, IsPreconnected (fixedSubMulAction H M : Set M))
    (r : FixedRow ρ M ⊥) :
    List.TFAE [
      (∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) ∧
        ∃ (f : C(M, sphere (0 : V) 1)) (hf : ∀ (g : G) x, f (g • x) = g • f x),
          ¬ r.deg f (isEquiv_of_smul hρ hf) ≡ 0 [ZMOD p],
      ∀ H : Subgroup G, (fixedSubMulAction H M : Set M).Nonempty → PrimeFixedMap M ρ p H,
      ∀ H : Subgroup G, IsMinimalOrbitType M H → PrimeFixedMap M ρ p H] :=
  theorem_5_8 hρ hG hM hc (fun H _ h => orientable_fixedSet hG hM hp r (hc H) h) r

end KushkuleyBalanov
