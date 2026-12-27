module

public import TopComb.ConfigurationCohomology.Equivariance
public import TopComb.ElementaryAbelianIndex.InducedModules

/-!
# The cohomology of configuration spaces as a properly induced representation

Let a finite `p`-group `G` act transitively on a set `ι` with `p ^ k` elements, and let `V` be a
real vector space of dimension `d ≥ 2`. In the degrees `i` with
`0 < i < (d - 1) (p ^ k - p ^ (k - 1))` the representation of `G` on `Hⁱ(F(V, ι); R)` is a direct
sum of submodules that are permuted by `G` without a fixed summand, that is, a sum of
representations induced from proper subgroups.

## Main results

* `isProperlyInduced_permuteRep`

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Sections 3 and 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

/-- **The cohomology of the configuration space is induced from proper subgroups in low degrees**:
the representation of a transitive finite `p`-group on `p ^ k` points on `Hⁱ(F(V, ι); R)` is
properly induced for `0 < i < (d - 1) (p ^ k - p ^ (k - 1))`. For `k = 1` these are the positive
degrees below the top degree `(d - 1) (p - 1)`. -/
theorem isProperlyInduced_permuteRep (R : Type) [CommRing R] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type} [Finite ι] {G : Type} [Group G] [MulAction G ι] {d : ℕ} [Finite G]
    {p k : ℕ} [Fact p.Prime] (hG : IsPGroup p G) [MulAction.IsPretransitive G ι]
    (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {i : ℕ} (hi : 0 < i)
    (hi' : i < (d - 1) * (p ^ k - p ^ (k - 1))) :
    IsProperlyInduced ((permuteRep R V ι i).comp (MulAction.toPermHom G ι)) := by
  obtain ⟨I, _, _, _, N, h, hN, hf⟩ :=
    exists_isInternal_permuted_summands R hG hι hd hV hi hi'
  exact IsProperlyInduced.of_isInternal h hN hf

end TopComb.ConfigurationCohomology
