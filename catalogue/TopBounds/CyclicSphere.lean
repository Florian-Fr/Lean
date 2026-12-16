module

public import TopBounds.Attr
public import TopComb.Index.CyclicSphere

@[expose] public section

/-!
# Spheres with a free cyclic action

The unit sphere `S(ℂ^{m+1}) = S^{2m+1}` with the free action of `ℤ/p` in which the generator acts
by `e^{2πi a_j/p}` on the `j`-th coordinate, for units `a_j` of `ℤ/p`
(`TopComb.CyclicSphere.diagSphere p a`); every free linear action of `ℤ/p` on `S(ℂ^{m+1})` has
this form in a unitary basis (not formalized). The scalar action `k • z = e^{2πik/p} z` is
`TopComb.CyclicSphere.S (m + 1)`.

* `sphere-cyclic.zp.gindex`: `ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1` (Dold's `G`-index,
  `TopComb.GIndex.gIndex`). The lower bound is Dold's theorem, since `S^{2m+1}` is
  `2m`-connected; the upper bound is an explicit `ℤ/p`-map to `E_{2m+1}(ℤ/p)`, which sends the
  real and the imaginary direction of the `j`-th coordinate to the levels `2j` and `2j + 1` of the
  join, through a `ℤ/p`-equivariant triangulation of the circle with `2p` vertices.
-/

namespace TopBounds.CyclicSphere

open TopComb TopComb.CyclicSphere

/-- **`ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1`** for a free diagonal action of `ℤ/p`, `p ≥ 2`, on the
unit sphere of `ℂ^{m+1}`. -/
@[topbounds "sphere-cyclic.zp.gindex"]
theorem gIndex_eq (p : ℕ) [NeZero p] [Fact (1 < p)] (m : ℕ) (a : Fin (m + 1) → (ZMod p)ˣ) :
    GIndex.gIndex (Multiplicative (ZMod p)) (diagSphere p a) = (2 * m + 1 : ℕ) :=
  gIndex_sphereW p a

/-- **`ind_{ℤ/p} S(ℂ^{m+1}) = 2m + 1`** for the scalar action `k • z = e^{2πik/p} z`. -/
@[topbounds "sphere-cyclic.zp.gindex"]
theorem gIndex_eq_scalar (p : ℕ) [NeZero p] [Fact (1 < p)] (m : ℕ) :
    GIndex.gIndex (Multiplicative (ZMod p)) (S (m + 1)) = (2 * m + 1 : ℕ) :=
  gIndex_sphere p m

end TopBounds.CyclicSphere
