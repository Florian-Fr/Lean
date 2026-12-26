module

public import TopComb.BorsukUlamForms.GluedBalls
public import TopComb.BorsukUlamForms.Hex
public import TopComb.BorsukUlamForms.LovaszFunctor
public import TopComb.BorsukUlamForms.LovaszSphere
public import TopComb.BorsukUlamForms.MatroidSperner
public import TopComb.BorsukUlamForms.PartitionKneser

/-!
# Combinatorial forms of the theorems of Brouwer and Borsuk: overview

The theorems of Brouwer and Borsuk are in `TopComb.BorsukUlam` and `TopComb.BorsukUlamBrouwer`, and
their forms for posets, colorings and maps of finite order in `TopComb.FixedPointTheorems.Overview`.
The modules of this folder contain statements in which these theorems are combined with matroids,
games, graphs and families of sets.

## Balls with a common boundary (`GluedBalls`)

* `TopComb.BorsukUlamForms.GluedBalls`: the union of copies of the unit ball along the boundary;
  `GluedBalls.joinHomeomorph`: it is the join of the set of the copies with the sphere;
  `GluedBalls.isConnBelow`: its connectivity.
* `GluedBalls.shift`: the extension of a map of the boundary sphere that permutes the balls
  cyclically; `GluedBalls.exists_forall_iterate_shift_eq`: **the theorem of Bárány, Shlosman and
  Szűcs**.
* `GluedBalls.sphereHomeomorph`: two balls form a sphere with the antipodal map.

## Sperner's lemma in a matroid (`MatroidSperner`)

* `TopComb.BorsukUlamForms.exists_ne_isBase_of_chartedSpace`: **the theorem of Lovász** for
  triangulated manifolds with vertices in a matroid.

## The game of Hex (`Hex`)

* `TopComb.BorsukUlamForms.hex_iff_brouwer`: **the theorem of Gale**: Brouwer's theorem for the ball
  of dimension `d` and the theorem that the game of Hex for `d` players has no draw are equivalent.

## The functor of Walker (`LovaszFunctor`, `LovaszSphere`)

* `TopComb.BorsukUlamForms.lovaszFunctor`: the functor from finite graphs to spaces with a free
  involution and homotopy classes of equivariant maps.
* `TopComb.BorsukUlamForms.sphereHomeomorph`: the complete graph with `k + 1` vertices gives the
  sphere `Sᵏ⁻¹` with the antipodal map.

## Families of sets with bounded multiplicities (`PartitionKneser`)

* `TopComb.PartitionKneser.exists_monochromatic_card_le`,
  `TopComb.PartitionKneser.exists_monochromatic_jwise`: monochromatic families of `k`-sets in which
  every element is in few sets, after K. S. Sarkaria and arXiv:1712.03456.
-/
