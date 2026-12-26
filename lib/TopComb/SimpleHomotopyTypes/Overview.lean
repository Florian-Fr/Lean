module

public import TopComb.SimpleHomotopyTypes.SimplyConnected

/-!
# Simple homotopy types of simply connected complexes: overview

Two finite simplicial complexes have the same simple homotopy type
(`TopComb.SameSimpleHomotopyType`) if they are joined by a sequence of isomorphisms, elementary
collapses and elementary expansions. All statements are in the namespace `TopComb.SimpleHomotopy`.

* `sameSimpleHomotopyType_iff_nonempty_homotopyEquiv`: **Whitehead's theorem.** Two finite simply
  connected complexes have the same simple homotopy type if and only if their polyhedra are homotopy
  equivalent. `formalDeformation_iff_nonempty_homotopyEquiv` is the version for complexes on the
  same infinite vertex type, and `contractibleSpace_iff_formalDeformation` says that the finite
  contractible complexes are those that can be transformed into a point.
* `isSimple_of_isEquiv`: every homotopy equivalence between the polyhedra of finite simply connected
  complexes is homotopic to a composition of inclusions given by collapses, their homotopy inverses,
  and isomorphisms.

## The proof

1. `Cls X Y` is the set of homotopy classes of maps, and `IsSimple K L φ` says that the class
   `φ : |K| → |L|` is a composition as above. The mapping cylinder `cyl f S K` of a simplicial map
   collapses to its base (`collapsesTo_cyl_base`).
2. `Att T K ψ L j`: the complex `L` with the class `j : |K| → |L|` arises by attaching a cone over
   the finite complex `T` to `K` along the homotopy class `ψ`. This is well defined up to simple
   classes (`exists_att`, `Att.simpleUnder`), and two cones can be attached in either order
   (`Att.comm`). For the boundary `T = Sph m` of the `m`-dimensional simplex it is the attachment of
   an `m`-cell (`att_simplex`, `Att.exists_simplex`).
3. Maps to `|L|` and to `|K|` are compared by `Att.exists_lift` and `Att.isNull_of_isNull` in small
   dimensions, and by `Att.exists_eq_zsmul` for the sphere to which the cell is attached; this uses
   the theorem of Hurewicz. The orientation of a cell does not matter (`Att.neg`).
4. `exists_twist`: for a trivially attached cell, the sphere that it creates can be changed by any
   class of maps of this sphere to `|K|`.
5. `Built Z K q l`: the class `q : |K| → |Z|` arises by attaching cells of the dimensions in the
   list `l`. The cells can be sorted (`Built.toHead`), and cells of the same dimension can be added
   to each other (`Built.exists_rearrangement`).
6. If `q` is a homotopy equivalence of simply connected polyhedra, cells of dimension at most one
   are replaced by cells of dimension two larger (`Built.trade`), and the other cells are removed
   in pairs (`Built.cancel`). Hence `q` is simple (`Built.isSimple`).

## References

* J. H. C. Whitehead, *Simplicial spaces, nuclei and m-groups*, 1939.
* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/
