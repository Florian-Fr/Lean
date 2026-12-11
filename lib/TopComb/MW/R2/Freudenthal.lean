module

public import TopComb.MW.R2.Basic
public import TopComb.Homotopy.Freudenthal.ProductOnto

@[expose] public section

/-!
# Bridge: `FrInjProdStmt` and `FrOntoProdStmt` from the homotopy library

The two Freudenthal interfaces for the `r = 2` local theorems (desuspension in local disjunction,
surjectivity in local realization) are the theorems `TopComb.FrProd.frInjProd` and
`TopComb.FrProd.frOntoProd` of the homotopy library
(`lib/TopComb/Homotopy/Freudenthal/Product.lean`, `ProductOnto.lean`), whose statements are those of
`TopComb.MW.R2.FrInjProdStmt` and `TopComb.MW.R2.FrOntoProdStmt` in the vocabulary of that library
(`TopComb.Cube`, `TopComb.FrProd.prodMap`, `TopComb.FrProd.AgreeAlong` are definitionally
`TopComb.MW.R2.Cube`, `TopComb.MW.R2.prodMap`, `TopComb.MW.R2.AgreeAlong`).

* `TopComb.MW.R2.frInjProdStmt : FrInjProdStmt` (unconditional);
* `TopComb.MW.R2.frOntoProdStmt : FrOntoProdStmt` (unconditional; it uses
  `TopComb.Slab.relUpgradeStmt`).
-/

namespace TopComb.MW.R2

/-- **`FrInjProdStmt` holds** (Freudenthal injectivity for the product suspension). -/
theorem frInjProdStmt : FrInjProdStmt := fun p q c hc hq h hcont hne hE =>
  FrProd.frInjProd p q c hc hq h hcont hne hE

/-- **`FrOntoProdStmt` holds** (Freudenthal surjectivity for the product suspension, with the
relative realization on the slab). -/
theorem frOntoProdStmt : FrOntoProdStmt := fun p q c hc hq h hcont hmaps Θ hΘc hΘm hΘe =>
  FrProd.frOntoProd p q c hc hq h hcont hmaps Θ hΘc hΘm hΘe

end TopComb.MW.R2
