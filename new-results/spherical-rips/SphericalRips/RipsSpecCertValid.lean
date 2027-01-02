import SphericalRips.RipsSpecCertSound

/-!
# Validity of the five programs of Appendix A

The table of Appendix A is checked against the graphs: every ring path runs through tight
neighbours of the apex joined by graph edges, every reflection `(i; j, k; l)` uses the four graph
edges `ij, ik, lj, lk` of already placed points `j, k, l`, and all vertices are placed.
-/

namespace SphericalRips.Ival

theorem prog0_valid : prog0.Valid := by decide
theorem prog1_valid : prog1.Valid := by decide
theorem prog2_valid : prog2.Valid := by decide
theorem prog3_valid : prog3.Valid := by decide
theorem prog4_valid : prog4.Valid := by decide

/-- Cert notation: a leaf excluded by the pair `(i, j)` (not an edge). -/
def Lf (i j : ℕ) : Cert := .leaf (some (i, j, false))
/-- A leaf excluded by the edge `(i, j)`. -/
def Le (i j : ℕ) : Cert := .leaf (some (i, j, true))
/-- A leaf whose evaluation is empty. -/
def Ln : Cert := .leaf none
/-- A bisected box. -/
def Bn (l r : Cert) : Cert := .node l r

end SphericalRips.Ival
