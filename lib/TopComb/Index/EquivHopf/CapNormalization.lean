module

public import TopComb.Index.EquivHopf.CupOrientation
public import TopComb.Index.EquivHopf.TriadPairing
public import TopComb.Index.EquivHopf.ProductCap

/-!
# Local cap products for the normal-first convention

The local dual orientation detects the full local homology class. Pair the
projected cap with that dual on the base, and apply the relative Kronecker
formula on the triad of the two complementary coordinate subspaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti

namespace TopComb.EquivHopf

variable {N E F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace (F × E) (F × N)]

omit [T2Space N] in
/-- An integral local homology class is determined by evaluation against a class
dual to a local generator. -/
theorem eq_orientation_of_kronecker_one {n : ℕ} {x : N} (o : LocalOrientation N x n)
    (a : PointClass x n) (ha : (pointPair x).singularKronecker ℤ n a o.val = 1)
    (z : ((pointPair x).singularHomology intCoeff n : ModuleCat ℤ))
    (hz : (pointPair x).singularKronecker ℤ n a z = 1) : z = o.val := by
  obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).mp o.property z
  rw [← hc, map_zsmul, ha] at hz
  have he : c = 1 := by
    simpa using congrArg ULift.down hz
  rw [← hc, he, one_zsmul]

/-- Capping the local orientation in a product with the normal generator and
projecting recovers the local orientation of the base, with positive sign. -/
theorem pointCapProj_orientation
    (s : HomologicalOrientation F F (finrank ℝ F))
    (o : HomologicalOrientation N E (finrank ℝ E))
    (w : HomologicalOrientation (F × N) (F × E) (finrank ℝ (F × E)))
    (x : N) (hc : CupOriented Module.finrank_prod.symm (s 0) (o x) (w (0, x))) :
    pointCapProj Module.finrank_prod.symm x
      ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) (w (0, x)).val =
      (o x).val := by
  let a := (s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)
  let b := (o x).cohomologyClass (chartAt E x) (mem_chart_source E x)
  have ha : (pointPair (0 : F)).singularKronecker ℤ _ a (s 0).val = 1 :=
    (s 0).kronecker_cohomologyClass _ _
  have hb : (pointPair x).singularKronecker ℤ _ b (o x).val = 1 :=
    (o x).kronecker_cohomologyClass _ _
  apply eq_orientation_of_kronecker_one (o x) b hb
  exact (triadCap_pointCup (productCapExcisive isClosed_singleton)
    Module.finrank_prod.symm a b (w (0, x)).val).trans (hc a b ha hb)

end TopComb.EquivHopf
