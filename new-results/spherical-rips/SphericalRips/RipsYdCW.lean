import SphericalRips.RipsYdCWPush
import SphericalRips.RipsYdCWBundle
import SphericalRips.RipsAttachCrit

/-!
# The space `Y_d` has the homotopy type of a CW complex

For `d = k + 2` with `k ≥ 1`, the space `Y_d = Q_d ∪_f D_*` of the second homotopy type is obtained
by attaching the pentagonal disk bundle `D_* = SO(d) ×_{G⁺} P_*` to the space `Q_d` of recovered
simplices along the map `f = R⁰ ∘ law : S_* → Q_d` of its boundary circle bundle
(`SphericalRips.Attach.Yd`, Lemma `lem:attach` of the manuscript). This file shows that `Y_d` has
the homotopy type of a CW complex (`SphericalRips.Attach.cwType_Yd`, an instance).

* `S_*` has the homotopy type of a finite CW complex: it is homeomorphic to the orbit space of a
  free smooth action of the finite group `G⁺` on the compact manifold `SO(d) × S¹`
  (`SphericalRips.YdCW.finiteCWType_attSphere`).
* `D_*` has the homotopy type of a finite CW complex: it deforms onto its zero section
  `SO(d)/G⁺`, a compact manifold (`SphericalRips.YdCW.finiteCWType_attDisk`).
* `Q_d ≅ SO(d)/A_{d+1}` has the homotopy type of a finite CW complex
  (`TopComb.CriticalSphere.finiteCWType_simplexRotationQuotient`).
* `S_* ⊂ D_*` is a closed cofibration (`SphericalRips.Attach.hasHomotopyExtensionProperty_sStar`),
  and a pushout along a cofibration of spaces of CW type, the cofibration having a finite CW model,
  has CW type (`SphericalRips.YdCW.cwType_of_isPushout`).
-/

noncomputable section

open CategoryTheory Topology Set TauCeti
open TopComb.Rips.Plateau (SimplexSpace)

namespace SphericalRips.Attach

variable {k : ℕ}

/-- **The boundary circle bundle `S_*` has the homotopy type of a finite CW complex.** -/
theorem finiteCWType_sStarCrit : FiniteCWType (SStarCrit k) := by
  have : Finite (attGrp (critM k)) := finite_attGrp_critM k
  exact YdCW.finiteCWType_attSphere (attGrp (critM k)) (pGauge_pRep (critData k).inj)
    (isDiskGauge_pGauge (critData k).inj (critData k).intPt) (r := 1) (finrank_plane_critM k)

/-- **The pentagonal disk bundle `D_*` has the homotopy type of a finite CW complex.** -/
theorem finiteCWType_dStarCrit : FiniteCWType (DStarCrit k) := by
  have : Finite (attGrp (critM k)) := finite_attGrp_critM k
  exact YdCW.finiteCWType_attDisk (attGrp (critM k)) (pRep (critData k).inj)
    (pGauge_pRep (critData k).inj) (isDiskGauge_pGauge (critData k).inj (critData k).intPt)

/-- **The space `Q_d` of recovered simplices has the homotopy type of a finite CW complex.** -/
theorem finiteCWType_simplexSpace : FiniteCWType (SimplexSpace (k + 1)) := by
  have := TopComb.CriticalSphere.finiteCWType_simplexRotationQuotient (k + 1)
  exact (eQd k).finiteCWType

/-- **`Y_d = Q_d ∪_f D_*` has the homotopy type of a CW complex** (`d = k + 2`, `k ≥ 1`). -/
instance cwType_Yd (hk : 1 ≤ k) : CWType (Yd hk) := by
  have : FiniteCWType (TopCat.of (SStarCrit k)) := finiteCWType_sStarCrit
  have : CWType (TopCat.of (DStarCrit k)) := finiteCWType_dStarCrit.toCWType
  have : CWType (TopCat.of (SimplexSpace (k + 1))) := finiteCWType_simplexSpace.toCWType
  have hr : range ⇑(ConcreteCategory.hom (TopCat.ofHom (sIncl (SStarCrit k)))) = SStarCrit k :=
    Subtype.range_coe
  refine YdCW.cwType_of_isPushout (isPushout_Yd hk) IsEmbedding.subtypeVal ?_
  rw [hr]
  exact hasHomotopyExtensionProperty_sStar (critData k).inj (critData k).intPt

end SphericalRips.Attach
