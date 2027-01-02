import SphericalRips.RipsCircBunAttFib
import SphericalRips.RipsCircRight
import SphericalRips.RipsModelDeg5Ident

/-!
# The triangle degree of the pentagonal model

Manuscript, proof of Proposition `prop:Wpmodels` (`p = 5`). The fibre of the pentagonal model
is `T₅ = C_5(u₅)`, the circle law space at the bound `u₅` with five labels
(`SphericalRips.CircLaw.wModelData_circ`). Its bundle `SO(3) ×_K T₅` is obtained from the image
of `SO(3) ×_K C^{(5)}_5(u₅)` by attaching `SO(3) ×_{C₅} (P°₅, ∂P°₅)`
(`SphericalRips.CircBunAtt.isAttachment_circ`); the orbit of the triangle law in
`C^{(5)}_5(u₅)` is a homotopy equivalence `K/C₃ → C^{(5)}_5(u₅)`
(`SphericalRips.CircLaw.orbit_five_hequiv`), and `|C₅| = 5` is odd. Hence the triangle map
`A → M₅` has degree `≡ 2 (mod 4)` on `H₃`
(`SphericalRips.ModelDeg5.triangleDegree_of_attach`):

* `triangleDegree_five`: `SphericalRips.S2Hom.TriangleDegree` for the pentagonal model data
  `wModelData_circ 5`, with five labels.
-/

noncomputable section

open Topology Real CategoryTheory

namespace SphericalRips.CircBunAtt

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.AttHom
  SphericalRips.MarkLift
open SphericalRips.ModelHom (K SO3 Bun C3 orbitC3 hs)

/-- The triangle law at the bound `ζ₁ = u₃`, five labels. -/
abbrev triThree : BLaw 2 5 (-cos (uP 3)) fun _ => True :=
  triBase (N := 5) (by norm_num) (half_le_neg_cos_uP (p := 3) le_rfl)

/-- **The triangle law of `C^{(5)}_5(u₅)`**. -/
def triFive : BLaw 2 5 (-cos (uP 5)) (NoPairCov 5) := circIncl (p := 5) le_rfl 5 triThree

theorem triFive_fixed (c : K) (hc : c ∈ C3) : c • triFive = triFive := by
  rw [triFive, ← circIncl_kSmul, triBase_fixed _ _ hc]

theorem orbitC3_triFive_mk (k : K) :
    orbitC3 triFive triFive_fixed (QuotientGroup.mk k) = k • triFive := rfl

theorem orbitC3_triFive :
    orbitC3 triFive triFive_fixed = (circIncl (p := 5) le_rfl 5).comp
      (triIncl (N := 5) (by norm_num) (half_le_neg_cos_uP (p := 3) le_rfl)) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [orbitC3_triFive_mk, ContinuousMap.comp_apply, orbit_five_mk]
    rfl

/-- The orbit map of the triangle law is an isomorphism on homology. -/
theorem isIso_hs_orbitC3_triFive (q : ℕ) :
    IsIso (hs (TopCat.ofHom (orbitC3 triFive triFive_fixed)) q) := by
  obtain ⟨e, he⟩ := orbit_five_hequiv (N := 5) (by norm_num)
    (half_le_neg_cos_uP (p := 3) le_rfl)
  rw [orbitC3_triFive, ← he, ← ModelHom.hsIsoOfHEq_hom]
  infer_instance

/-- The forgetful map sends the triangle law to the triangle law of `T₅`. -/
theorem forgetC_triFive :
    forgetC triFive = (wModelData_circ 5 (by decide) le_rfl 5 le_rfl).t₀ := by
  rw [triFive, forgetC_circIncl]
  exact congrFun (congrArg DFunLike.coe (mono_comp_triIncl (N := 5) (by norm_num)
    (half_le_neg_cos_uP (p := 3) le_rfl) _)) (QuotientGroup.mk 1)

theorem finrank_plane_five : Module.finrank ℝ (plane (polyM 5)) = 2 :=
  finrank_plane_polyM (by decide) le_rfl

/-- **The triangle degree of the pentagonal model** (proof of Proposition `prop:Wpmodels`,
`p = 5`): the triangle map `A → M₅ = SO(3) ×_K T₅` has degree `≡ 2 (mod 4)` on `H₃`. -/
theorem triangleDegree_five :
    S2Hom.TriangleDegree (wModelData_circ 5 (by decide) le_rfl 5 le_rfl) := by
  have hc := cAdm_noPairCov (N := 5) (bandParam_circ (p := 5) (by norm_num)) 5
  exact ModelDeg5.triangleDegree_of_attach (wModelData_circ 5 (by decide) le_rfl 5 le_rfl)
    forgetC_kSmul_circ
    (isClosedEmbedding_forgetC (bandParam_circ (by norm_num)) hc.cClosed).isEmbedding
    triFive_fixed (fun q _ => isIso_hs_orbitC3_triFive q) forgetC_triFive finrank_plane_five
    (isDiskGauge_pGauge _ (hasIntPt_polyM (p := 5) (by decide) (by norm_num))) (cGrp 5)
    (odd_card_cGrp 5 (by decide)) (cRep 5) (cRep_gauge 5)
    (isAttachment_circ (p := 5) (by decide) (by norm_num))

end SphericalRips.CircBunAtt
