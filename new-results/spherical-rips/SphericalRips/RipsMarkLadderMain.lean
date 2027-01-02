import SphericalRips.RipsMarkLadderIdent
import SphericalRips.RipsMarkRelMain

/-!
# The marked ladders from the marked lifts

Manuscript, Section `sec:marked` (Theorem `thm:marked`). The marked lifts `Λ_p = MarkRel.lam5`,
`MarkRel.lam7`, `MarkRel.lam9` (`[g, μ] ↦ g L_{a_p}(μ)`, with isomorphisms on relative homology
`MarkRel.isIso_lam5`, `MarkRel.isIso_lam7`, `MarkRel.isIso_lam9`) are the maps of pairs of the
marked ladders (`markedLadder`), together with the homotopy of the tetrahedral square at `p = 5`
(`TetraSquare`, proved in `RipsMarkLadderTetGeo`). Consequences: `S2WIdent`, `S2WIdentFive` and
`TetraGeneratesSeven`.
-/

noncomputable section

open CategoryTheory Topology Real

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.MarkLift SphericalRips.S2Hom

theorem key_lamOf {p : ℕ} {α' : ℝ} {Camb : Finset (Eu 3) → Prop} [RotInv 3 Camb]
    (hD : LiftData p (-cos (uP p)) α' (aP p) (aP p) (fun _ => True) Camb) (g : SO3)
    (t : MarkRel.Tp p) : (MarkRel.lamOf hD (Bun.mk g t)).key = liftKeyRot (aP p) g t.key := by
  rw [MarkRel.lamOf_mk, key_rotB, key_liftB]; rfl

theorem lam5_mapsTo' : Set.MapsTo MarkRel.lam5 (M0P 5) B0Five := MarkRel.lam5_mapsTo

theorem lam7_mapsTo' : Set.MapsTo MarkRel.lam7 (M0P 7) B0Seven := MarkRel.lam7_mapsTo

theorem lam9_mapsTo' : Set.MapsTo MarkRel.lam9 (M0P 9) B0Nine := MarkRel.lam9_mapsTo

/-- **The tetrahedral square at `p = 5`**: `Λ₅ ∘ a ≃ q ∘ forget` as maps `A → B⁰₅` (the lifts of
the regular triangle at the parameters `a ∈ [1/3, a₅]`, then a rotation about the pole, join the
two maps; at `a = 1/3` the lift of the regular triangle is a regular tetrahedron with a vertex at
the pole). -/
def TetraSquare : Prop :=
  ((resMap MarkRel.lam5 lam5_mapsTo').comp aFive).Homotopic (qFive.comp forgetApex)

/-- **The marked ladders**, from the marked lifts of `MarkRel` and the tetrahedral square. -/
def markedLadder (h : TetraSquare) : MarkedLadder where
  lam5 := MarkRel.lam5
  key5 := key_lamOf _
  mapsTo5 := lam5_mapsTo'
  rel5 k := MarkRel.isIso_lam5 Rz k
  sq5 := h
  lam7 := MarkRel.lam7
  key7 := key_lamOf _
  mapsTo7 := lam7_mapsTo'
  rel7 k := MarkRel.isIso_lam7 Rz k
  lam9 := MarkRel.lam9
  key9 := key_lamOf _
  mapsTo9 := lam9_mapsTo'
  rel9 k := MarkRel.isIso_lam9 Rz k

/-- **The homology form of `thm:marked`** (`S2WIdent`), given the tetrahedral square. -/
theorem s2WIdent_of (h : TetraSquare) : S2WIdent := (markedLadder h).s2WIdent

/-- **`S2WIdentFive`**, given the tetrahedral square. -/
theorem s2WIdentFive_of (h : TetraSquare) : S2WIdentFive := (markedLadder h).s2WIdentFive

/-- **`TetraGeneratesSeven`**, given the tetrahedral square. -/
theorem tetraGeneratesSeven_of (h : TetraSquare) : TetraGeneratesSeven :=
  (markedLadder h).tetraGeneratesSeven

end SphericalRips.MarkLadder
