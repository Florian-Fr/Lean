import SphericalRips.RipsConnMain
import SphericalRips.RipsTorusLoop
import SphericalRips.RipsAttachCrit
import TauCeti.Topology.Category.TopCat.DisjointOpens

/-!
# Connectivity for the space `Y_d = Q_d ∪_f D_*` (`thm:main-conn`, `cor:ABV`)

This module specializes `thm:main-conn` and `cor:ABV` (module `RipsConnMain`) to the space
`Y_d = Q_d ∪_f D_*` of the manuscript (`SphericalRips.Attach.Yd`, `d = k + 2`, `n = k + 1`).

* Point-set topology of `Y_d`: it is compact (`compactSpace_Yd`), Hausdorff (`t2Space_Yd`:
  `D_*` is compact Hausdorff, and `S_* ⊂ D_*` has the homotopy extension property, so the
  attaching space is Hausdorff), nonempty and path-connected.
* `YdPentagonLoop k hk`: the pentagon loop of `lem:monodromy` for `Y_d` (a loop in the boundary
  of the fibre of `D_*` over `1` whose image under `f` in `Q_d` lifts to a path of frames with
  three-cycle frame monodromy; `SphericalRips.Mono.PentagonLoop`).
* `YdApexData L`: the data of the apex rotation used for `d = 5, 6` in `prop:Yhom` (an element of
  `G⁺` fixing `P_*` pointwise that permutes three apices cyclically, a path to it from `1`,
  orthogonal equivariance of `f`, and the apex relabelling of the starting frame of `L`).
* `PentagonFrameData k hk`: a pentagon loop, and apex data when `d = 5, 6`.
* `secondModelHomology_Yd_of`: **`prop:Yhom` for `Y_d`, `d = 4` and `d ≥ 7`**, with no further
  input: `Y_d` is compact, Hausdorff and path-connected, `H₁(Y_d) = 0`, `H₂(Y_d) ≅ ℤ/2`.
* `secondModelHomology_Yd`: **`prop:Yhom` for `Y_d`** from `PentagonFrameData`: `H₁(Y_d) = 0`,
  `H₂(Y₃) ≅ ℤ`, and `H₂(Y_d) ≅ ℤ/2` for `d ≥ 4`; with the orientation character of `G⁺` on the
  pentagon (`det_pRep_pos_one`, `exists_det_pRep_neg`).
* `main_conn_Yd`: **Theorem `thm:main-conn`** for `n = k + 1 ≥ 2`, given
  `RightOfRStar (k + 1) (Yd hk)` (the homotopy equivalence `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the
  right of `r*_n`, `thm:second`) and `PentagonFrameData k hk`.
  `main_conn_Yd_of`: the same for `n = 3` and `n ≥ 6` from `RightOfRStar` alone.
* `cor_ABV_Yd`, `not_abvConjecture_Yd`, `not_abvConjecture_three`: **Corollary `cor:ABV`** for
  `n = 3` or `n ≥ 6`, from `RightOfRStar (k + 1) (Yd hk)` alone: the conjecture of Adams, Bush and
  Virk is false.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopComb TopComb.CriticalSphere
open TopComb.CriticalSphere.RegularFrame SphericalRips.Attach SphericalRips.AttHom
open SphericalRips.Mono

namespace SphericalRips.Conn

variable {k : ℕ}

/-! ### Point-set topology of `Y_d` -/

/-- The pentagon `P_*` is compact. -/
theorem isCompact_diskSet_pGauge (k : ℕ) : IsCompact (diskSet (pGauge (critM_injective k))) := by
  have h : diskSet (pGauge (critM_injective k)) = pBody (critM_injective k) :=
    diskSet_gauge (convex_pBody _) (pBody_mem_nhds _ (critM_hasIntPt k)) (isClosed_pBody _)
  have : ProperSpace (plane (critM k)) := FiniteDimensional.proper_real _
  rw [h]
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_pBody _) (isBounded_pBody _)

instance (k : ℕ) : Finite (attGrp (critM k)) := finite_attGrp_critM k

instance (k : ℕ) : CompactSpace (Disk (pGauge (critM_injective k))) :=
  isCompact_iff_compactSpace.mp (isCompact_diskSet_pGauge k)

instance (k : ℕ) : CompactSpace (DStarCrit k) := by
  have : CompactSpace (AttTot (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)) :=
    inferInstanceAs (CompactSpace (SOg (k + 2) × Disk (pGauge (critM_injective k))))
  exact inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel (attGrp (critM k))
    (AttTot (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)))))

/-- `D_* = SO(d) ×_{G⁺} P_*` is Hausdorff. -/
instance (k : ℕ) : T2Space (DStarCrit k) := by
  have : CompactSpace (AttTot (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)) :=
    inferInstanceAs (CompactSpace (SOg (k + 2) × Disk (pGauge (critM_injective k))))
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space
    (Γ := attGrp (critM k))
    (T := AttTot (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _))

variable (hk : 1 ≤ k)

/-- **`Y_d` is compact.** -/
instance compactSpace_Yd : CompactSpace (Yd hk) :=
  inferInstanceAs (CompactSpace (Quotient (attSetoid (SStarCrit k) (fCrit hk))))

/-- **`Y_d` is Hausdorff**: it is obtained from the Hausdorff space `Q_d` by attaching the compact
Hausdorff space `D_*` along the closed subspace `S_*`, which has the homotopy extension property
(`TauCeti.TopCat.t2Space_of_isPushout`). -/
instance t2Space_Yd : T2Space (Yd hk) := by
  have hR : Set.range (TopCat.ofHom (sIncl (SStarCrit k))).hom = SStarCrit k :=
    Subtype.range_coe
  refine TauCeti.TopCat.t2Space_of_isPushout (isPushout_Yd hk).flip
    (TauCeti.TopCat.extendsDisjointOpens_of_hasHomotopyExtensionProperty _
      Topology.IsInducing.subtypeVal ?_) ?_
  · rw [hR]
    exact hasHomotopyExtensionProperty_sStar (critM_injective k) (critM_hasIntPt k)
  · rw [hR]
    exact isClosed_sStar _ (critData k).intPt

/-- The attaching data of `Y_d`, in the form of `SphericalRips.AttHom.IsAttachment`. -/
theorem isAttachment_Yd' :
    IsAttachment (attSphere (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _))
      (Y := TopCat.of (Yd hk)) (Set.range (attIn (SStarCrit k) (fCrit hk)))
      (TopCat.ofHom (attDk (SStarCrit k) (fCrit hk))) :=
  isAttachment_Yd hk

theorem finrank_plane_eq (k : ℕ) : 1 + 1 = Module.finrank ℝ (plane (critM k)) := by
  rw [finrank_plane_critM]

instance (k : ℕ) : Nontrivial (plane (critM k)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_plane_critM]; norm_num)

instance : Nonempty (Yd hk) :=
  ⟨attIn (SStarCrit k) (fCrit hk) ((eQd k).symm (QuotientGroup.mk 1))⟩

/-- **`Y_d` is path-connected.** -/
instance pathConnectedSpace_Yd : PathConnectedSpace (Yd hk) := by
  have : PathConnectedSpace (Set.range (attIn (SStarCrit k) (fCrit hk))) :=
    (eQY hk).symm.surjective.pathConnectedSpace (eQY hk).symm.continuous
  exact pathConnectedSpace_attach (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)
    (isDiskGauge_pGauge _ (critM_hasIntPt k)) (isAttachment_Yd' hk)

/-! ### The pentagon loop and the apex data -/

/-- **The pentagon loop of `Y_d`** (`lem:monodromy`): a loop in the boundary of the fibre of `D_*`
over `1` whose image under the attaching map `f` in `Q_d` lifts to a path of ordered positively
oriented frames with three-cycle frame monodromy. -/
abbrev YdPentagonLoop (k : ℕ) (hk : 1 ≤ k) : Type :=
  PentagonLoop (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)
    (Y := TopCat.of (Yd hk)) (Φ := TopCat.ofHom (attDk (SStarCrit k) (fCrit hk)))
    (isAttachment_Yd hk) (eQY hk)

/-- **The apex data of `Y_d`** (proof of `prop:Yhom` for `d = 5, 6`): an element `rot ∈ G⁺`
fixing the pentagon `P_*` pointwise, a path of rotations from `1` to `rot`, orthogonal
equivariance of the attaching map `f`, and a three-cycle `apexMono` (of apex labels), disjoint
from the frame monodromy of the pentagon loop `L`, by which `rot` relabels the starting frame
of `L`. -/
structure YdApexData (L : YdPentagonLoop k hk) where
  /-- The apex rotation, an element of `G⁺`. -/
  rot : attGrp (critM k)
  rot_fix : ∀ v, pRep (critM_injective k) rot v = v
  /-- A path of rotations from `1` to `rot`. -/
  rotPath : Path (1 : Rotation (k + 1)) (rot : Rotation (k + 1))
  equivariant : ∀ (g h : Rotation (k + 1)) (v : sphereIn (pGauge (critM_injective k))),
    eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)
        (isAttachment_Yd' hk) (g * h, v)) =
      g • eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
        (pGauge_pRep _) (isAttachment_Yd' hk) (h, v))
  /-- The relabelling of the frame by `rot`. -/
  apexMono : alternatingGroup (Vertices (k + 1))
  apexMono_isThreeCycle : (apexMono : Equiv.Perm (Vertices (k + 1))).IsThreeCycle
  disjoint : (apexMono : Equiv.Perm (Vertices (k + 1))).Disjoint L.mono
  apex : (rot : Rotation (k + 1)) * L.frame 0 = L.frame 0 * alternatingRotation (k + 1) apexMono

/-- **The frame data of `Y_d`**: the pentagon loop of `lem:monodromy`, and, for `d = 5, 6`
(`k = 3, 4`), the apex data. -/
structure PentagonFrameData (k : ℕ) (hk : 1 ≤ k) where
  loop : YdPentagonLoop k hk
  apexData : k = 3 ∨ k = 4 → YdApexData hk loop

/-! ### `prop:Yhom` for `Y_d` -/

/-- `H₁(Y_d) = 0` for `d ≥ 4`, since `H₁(Q_d) = 0`. -/
theorem isZero_Yd_one_of_two_le (hk2 : 2 ≤ k) : IsZero (Hz (Yd hk) 1) :=
  isZero_attach_one_of_four_le (attGrp (critM k)) (pRep (critM_injective k))
    (pGauge_pRep _) (isDiskGauge_pGauge _ (critM_hasIntPt k)) (isAttachment_Yd' hk)
    (finrank_plane_eq k) (eQY hk) (by omega)

/-- `H₁(Y_d) = 0`. -/
theorem isZero_Yd_one (D : PentagonFrameData k hk) : IsZero (Hz (Yd hk) 1) := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact isZero_attach_one_of_pentagonLoop (isDiskGauge_pGauge _ (critM_hasIntPt 1))
      (finrank_plane_eq 1) D.loop
  · exact isZero_Yd_one_of_two_le hk hk2

/-- `H₂(Y_d) ≅ ℤ/2` for `d = 4` and `d ≥ 7`: `H₁(Q_d) = H₂(Q_d) = 0` and the fibres of `D_*` are
not coherently orientable. -/
theorem nonempty_Yd_two_zmod_of (hn : k + 1 = 3 ∨ 6 ≤ k + 1) :
    Nonempty (Hz (Yd hk) 2 ≃+ ZMod 2) :=
  ⟨attachHTwoEquivZModTwo (attGrp (critM k)) (pRep (critM_injective k)) (pGauge_pRep _)
    (isDiskGauge_pGauge _ (critM_hasIntPt k)) (isAttachment_Yd' hk) (finrank_plane_eq k)
    (eQY hk) hn (exists_det_pRep_neg (k := k) (by omega))⟩

theorem nonempty_Yd_two_int (D : PentagonFrameData k hk) (h : k + 1 = 2) :
    Nonempty (Hz (Yd hk) 2 ≃+ ℤ) := by
  obtain rfl : k = 1 := by omega
  obtain ⟨e, -⟩ := exists_attachHTwoEquivInt (isDiskGauge_pGauge _ (critM_hasIntPt 1))
    (finrank_plane_eq 1) D.loop det_pRep_pos_one
  exact ⟨e⟩

theorem nonempty_Yd_two_zmod (D : PentagonFrameData k hk) (h : 3 ≤ k + 1) :
    Nonempty (Hz (Yd hk) 2 ≃+ ZMod 2) := by
  have hnor := exists_det_pRep_neg (k := k) (by omega)
  by_cases h45 : k = 3 ∨ k = 4
  · let A := D.apexData h45
    exact ⟨Torus.attachHTwoEquivZModTwoOfPentagonLoop (isDiskGauge_pGauge _ (critM_hasIntPt k))
      (by omega) D.loop A.rot A.rot_fix A.rotPath A.equivariant A.apexMono
      A.apexMono_isThreeCycle A.disjoint A.apex (finrank_plane_eq k) hnor⟩
  · exact nonempty_Yd_two_zmod_of hk (by omega)

/-- **Proposition `prop:Yhom` for `Y_d`**, from the frame data: `Y_d` is compact, Hausdorff,
nonempty and path-connected, `H₁(Y_d) = 0`, `H₂(Y₃) ≅ ℤ` and `H₂(Y_d) ≅ ℤ/2` for `d ≥ 4`. -/
theorem secondModelHomology_Yd (D : PentagonFrameData k hk) :
    SecondModelHomology (k + 1) (Yd hk) where
  compactSpace := inferInstance
  t2Space := inferInstance
  nonempty := inferInstance
  pathConnectedSpace := inferInstance
  isZero_one := isZero_Yd_one hk D
  two_int := nonempty_Yd_two_int hk D
  two_zmod := nonempty_Yd_two_zmod hk D

/-- **Proposition `prop:Yhom` for `Y_d`, `d = 4` and `d ≥ 7`**, with no further input: here
`H₁(Q_d) = H₂(Q_d) = 0`, so `H₁(Y_d) = 0` and `H₂(Y_d) ≅ H₂(Y_d, Q_d) ≅ ℤ/2`. -/
theorem secondModelHomology_Yd_of (hn : k + 1 = 3 ∨ 6 ≤ k + 1) :
    SecondModelHomology (k + 1) (Yd hk) where
  compactSpace := inferInstance
  t2Space := inferInstance
  nonempty := inferInstance
  pathConnectedSpace := inferInstance
  isZero_one := isZero_Yd_one_of_two_le hk (by omega)
  two_int := fun h => by omega
  two_zmod := fun _ => nonempty_Yd_two_zmod_of hk hn

/-! ### `thm:main-conn` and `cor:ABV` for `Y_d` -/

/-- **Theorem `thm:main-conn`** (`n = k + 1 ≥ 2`), given the homotopy equivalence
`VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the right of `r*_n` (`RightOfRStar`) and the frame data of `Y_d`
(`PentagonFrameData`). -/
theorem main_conn_Yd (hR : RightOfRStar (k + 1) (Yd hk)) (D : PentagonFrameData k hk) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn (by omega) hR (secondModelHomology_Yd hk D)

/-- **Theorem `thm:main-conn`** for `n = k + 1` with `n = 3` or `n ≥ 6`, given only the homotopy
equivalence `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the right of `r*_n`. -/
theorem main_conn_Yd_of (hn : k + 1 = 3 ∨ 6 ≤ k + 1) (hR : RightOfRStar (k + 1) (Yd hk)) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn (by omega) hR (secondModelHomology_Yd_of hk hn)

/-- **Corollary `cor:ABV`** for `n = k + 1` with `n = 3` or `n ≥ 6`: the connectivity of
`VR(Sⁿ; r)` is `n + 3` on `ζ_n < r ≤ r*_n` and `n + 2` on `r*_n < r < r*_n + ε`. The only input
is the homotopy equivalence `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the right of `r*_n`. -/
theorem cor_ABV_Yd (hn : k + 1 = 3 ∨ 6 ≤ k + 1) (hR : RightOfRStar (k + 1) (Yd hk)) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 3 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ)) :=
  cor_ABV hn hR (secondModelHomology_Yd_of hk hn)

/-- **Corollary `cor:ABV`: the conjecture of Adams, Bush and Virk is false**, given, for one
`n = k + 1` with `n = 3` or `n ≥ 6`, the homotopy equivalence `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the
right of `r*_n`. -/
theorem not_abvConjecture_Yd (hn : k + 1 = 3 ∨ 6 ≤ k + 1) (hR : RightOfRStar (k + 1) (Yd hk)) :
    ¬ ABVConjecture :=
  not_abvConjecture hn hR (secondModelHomology_Yd_of hk hn)

/-- **The conjecture of Adams, Bush and Virk fails for the round three-sphere**, given the
homotopy equivalence `VR(S³; r) ≃ S³ ∗ Y₄` for `3π/5 = r*_3 < r < r*_3 + ε`: the connectivity
of `VR(S³; r)` is `6` on `(arccos(-1/4), 3π/5]` and `5` just to the right of `3π/5`. -/
theorem not_abvConjecture_three (hR : RightOfRStar 3 (Yd (k := 2) (by norm_num))) :
    ¬ ABVConjecture :=
  not_abvConjecture_Yd (k := 2) (by norm_num) (by norm_num) hR

end SphericalRips.Conn
