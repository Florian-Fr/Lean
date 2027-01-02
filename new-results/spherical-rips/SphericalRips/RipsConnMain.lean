import SphericalRips.RipsConnJoin
import SphericalRips.RipsMWGapPlateau
import TopComb.MetricThickening.CriticalSphere.RotationQuotientCodimensionTwo
import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralRank
import TopComb.MetricThickening.CriticalSphere.RotationQuotientThirdCore
import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralLowHomology
import TopComb.MetricThickening.CriticalSphere.TetrahedralQuotient

/-!
# Connectivity of `VR(Sⁿ; r)` around `r*_n` (`thm:main-conn`) and the conjecture of Adams, Bush
and Virk (`conj:ABV`, `cor:ABV`)

Theorem `thm:main-conn` of the manuscript: on `ζ_n < r ≤ r*_n` the connectivity of `VR(Sⁿ; r)` is
`n + 1` for `n = 2`, `n + 2` for `n = 4, 5` and `n + 3` for `n = 3` and `n ≥ 6`; on
`r*_n < r < r*_n + ε_n` it is `n + 2` for every `n ≥ 2`, and the first nonzero reduced homology
group is `H̃_{n+3} ≅ ℤ` (`n = 2`) or `ℤ/2` (`n ≥ 3`); the homotopy type changes immediately to the
right of `r*_n`.

The proof combines three inputs:

* the first plateau `VR(Sⁿ; r) ≃ Sⁿ ∗ Q_d` on `(ζ_n, r*_n]` (`thm:firstplateau`, proved:
  `SphericalRips.first_plateau_homotopyEquiv_uncond`);
* the low-degree integral homology of `Q_d = SO(d)/A_{d+1}` (`lem:Qhom`, library:
  `H₁(Q₃) ≅ ℤ/3`, `H₁(Q_d) = 0` for `d ≥ 4`, `H₂(Q_d) ≅ ℤ/3` for `d = 5, 6` and `0` otherwise,
  `H₃(Q_d)` of positive rank);
* the joins `Sⁿ ∗ Z` (module `RipsConnJoin`: `conn(Sⁿ ∗ Z) = n + j + 1` when the first nonzero
  homology group of `Z` is `H_{j+1}`).

The space just to the right of `r*_n` enters through two hypotheses, stated as structures:

* `RightOfRStar n Y`: there is `ε > 0` with `VR(Sⁿ; r) ≃ Sⁿ ∗ Y` for `r*_n < r < r*_n + ε`
  (`thm:second`, second line of `thm:main-drop`);
* `SecondModelHomology n Y`: `Y` is compact, Hausdorff, nonempty and path-connected with
  `H₁(Y) = 0` and `H₂(Y) ≅ ℤ` (`n = 2`) or `ℤ/2` (`n ≥ 3`) (`prop:Yhom`).

For the space `Y_d = Q_d ∪_f D_*` of the manuscript the second structure is derived in the module
`RipsConnYd`.

Main results:

* `conn_of_homotopyEquiv_plateau`: `conn(X) = plateauConn n` for `X ≃ Sⁿ ∗ Q_d`;
* `conn_of_homotopyEquiv_second`, `homology_of_homotopyEquiv_second`: `conn(X) = n + 2` and
  `H_{n+3}(X) ≅ ℤ` or `ℤ/2` for `X ≃ Sⁿ ∗ Y`;
* `isEmpty_homotopyEquiv_plateau_second`: such spaces are not homotopy equivalent;
* `main_conn`: **Theorem `thm:main-conn`**, under `RightOfRStar n Y` and
  `SecondModelHomology n Y`;
* `ABVConjecture`: the conjecture of Adams, Bush and Virk (ABV, Conjecture 7.1): for every
  `n`, `conn VR(Sⁿ; r)` is a non-decreasing function of `r > 0`;
* `cor_ABV`, `exists_conn_lt`, `not_abvConjecture`: **Corollary `cor:ABV`**: for `n = 3` and
  `n ≥ 6` the connectivity is `n + 3` on `(ζ_n, r*_n]` and `n + 2` on `(r*_n, r*_n + ε)`, so it
  is not monotone and the conjecture is false.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopComb TopComb.CriticalSphere
open TopComb.CriticalSphere.RegularFrame

namespace SphericalRips.Conn

/-! ### The space of regular simplices `Q_d` -/

/-- `Q_d = SO(d)/A_{d+1}` is Hausdorff. -/
instance (n : ℕ) : T2Space (SimplexRotationQuotient n) :=
  (simplexModuliHomeomorph n).symm.t2Space

/-- `Q_d` is path-connected. -/
instance (n : ℕ) : PathConnectedSpace (SimplexRotationQuotient n) :=
  inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

/-- `Q_d` is compact. -/
instance (n : ℕ) : CompactSpace (SimplexRotationQuotient n) := by
  let := compactSpace_rotation n
  exact inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

/-- A `ℤ`-module with a nontrivial additive image is not zero. -/
theorem not_isZero_of_addEquiv {A : ModuleCat.{0} ℤ} {B : Type*} [AddCommGroup B] [Nontrivial B]
    (e : A ≃+ B) : ¬ IsZero A := fun h => by
  have : Subsingleton A := (ModuleCat.isZero_iff_subsingleton).1 h
  exact not_subsingleton B e.symm.toEquiv.subsingleton

/-- A `ℤ`-module of nonzero rank is not zero. -/
theorem not_isZero_of_finrank {A : ModuleCat.{0} ℤ} (h : Module.finrank ℤ A ≠ 0) : ¬ IsZero A :=
  fun hz => by
    have : Subsingleton A := (ModuleCat.isZero_iff_subsingleton).1 hz
    exact h Module.finrank_zero_of_subsingleton

/-- `H₁(Q₃) ≅ ℤ/3` (`lem:Qhom`). -/
theorem not_isZero_qd_one_two : ¬ IsZero (Hz (SimplexRotationQuotient 2) 1) :=
  not_isZero_of_addEquiv tetrahedralRotationQuotientFirstHomologyAddEquiv

/-- `H₁(Q_d) = 0` for `d ≥ 4` (`lem:Qhom`). -/
theorem isZero_qd_one {n : ℕ} (hn : 3 ≤ n) : IsZero (Hz (SimplexRotationQuotient n) 1) :=
  isZero_rotationQuotientFirstHomology n hn

/-- `H₂(Q_d) = 0` for `d = 3, 4` and `d ≥ 7` (`lem:Qhom`). -/
theorem isZero_qd_two {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ 6 ≤ n) :
    IsZero (Hz (SimplexRotationQuotient n) 2) :=
  isZero_rotationQuotientSecondHomology n hn

/-- `H₂(Q_d) ≅ ℤ/3` for `d = 5, 6` (`lem:Qhom`). -/
theorem nonempty_qd_two_addEquiv {n : ℕ} (hn : n = 4 ∨ n = 5) :
    Nonempty (Hz (SimplexRotationQuotient n) 2 ≃+ ZMod 3) :=
  nonempty_rotationQuotientSecondHomology_addEquiv n hn

/-- `H₃(Q_d) ≠ 0` for `d ≥ 4` (`lem:Qhom`: `H₃(Q_d; ℚ) ≠ 0`). -/
theorem not_isZero_qd_three {n : ℕ} (hn : 3 ≤ n) : ¬ IsZero (Hz (SimplexRotationQuotient n) 3) := by
  refine not_isZero_of_finrank ?_
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
  · have h := finrank_singularHomology_int_eq_rat (TopCat.of (SimplexRotationQuotient 3)) 3
    rw [finrank_rotationQuotientThreeRationalHomology_three] at h
    change Module.finrank ℤ (Hz (SimplexRotationQuotient 3) 3) = 2 at h
    omega
  · have h := finrank_rotationQuotientThirdIntegralHomology n hn4
    change Module.finrank ℤ (Hz (SimplexRotationQuotient n) 3) = 1 at h
    omega

/-! ### The first plateau -/

/-- The connectivity of `VR(Sⁿ; r)` on the first plateau (`thm:main-conn`): `n + 1` for `n = 2`,
`n + 2` for `n = 4, 5`, and `n + 3` otherwise. -/
def plateauConn (n : ℕ) : ℕ := if n = 2 then n + 1 else if n = 4 ∨ n = 5 then n + 2 else n + 3

theorem plateauConn_of_eq_three_or_six_le {n : ℕ} (hn : n = 3 ∨ 6 ≤ n) : plateauConn n = n + 3 := by
  unfold plateauConn
  split_ifs <;> omega

/-- **Connectivity of `Sⁿ ∗ Q_d`** (proof of `thm:main-conn`, first interval): a space homotopy
equivalent to `Sⁿ ∗ Q_d`, `n ≥ 2`, has connectivity `plateauConn n`. -/
theorem conn_of_homotopyEquiv_plateau {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X
      (QuotientJoin (Examples.Sphere n) (SimplexRotationQuotient n))) :
    conn X = (((plateauConn n : ℕ) : ℤ) : WithTop ℤ) := by
  have h1 : 1 ≤ n := by omega
  unfold plateauConn
  split_ifs with h2 h45
  · subst h2
    exact conn_of_homotopyEquiv_sphereJoin (j := 0) h1 _ e (fun i hi hi' => by omega)
      not_isZero_qd_one_two
  · obtain ⟨f⟩ := nonempty_qd_two_addEquiv h45
    refine conn_of_homotopyEquiv_sphereJoin (j := 1) h1 _ e (fun i hi hi' => ?_)
      (not_isZero_of_addEquiv f)
    obtain rfl : i = 1 := by omega
    exact isZero_qd_one (by omega)
  · refine conn_of_homotopyEquiv_sphereJoin (j := 2) h1 _ e (fun i hi hi' => ?_)
      (not_isZero_qd_three (by omega))
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact isZero_qd_one (by omega)
    · exact isZero_qd_two (by omega)

/-- For `n = 4, 5` the first nonzero reduced homology group of `Sⁿ ∗ Q_d` is
`H_{n+3} ≅ H₂(Q_d) ≅ ℤ/3`. -/
theorem homology_of_homotopyEquiv_plateau {n : ℕ} (hn : n = 4 ∨ n = 5) {X : Type}
    [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X
      (QuotientJoin (Examples.Sphere n) (SimplexRotationQuotient n))) :
    Nonempty (Hz X (n + 3) ≃+ ZMod 3) := by
  obtain ⟨f⟩ := nonempty_qd_two_addEquiv hn
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact ⟨(addEquivOfIso (homologyIsoOfHomotopyEquiv _ e 1)).trans f⟩

/-! ### The second model -/

/-- **The homology of the second model** (`prop:Yhom`): the properties of `Y_d` used for the
connectivity just to the right of `r*_n`. `Y` is compact, Hausdorff, nonempty and path-connected,
`H₁(Y) = 0`, and `H₂(Y) ≅ ℤ` for `n = 2` (`d = 3`) and `H₂(Y) ≅ ℤ/2` for `n ≥ 3` (`d ≥ 4`). -/
structure SecondModelHomology (n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop where
  compactSpace : CompactSpace Y
  t2Space : T2Space Y
  nonempty : Nonempty Y
  pathConnectedSpace : PathConnectedSpace Y
  isZero_one : IsZero (Hz Y 1)
  two_int : n = 2 → Nonempty (Hz Y 2 ≃+ ℤ)
  two_zmod : 3 ≤ n → Nonempty (Hz Y 2 ≃+ ZMod 2)

theorem SecondModelHomology.not_isZero_two {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (hY : SecondModelHomology n Y) (hn : 2 ≤ n) : ¬ IsZero (Hz Y 2) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
  · obtain ⟨f⟩ := hY.two_int h
    exact not_isZero_of_addEquiv f
  · obtain ⟨f⟩ := hY.two_zmod h
    exact not_isZero_of_addEquiv f

/-- **Connectivity of `Sⁿ ∗ Y`** (proof of `thm:main-conn`, second interval): a space homotopy
equivalent to `Sⁿ ∗ Y`, `n ≥ 2`, with `Y` as in `SecondModelHomology`, has connectivity
`n + 2`. -/
theorem conn_of_homotopyEquiv_second {n : ℕ} (hn : 2 ≤ n) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : SecondModelHomology n Y)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere n) Y)) :
    conn X = (((n + 2 : ℕ) : ℤ) : WithTop ℤ) := by
  have := hY.compactSpace
  have := hY.t2Space
  have := hY.nonempty
  have := hY.pathConnectedSpace
  have h := conn_of_homotopyEquiv_sphereJoin (j := 1) (by omega) Y e
    (fun i hi hi' => by obtain rfl : i = 1 := (by omega); exact hY.isZero_one)
    (hY.not_isZero_two hn)
  rwa [show n + 1 + 1 = n + 2 by omega] at h

/-- The integral homology of `X ≃ Sⁿ ∗ Y` vanishes in degrees `1, …, n + 2`. -/
theorem isZero_of_homotopyEquiv_second {n : ℕ} (hn : 2 ≤ n) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : SecondModelHomology n Y)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere n) Y)) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi : i ≤ n + 2) : IsZero (Hz X i) := by
  have h := ((conn_eq_natCast_iff (n + 2)).1 (conn_of_homotopyEquiv_second hn hY e)).1
  exact IsConnBelow.isZero_homology (k := n + 2) h hi₁ hi

/-- **The first nonzero reduced homology group of `X ≃ Sⁿ ∗ Y`**: `H_{n+3}(X) ≅ H₂(Y)`, which is
`ℤ` for `n = 2` and `ℤ/2` for `n ≥ 3`. -/
theorem homology_of_homotopyEquiv_second {n : ℕ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : SecondModelHomology n Y)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere n) Y)) :
    (n = 2 → Nonempty (Hz X (n + 3) ≃+ ℤ)) ∧ (3 ≤ n → Nonempty (Hz X (n + 3) ≃+ ZMod 2)) := by
  have := hY.compactSpace
  have := hY.t2Space
  have := hY.nonempty
  have hdeg : n + 3 = (1 + (n + 1)) + 1 := by omega
  let g := addEquivOfIso (homologyIsoOfHomotopyEquiv Y e 1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f⟩ := hY.two_int h
    rw [hdeg]
    exact ⟨g.trans f⟩
  · obtain ⟨f⟩ := hY.two_zmod h
    rw [hdeg]
    exact ⟨g.trans f⟩

/-- **The homotopy type changes**: for `n ≥ 2`, a space `X ≃ Sⁿ ∗ Q_d` and a space `X' ≃ Sⁿ ∗ Y`
with `Y` as in `SecondModelHomology` are not homotopy equivalent. For `n ≠ 4, 5` the
connectivities differ; for `n = 4, 5` both are `n + 2`, and `H_{n+3}` is `ℤ/3` and `ℤ/2`. -/
theorem isEmpty_homotopyEquiv_plateau_second {n : ℕ} (hn : 2 ≤ n) {X X' Y : Type}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] (hY : SecondModelHomology n Y)
    (e : ContinuousMap.HomotopyEquiv X
      (QuotientJoin (Examples.Sphere n) (SimplexRotationQuotient n)))
    (e' : ContinuousMap.HomotopyEquiv X' (QuotientJoin (Examples.Sphere n) Y)) :
    IsEmpty (ContinuousMap.HomotopyEquiv X X') := by
  refine ⟨fun f => ?_⟩
  by_cases h45 : n = 4 ∨ n = 5
  · obtain ⟨a⟩ := homology_of_homotopyEquiv_plateau h45 e
    obtain ⟨b⟩ := (homology_of_homotopyEquiv_second hY e').2 (by omega)
    let c : ZMod 3 ≃+ ZMod 2 :=
      (a.symm.trans (addEquivOfIso (hzIsoOfHomotopyEquiv f (n + 3)))).trans b
    have := Nat.card_congr c.toEquiv
    simp at this
  · have h1 := conn_of_homotopyEquiv_plateau hn e
    have h2 := conn_of_homotopyEquiv_second hn hY e'
    rw [conn_congr f, h2, WithTop.coe_inj, Nat.cast_inj] at h1
    unfold plateauConn at h1
    split_ifs at h1 <;> omega

/-! ### The Vietoris–Rips complexes of the sphere -/

/-- The weak realization of the strict Vietoris–Rips complex `VR(Sⁿ; r)` of the round sphere with
its geodesic metric. -/
abbrev VRSphere (n : ℕ) (r : ℝ) (h0 : 0 < r) : Type :=
  (AbstractSimplicialComplex.vietorisRipsComplex (Rips.GeoSphere n) r h0).Realization

/-- **The homotopy type just to the right of `r*_n`** (`thm:second`, second line of
`thm:main-drop`): there is `ε > 0` such that `VR(Sⁿ; r) ≃ Sⁿ ∗ Y` for `r*_n < r < r*_n + ε`. -/
structure RightOfRStar (n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop where
  exists_homotopyEquiv : ∃ ε > 0, ∀ (r : ℝ) (h0 : 0 < r), rStar n < r → r < rStar n + ε →
    Nonempty (ContinuousMap.HomotopyEquiv (VRSphere n r h0) (QuotientJoin (Examples.Sphere n) Y))

/-- The connectivity of `VR(Sⁿ; r)` on the first plateau `ζ_n < r ≤ r*_n` is `plateauConn n`. -/
theorem conn_vrSphere_plateau {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r)
    (hrs : r ≤ rStar n) : conn (VRSphere n r h0) = (((plateauConn n : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨e⟩ := first_plateau_homotopyEquiv_uncond hn hr hrs h0
  exact conn_of_homotopyEquiv_plateau hn e

/-- **Theorem `thm:main-conn`.** Let `n ≥ 2`, and let `Y` satisfy `RightOfRStar n Y` and
`SecondModelHomology n Y`. There is `ε > 0` such that:

* on `ζ_n < r ≤ r*_n` the connectivity of `VR(Sⁿ; r)` is `n + 1` for `n = 2`, `n + 2` for
  `n = 4, 5`, and `n + 3` for `n = 3` and `n ≥ 6` (`plateauConn n`);
* on `r*_n < r < r*_n + ε` it is `n + 2`, the homology `H_i(VR(Sⁿ; r))` vanishes for
  `1 ≤ i ≤ n + 2`, and `H_{n+3}(VR(Sⁿ; r)) ≅ ℤ` for `n = 2` and `≅ ℤ/2` for `n ≥ 3`;
* the homotopy type changes immediately to the right of `r*_n`: no complex of the first interval
  is homotopy equivalent to a complex of the second. -/
theorem main_conn {n : ℕ} (hn : 2 ≤ n) {Y : Type} [TopologicalSpace Y] (hR : RightOfRStar n Y)
    (hY : SecondModelHomology n Y) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta n < r → r ≤ rStar n →
        conn (VRSphere n r h0) = (((plateauConn n : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar n < r → r < rStar n + ε →
        conn (VRSphere n r h0) = (((n + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ n + 2 → IsZero (Hz (VRSphere n r h0) i)) ∧
        (n = 2 → Nonempty (Hz (VRSphere n r h0) (n + 3) ≃+ ℤ)) ∧
        (3 ≤ n → Nonempty (Hz (VRSphere n r h0) (n + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta n < r → r ≤ rStar n → rStar n < r' →
        r' < rStar n + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere n r h0) (VRSphere n r' h0'))) := by
  obtain ⟨ε, hε, hR⟩ := hR.exists_homotopyEquiv
  refine ⟨ε, hε, fun r h0 hr hrs => conn_vrSphere_plateau hn h0 hr hrs,
    fun r h0 hr hrε => ?_, fun r r' h0 h0' hr hrs hr' hr'ε => ?_⟩
  · obtain ⟨e⟩ := hR r h0 hr hrε
    exact ⟨conn_of_homotopyEquiv_second hn hY e,
      fun i hi₁ hi => isZero_of_homotopyEquiv_second hn hY e hi₁ hi,
      homology_of_homotopyEquiv_second hY e⟩
  · obtain ⟨e⟩ := first_plateau_homotopyEquiv_uncond hn hr hrs h0
    obtain ⟨e'⟩ := hR r' h0' hr' hr'ε
    exact isEmpty_homotopyEquiv_plateau_second hn hY e e'

/-! ### The conjecture of Adams, Bush and Virk -/

/-- **The conjecture of Adams, Bush and Virk** (`conj:ABV`; H. Adams, J. Bush, Ž. Virk, *The
connectivity of Vietoris–Rips complexes of spheres*, arXiv:2407.15818, Conjecture 7.1): if `Sⁿ` is
the `n`-sphere, then `conn(VR(Sⁿ; r))` is a non-decreasing function of the scale parameter `r`.
Here `VR` is the strict complex of the round sphere with its geodesic metric, as in ABV, and
`conn` is the homotopy connectivity. -/
def ABVConjecture : Prop :=
  ∀ (n : ℕ) (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), r ≤ r' →
    conn (VRSphere n r h0) ≤ conn (VRSphere n r' h0')

/-- **Corollary `cor:ABV`**, connectivity values: for `n = 3` and `n ≥ 6`, under
`RightOfRStar n Y` and `SecondModelHomology n Y`, the connectivity of `VR(Sⁿ; r)` equals `n + 3`
for `ζ_n < r ≤ r*_n` and `n + 2` for `r*_n < r < r*_n + ε`. -/
theorem cor_ABV {n : ℕ} (hn : n = 3 ∨ 6 ≤ n) {Y : Type} [TopologicalSpace Y]
    (hR : RightOfRStar n Y) (hY : SecondModelHomology n Y) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta n < r → r ≤ rStar n →
        conn (VRSphere n r h0) = (((n + 3 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar n < r → r < rStar n + ε →
        conn (VRSphere n r h0) = (((n + 2 : ℕ) : ℤ) : WithTop ℤ)) := by
  obtain ⟨ε, hε, h1, h2, -⟩ := main_conn (by omega) hR hY
  refine ⟨ε, hε, fun r h0 hr hrs => ?_, fun r h0 hr hrε => (h2 r h0 hr hrε).1⟩
  rw [h1 r h0 hr hrs, plateauConn_of_eq_three_or_six_le hn]

/-- **Corollary `cor:ABV`**, failure of monotonicity: for `n = 3` and `n ≥ 6` there are scales
`r < r'` with `conn VR(Sⁿ; r') < conn VR(Sⁿ; r)`. -/
theorem exists_conn_lt {n : ℕ} (hn : n = 3 ∨ 6 ≤ n) {Y : Type} [TopologicalSpace Y]
    (hR : RightOfRStar n Y) (hY : SecondModelHomology n Y) :
    ∃ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), r < r' ∧
      conn (VRSphere n r' h0') < conn (VRSphere n r h0) := by
  obtain ⟨ε, hε, h1, h2⟩ := cor_ABV hn hR hY
  have hpos := rStar_pos n
  refine ⟨rStar n, rStar n + ε / 2, hpos, by linarith, by linarith, ?_⟩
  rw [h1 _ hpos (zeta_lt_rStar (by omega)) le_rfl, h2 _ _ (by linarith) (by linarith),
    WithTop.coe_lt_coe, Nat.cast_lt]
  omega

/-- **Corollary `cor:ABV`: the conjecture of Adams, Bush and Virk is false**, given
`RightOfRStar n Y` and `SecondModelHomology n Y` for one `n` with `n = 3` or `n ≥ 6`. -/
theorem not_abvConjecture {n : ℕ} (hn : n = 3 ∨ 6 ≤ n) {Y : Type} [TopologicalSpace Y]
    (hR : RightOfRStar n Y) (hY : SecondModelHomology n Y) : ¬ ABVConjecture := fun h => by
  obtain ⟨r, r', h0, h0', hrr', hlt⟩ := exists_conn_lt hn hR hY
  exact (h n r r' h0 h0' hrr'.le).not_gt hlt

end SphericalRips.Conn
