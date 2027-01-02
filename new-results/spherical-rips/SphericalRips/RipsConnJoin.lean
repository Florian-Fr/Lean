import TopComb.Connectivity.SpaceJoin
import TopComb.Connectivity.Bridge
import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology
import TopComb.Dimension.Sphere
import TopComb.Index.Conn

/-!
# Homotopy connectivity and joins with spheres

The manuscript writes `conn(X)` for the homotopy connectivity of a space, allowing the value
infinity (Section 2), and uses the following facts about the joins `Sⁿ ∗ Z` (Section 8, first
paragraph, and the proof of `thm:main-conn`):

* the join `Sⁿ ∗ Z` of the `n`-sphere, `n ≥ 1`, with a path-connected space `Z` is simply
  connected, and in fact `(n + 1)`-connected;
* reduced integral homology is shifted by `n + 1`: `H̃_{k+n+1}(Sⁿ ∗ Z) ≅ H̃_k(Z)`;
* hence, by the Hurewicz theorem, `conn(Sⁿ ∗ Z)` is `n` plus the degree of the first nonzero
  reduced integral homology group of `Z`.

Here:

* `TopComb.conn X : WithTop ℤ` (library) is the homotopy connectivity: the largest `k ≥ -2` such
  that `X` is `k`-connected (nonempty, with `π_j(X, x) = 0` for all `j ≤ k` and all `x`), and `⊤`
  if `X` is `k`-connected for every `k`; it is a homotopy invariant (`TopComb.conn_congr`).
  `conn_eq_natCast_iff`: `conn X = k ↔ IsConnBelow (k + 1) X ∧ ¬ IsConnBelow (k + 2) X`.
* `isConnBelow_sphereJoin`: `Sⁿ ∗ Z` is `(n + 1)`-connected for a path-connected `Z`;
  `simplyConnectedSpace_sphereJoin` (`n ≥ 1`).
* `sphereJoinHomologyIso`: `H_{k+n+2}(Sⁿ ∗ Z) ≅ H_{k+1}(Z)` for compact Hausdorff `Z` (the
  library's Mayer–Vietoris computation `TopComb.CriticalSphere.sphereJoinHomologySuccIso`).
* `conn_sphereJoin`: **if `Z` is compact, Hausdorff and path-connected, `H_i(Z) = 0` for
  `1 ≤ i ≤ j` and `H_{j+1}(Z) ≠ 0`, then `conn(Sⁿ ∗ Z) = n + j + 1`** (`n ≥ 1`). The upper bound is
  the Hurewicz theorem for simply connected spaces (`TopComb.isConnBelow_add_two_of_homology`,
  valid for all spaces); the lower bound is the vanishing of `H_{j+n+2}` on `(n+j+2)`-connected
  spaces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopComb

namespace SphericalRips.Conn

/-! ### Integral homology -/

/-- Integral singular homology `Hₘ(X; ℤ)`. -/
abbrev Hz (X : Type) [TopologicalSpace X] (m : ℕ) : ModuleCat.{0} ℤ :=
  ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology m

/-- A homotopy equivalence induces an isomorphism on integral homology. -/
def hzIsoOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (m : ℕ) : Hz X m ≅ Hz Y m :=
  e.singularHomologyIso (ModuleCat.of ℤ ℤ) m

/-- An isomorphism of `ℤ`-modules as an additive isomorphism. -/
def addEquivOfIso {A B : ModuleCat.{0} ℤ} (e : A ≅ B) : A ≃+ B :=
  e.toLinearEquiv.toAddEquiv

/-! ### Homotopy connectivity -/

/-- The connectivity of a `k`-connected space that is not `(k+1)`-connected is `k`
(`TopComb.conn`, the homotopy connectivity with values in `{-2, -1, 0, …} ∪ {⊤}`). -/
theorem conn_eq_natCast_iff {X : Type*} [TopologicalSpace X] (k : ℕ) :
    conn X = ((k : ℤ) : WithTop ℤ) ↔ IsConnBelow (k + 1) X ∧ ¬ IsConnBelow (k + 2) X := by
  rw [conn_eq_iff, show (k : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) - 1 + 1 = ((k + 2 : ℕ) : ℤ) - 1 by push_cast; ring,
    connGE_sub_one_iff, connGE_sub_one_iff]

/-- A space whose `(j+1)`-st integral homology is nonzero is not `(j+1)`-connected (`j ≥ 0`). -/
theorem not_isConnBelow_of_not_isZero {X : Type} [TopologicalSpace X] {j : ℕ}
    (h : ¬ IsZero (Hz X (j + 1))) : ¬ IsConnBelow (j + 2) X := fun hc =>
  h (IsConnBelow.isZero_homology (k := j + 1) hc (by omega) le_rfl)

/-! ### Joins with spheres -/

/-- The `n`-sphere is `(n-1)`-connected. -/
theorem isConnBelow_sphere (n : ℕ) : IsConnBelow n (Examples.Sphere n) :=
  isConnBelow_sphere_of_finrank (V := EuclideanSpace ℝ (Fin (n + 1))) (by simp)

/-- **The join `Sⁿ ∗ Z` with a path-connected space is `(n + 1)`-connected.** -/
theorem isConnBelow_sphereJoin (n : ℕ) (Z : Type) [TopologicalSpace Z] [Nonempty Z]
    [PathConnectedSpace Z] : IsConnBelow (n + 2) (QuotientJoin (Examples.Sphere n) Z) :=
  isConnBelow_quotientJoin (isConnBelow_sphere n) ((isConnBelow_one_iff Z).2 ⟨‹_›, ‹_›⟩)

/-- The `n`-sphere is path-connected for `n ≥ 1`. -/
theorem pathConnectedSpace_sphere {n : ℕ} (hn : 1 ≤ n) : PathConnectedSpace (Examples.Sphere n) :=
  ((isConnBelow_one_iff _).1 ((isConnBelow_sphere n).mono hn)).2

/-- **The join `Sⁿ ∗ Z`, `n ≥ 1`, with a nonempty space is simply connected.** -/
theorem simplyConnectedSpace_sphereJoin {n : ℕ} (hn : 1 ≤ n) (Z : Type) [TopologicalSpace Z]
    [Nonempty Z] : SimplyConnectedSpace (QuotientJoin (Examples.Sphere n) Z) :=
  have := pathConnectedSpace_sphere hn
  QuotientJoin.simplyConnectedSpace_of_left

/-- **The homology shift of the join**: `H_{k+n+2}(Sⁿ ∗ Z) ≅ H_{k+1}(Z)` for a nonempty compact
Hausdorff space `Z`. -/
def sphereJoinHomologyIso (n k : ℕ) (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [Nonempty Z] :
    Hz (QuotientJoin (Examples.Sphere n) Z) ((k + (n + 1)) + 1) ≅ Hz Z (k + 1) :=
  CriticalSphere.sphereJoinHomologySuccIso n k (Classical.arbitrary Z)

/-- The integral homology of `Sⁿ ∗ Z` vanishes in degrees `1, …, n + 1` for a path-connected
nonempty space `Z`. -/
theorem isZero_sphereJoin_homology_of_le (n : ℕ) (Z : Type) [TopologicalSpace Z] [Nonempty Z]
    [PathConnectedSpace Z] {i : ℕ} (hi₁ : 1 ≤ i) (hi : i ≤ n + 1) :
    IsZero (Hz (QuotientJoin (Examples.Sphere n) Z) i) :=
  IsConnBelow.isZero_homology (k := n + 1) (isConnBelow_sphereJoin n Z) hi₁ hi

/-- **Connectivity of a join with a sphere.** Let `n ≥ 1` and let `Z` be a nonempty compact
Hausdorff path-connected space whose integral homology vanishes in degrees `1, …, j` and not in
degree `j + 1`. Then `conn(Sⁿ ∗ Z) = n + j + 1`: the join is simply connected, and its first
nonzero reduced homology group is `H_{n+j+2}(Sⁿ ∗ Z) ≅ H_{j+1}(Z)`. -/
theorem conn_sphereJoin {n : ℕ} (hn : 1 ≤ n) (Z : Type) [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [Nonempty Z] [PathConnectedSpace Z] {j : ℕ}
    (hlow : ∀ i, 1 ≤ i → i ≤ j → IsZero (Hz Z i)) (hne : ¬ IsZero (Hz Z (j + 1))) :
    conn (QuotientJoin (Examples.Sphere n) Z) = (((n + j + 1 : ℕ) : ℤ) : WithTop ℤ) := by
  have := simplyConnectedSpace_sphereJoin hn Z
  rw [conn_eq_natCast_iff]
  refine ⟨?_, ?_⟩
  · rw [show n + j + 1 + 1 = (n + j) + 2 by omega]
    refine isConnBelow_add_two_of_homology fun i hi₂ hi => ?_
    change IsZero (Hz _ i)
    by_cases hin : i ≤ n + 1
    · exact isZero_sphereJoin_homology_of_le n Z (by omega) hin
    · obtain ⟨k, rfl⟩ : ∃ k, i = (k + (n + 1)) + 1 := ⟨i - (n + 2), by omega⟩
      exact (hlow (k + 1) (by omega) (by omega)).of_iso (sphereJoinHomologyIso n k Z)
  · rw [show n + j + 1 + 2 = (j + (n + 1)) + 2 by omega]
    refine not_isConnBelow_of_not_isZero fun h => hne ?_
    exact h.of_iso (sphereJoinHomologyIso n j Z).symm

/-- A space homotopy equivalent to `Sⁿ ∗ Z`, with `Z` as in `conn_sphereJoin`, has connectivity
`n + j + 1` and `H_{n+j+2} ≅ H_{j+1}(Z)`. -/
theorem conn_of_homotopyEquiv_sphereJoin {n : ℕ} (hn : 1 ≤ n) {X : Type} [TopologicalSpace X]
    (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    [PathConnectedSpace Z] (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere n) Z))
    {j : ℕ} (hlow : ∀ i, 1 ≤ i → i ≤ j → IsZero (Hz Z i)) (hne : ¬ IsZero (Hz Z (j + 1))) :
    conn X = (((n + j + 1 : ℕ) : ℤ) : WithTop ℤ) :=
  (conn_congr e).trans (conn_sphereJoin hn Z hlow hne)

/-- The homology shift transported along a homotopy equivalence `X ≃ Sⁿ ∗ Z`. -/
def homologyIsoOfHomotopyEquiv {n : ℕ} {X : Type} [TopologicalSpace X] (Z : Type)
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere n) Z)) (k : ℕ) :
    Hz X ((k + (n + 1)) + 1) ≅ Hz Z (k + 1) :=
  hzIsoOfHomotopyEquiv e _ ≪≫ sphereJoinHomologyIso n k Z

end SphericalRips.Conn
