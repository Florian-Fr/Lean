module

public import TopComb.TransformationGroups.OverHigherDisksExhaust

/-!
# The classification of `O(n + 1)`-spaces over `D^{k+1}`

Exercise V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295, first part. Let `G = O(n + 1)`, `K = O(n - 1)`, `H = O(n - 2)`, `n ≥ 2`. The
Hausdorff `G`-spaces over `D^{k+1}` with orbit type `G/K` over `S^k` and `G/H` over the interior,
up to equivalence over `D^{k+1}`, are classified

* by `π_k(S²)` for `k ≥ 3` (`TopComb.homotopyGroupEquivOrthogonalDiskClasses`),
* by `ℤ₊ = {0, 1, 2, …}` for `k = 2` (`TopComb.orthogonalDiskClassesEquivNat`).

In both cases the space `X_φ` of a map `φ : S^k → S²` (`TopComb.coneSpaceOver`) corresponds to the
class of `φ`, respectively to `|deg φ|`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology

namespace TopComb

variable {k m N : ℕ}

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

variable (k m N) in
/-- **An `O(N)`-space over `D^{k+1}`** with orbit type `O(N)/O(N - m)` over `S^k` and
`O(N)/O(N - m - 1)` over the interior: a Hausdorff `O(N)`-space with a homeomorphism of its orbit
space to `D^{k+1}` compatible with the orbit types. For `m = 2` and `N = n + 1` these are the spaces
of Exercise V.8 of Bredon, *Introduction to Compact Transformation Groups* (p. 295). -/
structure OrthogonalDiskSpace where
  /-- The total space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [mulAction : MulAction (orthogonalGroup (Fin N) ℝ) carrier]
  [continuousSMul : ContinuousSMul (orthogonalGroup (Fin N) ℝ) carrier]
  [t2Space : T2Space carrier]
  /-- The structure of an `O(N)`-space over `D^{k+1}`. -/
  space : SpaceOver (diskStructure k m N) carrier

attribute [instance] OrthogonalDiskSpace.topologicalSpace OrthogonalDiskSpace.mulAction
  OrthogonalDiskSpace.continuousSMul OrthogonalDiskSpace.t2Space

variable (k m N) in
/-- Equivalence over `D^{k+1}`. -/
def orthogonalDiskSetoid : Setoid (OrthogonalDiskSpace k m N) where
  r Y Y' := Y.space.Equivalent Y'.space
  iseqv := ⟨fun Y => ⟨EquivariantHomeomorph.refl _ Y.carrier, fun _ => rfl⟩,
    fun h => h.symm, fun h h' => h.trans h'⟩

variable (k m N) in
/-- **The equivalence classes over `D^{k+1}`** of the `O(N)`-spaces over `D^{k+1}` with orbit type
`O(N)/O(N - m)` over `S^k` and `O(N)/O(N - m - 1)` over the interior. -/
abbrev OrthogonalDiskClasses : Type 1 :=
  Quotient (orthogonalDiskSetoid k m N)

/-- The class of the space `X_φ`. -/
def coneClass (hN : m + 1 ≤ N) (φ : C(𝕊 k, 𝕊 m)) : OrthogonalDiskClasses k m N :=
  Quotient.mk _ ⟨DefectSpace N (sphereConeMap φ), coneSpaceOver hN φ⟩

theorem coneClass_eq_iff (hN : m + 1 ≤ N) {φ ψ : C(𝕊 k, 𝕊 m)} :
    coneClass hN φ = coneClass hN ψ ↔ (coneSpaceOver hN φ).Equivalent (coneSpaceOver hN ψ) :=
  Quotient.eq (r := orthogonalDiskSetoid k m N)

/-- The class of `W` is the class of `X_φ` exactly when `W` is equivalent to `X_φ`. -/
theorem mk_eq_coneClass_iff (hN : m + 1 ≤ N) (Y : OrthogonalDiskSpace k m N) {φ : C(𝕊 k, 𝕊 m)} :
    (Quotient.mk _ Y : OrthogonalDiskClasses k m N) = coneClass hN φ ↔
      Y.space.Equivalent (coneSpaceOver hN φ) :=
  Quotient.eq (r := orthogonalDiskSetoid k m N)

theorem coneClass_surjective (hk : 2 ≤ k) (hN : m + 1 ≤ N) :
    Surjective (coneClass (k := k) hN) := fun a => by
  induction a using Quotient.inductionOn with
  | h Y =>
    obtain ⟨φ, hφ⟩ := exists_coneSpaceOver_equivalent hk hN Y.space
    exact ⟨φ, ((mk_eq_coneClass_iff hN Y).2 hφ).symm⟩

/-- **The map `[S^k, S^m] → {classes}`, `[φ] ↦ [X_φ]`.** -/
def mapClassesToOrthogonalDisk (hN : m + 1 ≤ N) :
    MapClasses (𝕊 k) (𝕊 m) → OrthogonalDiskClasses k m N :=
  Quotient.lift (coneClass hN) fun _ _ h =>
    (coneClass_eq_iff hN).2 (coneSpaceOver_equivalent_of_homotopic hN h)

theorem mapClassesToOrthogonalDisk_mk (hN : m + 1 ≤ N) (φ : C(𝕊 k, 𝕊 m)) :
    mapClassesToOrthogonalDisk hN (Quotient.mk _ φ) = coneClass hN φ :=
  rfl

/-- **`[S^k, S²] ≅ {classes}` for `k ≥ 3`.** -/
theorem bijective_mapClassesToOrthogonalDisk (hk : 3 ≤ k) (hN : 3 ≤ N) :
    Bijective (mapClassesToOrthogonalDisk (k := k) (m := 2) hN) := by
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · induction a using Quotient.inductionOn with
    | h φ =>
    induction b using Quotient.inductionOn with
    | h ψ =>
    rcases (coneSpaceOver_equivalent_iff (m := 2) even_two (by omega) hN).1
      ((coneClass_eq_iff hN).1 h) with h | h
    · exact Quotient.sound h
    · exact Quotient.sound ((antipodalMap_homotopic hk φ).symm.trans h)
  · obtain ⟨φ, rfl⟩ := coneClass_surjective (by omega) hN a
    exact ⟨Quotient.mk _ φ, rfl⟩

/-- **The classification for `k ≥ 3`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.8 (p. 295)): the `O(n + 1)`-spaces over `D^{k+1}` with orbit type `O(n + 1)/O(n - 1)`
over `S^k` and `O(n + 1)/O(n - 2)` over the interior are classified by the elements of `π_k(S²)`,
the class of `φ` corresponding to `X_φ`. Here `N = n + 1`. -/
def homotopyGroupEquivOrthogonalDiskClasses (hk : 3 ≤ k) (hN : 3 ≤ N) (x : 𝕊 2) :
    HomotopyGroup (Fin k) (𝕊 2) x ≃ OrthogonalDiskClasses k 2 N :=
  have : NeZero k := ⟨by omega⟩
  have := simplyConnectedSpace_euclideanSphere (m := 2) le_rfl
  (Equiv.ofBijective _ (bijective_sphereClass x)).trans
    (Equiv.ofBijective _ (bijective_mapClassesToOrthogonalDisk hk hN))

theorem homotopyGroupEquivOrthogonalDiskClasses_apply (hk : 3 ≤ k) (hN : 3 ≤ N) (x : 𝕊 2)
    (a : HomotopyGroup (Fin k) (𝕊 2) x) : homotopyGroupEquivOrthogonalDiskClasses hk hN x a =
      mapClassesToOrthogonalDisk (m := 2) hN
        (have : NeZero k := ⟨by omega⟩; sphereClass x a) :=
  rfl

/-- `|deg φ|` for a self-map `φ` of `S²`. -/
def absDegree (φ : C(𝕊 2, 𝕊 2)) : ℕ :=
  (sphereTwoDegree (Quotient.mk _ φ)).natAbs

theorem coneSpaceOver_equivalent_iff_absDegree (hN : 3 ≤ N) {φ ψ : C(𝕊 2, 𝕊 2)} :
    (coneSpaceOver (m := 2) hN φ).Equivalent (coneSpaceOver (m := 2) hN ψ) ↔
      absDegree φ = absDegree ψ := by
  have h : ∀ φ ψ : C(𝕊 2, 𝕊 2), φ.Homotopic ψ ↔
      sphereTwoDegree (Quotient.mk _ φ) = sphereTwoDegree (Quotient.mk _ ψ) := fun φ ψ =>
    Iff.trans (Quotient.eq (r := mapHomotopySetoid (𝕊 2) (𝕊 2))).symm
      sphereTwoDegree.injective.eq_iff.symm
  rw [coneSpaceOver_equivalent_iff (m := 2) even_two one_le_two hN, h, h,
    sphereTwoDegree_antipodalMap, absDegree, absDegree, Int.natAbs_eq_natAbs_iff, neg_eq_iff_eq_neg]

/-- **The classification for `k = 2`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.8 (p. 295)): the `O(n + 1)`-spaces over `D³` with orbit type `O(n + 1)/O(n - 1)` over
`S²` and `O(n + 1)/O(n - 2)` over the interior are classified by `ℤ₊ = {0, 1, 2, …}`, `X_φ`
corresponding to `|deg φ|`. Here `N = n + 1`. -/
def orthogonalDiskClassesEquivNat (hN : 3 ≤ N) : OrthogonalDiskClasses 2 2 N ≃ ℕ :=
  (Equiv.ofBijective
    (fun d : ℕ => coneClass (k := 2) (m := 2) hN (sphereTwoDegree.symm d).out)
    ⟨fun d d' h => by
      have h1 := (coneSpaceOver_equivalent_iff_absDegree hN).1 ((coneClass_eq_iff hN).1 h)
      simpa only [absDegree, Quotient.out_eq, Equiv.apply_symm_apply, Int.natAbs_natCast] using h1,
    fun a => by
      obtain ⟨φ, rfl⟩ := coneClass_surjective le_rfl hN a
      refine ⟨absDegree φ, (coneClass_eq_iff hN).2
        ((coneSpaceOver_equivalent_iff_absDegree hN).2 ?_)⟩
      rw [absDegree, Quotient.out_eq, Equiv.apply_symm_apply, Int.natAbs_natCast]⟩).symm

theorem orthogonalDiskClassesEquivNat_coneClass (hN : 3 ≤ N) (φ : C(𝕊 2, 𝕊 2)) :
    orthogonalDiskClassesEquivNat hN (coneClass (m := 2) hN φ) = absDegree φ := by
  rw [orthogonalDiskClassesEquivNat, Equiv.symm_apply_eq]
  refine (coneClass_eq_iff hN).2 ((coneSpaceOver_equivalent_iff_absDegree hN).2 ?_)
  rw [absDegree, absDegree, Quotient.out_eq, Equiv.apply_symm_apply, Int.natAbs_natCast]

end TopComb
