module

public import TopComb.WreathSquare.Basic
public import TopComb.Cohomology.DoubleCover.TransferSequence
public import TopComb.Cohomology.ModTwo.ProductDegrees

@[expose] public section

/-!
# The mod-2 cohomology of `(X × X × S^k)/±`: degrees and finiteness

Let `W = WreathSquare X k` be the orbit space of `X × X × S^k` under `(x, y, s) ↦ (y, x, -s)`, and
let `f = firstClass X k ∈ H¹(W; 𝔽₂)` be the characteristic class of the double cover
`X × X × S^k → W`.

* `pull_toProjective`: `f` is the pullback of the generator of `H¹(ℝP^k; 𝔽₂)` under `W → ℝP^k`;
  hence `f^{k+1} = 0` (`mono_firstClass_eq_zero`).
* `map` and `mapSphere` pull `f` back to `f` (`pull_mapOdd_firstClass`), and `f` restricts to zero
  on the fibres `X × X` (`pull_fibre_firstClass`).
* `subsingleton_cohomology`: if `Hⁱ(X) = 0` for `i > n`, then `Hⁱ(W) = 0` for `i > 2n + k`.
* `finite_cohomology`: if every `Hⁱ(X)` is finite dimensional, then so is every `Hⁱ(W)`.
* `nontrivial_cohomology`: if `Hⁿ(X) ≠ 0`, then `H^{2n+k}(W) ≠ 0`.
* `finrank_cohomology_top`: if `Hⁱ(X) = 0` for `i > n`, every `Hⁱ(X)` is finite dimensional and
  `dim Hⁿ(X) = 1`, then `dim H^{2n+k}(W) = 1`.

So these four properties pass from `X` to `W`, with `n` replaced by `2n + k`. They hold for every
topological space `X` with the stated cohomology groups; compactness is not needed.
-/

noncomputable section

namespace TopComb.WreathSquare

open Height Height.DoubleCover Topology Examples Module
open TopComb.Postnikov (pull pull_comp)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k l n : ℕ}

/-! ### The class of the double cover -/

/-- **The class `f ∈ H¹(WreathSquare X k; 𝔽₂)`** of the double cover
`X × X × S^k → WreathSquare X k`. -/
def firstClass (X : Type) [TopologicalSpace X] (k : ℕ) : H (WreathSquare X k) 1 :=
  w₁ (isQuotientCoveringMap_mk (X := X) (k := k))

/-- The class `f` is the pullback of the class of the antipodal cover of `ℝP^k`. -/
theorem pull_toProjective (X : Type) [TopologicalSpace X] (k : ℕ) :
    pull (toProjective X k) R 1 (Geometry.antipodalClass k) = firstClass X k :=
  w₁_natural isQuotientCoveringMap_mk (Geometry.antipodal_principal k) Cover.toSphere
    (toProjective X k) (fun p ↦ (toProjective_mk p.1 p.2.1 p.2.2).symm)
    fun p ↦ (TauCeti.Sphere.neg_one_smul (Cover.toSphere p)).symm

/-- The maps induced by a map `X → Y` and an odd map of spheres pull `f` back to `f`. -/
@[simp] theorem pull_mapOdd_firstClass (g : C(X, Y)) (ι : C(Sphere k, Sphere l))
    (hι : ∀ s, ι (-s) = -ι s) : pull (mapOdd g ι hι) R 1 (firstClass Y l) = firstClass X k :=
  w₁_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk (Cover.map g ι) (mapOdd g ι hι)
    (fun p ↦ (mapOdd_mk g ι hι p.1 p.2.1 p.2.2).symm) (Cover.map_neg_one_smul g hι)

@[simp] theorem pull_map_firstClass (g : C(X, Y)) :
    pull (map g) R 1 (firstClass Y k) = firstClass X k := pull_mapOdd_firstClass g _ _

@[simp] theorem pull_mapSphere_firstClass (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    pull (mapSphere X ι hι) R 1 (firstClass X l) = firstClass X k := pull_mapOdd_firstClass _ ι hι

/-- The class `f` restricts to zero on every fibre `X × X`. -/
@[simp] theorem pull_fibre_firstClass (s : Sphere k) :
    pull (fibre X s) R 1 (firstClass X k) = 0 := by
  rw [fibre_eq_comp, pull_comp]
  exact (congrArg _ (pull_class_zero isQuotientCoveringMap_mk _)).trans (map_zero _)

/-- **`f^{k+1} = 0`.** -/
theorem mono_firstClass_eq_zero (X : Type) [TopologicalSpace X] (k : ℕ) :
    mono (firstClass X k) (k + 1) = 0 := by
  have h : mono (Geometry.antipodalClass k) (k + 1) = 0 :=
    not_not.mp (mt (Geometry.antipodal_power_iff k k).mp (lt_irrefl k))
  rw [← pull_toProjective, ← pull_mono, h, map_zero]

/-- `f^m = 0` for `m > k`. -/
theorem mono_firstClass_eq_zero_of_lt (X : Type) [TopologicalSpace X] {k m : ℕ} (h : k < m) :
    mono (firstClass X k) m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  exact persist _ (mono_firstClass_eq_zero X k) (Nat.lt_succ_iff.mp h)

/-! ### The total space of the double cover -/

/-- The space `X × X × S^k` as a product of two spaces. -/
def Cover.homeomorph (X : Type) [TopologicalSpace X] (k : ℕ) : Cover X k ≃ₜ (X × X) × Sphere k :=
  (Homeomorph.prodAssoc X X (Sphere k)).symm

/-- If `Hⁱ(X) = 0` for `i > n`, then `Hⁱ(X × X × S^k) = 0` for `i > 2n + k`. -/
theorem Cover.subsingleton_cohomology (hX : ∀ i, n < i → Subsingleton (H X i)) {i : ℕ}
    (hi : 2 * n + k < i) : Subsingleton (H (Cover X k) i) := by
  have := subsingleton_prod (X := X × X) (Y := Sphere k) (m := n + n) (n := k)
    (fun j hj ↦ subsingleton_prod hX hX hj) (fun j hj ↦ subsingleton_sphere hj)
    (show n + n + k < i by omega)
  exact (pullEquiv (Cover.homeomorph X k) i).symm.toEquiv.subsingleton

/-- If every `Hⁱ(X)` is finite dimensional, then so is every `Hⁱ(X × X × S^k)`. -/
theorem Cover.finite_cohomology (hX : ∀ i, Module.Finite F (H X i)) (i : ℕ) :
    Module.Finite F (H (Cover X k) i) :=
  have := finite_prod (X := X × X) (Y := Sphere k) (finite_prod hX hX) (finite_sphere k) i
  Module.Finite.equiv (pullEquiv (Cover.homeomorph X k) i)

/-- If `Hⁿ(X) ≠ 0`, then `H^{2n+k}(X × X × S^k) ≠ 0`. -/
theorem Cover.nontrivial_cohomology (hX : Nontrivial (H X n)) :
    Nontrivial (H (Cover X k) (2 * n + k)) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : H X n)
  obtain ⟨c, hc⟩ := exists_ne (0 : H (Sphere k) k)
  have h := external_cup_ne_zero (show 2 * n + k = 2 * n + k from rfl)
    (Height.cup (two_mul n).symm (pull .fst R n a) (pull .snd R n a) : H (X × X) (2 * n)) c
    (external_cup_ne_zero _ a a ha ha) hc
  have : Nontrivial (H ((X × X) × Sphere k) (2 * n + k)) := ⟨_, _, h⟩
  exact (pullEquiv (Cover.homeomorph X k) (2 * n + k)).symm.toEquiv.nontrivial

/-! ### The orbit space -/

/-- **Vanishing.** If `Hⁱ(X; 𝔽₂) = 0` for `i > n`, then `Hⁱ((X × X × S^k)/±; 𝔽₂) = 0` for
`i > 2n + k`. -/
theorem subsingleton_cohomology (hX : ∀ i, n < i → Subsingleton (H X i)) (i : ℕ)
    (hi : 2 * n + k < i) : Subsingleton (H (WreathSquare X k) i) :=
  subsingleton_base isQuotientCoveringMap_mk (fun _ hj ↦ Cover.subsingleton_cohomology hX hj)
    (mono_firstClass_eq_zero X k) hi

/-- **Finiteness.** If every group `Hⁱ(X; 𝔽₂)` is finite dimensional, then so is every group
`Hⁱ((X × X × S^k)/±; 𝔽₂)`. -/
theorem finite_cohomology (hX : ∀ i, Module.Finite F (H X i)) (i : ℕ) :
    Module.Finite F (H (WreathSquare X k) i) :=
  finite_base isQuotientCoveringMap_mk (Cover.finite_cohomology hX) (mono_firstClass_eq_zero X k) i

/-- **Nonvanishing.** If `Hⁿ(X; 𝔽₂) ≠ 0`, then `H^{2n+k}((X × X × S^k)/±; 𝔽₂) ≠ 0`. -/
theorem nontrivial_cohomology (hX : Nontrivial (H X n)) :
    Nontrivial (H (WreathSquare X k) (2 * n + k)) :=
  have := Cover.nontrivial_cohomology (k := k) hX
  nontrivial_base isQuotientCoveringMap_mk

/-- **The top degree is one-dimensional.** If `Hⁱ(X; 𝔽₂) = 0` for `i > n`, every `Hⁱ(X; 𝔽₂)` is
finite dimensional and `Hⁿ(X; 𝔽₂)` has dimension one, then `H^{2n+k}((X × X × S^k)/±; 𝔽₂)` has
dimension one. -/
theorem finrank_cohomology_top (hX : ∀ i, n < i → Subsingleton (H X i))
    (hfin : ∀ i, Module.Finite F (H X i)) (h1 : finrank F (H X n) = 1) :
    finrank F (H (WreathSquare X k) (2 * n + k)) = 1 := by
  have h2 : finrank F (H (X × X) (2 * n)) = 1 := by
    rw [two_mul, finrank_prod_top hfin hfin hX hX, h1]
  cases k with
  | zero =>
    obtain ⟨s⟩ := sphere_nonempty 0
    exact (pullEquiv (homeomorphZero X s) (2 * n)).finrank_eq.trans h2
  | succ k =>
    have hE : finrank F (H (Cover X (k + 1)) (2 * n + (k + 1))) = 1 := by
      rw [← (pullEquiv (Cover.homeomorph X (k + 1)) _).finrank_eq,
        finrank_prod_top (finite_prod hfin hfin) (finite_sphere (k + 1))
          (fun j hj ↦ subsingleton_prod hX hX (show n + n < j by omega))
          (fun j hj ↦ subsingleton_sphere hj), h2, finrank_sphere]
    have := subsingleton_cohomology (k := k + 1) hX (2 * n + (k + 1) + 1) (Nat.lt_succ_self _)
    have := Cover.finite_cohomology (k := k + 1) hfin (2 * n + (k + 1))
    have := finite_cohomology (k := k + 1) hfin (2 * n + (k + 1))
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (transfer (isQuotientCoveringMap_mk (X := X) (k := k + 1)) (2 * n + (k + 1))).hom)
      (transfer_surjective _)
    have hX' : Nontrivial (H X n) := Module.nontrivial_of_finrank_pos (one_pos.trans_eq h1.symm)
    have := nontrivial_cohomology (k := k + 1) hX'
    have hpos := Module.finrank_pos (R := F) (M := H (WreathSquare X (k + 1)) (2 * n + (k + 1)))
    omega

end TopComb.WreathSquare
