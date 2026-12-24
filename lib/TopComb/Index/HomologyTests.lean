module

public import TopComb.Index.Relations
public import TopComb.Cohomology.DoubleCover.Transfer
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Reduced

@[expose] public section

/-!
# The height of a free ℤ/2-space and its mod-2 homology

Let `X` be a Hausdorff space with a free continuous involution, and `w = w₁(X) ∈ H¹(X/ℤ₂; 𝔽₂)`.

* `Z2.w₁Power X k` is the class `w^k ∈ H^k(X/ℤ₂; 𝔽₂)`, with `w^0 = 1`; it is nonzero if and only if
  `ht X ≥ k` (`Z2.w₁Power_ne_zero_iff`).
* `Z2.HeightGE.succ_of_homotopic_invariant`, `Z2.ht_add_one_le_of_homotopic_invariant`: if an
  equivariant map `f : X → Y` is homotopic to a map `k` with `k(-x) = k(x)`, then
  `ht X + 1 ≤ ht Y`. The proof uses the transfer (`TopComb.Cohomology.DoubleCover.Transfer`).
* `Z2.ReducedCohomology X n`: the reduced cohomology `H̃ⁿ(X; 𝔽₂)`, the quotient of `Hⁿ(X; 𝔽₂)` by
  the classes pulled back from a point.
* `Z2.nontrivial_reducedCohomology_of_ht_eq`, `Z2.not_isZero_reducedHomology_of_ht_eq`: if
  `ht X = d`, then `H̃^d(X; 𝔽₂) ≠ 0` and `H̃_d(X; 𝔽₂) ≠ 0`.
* `Z2.heightGE_of_isZero_reducedHomology`: if `X` is nonempty and `H̃_i(X; 𝔽₂) = 0` for `i < n`,
  then `ht X ≥ n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 8.24, p. 123;
  Theorem 19.16 and Corollary 19.17, pp. 338–340.
* C. Schultz, *A short proof of `w₁ⁿ(Hom(C_{2r+1}, K_{n+2})) = 0` for all `n` and a graph colouring
  theorem by Babson and Kozlov*, arXiv:math/0507346, for a short proof in the same spirit.
-/

noncomputable section

namespace TopComb.Z2

open CategoryTheory CategoryTheory.Limits TauCeti Topology AlgebraicTopology
open Height Height.DoubleCover

/-! ### The powers of `w₁` -/

section Powers

variable (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

/-- The power `w₁(X)^k ∈ H^k(X/ℤ₂; 𝔽₂)` of the first Stiefel–Whitney class of a free ℤ/2-space, with
`w₁(X)^0 = 1`. -/
def w₁Power : (k : ℕ) → H (Orbits X) k
  | 0 => (TopCat.of (Orbits X)).singularCohomologyZeroOne (k := F)
  | k + 1 => power (w₁ (isQuotientCoveringMap_orbitMap (X := X))) k

/-- The powers with positive exponent are the classes `Height.power`. -/
theorem w₁Power_succ (k : ℕ) :
    w₁Power X (k + 1) = power (w₁ (isQuotientCoveringMap_orbitMap (X := X))) k := rfl

variable {X}

/-- **`w₁(X)^k ≠ 0` if and only if `ht X ≥ k`.** In particular `w₁(X)^0 ≠ 0` if and only if `X` is
nonempty. -/
theorem w₁Power_ne_zero_iff {k : ℕ} : w₁Power X k ≠ 0 ↔ HeightGE X k := by
  cases k with
  | zero =>
    rw [heightGE_zero_iff]
    constructor
    · intro h
      by_contra hX
      rw [not_nonempty_iff] at hX
      have : IsEmpty (Orbits X) := ⟨fun b => Quotient.inductionOn b fun x => hX.false x⟩
      have : Subsingleton (H (Orbits X) 0) := ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_isEmpty R F R (TopCat.of (Orbits X)) 0)
      exact h (Subsingleton.elim _ _)
    · rintro ⟨x⟩ h
      have h1 := singularCohomologyZeroEval_singularCohomologyZeroOne (k := F)
        (X := TopCat.of (Orbits X)) (orbitMap X x)
      change (TopCat.of (Orbits X)).singularCohomologyZeroOne (k := F) = 0 at h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
  | succ k =>
    have h := heightLE_iff_not_heightGE (X := X) (d := k)
    rw [heightLE_iff_of_cover (isQuotientCoveringMap_orbitMap (X := X))] at h
    rw [w₁Power_succ, ne_eq, h, not_not]

/-- `w₁(X)^k = 0` if and only if `ht X < k`. -/
theorem w₁Power_eq_zero_iff {k : ℕ} : w₁Power X k = 0 ↔ ht X < k := by
  rw [ht_lt_iff, ← w₁Power_ne_zero_iff, not_not]

end Powers

/-! ### Maps homotopic to an invariant map -/

section Invariant

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y]

/-- **The height drops along maps homotopic to an invariant map.** Let `f : X → Y` be an equivariant
map of free ℤ/2-spaces that is homotopic (not equivariantly) to a map `k` with `k(-x) = k(x)`. Then
`ht X ≥ n` implies `ht Y ≥ n + 1`. -/
theorem HeightGE.succ_of_homotopic_invariant {n : ℕ} (h : HeightGE X n) (f : EquivariantMap ℤˣ X Y)
    (k : C(X, Y)) (hk : ∀ x, k ((-1 : ℤˣ) • x) = k x) (hfk : f.toContinuousMap.Homotopic k) :
    HeightGE Y (n + 1) := by
  have hX := isQuotientCoveringMap_orbitMap (X := X)
  have hY := isQuotientCoveringMap_orbitMap (X := Y)
  have he (x : X) : f.toContinuousMap ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f.toContinuousMap x :=
    f.map_smul' (-1) x
  by_contra hc
  rw [← heightLE_iff_not_heightGE, heightLE_iff_of_cover hY] at hc
  cases n with
  | zero =>
    obtain ⟨x⟩ := h.nonempty
    obtain ⟨K⟩ := hfk
    have h1 : Joined (f.toContinuousMap x) (k x) := ⟨K.evalAt x⟩
    have h2 : Joined (f.toContinuousMap ((-1 : ℤˣ) • x)) (k ((-1 : ℤˣ) • x)) := ⟨K.evalAt _⟩
    rw [hk, he] at h2
    exact w₁_ne_zero_of_joined hY (h1.trans h2.symm) hc
  | succ n =>
    have hq : Function.FactorsThrough ((orbitMap Y).comp f.toContinuousMap) (orbitMap X) := by
      intro a b hab
      obtain ⟨g, rfl⟩ := hX.apply_eq_iff_mem_orbit.mp hab
      change orbitMap Y (f.toContinuousMap (g • b)) = orbitMap Y (f.toContinuousMap b)
      rw [f.map_smul', orbitMap_smul]
    have hkf : Function.FactorsThrough k (orbitMap X) := by
      intro a b hab
      obtain ⟨g, rfl⟩ := hX.apply_eq_iff_mem_orbit.mp hab
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp only [one_smul]
      · exact hk b
    let g := hX.toIsQuotientMap.lift _ hq
    let k' := hX.toIsQuotientMap.lift k hkf
    have hg (x : X) : orbitMap Y (f.toContinuousMap x) = g (orbitMap X x) :=
      (DFunLike.congr_fun (hX.toIsQuotientMap.lift_comp _ hq) x).symm
    have hk' : k'.comp (orbitMap X) = k := hX.toIsQuotientMap.lift_comp k hkf
    have hz := power_w₁_eq_zero_of_homotopic_factor hX hY f.toContinuousMap g hg he k'
      (by rwa [hk']) hc
    exact h.2.2 n (Nat.lt_succ_self n) (by rwa [power_w₁_eq_zero_iff_of_cover _ hX])

/-- **`ht X + 1 ≤ ht Y`** if some equivariant map `X → Y` of free ℤ/2-spaces is homotopic to a map
that takes the same value at `x` and `-x`. For empty `X` the left side is `⊥`. -/
theorem ht_add_one_le_of_homotopic_invariant (f : EquivariantMap ℤˣ X Y) (k : C(X, Y))
    (hk : ∀ x, k ((-1 : ℤˣ) • x) = k x) (hfk : f.toContinuousMap.Homotopic k) :
    ht X + 1 ≤ ht Y := by
  refine le_of_forall_natCast_le fun n hn => le_ht_iff.mpr ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [ht_eq_bot_iff.mpr hX, WithBot.bot_add] at hn
    exact absurd (le_bot_iff.mp hn) (natCast_ne_bot n)
  cases n with
  | zero => exact heightGE_zero_iff.mpr (hX.map f)
  | succ n =>
    refine HeightGE.succ_of_homotopic_invariant ?_ f k hk hfk
    rw [← not_not (a := HeightGE X n), ← ht_lt_iff]
    intro hlt
    refine absurd hn (not_le.mpr ?_)
    rcases n with _ | n
    · exact absurd hlt (not_lt.mpr (le_ht_iff.mpr (heightGE_zero_iff.mpr hX)))
    · rw [ht_lt_iff, ← heightLE_iff_not_heightGE, ← ht_le_iff] at hlt
      calc ht X + 1 ≤ (n : WithBot ℕ∞) + 1 := by gcongr
        _ < ((n + 1 + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.lt_succ_self (n + 1)

end Invariant

/-! ### Reduced cohomology -/

section Reduced

/-- The reduced mod-2 cohomology `H̃ⁿ(X; 𝔽₂)`: the quotient of `Hⁿ(X; 𝔽₂)` by the classes pulled
back from a point. For nonempty `X` these are the constant classes for `n = 0`, and only `0` for
`n > 0`. -/
abbrev ReducedCohomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  H X n ⧸ LinearMap.range (TopCat.singularCohomologyMap (R := Height.R) (k := F) (M := Height.R)
    (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) n).hom

variable {X : Type} [TopologicalSpace X]

/-- In positive degrees reduced cohomology is cohomology. -/
theorem subsingleton_reducedCohomology_succ_iff {n : ℕ} :
    Subsingleton (ReducedCohomology X (n + 1)) ↔ Subsingleton (H X (n + 1)) := by
  have : Subsingleton (H PUnit (n + 1)) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_point R F R (TopCat.of PUnit) (Nat.succ_ne_zero n))
  have hr : LinearMap.range (TopCat.singularCohomologyMap (R := Height.R) (k := F) (M := Height.R)
      (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) (n + 1)).hom = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    rw [Subsingleton.elim c 0, map_zero]
    exact zero_mem _
  rw [Submodule.Quotient.subsingleton_iff, hr]
  exact subsingleton_iff_bot_eq_top.trans (Submodule.subsingleton_iff F)

variable [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

/-- If `ht X ≥ n + 1` and `ht X ≤ n + 1`, then `H^{n+1}(X; 𝔽₂) ≠ 0`: the class `w₁^{n+1}` is the
transfer of a class of `X`. -/
private theorem nontrivial_cohomology {n : ℕ} (h : HeightGE X (n + 1)) (h' : HeightLE X (n + 1)) :
    ¬ Subsingleton (H X (n + 1)) := by
  intro hs
  have hX := isQuotientCoveringMap_orbitMap (X := X)
  obtain ⟨y, hy⟩ := exists_transfer_eq hX (n + 1) (power (w₁ hX) n) (h' hX)
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact h.2.2 n (Nat.lt_succ_self n) hy.symm

/-- **If `ht X = d`, then `H̃^d(X; 𝔽₂) ≠ 0`** (Kozlov, *Combinatorial Algebraic Topology*,
Theorem 19.16). -/
theorem nontrivial_reducedCohomology_of_ht_eq {d : ℕ} (h : ht X = d) :
    Nontrivial (ReducedCohomology X d) := by
  have h1 : HeightGE X d := le_ht_iff.mp h.ge
  have h2 : HeightLE X d := ht_le_iff.mp h.le
  rw [← not_subsingleton_iff_nontrivial]
  cases d with
  | succ n =>
    rw [subsingleton_reducedCohomology_succ_iff]
    exact nontrivial_cohomology h1 h2
  | zero =>
    intro hs
    obtain ⟨x⟩ := h1.nonempty
    have hX := isQuotientCoveringMap_orbitMap (X := X)
    obtain ⟨l, hl⟩ := exists_label_of_w₁_eq_zero hX (h2 hX)
    obtain ⟨u, hu⟩ := exists_singularCohomologyZeroEval_eq (k := F) (X := TopCat.of X) l.value hl
    rw [Submodule.Quotient.subsingleton_iff] at hs
    obtain ⟨c, hc⟩ : u ∈ LinearMap.range (TopCat.singularCohomologyMap (R := Height.R) (k := F)
      (M := Height.R) (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) 0).hom := hs ▸ trivial
    have hv (y : X) : l.value y =
        singularCohomologyZeroEval (k := F) (X := TopCat.of PUnit) PUnit.unit c := by
      rw [← hu y, ← hc]
      exact singularCohomologyZeroEval_naturality (k := F)
        (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) y c
    have := (hv ((-1 : ℤˣ) • x)).trans (hv x).symm
    rw [l.flip] at this
    exact one_ne_zero (add_eq_left.mp this)

/-- **If `ht X = d`, then `H̃_d(X; 𝔽₂) ≠ 0`** (Kozlov, *Combinatorial Algebraic Topology*,
Corollary 19.17). -/
theorem not_isZero_reducedHomology_of_ht_eq {d : ℕ} (h : ht X = d) :
    ¬ IsZero ((reducedSingularHomologyFunctor Height.R d).obj (TopCat.of X)) := by
  have h1 : HeightGE X d := le_ht_iff.mp h.ge
  have h2 : HeightLE X d := ht_le_iff.mp h.le
  intro hz
  cases d with
  | succ n =>
    have hs : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} F) (n + 1)).obj
        Height.R).obj (TopCat.of X)) := ModuleCat.subsingleton_of_isZero
      (hz.of_iso ((reducedSingularHomologySuccIso Height.R n).app (TopCat.of X)).symm)
    exact nontrivial_cohomology h1 h2
      ((TopCat.of X).singularCohomologyDualEquiv (k := F) (n + 1)).toEquiv.subsingleton
  | zero =>
    obtain ⟨x⟩ := h1.nonempty
    have hX := isQuotientCoveringMap_orbitMap (X := X)
    rw [reducedSingularHomologyFunctor_zero_obj] at hz
    have hm : Mono ((TopCat.of X).singularHomology₀ε Height.R) :=
      Preadditive.mono_of_isZero_kernel _ hz
    have he : singularHomology₀Section (X := TopCat.of X) Height.R x =
        singularHomology₀Section Height.R ((-1 : ℤˣ) • x) := by
      rw [← cancel_mono ((TopCat.of X).singularHomology₀ε Height.R),
        singularHomology₀Section_singularHomology₀ε, singularHomology₀Section_singularHomology₀ε]
    have hj := (singularHomology₀Section_apply_eq_iff (M := Height.R) (X := TopCat.of X)
      (r := (1 : F)) one_ne_zero).mp (congrArg (fun φ => φ.hom (1 : F)) he)
    exact w₁_ne_zero_of_joined hX hj (h2 hX)

/-- **Vanishing homology bounds the height from below**: if `X` is nonempty and
`H̃_i(X; 𝔽₂) = 0` for all `i < n`, then `ht X ≥ n`. -/
theorem heightGE_of_isZero_reducedHomology [Nonempty X] {n : ℕ}
    (h : ∀ i < n, IsZero ((reducedSingularHomologyFunctor Height.R i).obj (TopCat.of X))) :
    HeightGE X n := by
  induction n with
  | zero => exact heightGE_zero_iff.mpr ‹_›
  | succ n ih =>
    have hn := ih fun i hi => h i (by omega)
    by_contra hc
    refine not_isZero_reducedHomology_of_ht_eq (le_antisymm ?_ (le_ht_iff.mpr hn))
      (h n (Nat.lt_succ_self n))
    exact ht_le_iff.mpr (heightLE_iff_not_heightGE.mpr hc)

end Reduced

end TopComb.Z2
