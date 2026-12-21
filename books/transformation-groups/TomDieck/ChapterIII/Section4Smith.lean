module

public import TopComb.Cech.Floyd
public import TopComb.Cech.FloydCircle
public import TopComb.Cech.FloydTorus
public import TopComb.Cech.FreeActions
public import TopComb.Cech.SmithGysinGeneral

/-!
# Chapter III, Section 4: the theorems of P. A. Smith in Čech cohomology

tom Dieck, *Transformation Groups*, III.4 (pp. 199–207): Definition (4.21), Theorems (4.22),
(4.23), Remark (4.30), Proposition (4.10), Proposition (4.16)(i) and the two statements on free
actions of p. 207.

**Setting.** The book works with finite-dimensional `G`-complexes of finite orbit type and a
"suitable" cohomology (p. 177). Here the spaces are paracompact Hausdorff and finitistic
(`TopComb.Cech.Finitistic`: every open covering has a finite-dimensional open refinement), and
the cohomology is Čech cohomology (`TopComb.Cech.cohomology`); a finite-dimensional `G`-complex
is such a space. For `G = ℤ/p` (and, more generally, a finite `p`-group) the coefficients are
`K = 𝔽_p` (`TopComb.Smith.fieldCoeff (ZMod p)`); for the circle (`p = 0` in (4.11)) they are
`K = ℚ`, the action has finitely many orbit types (`(range stabilizer).Finite`) and the orbit
space is finitistic. The fixed point set `X^G` is `MulAction.fixedPoints G X` and `A^G` is
`Subtype.val ⁻¹' A`. The sphere of dimension `r = −1` is the empty set.

The proofs are the Čech forms of Bredon's Theorems III.7.9, III.7.11, III.8.1, III.8.2 and
III.10.7–III.10.10 in the shared library.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech Set
open scoped Pointwise

namespace TomDieck

universe u

/-- Sums over `Set.Ici 0` are sums over `ℕ`. -/
theorem tsum_Ici_zero_eq (f : ℕ → ℕ∞) : ∑' j : Set.Ici 0, f j = ∑' j, f j := by
  rw [show Set.Ici (0 : ℕ) = Set.univ from Set.eq_univ_of_forall fun j => Nat.zero_le j]
  exact tsum_univ f

section Definition

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X]

/-- `rk V = 1` exactly when `V ≅ K`, for a vector space `V` over `K = ZMod p`. -/
theorem rankENat_eq_one_iff_nonempty_linearEquiv {V : Type u} [AddCommGroup V]
    [Module (ZMod p) V] : rankENat (ZMod p) V = 1 ↔ Nonempty (V ≃ₗ[ZMod p] ZMod p) := by
  rw [rankENat, Cardinal.toENat_eq_one, Module.nonempty_linearEquiv_iff_lift_rank_eq,
    Module.rank_self, Cardinal.lift_one, Cardinal.lift_eq_one]

/-- `rk V = 0` exactly when `V = 0`. -/
theorem rankENat_eq_zero_iff_subsingleton {V : Type u} [AddCommGroup V] [Module (ZMod p) V] :
    rankENat (ZMod p) V = 0 ↔ Subsingleton V := by
  rw [rankENat, Cardinal.toENat_eq_zero, rank_zero_iff]

/-- **Definition (4.21), disks** (p. 202). A pair `(X, A)` is a `K`-cohomology `n`-disk if
`Hⁱ(X, A; K) = 0` for `i ≠ n` and `Hⁿ(X, A; K) ≅ K`; here `K = 𝔽_p` and `H*` is Čech
cohomology (`TopComb.Cech.IsModCohomologyDisk`). -/
theorem definition_III_4_21_disk (A : Set X) (n : ℕ) :
    IsModCohomologyDisk p X A n ↔
      (∀ i, i ≠ n →
        Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i)) ∧
      Nonempty (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n ≃ₗ[ZMod p]
        ZMod p) := by
  refine ⟨fun h => ⟨fun i hi => ?_, ?_⟩, fun ⟨h0, h1⟩ i => ?_⟩
  · have := h i
    simp only [hi, ↓reduceIte, Nat.cast_zero] at this
    exact rankENat_eq_zero_iff_subsingleton.mp this
  · have := h n
    simp only [↓reduceIte, Nat.cast_one] at this
    exact rankENat_eq_one_iff_nonempty_linearEquiv.mp this
  · by_cases hi : i = n
    · subst hi
      simp only [↓reduceIte, Nat.cast_one]
      exact rankENat_eq_one_iff_nonempty_linearEquiv.mpr h1
    · simp only [hi, ↓reduceIte, Nat.cast_zero]
      have := h0 i hi
      exact rankENat_eq_zero_iff_subsingleton.mpr this

/-- **Definition (4.21), spheres** (p. 202). A space `X` is a `K`-cohomology `n`-sphere if
`H*(X; K) ≅ H*(Sⁿ; K)`: the ranks of `Hⁱ(X; K)` are those of the `n`-sphere, `1, 0, …, 0, 1` in
degrees `0, …, n` (rank `2` in degree `0` when `n = 0`) and `0` above `n`; here `K = 𝔽_p` and
`H*` is Čech cohomology (`TopComb.Cech.IsModCohomologySphere`). -/
theorem definition_III_4_21_sphere (n : ℕ) :
    IsModCohomologySphere p X n ↔
      ∀ i, rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) =
        (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞) :=
  Iff.rfl

end Definition

section PGroups

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (hX : Finitistic X)

include hG hX

/-- **Theorem (4.22)** (P. A. Smith, p. 202), for `p ≠ 0`. If `(X, A)` is a `K`-cohomology
`n`-disk, then `(X^G, A^G)` is a `K`-cohomology `r`-disk for some `r ∈ [0, n]`; if `p ≠ 2`, then
`n − r` is even. Stated for a finite `p`-group `G` (the book's `G = ℤ/p`, and Remark (4.30)). -/
theorem theorem_III_4_22 {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
    (hD : IsModCohomologyDisk p X A n) :
    ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
      (p ≠ 2 → Even (n - r)) :=
  fixed_isModCohomologyDisk hG hX hAc hA hD

/-- **Theorem (4.23)** (P. A. Smith, p. 202), for `p ≠ 0`. If `X` is a `K`-cohomology
`n`-sphere, then `X^G` is a `K`-cohomology `r`-sphere for some `r ∈ [−1, n]` (`r = −1` meaning
`X^G = ∅`); if `p ≠ 2`, then `n − r` is even. Stated for a finite `p`-group `G` (the book's
`G = ℤ/p`, and Remark (4.30)). -/
theorem theorem_III_4_23 {n : ℕ} (hS : IsModCohomologySphere p X n) :
    (IsEmpty (fixedPoints G X) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedPoints G X) r ∧ (p ≠ 2 → Even (n - r)) :=
  fixed_isModCohomologySphere hG hX hS

/-- **Remark (4.30)** (p. 204), for a finite `p`-group `P`: if `(X, A)` is an `𝔽_p`-cohomology
`n`-disk, then `(X^P, A^P)` is an `𝔽_p`-cohomology `r`-disk for some `r ≤ n`, with `n ≡ r`
mod `2` if `p` is odd; similarly for spheres. -/
theorem remark_III_4_30 :
    (∀ {A : Set X}, IsClosed A → (∀ g : G, g • A ⊆ A) → ∀ {n : ℕ},
      IsModCohomologyDisk p X A n →
        ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
          (p ≠ 2 → Even (n - r))) ∧
    ∀ {n : ℕ}, IsModCohomologySphere p X n →
      (IsEmpty (fixedPoints G X) ∧ (p ≠ 2 → Odd n)) ∨
        ∃ r ≤ n, IsModCohomologySphere p (fixedPoints G X) r ∧ (p ≠ 2 → Even (n - r)) :=
  ⟨fun hAc hA _ hD => theorem_III_4_22 hG hX hAc hA hD, fun hS => theorem_III_4_23 hG hX hS⟩

end PGroups

section CyclicPrime

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (g : G)
  (hg : ∀ h : G, h ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)
  {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)

include hG hg hX hAc hA

/-- **Proposition (4.10)** (p. 199), for `G = ℤ/p` and coefficients an `𝔽_p`-module `M`, where
`F = X^G`: if `Hⁱ(X, A; M) = 0` for `i > n`, then `Hⁱ(X^G, A^G; M) = 0` for `i > n`. -/
theorem proposition_III_4_10 (M : ModuleCat.{u} (ZMod p)) {n : ℕ}
    (hn : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) :
    ∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A) M i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  exact fun i hi => subsingleton_fixedPointsCohomology_of_finitistic hA M hG hg hX hAc
    (N := n + 1) (fun j hj => hn j hj) hi

/-- **Proposition (4.16)(i)** (p. 200), for `G = ℤ/p`:
`∑ᵢ dim Hⁱ(X^G, A^G; 𝔽_p) ≤ ∑ᵢ dim Hⁱ(X, A; 𝔽_p)`, as an inequality in `ℕ∞` (so without the
book's finiteness hypothesis). -/
theorem proposition_III_4_16_i :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≤
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  have hp := (Fact.out : p.Prime).two_le
  have h := floyd_rank_inequality hA (Smith.fieldCoeff.{0, u} (ZMod p)) hAc hG hg hX (i := 1) le_rfl
    (by omega) 0
  have e1 := tsum_Ici_zero_eq fun j => rankENat (ZMod p)
    (fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) A j)
  have e2 := tsum_Ici_zero_eq fun j => rankENat (ZMod p)
    (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j)
  calc _ = _ := e1.symm
    _ ≤ _ := le_add_self
    _ ≤ _ := h
    _ = _ := e2

end CyclicPrime

section Circle

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] (hB : Finitistic (orbitRel.Quotient Circle X))
  (hfin : (range fun x : X => stabilizer Circle x).Finite)

include hB hfin

/-- **Proposition (4.10)** (p. 199), for `G = S¹` and coefficients a module `M` over a
`ℚ`-algebra, where `F = X^G`: if `Hⁱ(X, A; M) = 0` for `i > n`, then `Hⁱ(X^G, A^G; M) = 0` for
`i > n`. -/
theorem proposition_III_4_10_circle {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{u} R) {n : ℕ}
    (hn : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) :
    ∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i) :=
  (subsingleton_fixed_orbit_of_vanishing_rational hA hAc hB hfin M hn).1

/-- **Theorem (4.22)** (P. A. Smith, p. 202), for `p = 0`: `G = S¹`, `K = ℚ`. If `(X, A)` is a
`ℚ`-cohomology `n`-disk, then `(X^G, A^G)` is a `ℚ`-cohomology `r`-disk for some `r ∈ [0, n]`
with `n − r` even. -/
theorem theorem_III_4_22_circle {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
    {n : ℕ} (hD : IsRatCohomologyDisk X A n) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints Circle X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  circle_fixed_isRatCohomologyDisk hB hfin hA hAc hD

/-- **Theorem (4.23)** (P. A. Smith, p. 202), for `p = 0`: `G = S¹`, `K = ℚ`. If `X` is a
`ℚ`-cohomology `n`-sphere, then `X^G` is a `ℚ`-cohomology `r`-sphere for some `r ∈ [−1, n]`
with `n − r` even (`r = −1` meaning `X^G = ∅`, and then `n` is odd). -/
theorem theorem_III_4_23_circle {n : ℕ} (hS : IsRatCohomologySphere X n) :
    (IsEmpty (fixedPoints Circle X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints Circle X) r ∧ Even (n - r) :=
  circle_fixed_isRatCohomologySphere hB hfin hS

end Circle

section Torus

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (hX : TorusFinitistic k X) (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite)

include hX hfin

/-- **Remark (4.30)** (p. 204), for `p = 0`: a `k`-dimensional torus `T` with finitely many orbit
types acting on `X`, whose orbit spaces by the closed connected subgroups of `T` are finitistic
(`TopComb.Cech.TorusFinitistic`). If `(X, A)` is a `ℚ`-cohomology `n`-disk, then `(X^T, A^T)` is
a `ℚ`-cohomology `r`-disk with `r ≤ n` and `n − r` even; similarly for spheres. -/
theorem remark_III_4_30_torus :
    (∀ {A : Set X}, IsClosed A → (∀ g : Fin k → Circle, g • A ⊆ A) → ∀ {n : ℕ},
      IsRatCohomologyDisk X A n →
        ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
          Even (n - r)) ∧
    ∀ {n : ℕ}, IsRatCohomologySphere X n →
      (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
        ∃ r ≤ n, IsRatCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) :=
  ⟨fun hAc hA _ hD => torus_fixed_isRatCohomologyDisk hX hfin hAc hA hD,
    fun hS => torus_fixed_isRatCohomologySphere hX hfin hS⟩

end Torus

section FreeActions

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **Page 207**: `ℤ/p × ℤ/p` cannot act freely on a finite-dimensional `ℤ`-cohomology
`n`-sphere. Here: on a finitistic integral Čech cohomology `n`-sphere. -/
theorem unnumbered_III_4_p207_not_free {p : ℕ} [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p × ZMod p)) X]
    [ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X] (hX : Finitistic X) {n : ℕ}
    (hS : IsIntCohomologySphere X n) :
    ¬ ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : X), g • x = x → g = 1 :=
  not_free_zmod_prod hX (hS.isModCohomologySphere p)

/-- **Page 207**: a finite group `G` acting freely on a finite-dimensional `ℤ`-cohomology
sphere has all abelian subgroups cyclic. Here: on a finitistic integral Čech cohomology
`n`-sphere. -/
theorem unnumbered_III_4_p207_abelian_cyclic (G : Type*) [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {n : ℕ} (hS : IsIntCohomologySphere X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (H : Subgroup G)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  isCyclic_of_free_of_isIntCohomologySphere hX hS hfree H hH

end FreeActions

end TomDieck
