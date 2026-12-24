module

public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TopComb.HomPlus.Cohomology
public import TopComb.HomPlus.CycleJoin
public import TopComb.HomPlus.PathCohomology

/-!
# The cohomology of `Hom₊(C_m, K_n)`

The homotopy type of `Hom₊(C_m, K_n)` gives its cohomology with coefficients in any module. For `m ≥
2` let `k` be the integer closest to `m / 3`, that is, `k = ⌊(m + 1) / 3⌋`, so that `m = 3k` or `m =
3k ± 1`.

* `nonempty_cohomology_sphereBouquet_equiv`, `subsingleton_cohomology_sphereBouquet`: the cohomology
  of a finite wedge of spheres of the same dimension with coefficients in any module.
* `nonempty_homotopyEquiv_homPlus_cycleGraph`: for `m ≥ 2` and `n ≥ 1` the complex `Hom₊(C_m, K_n)`
  is homotopy equivalent to a wedge of `2^n` spheres of dimension `n k - 1` if `3` divides `m`, and
  to one sphere of this dimension otherwise.
* `JoinComplex.nonempty_homology_cyclePlus_equiv`, `JoinComplex.subsingleton_homology_cyclePlus_of`:
  the cohomology of the cochain complex of `Hom₊(C_m, K_n)` in positive degrees: it is zero except
  in the degree `n k - 1`, where it is `M^{2^n}` or `M`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollary 20.8 and
  Proposition 20.9, p. 353.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory AlgebraicTopology
open scoped ContinuousMap

namespace TopComb

/-! ### The cohomology of a wedge of spheres -/

section Bouquet

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- The homology of a finite wedge of spheres with coefficients in a commutative ring is free. -/
theorem projective_singularHomology_sphereBouquet (β d q : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.sphereBouquet β d)) := by
  rw [TopCat.sphereBouquet_def]
  have h (q : ℕ) : Module.Free R ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
      (TopCat.sphereWedge fun _ : Fin β => d)) :=
    .of_equiv (TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := R)
      (fun _ : Fin β => d) q).symm
  have : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.sphereWedge fun _ : Fin β => d)) :=
    ModuleCat.free_singularHomology_of_free_reducedSingularHomology (ModuleCat.of R R) q
  exact (IsProjective.iff_projective _).1 (@Module.Projective.of_free R _ _ _ _ this)

/-- The cohomology of a wedge of `β` spheres of dimension `d` in the degree `q + 1` consists of the
functions on the set of the spheres with this dimension. -/
theorem nonempty_cohomology_sphereBouquet_succ_equiv (β d q : ℕ) :
    Nonempty ((TopCat.sphereBouquet β d).singularCohomology (ModuleCat.of R R) R M (q + 1) ≃ₗ[R]
      ({_i : Fin β // d = q + 1} → M)) := by
  have := projective_singularHomology_sphereBouquet R β d
  rw [TopCat.sphereBouquet_def] at this ⊢
  let e := ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) q).app
    (TopCat.sphereWedge fun _ : Fin β => d)).toLinearEquiv.symm ≪≫ₗ
      TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := R) (fun _ : Fin β => d) (q + 1)
  exact ⟨(TopCat.sphereWedge fun _ : Fin β => d).singularKroneckerEquivOfProjectiveHomology
    (ModuleCat.of R R) M (q + 1) ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
      LinearEquiv.arrowCongr e (LinearEquiv.refl R M) ≪≫ₗ
        (Finsupp.llift M R R {_i : Fin β // d = q + 1}).symm⟩

/-- **The cohomology of a wedge of `β` spheres of dimension `d ≥ 1`** in the degree `d` is `M^β`,
for coefficients in any module `M`. -/
theorem nonempty_cohomology_sphereBouquet_equiv (β : ℕ) {d : ℕ} (hd : d ≠ 0) :
    Nonempty ((TopCat.sphereBouquet β d).singularCohomology (ModuleCat.of R R) R M d ≃ₗ[R]
      (Fin β → M)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  obtain ⟨e⟩ := nonempty_cohomology_sphereBouquet_succ_equiv R M β (d + 1) d
  exact ⟨e ≪≫ₗ LinearEquiv.funCongrLeft R M (Equiv.subtypeUnivEquiv fun _ => rfl).symm⟩

/-- The cohomology of a wedge of spheres of dimension `d` is zero in the positive degrees different
from `d`, for coefficients in any module. -/
theorem subsingleton_cohomology_sphereBouquet (β : ℕ) {d q : ℕ} (hq : q ≠ 0) (h : q ≠ d) :
    Subsingleton ((TopCat.sphereBouquet β d).singularCohomology (ModuleCat.of R R) R M q) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨e⟩ := nonempty_cohomology_sphereBouquet_succ_equiv R M β d q
  have : IsEmpty {_i : Fin β // d = q + 1} := ⟨fun i => h i.2.symm⟩
  exact e.injective.subsingleton

end Bouquet

/-! ### The complex `Hom₊(C_m, K_n)` -/

/-- The number of the spheres in `Hom₊(C_m, K_n)`: `2^n` if `3` divides `m`, and `1` otherwise. -/
def cycleSphereCount (m n : ℕ) : ℕ := if 3 ∣ m then 2 ^ n else 1

/-- **The homotopy type of `Hom₊(C_m, K_n)`** for `m ≥ 2` and `n ≥ 1`: a wedge of spheres of
dimension `n k - 1`, where `k = ⌊(m + 1) / 3⌋`, with `2^n` spheres if `3` divides `m`, and one
sphere otherwise. -/
theorem nonempty_homotopyEquiv_homPlus_cycleGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Nonempty ((homPlusComplex (SimpleGraph.cycleGraph m).Adj
      (⊤ : SimpleGraph (Fin n)).Adj).Realization ≃ₕ
        TopCat.sphereBouquet (cycleSphereCount m n) (n * ((m + 1) / 3) - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, (m + 1) / 3 = k + 1 := ⟨(m + 1) / 3 - 1, by omega⟩
  rw [hk, cycleSphereCount]
  by_cases h : 3 ∣ m
  · rw [ite_eq_left h]
    obtain rfl : m = 3 * k + 3 := by omega
    have := nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph (ι := Fin n) k
    rwa [Fintype.card_fin] at this
  · rw [ite_eq_right h]
    have := nonempty_homotopyEquiv_sphereBouquet_one_homPlus_cycleGraph (ι := Fin n)
      (k := k) (m := m) (by omega)
    rwa [Fintype.card_fin] at this

namespace JoinComplex

variable {m n j : ℕ} {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The cohomology of the cochain complex of `Hom₊(C_m, K_n)` is that of a wedge of spheres. -/
theorem nonempty_homology_cyclePlus_equiv_bouquet (hm : 2 ≤ m) (hn : 1 ≤ n) (j : ℕ) :
    Nonempty ((cochainComplex R (cyclePlus m (Fin n)) M).homology j ≃ₗ[R]
      (TopCat.sphereBouquet (cycleSphereCount m n) (n * ((m + 1) / 3) - 1)).singularCohomology
        (ModuleCat.of R R) R M j) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_homPlus_cycleGraph hm hn
  exact ⟨(homPlusCohomologyIso (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj M
    j).symm.toLinearEquiv ≪≫ₗ e.symm.singularCohomologyLinearEquiv (ModuleCat.of R R) R M j⟩

/-- **The cohomology of `Hom₊(C_m, K_n)`** in the degree `n k - 1`, `k = ⌊(m + 1) / 3⌋`: it is
`M^{2^n}` if `3` divides `m`, and `M` otherwise. -/
theorem nonempty_homology_cyclePlus_equiv (hm : 2 ≤ m) (hn : 1 ≤ n) (h0 : j ≠ 0)
    (hj : j + 1 = n * ((m + 1) / 3)) :
    Nonempty ((cochainComplex R (cyclePlus m (Fin n)) M).homology j ≃ₗ[R]
      (Fin (cycleSphereCount m n) → M)) := by
  obtain ⟨e⟩ := nonempty_homology_cyclePlus_equiv_bouquet M hm hn j
  rw [← hj, Nat.add_sub_cancel] at e
  obtain ⟨f⟩ := nonempty_cohomology_sphereBouquet_equiv R M (cycleSphereCount m n) h0
  exact ⟨e ≪≫ₗ f⟩

/-- **The cohomology of `Hom₊(C_m, K_n)`** is zero in the positive degrees different from `n k - 1`,
`k = ⌊(m + 1) / 3⌋`. -/
theorem subsingleton_homology_cyclePlus_of (hm : 2 ≤ m) (hn : 1 ≤ n) (h0 : j ≠ 0)
    (hj : j + 1 ≠ n * ((m + 1) / 3)) :
    Subsingleton ((cochainComplex R (cyclePlus m (Fin n)) M).homology j) := by
  obtain ⟨e⟩ := nonempty_homology_cyclePlus_equiv_bouquet M hm hn j
  have := subsingleton_cohomology_sphereBouquet R M (cycleSphereCount m n) h0
    (d := n * ((m + 1) / 3) - 1) (by omega)
  exact e.injective.subsingleton

end JoinComplex

end TopComb
