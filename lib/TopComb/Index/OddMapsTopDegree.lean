module

public import TopComb.Cohomology.CoprimeTorsion
public import TopComb.Cohomology.FlatCoefficients
public import TopComb.Cohomology.ModTwo.CupProducts
public import TopComb.Index.HomologyTests
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Equivariant maps are nonzero in the degree of the height

Let `X` be a free `ℤ/2`-space with `w₁(X)^{n+1} = 0`.

* `Z2.exists_pull_ne_zero`: an equivariant map `f : Y → X` from a free `ℤ/2`-space with
  `w₁(Y)^n ≠ 0` is nonzero on `H^n( ; 𝔽₂)`. For `Y = S^n` this is Lemma 5.7 of S. Lim, F. Mémoli,
  Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355
  (`Z2.pull_ne_zero_of_sphere`).
* `Z2.not_coindexGE_of_isZero_homology_localization`, `Z2.not_coindexGE_of_nsmul_homology`: if
  moreover `n ≥ 1` and `H_n(X; ℤ₍₂₎) = 0`, for instance because `H_n(X; ℤ)` is annihilated by an
  odd number, then there is no equivariant map `S^n → X`.

By the exact sequence of the double cover `X → X/±1` the class `w₁(X)^n` is the transfer of a class
`a` of `X`. Transfers are natural, so that the transfer of `f^*a` is `w₁(Y)^n ≠ 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology

namespace TopComb.Z2

open Height Height.DoubleCover Examples
open TopComb.Postnikov (pull)

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y]

/-- **Equivariant maps are nonzero in the degree of the height**: if `ht X ≤ n` and `ht Y ≥ n`, then
every equivariant map `f : Y → X` is nonzero on `H^n( ; 𝔽₂)`; more precisely, there is a class `a`
of `X` such that the transfer of `f^*a` is `w₁(Y)^n`. -/
theorem exists_pull_ne_zero {n : ℕ} (hX : HeightLE X n) (hY : HeightGE Y n)
    (f : EquivariantMap ℤˣ Y X) : ∃ a : H X n, pull f.toContinuousMap Height.R n a ≠ 0 := by
  have hpX := isQuotientCoveringMap_orbitMap (X := X)
  have hpY := isQuotientCoveringMap_orbitMap (X := Y)
  have hfac : Function.FactorsThrough ((orbitMap X).comp f.toContinuousMap) (orbitMap Y) :=
    fun x y hxy => by
      obtain ⟨c, rfl⟩ := hpY.apply_eq_iff_mem_orbit.mp hxy
      change orbitMap X (f.toContinuousMap (c • y)) = orbitMap X (f.toContinuousMap y)
      rw [f.map_smul', hpX.map_smul]
  let g : C(Orbits Y, Orbits X) := hpY.toIsQuotientMap.lift _ hfac
  have hg (y : Y) : orbitMap X (f.toContinuousMap y) = g (orbitMap Y y) :=
    (DFunLike.congr_fun (hpY.toIsQuotientMap.lift_comp _ hfac) y).symm
  have hw : pull g Height.R 1 (w₁ hpX) = w₁ hpY :=
    w₁_natural hpY hpX f.toContinuousMap g hg fun _ => f.map_smul' _ _
  obtain ⟨a, ha⟩ := exists_transfer_eq hpX n (mono (w₁ hpX) n)
    ((mono_succ (w₁ hpX) n).symm.trans (hX hpX))
  refine ⟨a, fun h => ?_⟩
  have h1 := transfer_natural hpY hpX f.toContinuousMap g hg (fun _ => f.map_smul' _ _) n a
  rw [ha] at h1
  have h2 : mono (w₁ hpY) n = 0 := by
    rw [← hw, ← pull_mono]
    refine h1.symm.trans ?_
    exact (congrArg _ h).trans (map_zero _)
  cases n with
  | zero =>
    have := hY.nonempty
    have : Nonempty (Orbits Y) := ⟨orbitMap Y (Classical.arbitrary Y)⟩
    exact Height.one_ne_zero h2
  | succ n => exact (hY.2.2 n (Nat.lt_succ_self n)) h2

/-- **Lemma 5.7 of arXiv:2612.10355**: if `w₁(X)^{n+1} = 0`, then every odd map `S^n → X` is nonzero
on `H^n( ; 𝔽₂)`. -/
theorem pull_ne_zero_of_sphere {n : ℕ} (hX : HeightLE X n) (f : EquivariantMap ℤˣ (Sphere n) X) :
    pull f.toContinuousMap Height.R n ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_pull_ne_zero hX (le_ht_iff.mp (ht_sphere n).ge) f
  exact fun h => ha (by rw [h]; rfl)

/-- The groups `H_m(S^{m+1}; ℤ)` have no torsion: they are zero for `m ≥ 1` and `ℤ` for `m = 0`. -/
theorem eq_zero_of_nsmul_homology_sphere {m p : ℕ} (hp : p ≠ 0)
    (z : Cohomology.homologyWith (ModuleCat.of ℤ ℤ) m (TopCat.of (Sphere (m + 1))))
    (hz : p • z = 0) : z = 0 := by
  have h := isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (E := EuclideanSpace ℝ (Fin (m + 1 + 1))) (n := m + 1) (k := m) (by simp) (by omega)
  cases m with
  | succ m =>
    have := ModuleCat.subsingleton_of_isZero (h.of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app _).symm)
    exact Subsingleton.elim _ _
  | zero =>
    rw [reducedSingularHomologyFunctor_zero_obj] at h
    have hm : Mono ((TopCat.of (Sphere (0 + 1))).singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
      Preadditive.mono_of_isZero_kernel _ h
    refine (ModuleCat.mono_iff_injective _).mp hm ?_
    rw [map_zero]
    have h1 : p • ((TopCat.of (Sphere (0 + 1))).singularHomology₀ε (ModuleCat.of ℤ ℤ)) z =
        (0 : ℤ) := by rw [← map_nsmul, hz, map_zero]
    exact (smul_eq_zero.mp h1).resolve_left hp

/-- If `ht X ≤ m + 1` and every element of `H_{m+1}(X; ℤ)` is annihilated by an odd number, then
there is no odd map `S^{m+1} → X`. -/
theorem not_coindexGE_of_odd_torsion {m : ℕ} (hX : HeightLE X (m + 1))
    (h : ∀ z : Cohomology.homologyWith (ModuleCat.of ℤ ℤ) (m + 1) (TopCat.of X),
      ∃ r : ℕ, r.Coprime 2 ∧ r • z = 0) : ¬ CoindexGE X (m + 1) := by
  rintro ⟨f, hf⟩
  let F : EquivariantMap ℤˣ (Sphere (m + 1)) X := ⟨f, fun g x => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [Sphere.neg_one_smul]
      exact hf x⟩
  refine pull_ne_zero_of_sphere hX F ?_
  exact Cohomology.singularCohomologyMap_eq_zero_of_coprime_torsion 2 (TopCat.ofHom f)
    (fun z => eq_zero_of_nsmul_homology_sphere two_ne_zero z) h

/-- **Lemma 5.7 of arXiv:2612.10355**, second part: if `w₁(X)^{n+1} = 0` and `H_n(X; ℤ₍₂₎) = 0` for
some `n ≥ 1`, then there is no odd map `S^n → X`. -/
theorem not_coindexGE_of_isZero_homology_localization {n : ℕ} (hn : 1 ≤ n)
    (hX : HeightLE X n)
    (h : IsZero (Cohomology.homologyWith (Cohomology.localInt 2) n (TopCat.of X))) :
    ¬ CoindexGE X n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact not_coindexGE_of_odd_torsion hX
    (Cohomology.exists_nsmul_eq_zero_of_isZero_homology_localization 2 h)

/-- **An odd annihilator of the homology bounds the coindex**: if `ht X ≤ m + 1` and
`r • H_{m+1}(X; ℤ) = 0` for an odd number `r`, then there is no odd map `S^{m+1} → X`. -/
theorem not_coindexGE_of_nsmul_homology {m r : ℕ} (hX : HeightLE X (m + 1)) (hr : Odd r)
    (h : ∀ z : Cohomology.homologyWith (ModuleCat.of ℤ ℤ) (m + 1) (TopCat.of X), r • z = 0) :
    ¬ CoindexGE X (m + 1) :=
  not_coindexGE_of_odd_torsion hX fun z => ⟨r, Nat.coprime_two_right.mpr hr, h z⟩

/-- **An odd annihilator of the homology bounds the coindex**, for the coindex: if `ht X ≤ m + 1`
and `r • H_{m+1}(X; ℤ) = 0` for an odd number `r`, then `coind X ≤ m`. -/
theorem coind_le_of_nsmul_homology {m r : ℕ} (hX : HeightLE X (m + 1)) (hr : Odd r)
    (h : ∀ z : Cohomology.homologyWith (ModuleCat.of ℤ ℤ) (m + 1) (TopCat.of X), r • z = 0) :
    coind X ≤ m := by
  refine le_of_forall_natCast_le fun k hk => ?_
  by_contra hkm
  exact not_coindexGE_of_nsmul_homology hX hr h
    (le_coind_iff.mp ((by exact_mod_cast not_le.mp hkm : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ k).trans hk))

end TopComb.Z2
