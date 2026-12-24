module

public import TopComb.Cech.CircleProduct
public import TopComb.Cech.OddSphereProducts
public import TopComb.CechBorel.DualitySpheres
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# Products of odd-dimensional unit spheres

The product `S^{n₁} × ⋯ × S^{n_k}` of unit spheres of odd dimensions `nᵢ` has the property
`TopComb.Cech.IsOddSphereProduct ℤ _ n` that expresses `X ∼_ℤ S^{n₁} × ⋯ × S^{n_k}` in Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.10.2 (p. 423).

* `TopComb.Cech.IsOddSphereProduct.prod_of_hasSphereBasis`: the product of a cohomology sphere of
  odd dimension with a cohomology product of odd-dimensional spheres, over a field;
* `TopComb.Cech.isOddSphereProduct_spheres`: the products of unit spheres, over `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Set TensorProduct Metric Module

universe u

namespace TopComb.Cech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid

section Field

variable {K : Type} [Field K] {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]

/-- **Products with a cohomology sphere of odd dimension**: if the cohomology ring of `S` over the
field `K` is that of a sphere of odd dimension `m`, `X` is a cohomology product of spheres of odd
dimensions `nᵢ`, and the cross product `Ȟ^*(S) ⊗ Ȟ^*(X) → Ȟ^*(S × X)` is bijective, then `S × X` is
a cohomology product of spheres of the dimensions `m, n₁, …, n_k`. -/
theorem IsOddSphereProduct.prod_of_hasSphereBasis {m : ℕ} (hm : Odd m) (hS : HasSphereBasis K S m)
    (h : Function.Bijective (crossMap K S (∅ : Set X))) {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, Odd (n i)) (hX : IsOddSphereProduct K X n) :
    IsOddSphereProduct K (S × X) (Fin.cons m n : Fin (k + 1) → ℕ) := by
  obtain ⟨s, hs, hs'⟩ := hS
  obtain ⟨b₁, e₁⟩ := exists_basis_eq hs
  obtain ⟨hfd, hrk⟩ := hX.finrank
  obtain ⟨a, ha, hb⟩ := isOddSphereProduct_iff.1 hX
  let f := cohomologyRingMap (R := K) (continuous_fst : Continuous (Prod.fst : S × X → S))
  let g := cohomologyRingMap (R := K) (continuous_snd : Continuous (Prod.snd : S × X → X))
  let Φ : CohomologyRing K S ⊗[K] CohomologyRing K X ≃ₗ[K] CohomologyRing K (S × X) :=
    LinearEquiv.ofBijective (crossMap K S (∅ : Set X)) h
  have : FiniteDimensional K (CohomologyRing K S) := .of_basis b₁
  have : FiniteDimensional K (CohomologyRing K (S × X)) := Module.Finite.equiv Φ
  let c : ∀ i, CohomologyGroup K (S × X) ((Fin.cons m n : Fin (k + 1) → ℕ) i) :=
    Fin.cases (groupMap continuous_fst m s) fun i => groupMap continuous_snd (n i) (a i)
  have h₀ : (DirectSum.of (CohomologyGroup K (S × X)) _ (c 0) : CohomologyRing K (S × X)) =
      f (DirectSum.of _ m s) := (cohomologyRingMap_of continuous_fst m s).symm
  have h₁ : ∀ i : Fin k, (DirectSum.of (CohomologyGroup K (S × X)) _ (c i.succ) :
      CohomologyRing K (S × X)) = g (DirectSum.of _ (n i) (a i)) := fun i =>
    (cohomologyRingMap_of continuous_snd (n i) (a i)).symm
  have hodd : ∀ i, Odd ((Fin.cons m n : Fin (k + 1) → ℕ) i) := Fin.cases hm hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hsq : ∀ i, (DirectSum.of (CohomologyGroup K (S × X)) _ (c i) *
      DirectSum.of (CohomologyGroup K (S × X)) _ (c i) : CohomologyRing K (S × X)) = 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h₀, ← map_mul, hs', ite_eq_right hm0, map_zero]
    · rw [h₁, ← map_mul]
      exact (congrArg g (ha.1 i)).trans (map_zero g)
  refine isOddSphereProduct_of_prod_ne_zero hodd c hsq ?_ ?_
  · let x := (List.ofFn fun i => (DirectSum.of (CohomologyGroup K X) (n i) (a i) :
      CohomologyRing K X)).prod
    have hx : x ≠ 0 := fun h0 => (extBasis K k).ne_zero Finset.univ (hb.1 (by
      rw [exteriorMap_extBasis_univ, map_zero]
      exact h0))
    have h₂ : (List.ofFn fun i => (DirectSum.of (CohomologyGroup K (S × X)) _ (c i) :
        CohomologyRing K (S × X))).prod = Φ (b₁ 1 ⊗ₜ x) := by
      rw [List.ofFn_succ, List.prod_cons, h₀, funext h₁]
      refine Eq.trans ?_ (crossMap_tmul (b₁ 1) x).symm
      rw [e₁]
      refine congrArg (f (DirectSum.of _ m s) * ·) ?_
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [h₂]
    refine fun h0 => hx ?_
    have h₃ := (map_eq_zero_iff Φ Φ.injective).1 h0
    let b₂ := Module.finBasis K (CohomologyRing K X)
    refine b₂.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => ?_)
    have h₄ := DFunLike.congr_fun (congrArg (b₁.tensorProduct b₂).repr h₃) (1, j)
    rw [Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_eq_same,
      map_zero] at h₄
    simpa using h₄
  · rw [tsum_rankENat_eq_finrank, ← Φ.finrank_eq, Module.finrank_tensorProduct,
      Module.finrank_eq_card_basis b₁, hrk, Fintype.card_fin, pow_succ']

/-- A point is a cohomology product of no spheres. -/
theorem isOddSphereProduct_punit (n : Fin 0 → ℕ) :
    IsOddSphereProduct K PUnit.{u + 1} n := by
  have h0 : rankENat K (CohomologyGroup K PUnit.{u + 1} 0) = 1 := by
    have h := finrank_zero_eq_one_of_connectedSpace (k := K) (Y := PUnit.{u + 1})
    have : FiniteDimensional K (CohomologyGroup K PUnit.{u + 1} 0) :=
      Module.finite_of_finrank_eq_succ h
    rw [rankENat_eq_finrank]
    exact_mod_cast h
  refine isOddSphereProduct_of_prod_ne_zero (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) ?_ ?_
  · rw [List.ofFn_zero, List.prod_nil]
    exact fun h => one_ne_zero_of_nonempty (k := K) (Y := PUnit.{u + 1})
      (DirectSum.of_injective 0 (h.trans (map_zero _).symm))
  · rw [tsum_eq_single 0 fun i hi => by
      have := subsingleton_cohomologyGroup_point.{u} K hi
      exact rankENat_eq_zero, h0]
    simp

end Field

section Integral

/-- From the primes to `ℤ`, for a free finitely generated cohomology ring. -/
theorem isOddSphereProduct_int_of_free {Y : Type u} [TopologicalSpace Y]
    [Module.Free ℤ (CohomologyRing ℤ Y)] [Module.Finite ℤ (CohomologyRing ℤ Y)] {k : ℕ}
    {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (h : ∀ p : ℕ, ∀ _ : Fact p.Prime, IsOddSphereProduct (ZMod p) Y n) :
    IsOddSphereProduct ℤ Y n :=
  isOddSphereProduct_int cohomologyFG_of_finite_ring
    (fun _ hp => torsion_free_of_free_ring hp.ne_zero) (r := fun _ => n) (fun _ => hn)
    (fun p => h p ⟨p.2⟩) ⟨2, Nat.prime_two⟩

/-- A direct sum of free groups of finite rank is free of finite rank if it is bounded. -/
theorem free_finite_directSum {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ (V i)]
    (hV : ∀ i, Module.Free ℤ (V i) ∧ Module.Finite ℤ (V i)) (N : ℕ)
    (hN : ∀ i ≥ N, Subsingleton (V i)) :
    Module.Free ℤ (⨁ i, V i) ∧ Module.Finite ℤ (⨁ i, V i) := by
  have := fun i => (hV i).1
  have := fun i => (hV i).2
  refine ⟨Module.Free.directSum ℤ V, Module.Finite.of_surjective (∑ i : Fin N,
    DirectSum.lof ℤ ℕ V i ∘ₗ (LinearMap.proj i : (∀ i : Fin N, V i) →ₗ[ℤ] _)) ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro x _
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | of i x =>
    by_cases hi : i < N
    · refine ⟨Pi.single ⟨i, hi⟩ x, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
      · simp [DirectSum.lof_eq_of]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · have := hN i (not_lt.1 hi)
      rw [Subsingleton.elim x 0, map_zero]
      exact Submodule.zero_mem _

/-- The integral cohomology ring of a unit sphere of positive dimension is a free abelian group of
finite rank. -/
theorem free_finite_sphere {m : ℕ} (hm : m ≠ 0) :
    Module.Free ℤ (CohomologyRing ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) ∧
      Module.Finite ℤ (CohomologyRing ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
  have h := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) hm (by simp)
  exact free_finite_directSum (fun i => ⟨.of_equiv (h i).some.symm, .equiv (h i).some.symm⟩)
    (m + 1) fun i hi => h.subsingleton (by omega) (by omega)

/-- The product of an odd-dimensional unit sphere with a cohomology product of odd-dimensional
spheres, over `ℤ`. -/
theorem IsOddSphereProduct.sphere_prod {X : Type} [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] {m : ℕ} (hm : Odd m) {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (hX : IsOddSphereProduct ℤ X n) :
    IsOddSphereProduct ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × X)
      (Fin.cons m n : Fin (k + 1) → ℕ) := by
  obtain ⟨h₁, h₂⟩ := free_finite_sphere (m := m) (by rintro rfl; simp at hm)
  obtain ⟨h₃, h₄⟩ := hX.free_finite
  have hflat : Module.Flat ℤ (⨁ j, RelCohomology ℤ X ∅ j) :=
    @Module.Flat.of_free ℤ (CohomologyRing ℤ X) _ _ _ h₃
  let Φ : CohomologyRing ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ⊗[ℤ]
      CohomologyRing ℤ X ≃ₗ[ℤ] CohomologyRing ℤ
        (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × X) :=
    LinearEquiv.ofBijective _ (bijective_crossMap_sphere ℤ (m + 1) (X := X) isClosed_empty)
  have := Module.Free.of_equiv Φ
  have := Module.Finite.equiv Φ
  refine isOddSphereProduct_int_of_free (Fin.cases hm hn) fun p _ => ?_
  exact (hX.reduce hn p).prod_of_hasSphereBasis hm (hasSphereBasis_sphere p m)
    (bijective_crossMap_sphere (ZMod p) (m + 1) isClosed_empty) hn

/-- **Products of odd-dimensional unit spheres**: `S^{n₁} × ⋯ × S^{n_k}`, all `nᵢ` odd, satisfies
the property `TopComb.Cech.IsOddSphereProduct ℤ _ n` by which `X ∼_ℤ S^{n₁} × ⋯ × S^{n_k}` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.10.2, p. 423) is expressed. -/
theorem isOddSphereProduct_spheres {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, Odd (n i)) :
    IsOddSphereProduct ℤ (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1) n := by
  induction k with
  | zero =>
    have h : ∀ i, Module.Free ℤ (CohomologyGroup ℤ PUnit.{1} i) ∧
        Module.Finite ℤ (CohomologyGroup ℤ PUnit.{1} i) := fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · let e : CohomologyGroup ℤ PUnit.{1} 0 ≃ₗ[ℤ] ℤ :=
          (pointEquiv intCoeff.{0}).trans ULift.moduleEquiv
        exact ⟨.of_equiv e.symm, .equiv e.symm⟩
      · have := subsingleton_cohomologyGroup_point.{0} ℤ hi.ne'
        exact ⟨inferInstance, inferInstance⟩
    obtain ⟨h₁, h₂⟩ := free_finite_directSum h 1 fun i hi =>
      subsingleton_cohomologyGroup_point.{0} ℤ (by omega)
    exact (isOddSphereProduct_int_of_free hn fun p _ => isOddSphereProduct_punit n).of_homeomorph
      (Homeomorph.homeomorphOfUnique _ PUnit.{1})
  | succ k ih =>
    have h := (ih (fun i => n i.succ) fun i => hn i.succ).sphere_prod (hn 0) fun i => hn i.succ
    have e : (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n 0 + 1))) 1 ×
          ∀ i : Fin k, sphere (0 : EuclideanSpace ℝ (Fin (n i.succ + 1))) 1 :=
      { toEquiv := (Fin.consEquiv fun i => sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1).symm
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ)
        continuous_invFun := continuous_pi (Fin.cases continuous_fst fun i =>
          (continuous_apply i).comp continuous_snd) }
    have h' := h.of_homeomorph e
    rwa [show (Fin.cons (n 0) fun i : Fin k => n i.succ : Fin (k + 1) → ℕ) = n from
      Fin.cons_self_tail n] at h'

end Integral

end TopComb.Cech
