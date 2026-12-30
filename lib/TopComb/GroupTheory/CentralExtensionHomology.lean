module

public import TopComb.Cohomology.CoprimeTorsion
public import TopComb.GroupTheory.CentralExtensionCohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology

/-!
# Vanishing of the second homology of a group from split central extensions

Let `p` be a prime number and `G` a group such that every central extension of `G` with a kernel of
exponent `p` splits. Then `H²(G; 𝔽_p) = 0`
(`subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions`), and so
`H₂(G; 𝔽_p) = 0` by the universal coefficient theorem over the field `𝔽_p`.

* `isZero_groupHomology_zmod_of_subsingleton_cohomology`: `H_n(G; 𝔽_p) = 0` if `Hⁿ(G; 𝔽_p) = 0`;
* `isZero_groupHomologyTwo_zmod_of_split_central_extensions`: the statement above;
* `groupHomologyTrivialEquiv`: isomorphic groups have isomorphic homology;
* `exists_nsmul_eq_of_isZero_zmod`: if `H_n(X; 𝔽_p) = 0` for a space `X`, then every element of
  `H_n(X; ℤ)` is divisible by `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti

namespace TopComb

variable (p : ℕ) [Fact p.Prime]

/-- Over the field with `p` elements the homology of a group vanishes in every degree in which the
cohomology vanishes. -/
theorem isZero_groupHomology_zmod_of_subsingleton_cohomology (G : Type) [Group G] (n : ℕ)
    (h : Subsingleton (groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) n)) :
    IsZero (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) n) := by
  let k := ZMod p
  let B := TopCat.of (classifyingSpace G)
  let H := ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj B
  have h1 : Subsingleton (B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G k
      n).toLinearEquiv.injective.subsingleton
  have h2 : Subsingleton (H ⟶ ModuleCat.of k k) :=
    (B.singularKronecker_surjective (R := ModuleCat.of k k) (M := ModuleCat.of k k) n).subsingleton
  have h3 : IsZero H := by
    refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => ?_)
    refine (Module.forall_dual_apply_eq_zero_iff k x).1 fun f => ?_
    have := congrArg (fun g : H ⟶ ModuleCat.of k k => g x) (h2.elim (ModuleCat.ofHom f) 0)
    exact this
  exact h3.of_iso (classifyingSpaceSingularHomologyIsoGroupHomology k G n).symm

/-- If every central extension of `G` with a kernel of exponent `p` splits, then
`H₂(G; 𝔽_p) = 0`. -/
theorem isZero_groupHomologyTwo_zmod_of_split_central_extensions (G : Type) [Group G]
    (hsplit : ∀ {E : Type} [Group E] (q : E →* G), Function.Surjective q →
      q.ker ≤ Subgroup.center E → (∀ x ∈ q.ker, x ^ p = 1) →
      ∃ s : G →* E, q.comp s = MonoidHom.id G) :
    IsZero (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) 2) :=
  isZero_groupHomology_zmod_of_subsingleton_cohomology p G 2
    (subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions G p hsplit)

/-- Isomorphic groups have isomorphic homology with trivial coefficients. -/
def groupHomologyTrivialEquiv (k : Type) [CommRing k] {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (n : ℕ) : groupHomology (Rep.trivial k G k) n ≅ groupHomology (Rep.trivial k H k) n :=
  groupHomology.mapIso (A := Rep.trivial k G k) (B := Rep.trivial k H k) e (LinearEquiv.refl k k)
    (fun _ => rfl) n

/-- If `H_n(X; 𝔽_p) = 0`, then multiplication by `p` is surjective on `H_n(X; ℤ)`. -/
theorem exists_nsmul_eq_of_isZero_zmod {X : TopCat.{0}} {n : ℕ}
    (h : IsZero (((singularChains (ZMod p)).obj X).homology n))
    (x : ((singularChains ℤ).obj X).homology n) : ∃ y, p • y = x := by
  let G := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod p))
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T) G := fun _ => ⟨inferInstance⟩
  let e := G.singularHomologyFunctorObjCompIso (ModuleCat.of (ZMod p) (ZMod p)) n
  let l : G.obj (ModuleCat.of (ZMod p) (ZMod p)) ≅ ModuleCat.of ℤ (ULift.{0} (ZMod p)) :=
    LinearEquiv.toModuleIso (X₁ := G.obj (ModuleCat.of (ZMod p) (ZMod p)))
      (AddEquiv.ulift.symm : ZMod p ≃+ ULift.{0} (ZMod p)).toIntLinearEquiv
  let e' := (e ≪≫ (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso l).app X
  have h0 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} (ZMod p)))).obj X) := (G.map_isZero h).of_iso e'.symm
  have hex := X.singularHomology_exact_coefficient₂ (zmodCoefficientSequence_shortExact.{0} p) n
  have hm := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p n
  let i := (Cohomology.liftIntIso n).app X
  obtain ⟨y, h1⟩ : ∃ y : Cohomology.homologyWith (ModuleCat.of ℤ (ULift.{0} ℤ)) n X,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
        (zmodCoefficientSequence.{0} p).f).app X).hom y = i.inv x :=
    (ShortComplex.moduleCat_exact_iff _).1 hex (i.inv x)
      ((ModuleCat.isZero_iff_subsingleton.1 h0).elim _ _)
  suffices h : ∃ y : Cohomology.homologyWith (ModuleCat.of ℤ ℤ) n X, p • y = x from h
  refine ⟨i.hom y, ?_⟩
  rw [hm, LinearMap.lsmul_apply] at h1
  have h2 : p • y = i.inv x :=
    ((natCast_zsmul _ p).symm.trans (int_smul_eq_zsmul _ _ _).symm).trans h1
  rw [← map_nsmul, h2]
  exact i.toLinearEquiv.apply_symm_apply x

omit [Fact p.Prime] in
/-- An abelian group is zero if a number `N ≠ 0` annihilates it and all its elements are divisible
by the prime factors of `N`. -/
theorem eq_zero_of_nsmul_of_divisible {A : Type*} [AddCommGroup A] {N : ℕ} (hN : N ≠ 0)
    (h : ∀ q, q.Prime → q ∣ N → ∀ x : A, ∃ y, q • y = x) (hx : ∀ x : A, N • x = 0) (x : A) :
    x = 0 := by
  induction N using Nat.recOnMul with
  | zero => exact absurd rfl hN
  | one => simpa using hx x
  | prime q hq =>
    obtain ⟨y, rfl⟩ := h q hq dvd_rfl x
    exact hx y
  | mul a b ha hb =>
    have hb0 := right_ne_zero_of_mul hN
    -- all elements are divisible by `a`
    have hdiv : ∀ c, c ≠ 0 → (∀ q, q.Prime → q ∣ c → ∀ x : A, ∃ y, q • y = x) →
        ∀ x : A, ∃ y, c • y = x := by
      intro c
      induction c using Nat.recOnMul with
      | zero => exact fun h => absurd rfl h
      | one => exact fun _ _ x => ⟨x, one_nsmul x⟩
      | prime q hq => exact fun _ h => h q hq dvd_rfl
      | mul c d hc hd =>
        intro h0 h x
        obtain ⟨y, rfl⟩ := hc (left_ne_zero_of_mul h0) (fun q hq hd => h q hq (hd.mul_right d)) x
        obtain ⟨z, rfl⟩ := hd (right_ne_zero_of_mul h0) (fun q hq hd => h q hq (hd.mul_left c)) y
        exact ⟨z, mul_nsmul' z c d⟩
    refine hb hb0 (fun q hq hd => h q hq (hd.mul_left a)) fun x => ?_
    obtain ⟨y, rfl⟩ := hdiv a (left_ne_zero_of_mul hN)
      (fun q hq hd => h q hq (hd.mul_right b)) x
    rw [← mul_nsmul, hx]

/-- If `H_{n+1}(X; ℤ)` is annihilated by numbers prime to `p` and `H_n(X; ℤ)` has no
`p`-torsion, then `H_{n+1}(X; 𝔽_p) = 0`. -/
theorem isZero_homology_zmod_of_coprime_torsion {X : TopCat.{0}} {n : ℕ}
    (hX : ∀ z : ((singularChains ℤ).obj X).homology n, p • z = 0 → z = 0)
    (hY : ∀ z : ((singularChains ℤ).obj X).homology (n + 1), ∃ r : ℕ, r.Coprime p ∧ r • z = 0) :
    IsZero (((singularChains (ZMod p)).obj X).homology (n + 1)) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h := Cohomology.singularHomologyMap_eq_zero_of_coprime_torsion p (𝟙 X) hX hY
  rwa [CategoryTheory.Functor.map_id] at h

end TopComb
