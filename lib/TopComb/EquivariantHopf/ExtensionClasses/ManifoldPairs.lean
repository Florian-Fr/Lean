module

public import TopComb.EquivariantHopf.ExtensionClasses.AbsoluteClass
public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.EulerCharacteristic.SingularComparison

/-!
# Classes of pairs in a manifold and transitive actions on the components

Let a finite group `W` act on a closed oriented manifold `M` of dimension `n = m + 1 ≥ 1` and
preserve a closed Euclidean neighbourhood retract `B`. Let `w ∈ W` multiply the orientation by
`ε(w)`, and let `ω = Σ_w ε(w⁻¹) w`. The manifold may be disconnected; the condition on the
orientation is stated for the classes of the points of `M` in `Hⁿ(M; ℤ)`.

* `TopComb.pointCohomologyClass`: the class of a point in `Hⁿ(M; ℤ)`.
* `TopComb.pairComparison_surjective`: Čech classes represent all classes of `Hⁿ(M, B; ℤ)`.
* `TopComb.exists_twisted_sum_of_transitive`: suppose that points of `M ∖ B` in the same path
  component of `M` can be joined in `M ∖ B` after a translation by an element of `W`. If
  `ω · j^* u = 0` for `u ∈ Hⁿ(M, B; ℤ)`, then `u` is a sum of elements `c - ε(w⁻¹) w^* c`.
* `TopComb.RelGCWComplex.absoluteForgetClass_injective_of_transitive`: so the condition (5.25) holds
  for a relative complex `(M, B)` with free cells.

This is the argument for Remark 5.6 in A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, p. 107. The proof uses
Alexander duality `Ȟⁿ(M, B; ℤ) ≅ H₀(M ∖ B; ℤ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti Set Topology Module

namespace TopComb

open Fundamental Cech AlexanderDuality

attribute [local instance 2000] ModuleCat.instLinear

variable {M E : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (O : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- The class of a point of `M ∖ A` in `Ȟⁿ(M, A; ℤ) ≅ H₀(M ∖ A; ℤ)`. -/
theorem exists_pointClass {A : Set M} (hA : IsClosed A) (x : complOpens hA) :
    ∃ t : cohomology PUnit.{1} M A Z n, complDuality O hn Z hA n 0 (Nat.add_zero n) t =
      singularHomology₀Section (X := TopCat.of (complOpens hA)) Z x (1 : ℤ) :=
  (bijective_complDuality O hn Z hA n 0 _).2 _

omit [SecondCountableTopology M] in
/-- The class of a point restricts to the class of this point. -/
theorem complDuality_restrictMap_point {A A' : Set M} (hA : IsClosed A) (hA' : IsClosed A')
    (h : A ⊆ A') (x : complOpens hA') {t : cohomology PUnit.{1} M A' Z n}
    (ht : complDuality O hn Z hA' n 0 (Nat.add_zero n) t =
      singularHomology₀Section (X := TopCat.of (complOpens hA')) Z x (1 : ℤ)) :
    complDuality O hn Z hA n 0 (Nat.add_zero n) (restrictMap Z n h t) =
      singularHomology₀Section (X := TopCat.of (complOpens hA)) Z (complInclusion hA hA' h x)
        (1 : ℤ) := by
  have h1 := ConcreteCategory.congr_hom
    (complDuality_naturality O hn Z hA n 0 hA' h (Nat.add_zero n)) t
  refine h1.trans ?_
  change singularHomologyMap Z 0 _ (complDuality O hn Z hA' n 0 _ t) = _
  rw [ht]
  exact ConcreteCategory.congr_hom (singularHomology₀Section_naturality Z
    (TopCat.ofHom (complInclusion hA hA' h)) x) (1 : ℤ)

section PointClasses

variable {X : TopCat.{0}} {N : ModuleCat.{0} ℤ}
  (D : N ⟶ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).obj X)
  (hD : Function.Bijective D) (t : X → N)
  (ht : ∀ x, D (t x) = singularHomology₀Section Z x (1 : ℤ))

/-- An additive map as a morphism of modules over the integers. -/
def intModuleHom {N : ModuleCat.{0} ℤ} {A : Type} [AddCommGroup A] (f : N →+ A) :
    N ⟶ ModuleCat.of ℤ A :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r v ↦ (congrArg f (int_smul_eq_zsmul N.isModule r v)).trans
        (map_zsmul f r v) }

include hD ht

/-- Let `D : N → H₀(X; ℤ)` be bijective and let `t x ∈ N` correspond to the class of the point `x`.
Additive maps on `N` are determined by their values at the elements `t x`. -/
theorem addMonoidHom_ext_pointClass {A : Type} [AddCommGroup A] {f g : N →+ A}
    (h : ∀ x, f (t x) = g (t x)) : f = g := by
  have : IsIso D := (ConcreteCategory.isIso_iff_bijective D).2 hD
  have hDi (v : N) : inv D (D v) = v := ConcreteCategory.congr_hom (IsIso.hom_inv_id D) v
  have h1 : inv D ≫ intModuleHom f = inv D ≫ intModuleHom g := by
    refine singularHomology₀_hom_ext Z fun x ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change f (inv D (singularHomology₀Section Z x (1 : ℤ))) =
      g (inv D (singularHomology₀Section Z x (1 : ℤ)))
    rw [← ht, hDi, h]
  ext v
  rw [← hDi v]
  exact ConcreteCategory.congr_hom h1 (D v)

omit hD in
/-- Let `D : N → H₀(X; ℤ)` map `t x ∈ N` to the class of the point `x`.
There is an additive map on `N` with prescribed values at the elements `t x`, if these values are
constant along paths. -/
theorem exists_addMonoidHom_pointClass {A : Type} [AddCommGroup A] (v : X → A)
    (hv : ∀ x y, Joined x y → v x = v y) : ∃ f : N →+ A, ∀ x, f (t x) = v x := by
  let v' (x : X) : Z ⟶ ModuleCat.of ℤ A := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (v x))
  have hv' ⦃x y : X⦄ (γ : Path x y) : v' x = v' y :=
    congrArg (fun a ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)) (hv x y ⟨γ⟩)
  refine ⟨(D ≫ singularHomology₀Desc Z v' hv').hom.toAddMonoidHom, fun x ↦ ?_⟩
  change singularHomology₀Desc Z v' hv' (D (t x)) = v x
  rw [ht]
  refine (ConcreteCategory.congr_hom
    (singularHomology₀Section_singularHomology₀Desc Z v' hv' x) (1 : ℤ)).trans ?_
  exact one_smul ℤ (v x)

end PointClasses

include O hn in
/-- If `M ∖ A` is path connected, `Ȟⁿ(M, A; ℤ) → Ȟⁿ(M; ℤ)` is injective. -/
theorem restrictMap_injective_of_pathConnected {A : Set M}
    (hA : IsClosed A) [PathConnectedSpace (complOpens hA)] :
    Function.Injective (restrictMap Z n (empty_subset A) :
      cohomology PUnit.{1} M A Z n → cohomology PUnit.{1} M ∅ Z n) := by
  have h : Function.Injective (complDuality O hn Z hA n 0 (Nat.add_zero n) ≫ singularHomologyMap Z 0
      (TopCat.ofHom (complInclusion isClosed_empty hA (empty_subset A)))) := by
    rw [ConcreteCategory.coe_comp]
    exact ((ModuleCat.mono_iff_injective _).1
      (mono_singularHomologyMap_zero_of_pathConnectedSpace Z _)).comp
        (bijective_complDuality O hn Z hA n 0 _).1
  rw [← complDuality_naturality O hn Z isClosed_empty n 0 hA (empty_subset A) (Nat.add_zero n),
    ConcreteCategory.coe_comp] at h
  exact h.of_comp

/-! ### Comparison with singular cohomology -/

section Comparison

variable {A A' : Set M}

/-- The comparison map `Ȟⁿ(M, A; ℤ) → Hⁿ(M, A; ℤ)`. -/
def pairComparison (A : Set M) (n : ℕ) :
    cohomology PUnit.{1} M A Z n →ₗ[ℤ] integralPairCohomology A n :=
  (cechToSingularRel (TopCat.of M) ℤ Z n A).hom

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem pairToSpace_pairComparison (t : cohomology PUnit.{1} M A Z n) :
    pairToSpace A n (pairComparison A n t) =
      cechToSingular (TopCat.of M) ℤ Z n (restrictMap Z n (empty_subset A) t) :=
  (ConcreteCategory.congr_hom (restrictMap_comp_cechToSingular (Z := TopCat.of M) (R := ℤ)
    (M := Z) (n := n) A) t).symm

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem pairComparison_cohomologyMap (φ : C(M, M)) (h : MapsTo φ A A')
    (t : cohomology PUnit.{1} M A' Z n) :
    pairComparison A n (cohomologyMap (G := PUnit.{1}) .rel Z n φ.continuous (fun _ _ ↦ rfl) h t) =
      pairPullback φ h n (pairComparison A' n t) :=
  ConcreteCategory.congr_hom (cohomologyMap_comp_cechToSingularRel (X := TopCat.of M)
    (Y := TopCat.of M) (TopCat.ofHom φ) h ℤ Z n) t

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem pairComparison_restrictMap (h : A ⊆ A') (t : cohomology PUnit.{1} M A' Z n) :
    pairComparison A n (restrictMap Z n h t) =
      pairPullback (.id M) (fun _ hx ↦ h hx) n (pairComparison A' n t) :=
  (congrArg (pairComparison A n) (ConcreteCategory.congr_hom
    (restrictMap_eq_cohomologyMap_id' ℤ Z n (Z := TopCat.of M) h) t)).trans
      (pairComparison_cohomologyMap (.id M) _ t)

end Comparison

/-- **The cohomology class of a point** `x` of the closed oriented `n`-manifold `M`: the element of
`Hⁿ(M; ℤ)` which corresponds to the class of `x` in `H₀(M; ℤ)` by Poincaré duality. -/
def pointCohomologyClass (x : M) : integralCohomology M n :=
  cechToSingular (TopCat.of M) ℤ Z n
    (exists_pointClass O hn isClosed_empty ⟨x, notMem_empty x⟩).choose

theorem pairToSpace_pointClass {A : Set M} (hA : IsClosed A) (x : complOpens hA)
    {t : cohomology PUnit.{1} M A Z n} (ht : complDuality O hn Z hA n 0 (Nat.add_zero n) t =
      singularHomology₀Section (X := TopCat.of (complOpens hA)) Z x (1 : ℤ)) :
    pairToSpace A n (pairComparison A n t) = pointCohomologyClass O hn (x : M) := by
  rw [pairToSpace_pairComparison]
  refine congrArg (cechToSingular (TopCat.of M) ℤ Z n) ?_
  refine (bijective_complDuality O hn Z isClosed_empty n 0 (Nat.add_zero n)).1 ?_
  rw [complDuality_restrictMap_point O hn isClosed_empty hA (empty_subset A) x ht]
  exact (exists_pointClass O hn isClosed_empty ⟨(x : M), notMem_empty _⟩).choose_spec.symm

/-- Additive maps on `Hⁿ(M; ℤ)` are determined by their values at the classes of points. -/
theorem addMonoidHom_ext_pointCohomologyClass {A : Type} [AddCommGroup A]
    {f g : integralCohomology M n →+ A}
    (h : ∀ x, f (pointCohomologyClass O hn x) = g (pointCohomologyClass O hn x)) : f = g := by
  have := isIso_cechToSingular_of_chartedSpace (E := E) (X := M) (R := ℤ) (M := Z) n
  have h1 := addMonoidHom_ext_pointClass (X := TopCat.of (complOpens isClosed_empty)) _
    (bijective_complDuality O hn Z (isClosed_empty (X := M)) n 0 (Nat.add_zero n)) _
    (fun x ↦ (exists_pointClass O hn isClosed_empty x).choose_spec)
    (f := f.comp (cechToSingular (TopCat.of M) ℤ Z n).hom.toAddMonoidHom)
    (g := g.comp (cechToSingular (TopCat.of M) ℤ Z n).hom.toAddMonoidHom) fun x ↦ h x
  ext v
  obtain ⟨v, rfl⟩ := (ConcreteCategory.bijective_of_isIso (cechToSingular (TopCat.of M) ℤ Z n)).2 v
  exact DFunLike.congr_fun h1 v

/-- There is an additive map on `Hⁿ(M; ℤ)` with prescribed values at the classes of points, if these
values are constant along paths. -/
theorem exists_addMonoidHom_pointCohomologyClass {A : Type} [AddCommGroup A] (v : M → A)
    (hv : ∀ x y, Joined x y → v x = v y) :
    ∃ f : integralCohomology M n →+ A, ∀ x, f (pointCohomologyClass O hn x) = v x := by
  have := isIso_cechToSingular_of_chartedSpace (E := E) (X := M) (R := ℤ) (M := Z) n
  obtain ⟨f, hf⟩ := exists_addMonoidHom_pointClass (X := TopCat.of (complOpens isClosed_empty))
    (complDuality O hn Z (isClosed_empty (X := M)) n 0 (Nat.add_zero n)) _
    (fun x ↦ (exists_pointClass O hn isClosed_empty x).choose_spec) (fun x ↦ v x)
    fun x y h ↦ hv x y (h.map continuous_subtype_val)
  refine ⟨f.comp (inv (cechToSingular (TopCat.of M) ℤ Z n)).hom.toAddMonoidHom, fun x ↦ ?_⟩
  refine Eq.trans (congrArg f ?_) (hf ⟨x, notMem_empty x⟩)
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (cechToSingular (TopCat.of M) ℤ Z n)) _

/-- Points which are joined by a path have the same cohomology class. -/
theorem pointCohomologyClass_eq_of_joined {x y : M} (h : Joined x y) :
    pointCohomologyClass O hn x = pointCohomologyClass O hn y := by
  refine congrArg (cechToSingular (TopCat.of M) ℤ Z n) ?_
  refine (bijective_complDuality O hn Z isClosed_empty n 0 (Nat.add_zero n)).1 ?_
  rw [(exists_pointClass O hn isClosed_empty ⟨x, notMem_empty x⟩).choose_spec,
    (exists_pointClass O hn isClosed_empty ⟨y, notMem_empty y⟩).choose_spec]
  let f : C(M, complOpens (isClosed_empty (X := M))) := ⟨fun z ↦ ⟨z, notMem_empty z⟩, by fun_prop⟩
  have h' : Joined (f x) (f y) := h.map f.continuous
  exact congrArg (fun f : Z ⟶ _ ↦ f (1 : ℤ)) (singularHomology₀Section_eq_of_joined Z h')

/-- **Point classes and homeomorphisms.** Let `φ : M → M` map `A` into `A'`, let `M ∖ A` be path
connected, and let `φ^*` map the cohomology class of `x' ∈ M ∖ A'` to `s` times that of
`x ∈ M ∖ A`. Then the same holds for the classes in `Ȟⁿ(M, A'; ℤ)` and `Ȟⁿ(M, A; ℤ)`. -/
theorem cohomologyMap_pointClass {A A' : Set M} (hA : IsClosed A)
    (hA' : IsClosed A') [PathConnectedSpace (complOpens hA)] (φ : C(M, M)) (h : MapsTo φ A A')
    {s : ℤ} (x : complOpens hA) (x' : complOpens hA')
    (hs : integralPullback φ n (pointCohomologyClass O hn (x' : M)) =
      s • pointCohomologyClass O hn (x : M)) {t : cohomology PUnit.{1} M A Z n}
    (ht : complDuality O hn Z hA n 0 (Nat.add_zero n) t =
      singularHomology₀Section (X := TopCat.of (complOpens hA)) Z x (1 : ℤ))
    {t' : cohomology PUnit.{1} M A' Z n}
    (ht' : complDuality O hn Z hA' n 0 (Nat.add_zero n) t' =
      singularHomology₀Section (X := TopCat.of (complOpens hA')) Z x' (1 : ℤ)) :
    cohomologyMap (G := PUnit.{1}) .rel Z n φ.continuous (fun _ _ ↦ rfl) h t' = s • t := by
  have hc : Function.Injective (cechToSingular (TopCat.of M) ℤ Z n) :=
    have := isIso_cechToSingular_of_chartedSpace (E := E) (X := M) (R := ℤ) (M := Z) n
    (ConcreteCategory.bijective_of_isIso _).1
  refine restrictMap_injective_of_pathConnected O hn hA (hc ?_)
  rw [← pairToSpace_pairComparison, ← pairToSpace_pairComparison, pairComparison_cohomologyMap,
    pairToSpace_pairPullback, map_zsmul, map_zsmul, pairToSpace_pointClass O hn hA x ht,
    pairToSpace_pointClass O hn hA' x' ht', hs]

omit [SecondCountableTopology M] [CompactSpace M] in
/-- If `B` is a closed Euclidean neighbourhood retract, a class of `Hⁿ(M, B; ℤ)` which vanishes in
`Hⁿ(M; ℤ)` comes from a class of `Ȟⁿ(M, B; ℤ)` which vanishes in `Ȟⁿ(M; ℤ)`. -/
theorem exists_pairComparison_eq {B : Set M} (hB : IsClosed B) (hE : IsENR B) {m : ℕ}
    {u : integralPairCohomology B (m + 1)} (hu : pairToSpace B (m + 1) u = 0) :
    ∃ t : cohomology PUnit.{1} M B Z (m + 1), pairComparison B (m + 1) t = u ∧
      restrictMap Z (m + 1) (empty_subset B) t = 0 := by
  obtain ⟨b, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of M) B).singularCohomology_exact_relative Z ℤ Z m (m + 1)) u hu
  have := hE.isIso_cechToSingular ℤ Z m
  obtain ⟨b', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (cechToSingular (TopCat.of B) ℤ Z m)).2 b
  refine ⟨closedConnecting B Z m hB b', ?_, (exact_closedPair₃ B Z m hB _).2 ⟨b', rfl⟩⟩
  have h1 := ConcreteCategory.congr_hom (cohomologyInConnecting_comp_cechToSingularRel_empty
    (Z := TopCat.of M) ℤ Z m B) ((cohomologyInIsoOfClosed B Z m hB).inv b')
  refine h1.trans ?_
  have h2 : cohomologyInRestriction (Y := TopCat.of M) ℤ Z m B
      ((cohomologyInIsoOfClosed B Z m hB).inv b') = b' :=
    ConcreteCategory.congr_hom (cohomologyInIsoOfClosed B Z m hB).inv_hom_id b'
  exact congrArg (fun v ↦ ((TopPair.ofSubset (X := TopCat.of M) B).singularCohomologyδ Z ℤ Z m
    (m + 1)) (cechToSingular (TopCat.of B) ℤ Z m v)) h2

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem singularMap_subsetInclusion_pairToSpace {B : Set M} (u : integralPairCohomology B n) :
    singularMap ℤ Z n (subsetInclusion (X := TopCat.of M) B) (pairToSpace B n u) = 0 :=
  have h {S : ShortComplex (ModuleCat.{0} ℤ)} (_ : S.Exact) (u : S.X₁) : S.g (S.f u) = 0 :=
    S.moduleCat_zero_apply u
  h ((TopPair.ofSubset (X := TopCat.of M) B).singularCohomology_exact_space Z ℤ Z n) u

omit [CompactSpace M] in
variable (E) in
include E in
/-- If `B` is a closed Euclidean neighbourhood retract, `Ȟⁿ(M, B; ℤ) → Hⁿ(M, B; ℤ)` is
surjective for a manifold `M`. -/
theorem pairComparison_surjective {B : Set M} (hB : IsClosed B) (hE : IsENR B)
    (m : ℕ) : Function.Surjective (pairComparison B (m + 1)) := fun u ↦ by
  have := isIso_cechToSingular_of_chartedSpace (E := E) (X := M) (R := ℤ) (M := Z) (m + 1)
  have := hE.isIso_cechToSingular ℤ Z (m + 1)
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (cechToSingular (TopCat.of M) ℤ Z (m + 1))).2 (pairToSpace B (m + 1) u)
  have h0 := ConcreteCategory.congr_hom (cechMap_comp_cechToSingular ℤ Z (m + 1)
    (subsetInclusion (X := TopCat.of M) B)) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha,
    singularMap_subsetInclusion_pairToSpace] at h0
  have h1 : cohomologyRestriction B Z (m + 1) a = 0 :=
    (injective_iff_map_eq_zero _).1 (ConcreteCategory.bijective_of_isIso
      (cechToSingular (TopCat.of B) ℤ Z (m + 1))).1 _ h0
  obtain ⟨t, ht⟩ := (exact_closedPair₁ B Z (m + 1) hB a).1 h1
  have h2 : pairToSpace B (m + 1) (u - pairComparison B (m + 1) t) = 0 := by
    rw [map_sub, sub_eq_zero, ← ha, pairToSpace_pairComparison]
    exact congrArg _ ht.symm
  obtain ⟨t', ht', -⟩ := exists_pairComparison_eq hB hE h2
  exact ⟨t' + t, by rw [map_add, ht', sub_add_cancel]⟩

section Action

variable {W : Type} [Group W] [Fintype W] [MulAction W M] [ContinuousConstSMul W M] {m : ℕ}
  {B : Set M}

/-- **The kernel of `j^*` for a transitive action on the components.** Let the finite group `W` act
on the closed oriented manifold `M` of dimension `n = m + 1` and preserve the closed Euclidean
neighbourhood retract `B`. Let `w ∈ W` multiply the orientation by `ε(w)`: the class of the point
`w x` is mapped by `w^*` to `ε(w)` times the class of `x`. Suppose that for `x, y ∈ M ∖ B` in the
same path component of `M` there is `w ∈ W` such that `w x` and `y` are in the same path component
of `M ∖ B`. If `u ∈ Hⁿ(M, B; ℤ)` satisfies `ω · j^* u = 0` in `Hⁿ(M; ℤ)`, then `u` is a sum of
elements `c - ε(w⁻¹) w^* c`. -/
theorem exists_twisted_sum_of_transitive
    (O : HomologicalOrientation M E (m + 1)) (hn : finrank ℝ E = m + 1) (hB : IsClosed B)
    (hE : IsENR B) (hBW : ∀ w : W, MapsTo (translation M w) B B) (ε : W →* ℤˣ)
    (hε : ∀ (w : W) (x : M), integralPullback (translation M w) (m + 1)
      (pointCohomologyClass O hn (w • x)) = ((ε w : ℤˣ) : ℤ) • pointCohomologyClass O hn x)
    (hT : ∀ x ∉ B, ∀ y ∉ B, Joined x y → ∃ w : W, JoinedIn Bᶜ (w • x) y)
    {u : integralPairCohomology B (m + 1)}
    (hu : absoluteWeightedNorm M ε (m + 1) (pairToSpace B (m + 1) u) = 0) :
    ∃ c : W → integralPairCohomology B (m + 1), u = ∑ w : W, (c w - ((ε w⁻¹ : ℤˣ) : ℤ) •
      pairPullback (translation M w) (hBW w) (m + 1) (c w)) := by
  classical
  -- the sums of the elements `c - ε(w⁻¹) w^* c`
  let T : (W → integralPairCohomology B (m + 1)) →+ integralPairCohomology B (m + 1) :=
    AddMonoidHom.mk' (fun c ↦ ∑ w : W, (c w - ((ε w⁻¹ : ℤˣ) : ℤ) •
      pairPullback (translation M w) (hBW w) (m + 1) (c w))) fun c c' ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Pi.add_apply, map_add, zsmul_add]
        abel
  have hTc (c : W → integralPairCohomology B (m + 1)) : T c = ∑ w : W, (c w - ((ε w⁻¹ : ℤˣ) : ℤ) •
      pairPullback (translation M w) (hBW w) (m + 1) (c w)) := rfl
  suffices h : u ∈ T.range by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, hTc c⟩
  have hTw (w : W) (c : integralPairCohomology B (m + 1)) : c - ((ε w⁻¹ : ℤˣ) : ℤ) •
      pairPullback (translation M w) (hBW w) (m + 1) c ∈ T.range := by
    refine ⟨Pi.single w c, ?_⟩
    rw [hTc, Finset.sum_eq_single w (fun w' _ h ↦ ?_) fun h ↦ absurd (Finset.mem_univ w) h]
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, map_zero, zsmul_zero, sub_zero]
  -- the class of a point
  choose t ht using exists_pointClass O hn hB
  have hDB := (bijective_complDuality O hn Z hB (m + 1) 0 (Nat.add_zero _)).1
  have hloc : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  -- the class of a translate
  have hθ (w : W) (x x' : complOpens hB) (hx : (x' : M) = w • (x : M)) :
      pairPullback (translation M w) (hBW w) (m + 1) (pairComparison B (m + 1) (t x')) =
        ((ε w : ℤˣ) : ℤ) • pairComparison B (m + 1) (t x) := by
    let C : Set M := pathComponentIn Bᶜ (x : M)
    have hA : IsClosed Cᶜ := (hB.isOpen_compl.pathComponentIn (x : M)).isClosed_compl
    have hA' : IsClosed (translation M w⁻¹ ⁻¹' Cᶜ) := hA.preimage (translation M w⁻¹).continuous
    have hBA : B ⊆ Cᶜ := fun b hb hC ↦ pathComponentIn_subset hC hb
    have hBA' : B ⊆ translation M w⁻¹ ⁻¹' Cᶜ := fun b hb ↦ hBA (hBW w⁻¹ hb)
    have hw : MapsTo (translation M w) Cᶜ (translation M w⁻¹ ⁻¹' Cᶜ) := fun a ha ↦ by
      change w⁻¹ • w • a ∈ Cᶜ
      rwa [inv_smul_smul]
    have hxC : (x : M) ∈ C := mem_pathComponentIn_self x.2
    have : PathConnectedSpace (complOpens hA) :=
      isPathConnected_iff_pathConnectedSpace.1 (by
        change IsPathConnected Cᶜᶜ
        rw [compl_compl]
        exact isPathConnected_pathComponentIn x.2)
    let y : complOpens hA := ⟨x, fun h ↦ h hxC⟩
    let y' : complOpens hA' := ⟨x', fun h ↦ by
      change w⁻¹ • (x' : M) ∈ Cᶜ at h
      rw [hx, inv_smul_smul] at h
      exact h hxC⟩
    obtain ⟨s, hs⟩ := exists_pointClass O hn hA y
    obtain ⟨s', hs'⟩ := exists_pointClass O hn hA' y'
    have h1 : t x = restrictMap Z (m + 1) hBA s := hDB ((ht x).trans
      (complDuality_restrictMap_point O hn hB hA hBA y hs).symm)
    have h1' : t x' = restrictMap Z (m + 1) hBA' s' := hDB ((ht x').trans
      (complDuality_restrictMap_point O hn hB hA' hBA' y' hs').symm)
    have h2 := cohomologyMap_pointClass O hn hA hA' (translation M w) hw y y'
      (by change integralPullback _ _ (pointCohomologyClass O hn (x' : M)) = _; rw [hx, hε])
      hs hs'
    have h3 := pairComparison_cohomologyMap (translation M w) hw s'
    rw [h2, map_zsmul] at h3
    have h4 := pairPullback_comp (.id M) (fun _ hx ↦ hBA' hx) (translation M w) (hBW w)
      (pairComparison _ (m + 1) s')
    have h5 := pairPullback_comp (translation M w) hw (.id M) (fun _ hx ↦ hBA hx)
      (pairComparison _ (m + 1) s')
    rw [h1, h1', pairComparison_restrictMap, pairComparison_restrictMap]
    refine h4.symm.trans (h5.trans ?_)
    rw [← h3, map_zsmul]
  -- the set of the orbits of `W` on the set of path components of `M`
  let r : Setoid M :=
    { r := fun x y ↦ ∃ w : W, Joined (w • x) y
      iseqv :=
        { refl := fun x ↦ ⟨1, by rw [one_smul]⟩
          symm := fun {x y} ⟨w, h⟩ ↦ ⟨w⁻¹, by
            have h1 := h.symm.map (continuous_const_smul w⁻¹)
            rwa [inv_smul_smul] at h1⟩
          trans := fun {x y z} ⟨w, h⟩ ⟨w', h'⟩ ↦ ⟨w' * w, by
            rw [mul_smul]
            exact (h.map (continuous_const_smul w')).trans h'⟩ } }
  -- the classes of two points in the same orbit agree modulo these sums
  have hpt (x y : complOpens hB) (hxy : r (x : M) (y : M)) :
      pairComparison B (m + 1) (t y) - pairComparison B (m + 1) (t x) ∈ T.range := by
    obtain ⟨w₁, hw₁⟩ := hxy
    have hx₁ : w₁ • (x : M) ∉ B := fun h ↦ x.2 (by
      have h1 : w₁⁻¹ • w₁ • (x : M) ∈ B := hBW w₁⁻¹ h
      rwa [inv_smul_smul] at h1)
    obtain ⟨w₂, hw⟩ := hT _ hx₁ y y.2 hw₁
    rw [← mul_smul] at hw
    set w := w₂ * w₁
    let x' : complOpens hB := ⟨w • (x : M), hw.source_mem⟩
    have h1 : t y = t x' := hDB (by
      rw [ht, ht]
      exact congrArg (fun f : Z ⟶ _ ↦ f (1 : ℤ))
        (singularHomology₀Section_eq_of_joined Z hw.joined_subtype).symm)
    have h2 := hTw w (pairComparison B (m + 1) (t x'))
    rw [hθ w x x' rfl, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, one_smul] at h2
    rwa [h1]
  -- counting points in the orbits
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_pointCohomologyClass O hn
    (fun x ↦ Finsupp.single (Quotient.mk r x) (1 : ℤ)) fun x y h ↦ by
      rw [Quotient.sound (s := r) (a := x) (b := y) ⟨1, by rwa [one_smul]⟩]
  have hψw (w : W) (a : integralCohomology M (m + 1)) :
      ψ (integralPullback (translation M w) (m + 1) a) = ((ε w : ℤˣ) : ℤ) • ψ a := by
    refine DFunLike.congr_fun (addMonoidHom_ext_pointCohomologyClass O hn
      (f := ψ.comp (integralPullback (translation M w) (m + 1)).toAddMonoidHom)
      (g := ((ε w : ℤˣ) : ℤ) • ψ) fun x ↦ ?_) a
    change ψ (integralPullback (translation M w) (m + 1) (pointCohomologyClass O hn x)) =
      ((ε w : ℤˣ) : ℤ) • ψ (pointCohomologyClass O hn x)
    obtain ⟨x, rfl⟩ : ∃ x', x = w • x' := ⟨w⁻¹ • x, (smul_inv_smul w x).symm⟩
    rw [hε, map_zsmul, hψ, hψ, Quotient.sound (s := r) (a := x) (b := w • x) ⟨w, .refl _⟩]
  have hψu : ψ (pairToSpace B (m + 1) u) = 0 := by
    have h1 := congrArg ψ hu
    rw [absoluteWeightedNorm_apply, map_sum, map_zero, Finset.sum_congr rfl
      (g := fun _ ↦ ψ (pairToSpace B (m + 1) u)) fun w _ ↦ by
        rw [map_zsmul, hψw, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, one_smul], Finset.sum_const, Finset.card_univ] at h1
    exact (smul_eq_zero.1 h1).resolve_left Fintype.card_ne_zero
  -- the class modulo the sums is determined by the numbers of points
  let q : integralPairCohomology B (m + 1) →+ (integralPairCohomology B (m + 1) ⧸ T.range) :=
    QuotientAddGroup.mk' T.range
  let a (o : Quotient r) : integralPairCohomology B (m + 1) ⧸ T.range :=
    if h : ∃ x : complOpens hB, Quotient.mk r (x : M) = o then
      q (pairComparison B (m + 1) (t h.choose)) else 0
  let ρ : (Quotient r →₀ ℤ) →+ (integralPairCohomology B (m + 1) ⧸ T.range) :=
    Finsupp.liftAddHom fun o ↦ (zmultiplesHom _ (a o))
  have hρ (x : complOpens hB) : ρ (Finsupp.single (Quotient.mk r (x : M)) 1) =
      q (pairComparison B (m + 1) (t x)) := by
    have h : ∃ x' : complOpens hB, Quotient.mk r (x' : M) = Quotient.mk r (x : M) := ⟨x, rfl⟩
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    simp only [a, dite_eq_left h]
    exact (QuotientAddGroup.eq_iff_sub_mem.2 (hpt _ _ (r.symm (Quotient.exact h.choose_spec))))
  obtain ⟨u', rfl⟩ := pairComparison_surjective E hB hE m u
  rw [← QuotientAddGroup.eq_zero_iff]
  have h1 := addMonoidHom_ext_pointClass (X := TopCat.of (complOpens hB)) _
    (bijective_complDuality O hn Z hB (m + 1) 0 (Nat.add_zero _)) t ht
    (f := q.comp (pairComparison B (m + 1)).toAddMonoidHom)
    (g := ρ.comp (ψ.comp ((pairToSpace B (m + 1)).toAddMonoidHom.comp
      (pairComparison B (m + 1)).toAddMonoidHom))) fun x ↦ by
      change q (pairComparison B (m + 1) (t x)) =
        ρ (ψ (pairToSpace B (m + 1) (pairComparison B (m + 1) (t x))))
      rw [pairToSpace_pointClass O hn hB x (ht x), hψ, hρ]
  refine (DFunLike.congr_fun h1 u').trans ?_
  change ρ (ψ (pairToSpace B (m + 1) (pairComparison B (m + 1) u'))) = 0
  rw [hψu, map_zero]

end Action

/-- If `M` is path connected and `φ^*` is multiplication with `s` on `Hⁿ(M; ℤ)`, then `φ^*` maps the
class of each point to `s` times the class of any other point. -/
theorem integralPullback_pointCohomologyClass [PathConnectedSpace M] {φ : C(M, M)} {s : ℤ}
    (h : ∀ v, integralPullback φ n v = s • v) (x y : M) :
    integralPullback φ n (pointCohomologyClass O hn y) = s • pointCohomologyClass O hn x := by
  rw [h, pointCohomologyClass_eq_of_joined O hn (PathConnectedSpace.joined x y)]

/-- **The condition (5.25) for a transitive action on the components.** Let `(M, B)` be a relative
`W`-complex with free cells for a finite group `W`, where `M` is a closed oriented manifold of
dimension `n = m + 1` and `B` a closed Euclidean neighbourhood retract. Let `W` act on the
orientation of `M` as on `Hⁿ(V; ℤ) ≅ ℤ`. If points of `M ∖ B` in the same path component of `M` can
be joined in `M ∖ B` after a translation by an element of `W`, then
`𝔥ⁿ_W(M, B; Hₙ V) → Hⁿ(M; ℤ)` is injective. -/
theorem RelGCWComplex.absoluteForgetClass_injective_of_transitive {W V : Type} [Group W]
    [TopologicalSpace V] [TopologicalSpace W] [DiscreteTopology W] [Fintype W] [MulAction W M]
    [ContinuousSMul W M] [MulAction W V] [ContinuousSMul W V] {m : ℕ} {B : Set M}
    (K : RelGCWComplex.{0, 0} W (univ : Set M) B) (hdim : (univ : Set M) ⊆ K.skeletonLT (m + 2))
    (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1))
    (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)
    (O : HomologicalOrientation M E (m + 1)) (hn : finrank ℝ E = m + 1) (hB : IsClosed B)
    (hE : IsENR B)
    (hε : ∀ (w : W) (x : M), integralPullback (translation M w) (m + 1)
      (pointCohomologyClass O hn (w • x)) =
        ((orientationSign (G := W) o w : ℤˣ) : ℤ) • pointCohomologyClass O hn x)
    (hT : ∀ x ∉ B, ∀ y ∉ B, Joined x y → ∃ w : W, JoinedIn Bᶜ (w • x) y) :
    Function.Injective (K.absoluteForgetClass hdim o) := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -, hk⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨u, rfl⟩ := hs v
  rw [K.absoluteForgetClass_apply, hν, pairToSpace_weightedNorm] at hv
  exact (hk u).2 (exists_twisted_sum_of_transitive O hn hB hE K.mapsTo_translation _ hε hT hv)

end TopComb
