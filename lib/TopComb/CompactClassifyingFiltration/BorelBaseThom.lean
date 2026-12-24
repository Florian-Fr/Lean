module

public import TopComb.CompactClassifyingFiltration.BorelBaseLerayHirsch
public import TopComb.BorelGeneralGroups.ThomIsomorphism
public import TopComb.Cohomology.IntegralLerayHirsch.Borel
public import TauCeti.Topology.Homotopy.Contractible

/-!
# The Thom isomorphism of a representation from the Leray–Hirsch theorem

Let `G` be a topological group, `V` a complex representation of `G`, `X` a `G`-space, `k` a
commutative ring and `r = dim_ℝ V`. Since `Hᵖ(V, V₀; k) = 0` for `p ≠ r`, `V₀ = V ∖ {0}`, a class
`t ∈ Hʳ_G(V × X, V₀ × X; k)` that restricts to a generator of `Hʳ(V, V₀; k) ≅ k` on the fibres
restricts to a basis of `H*(V, V₀; k)`, and the Leray–Hirsch theorem over `X_G` says that
`a ↦ pr^* a ⌣ t` is bijective (`TopComb.JoinBorel.bijective_pullbackCup_nonzero`). Such classes
exist (`TopComb.JoinBorel.exists_generator_nonzero`). For an invariant norm the same holds for
the pair `(DV × X, SV × X)` (`TopComb.JoinBorel.bijective_pullbackCup_disc`,
`TopComb.JoinBorel.exists_generator_disc`).

References: T. tom Dieck, *Transformation Groups*, III.(1.10) and Exercise III.(1.19), 1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti TopCat Bundle Module Metric

namespace TopComb.JoinBorel

open IntegralLerayHirsch

/-! ### One class -/

section Single

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F X : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (A : SubMulAction G F) {k : Type} [CommRing k] {r : ℕ}

local notation "kk" => ModuleCat.of k k

/-- **The Leray–Hirsch theorem for one class.** Let `t ∈ Hʳ_G(F × X, A × X; k)` restrict to a basis
of `H*(F, A; k)` on a fibre over a point of every orbit of path components of `X`; so
`Hᵖ(F, A; k) = 0` for `p ≠ r`. Then `a ↦ pr^* a ⌣ t` is bijective in every degree. -/
theorem bijective_pullbackCup_baseProjHom
    (t : (pair (prodSub A X)).singularCohomology kk k kk r) (S : Set X)
    (hS : ∀ x : X, ∃ s ∈ S, ∃ g : G, Joined s (g • x))
    (ht : ∀ x ∈ S, ∃ e : MilnorJoin G, ∀ p,
      LinearIndependent k (singleClass (TopPair.singularCohomologyMap (baseFiberAt A e x) r t) p) ∧
        ⊤ ≤ Submodule.span k
          (range (singleClass (TopPair.singularCohomologyMap (baseFiberAt A e x) r t) p)))
    (q m : ℕ) (h : q + r = m) :
    Function.Bijective ((pair (prodSub A X)).pullbackCup kk (baseProjHom G F X) r q m h t) := by
  refine bijective_pullbackCup_of_singleClass _ t q m h ?_
  refine bijective_pairLerayHirsch_baseProjHom A _ S hS (fun x hx ↦ ?_) m
  obtain ⟨e, he⟩ := ht x hx
  refine ⟨e, fun p ↦ ?_⟩
  have h₃ : (fun i ↦ TopPair.singularCohomologyMap (baseFiberAt A e x) p (singleClass t p i)) =
      singleClass (TopPair.singularCohomologyMap (baseFiberAt A e x) r t) p :=
    funext fun i ↦ singularCohomologyMap_singleClass _ _ p i
  rw [h₃]
  exact he p

end Single

/-- A generator of `Hʳ(V, V ∖ 0; k)`, `r = dim V`, is a basis of `H*(V, V ∖ 0; k)`, for every
commutative ring `k`. -/
theorem basis_singleClass_nonzero {k : Type} [CommRing k] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (u : (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V)) (hu : Submodule.span k {u} = ⊤) (p : ℕ) :
    LinearIndependent k (singleClass u p) ∧ ⊤ ≤ Submodule.span k (range (singleClass u p)) := by
  rcases eq_or_ne p (finrank ℝ V) with rfl | hp
  · let e := singularCohomologyComplSingletonFinrankEquivSelf (k := k) (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V))
    let _ : Unique (PLift (finrank ℝ V = finrank ℝ V)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ rfl⟩
    refine ⟨Fintype.linearIndependent_iff.2 fun a ha i ↦ ?_, ?_⟩
    · rw [Fintype.sum_unique] at ha
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
        (hu ▸ Submodule.mem_top : e.symm (1 : k) ∈ Submodule.span k {u})
      have h₁ : a default • e.symm (1 : k) = 0 := by
        rw [← hb, smul_comm]
        exact (congrArg (b • ·) ha).trans (smul_zero b)
      have h₂ := congrArg e h₁
      rw [map_smul, LinearEquiv.apply_symm_apply, map_zero] at h₂
      rw [Subsingleton.elim i default]
      exact (mul_one _).symm.trans h₂
    · rw [← hu]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨⟨rfl⟩, rfl⟩
  · have hZ := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_complSingleton_of_ne (k := k) (ModuleCat.of k k)
        (ModuleCat.of k k) (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl hp)
    have : IsEmpty (PLift (p = finrank ℝ V)) := ⟨fun h ↦ hp h.down⟩
    refine ⟨linearIndependent_empty_type, fun y _ ↦ ?_⟩
    rw [hZ.elim y 0]
    exact zero_mem _

/-! ### Vector spaces and punctured vector spaces -/

section Thom

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (V : Type) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [ContinuousSMul G V]

variable {G X} in
/-- The inclusion `v ↦ [e, (v, x)]` of the pair `(V, V₀)` as a fibre of `(V × X)_G → X_G`. -/
def nonzeroFiberAt (e : MilnorJoin G) (x : X) :
    TopPair.ofSubset (X := TopCat.of V) {0}ᶜ ⟶ pair (nonzeroSub G X V) :=
  TopPair.ofHom (Y := pair (nonzeroSub G X V))
    (TopCat.ofHom ⟨fun v ↦ Quotient.mk _ (e, (v, x)), continuous_quotient_mk'.comp (by fun_prop)⟩)
    (TopCat.ofHom ⟨fun v : ({0}ᶜ : Set V) ↦ Quotient.mk _ (e, ⟨(v.1, x), v.2⟩),
      continuous_quotient_mk'.comp (by fun_prop)⟩) rfl

variable {G X V}

omit [SMulCommClass G ℂ V] in
/-- **The Thom isomorphism as a case of the Leray–Hirsch theorem**, for a topological group `G` and
a commutative ring `k`. If `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, restricts to a generator of
`Hʳ(V, V₀; k)` on a fibre over a point of every orbit of path components of `X`, then
`H^q_G(X; k) → H^{q+r}_G(V × X, V₀ × X; k)`, `a ↦ pr^* a ⌣ t`, is bijective in every degree. -/
theorem bijective_pullbackCup_nonzero {k : Type} [CommRing k]
    (t : PairCohomology.Group k (pair (nonzeroSub G X V)) (finrank ℝ V)) (S : Set X)
    (hS : ∀ x : X, ∃ s ∈ S, ∃ g : G, Joined s (g • x))
    (ht : ∀ x ∈ S, ∃ e : MilnorJoin G, Submodule.span k
      {TopPair.singularCohomologyMap (nonzeroFiberAt V e x) (finrank ℝ V) t} = ⊤)
    (q m : ℕ) (h : q + finrank ℝ V = m) :
    Function.Bijective ((pair (nonzeroSub G X V)).pullbackCup (ModuleCat.of k k)
      (ofHom (induced (vecProj G X V))) _ q m h t) := by
  let A : SubMulAction G V := ⟨{0}ᶜ, fun g _ hv ↦ (smul_ne_zero_iff_ne g).2 hv⟩
  refine bijective_pullbackCup_baseProjHom A t S hS (fun x hx ↦ ?_) q m h
  obtain ⟨e, he⟩ := ht x hx
  exact ⟨e, fun p ↦ basis_singleClass_nonzero _ he p⟩

/-- A fibre of `(V × X)_G → X_G` followed by the isomorphism with the Thom pair is a linear
automorphism of `V` followed by the inclusion of a fibre of the vector bundle. -/
theorem exists_iso_nonzeroFiberAt (e : MilnorJoin G) (x : X) :
    ∃ (b : orbitRel.Quotient G (MilnorJoin G × X)) (ψ : TopPair.ofSubset (X := TopCat.of V) {0}ᶜ ≅
        TopPair.ofSubset (X := TopCat.of ((vectorBundle G X V).Fiber b)) {0}ᶜ),
      nonzeroFiberAt V e x ≫ (thomPairIso G X V).hom =
        ψ.hom ≫ fiberThomPairMap V (vectorBundle G X V).Fiber b := by
  let N := joinNumeration G X
  let b : orbitRel.Quotient G (MilnorJoin G × X) := Quotient.mk _ (e, x)
  let g : G := (N.c ((N.bundle V).indexAt b) (e, x))⁻¹
  have hg (v : V) : v ∈ ({0}ᶜ : Set V) ↔ g • v ∈ ({0}ᶜ : Set V) := (smul_ne_zero_iff_ne g).symm
  refine ⟨b, TopPair.ofSubsetIso (X := TopCat.of V)
    (Y := TopCat.of ((vectorBundle G X V).Fiber b)) (Homeomorph.smul g) hg, ?_⟩
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact ((fiberThomPairMap_fst_apply V (vectorBundle G X V).Fiber b _).trans
    (congrArg (Bundle.TotalSpace.mk b)
      (ofSubsetIso_hom_fst_apply (X := TopCat.of V)
        (Y := TopCat.of ((vectorBundle G X V).Fiber b)) (Homeomorph.smul g) hg v))).symm

variable (G X V) in
/-- There is a class in `Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, that restricts to a generator of
`Hʳ(V, V₀; k)` on every fibre. -/
theorem exists_generator_nonzero (k : Type) [CommRing k] :
    ∃ t : PairCohomology.Group k (pair (nonzeroSub G X V)) (finrank ℝ V),
      ∀ (e : MilnorJoin G) (x : X), Submodule.span k
        {TopPair.singularCohomologyMap (nonzeroFiberAt V e x) (finrank ℝ V) t} = ⊤ := by
  obtain ⟨u, hu⟩ :=
    (VectorBundleOrientation.complex V (vectorBundle G X V).Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) k
  refine ⟨TopPair.singularCohomologyMap (thomPairIso G X V).hom _ u, fun e x ↦ ?_⟩
  obtain ⟨b, ψ, hψ⟩ := exists_iso_nonzeroFiberAt (V := V) e x
  have h₁ := (isThomClass_iff.1 hu).2 b
  let ε : (TopPair.ofSubset (X := TopCat.of ((vectorBundle G X V).Fiber b))
      {0}ᶜ).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (finrank ℝ V) ≃ₗ[k]
      (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) (finrank ℝ V) :=
    ((TopPair.singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k k)
      (finrank ℝ V)).mapIso ψ.op).toLinearEquiv
  have h₂ := (Submodule.map_eq_top_iff (e := ε)).2 h₁
  rw [← Submodule.span_image_linearEquiv ε, image_singleton] at h₂
  rw [← TopPair.singularCohomologyMap_comp_apply, hψ, TopPair.singularCohomologyMap_comp_apply]
  exact h₂

/-! ### Discs and spheres -/

section Disc

variable (V) in
/-- The pair `(DV, SV)` of the unit disc and the unit sphere. -/
abbrev discPair : TopPair.{0} :=
  TopPair.ofInclusion (X := TopCat.of V) (sphere_subset_closedBall (x := (0 : V)) (ε := 1))

variable (V) in
/-- The inclusion `(DV, SV) → (V, V₀)` of the unit disc and the unit sphere. -/
def discPairIncl : discPair V ⟶ TopPair.ofSubset (X := TopCat.of V) {0}ᶜ :=
  TopPair.ofHom (X := discPair V) (Y := TopPair.ofSubset (X := TopCat.of V) {0}ᶜ)
    (ofHom ⟨fun v ↦ v.1, continuous_subtype_val⟩)
    (ofHom ⟨fun v ↦ ⟨v.1, ne_zero_of_mem_unit_sphere v⟩, by fun_prop⟩) rfl

omit [FiniteDimensional ℂ V] in
/-- The inclusion `SV → V₀` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_unitSphere :
    ∃ w : ContinuousMap.HomotopyEquiv (sphere (0 : V) 1) ({0}ᶜ : Set V),
      w.toFun = (TopPair.Hom.snd (discPairIncl V)).hom := by
  have hpos (v : ({0}ᶜ : Set V)) : 0 < ‖v.1‖ := norm_pos_iff.2 v.2
  have hc : Continuous fun v : ({0}ᶜ : Set V) ↦ ‖v.1‖⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun v ↦ (hpos v).ne'
  let r : C(({0}ᶜ : Set V), sphere (0 : V) 1) := ⟨fun v ↦ ⟨‖v.1‖⁻¹ • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos v).ne']⟩,
    by fun_prop⟩
  let i : C(sphere (0 : V) 1, ({0}ᶜ : Set V)) := (TopPair.Hom.snd (discPairIncl V)).hom
  have h₁ : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun v ↦ Subtype.ext (by
    change ‖v.1‖⁻¹ • v.1 = v.1
    rw [mem_sphere_zero_iff_norm.1 v.2, inv_one, one_smul])
  have hne (t : unitInterval) (v : ({0}ᶜ : Set V)) : (1 - t : ℝ) * ‖v.1‖⁻¹ + t ≠ 0 := by
    have h₂ := inv_pos.2 (hpos v)
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact h₂.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h₂.le) h).ne'
  have hc' : Continuous fun z : unitInterval × ({0}ᶜ : Set V) ↦
      (⟨((1 - z.1 : ℝ) * ‖z.2.1‖⁻¹ + z.1) • z.2.1, smul_ne_zero (hne z.1 z.2) z.2.2⟩ :
        ({0}ᶜ : Set V)) := by
    have h₂ : Continuous fun z : unitInterval × ({0}ᶜ : Set V) ↦ ‖z.2.1‖⁻¹ :=
      hc.comp continuous_snd
    fun_prop
  refine ⟨⟨i, r, h₁ ▸ .refl _, ⟨⟨⟨fun z ↦ ⟨((1 - z.1 : ℝ) * ‖z.2.1‖⁻¹ + z.1) • z.2.1,
    smul_ne_zero (hne z.1 z.2) z.2.2⟩, hc'⟩, fun v ↦ ?_, fun v ↦ ?_⟩⟩⟩, rfl⟩
  · exact Subtype.ext (by simp; rfl)
  · exact Subtype.ext (by simp)

omit [FiniteDimensional ℂ V] in
/-- The inclusion induces isomorphisms `H*(V, V₀) ≅ H*(DV, SV)`. -/
theorem isIso_discPairIncl (k : Type) [CommRing k] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (discPairIncl V) n) := by
  obtain ⟨w, hw⟩ := exists_homotopyEquiv_unitSphere (V := V)
  have : ContractibleSpace (closedBall (0 : V) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace V := RealTopologicalVectorSpace.contractibleSpace
  let w' : ContinuousMap.HomotopyEquiv (closedBall (0 : V) 1) V :=
    ⟨(TopPair.Hom.fst (discPairIncl V)).hom, .const _ ⟨0, by simp⟩,
      ContinuousMap.homotopic_of_contractibleSpace _ _,
      ContinuousMap.homotopic_of_contractibleSpace _ _⟩
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
  · exact w'.isIso_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k k) m
  · have h := w.isIso_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k k) m
    rwa [hw] at h

variable (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)

/-- The inclusion `v ↦ [e, (v, x)]` of the pair `(DV, SV)` as a fibre of `(DV × X)_G → X_G`. -/
def discFiberAt (e : MilnorJoin G) (x : X) : discPair V ⟶ pair (sphereSub G X V hV) :=
  TopPair.ofHom (X := discPair V) (Y := pair (sphereSub G X V hV))
    (ofHom ⟨fun v ↦ Quotient.mk _ (e, ⟨(v.1, x), mem_closedBall_zero_iff.1 v.2⟩),
      continuous_quotient_mk'.comp (by fun_prop)⟩)
    (ofHom ⟨fun v ↦ Quotient.mk _ (e, ⟨⟨(v.1, x), (mem_sphere_zero_iff_norm.1 v.2).le⟩,
      mem_sphere_zero_iff_norm.1 v.2⟩), continuous_quotient_mk'.comp (by fun_prop)⟩) rfl

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The fibres of `(DV × X)_G → X_G` and of `(V × X)_G → X_G`. -/
theorem discFiberAt_comp (e : MilnorJoin G) (x : X) :
    discFiberAt hV e x ≫ discInclusion G X V hV = discPairIncl V ≫ nonzeroFiberAt V e x :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

omit [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The restriction of a class of `(V × X)_G` to the fibre `(DV, SV)` is a generator exactly if the
restriction to `(V, V₀)` is one. -/
theorem span_discFiberAt_iff {k : Type} [CommRing k] {n : ℕ} (e : MilnorJoin G) (x : X)
    (t : PairCohomology.Group k (pair (nonzeroSub G X V)) n) :
    Submodule.span k {(TopPair.singularCohomologyMap (discFiberAt hV e x) n
        (TopPair.singularCohomologyMap (discInclusion G X V hV) n t))} = ⊤ ↔
      Submodule.span k {TopPair.singularCohomologyMap (nonzeroFiberAt V e x) n t} = ⊤ := by
  have := isIso_discPairIncl (V := V) k n
  let ε := (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (discPairIncl V) n)).toLinearEquiv
  refine Iff.trans ?_ (Submodule.map_eq_top_iff (e := ε))
  rw [← Submodule.span_image_linearEquiv ε, image_singleton]
  refine Eq.congr_left (congrArg (fun u ↦ Submodule.span k (Set.singleton u)) ?_)
  refine (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  rw [discFiberAt_comp]
  exact TopPair.singularCohomologyMap_comp_apply _ _ _ _

omit [SMulCommClass G ℂ V] in
/-- **The Thom isomorphism for discs and spheres as a case of the Leray–Hirsch theorem**, for a
topological group `G`, a representation `V` with invariant norm and a commutative ring `k`. If
`t ∈ Hʳ_G(DV × X, SV × X; k)`, `r = dim_ℝ V`, restricts to a generator of `Hʳ(DV, SV; k)` on a fibre
over a point of every orbit of path components of `X`, then
`H^q_G(X; k) → H^{q+r}_G(DV × X, SV × X; k)`, `a ↦ pr^* a ⌣ t`, is bijective in every degree. -/
theorem bijective_pullbackCup_disc {k : Type} [CommRing k]
    (t : PairCohomology.Group k (pair (sphereSub G X V hV)) (finrank ℝ V)) (S : Set X)
    (hS : ∀ x : X, ∃ s ∈ S, ∃ g : G, Joined s (g • x))
    (ht : ∀ x ∈ S, ∃ e : MilnorJoin G, Submodule.span k
      {TopPair.singularCohomologyMap (discFiberAt hV e x) (finrank ℝ V) t} = ⊤)
    (q m : ℕ) (h : q + finrank ℝ V = m) :
    Function.Bijective ((pair (sphereSub G X V hV)).pullbackCup (ModuleCat.of k k)
      (ofHom (induced (discProj G X V hV))) _ q m h t) := by
  have hiso (n : ℕ) := isIso_discInclusion G X V hV (ModuleCat.of k k) k (ModuleCat.of k k) n
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (discInclusion G X V hV) _)).2 t
  have hb := bijective_pullbackCup_nonzero t S hS (fun x hx ↦ by
    obtain ⟨e, he⟩ := ht x hx
    exact ⟨e, (span_discFiberAt_iff hV e x t).1 he⟩) q m h
  have hg : TopPair.Hom.fst (discInclusion G X V hV) ≫ ofHom (induced (vecProj G X V)) =
      ofHom (induced (discProj G X V hV)) ≫ 𝟙 (of (Space G X)) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp
    ((ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (discInclusion G X V hV) m)).comp hb)
  refine (TopPair.pullbackCup_naturality (discInclusion G X V hV) _ _ (𝟙 _) hg h t a).symm.trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ q) a)

variable (X) in
/-- There is a class in `Hʳ_G(DV × X, SV × X; k)`, `r = dim_ℝ V`, that restricts to a generator of
`Hʳ(DV, SV; k)` on every fibre. -/
theorem exists_generator_disc (k : Type) [CommRing k] :
    ∃ t : PairCohomology.Group k (pair (sphereSub G X V hV)) (finrank ℝ V),
      ∀ (e : MilnorJoin G) (x : X), Submodule.span k
        {TopPair.singularCohomologyMap (discFiberAt hV e x) (finrank ℝ V) t} = ⊤ := by
  obtain ⟨t, ht⟩ := exists_generator_nonzero G X V k
  exact ⟨_, fun e x ↦ (span_discFiberAt_iff hV e x t).2 (ht e x)⟩

end Disc

end Thom

end TopComb.JoinBorel
