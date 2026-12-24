module

public import TopComb.BorelGeneralGroups.AssociatedBundles
public import TopComb.BorelGeneralGroups.Restriction
public import TauCeti.Topology.VectorBundle.Thom.RankZero

/-!
# The Thom isomorphism in the equivariant cohomology of topological groups

Let `G` be a topological group, `V` a finite-dimensional complex representation of `G` and `X` a
`G`-space. The Borel construction of `V × X` is the total space of the vector bundle over
`X_G = EG ×_G X` with fibre `V` that is associated with the numerable principal space `EG × X`. The
bundle is oriented by its complex structure, and the Thom isomorphism gives a class
`t ∈ H²ⁿ_G(V × X, V₀ × X; k)`, `n = dim_ℂ V`, `V₀ = V ∖ {0}`, such that

`Hⁱ_G(X; M) → Hⁱ⁺²ⁿ_G(V × X, V₀ × X; M)`, `a ↦ pr^*(a) ⌣ t`,

is bijective for every commutative ring `k` and every `k`-module `M`. If the norm of `V` is
invariant, the pair may be replaced by `(DV × X, SV × X)`. This is T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, III.(1.10).

* `TopComb.JoinBorel.nonzeroSub`, `TopComb.JoinBorel.thomPairIso`: the pair `(V × X, V₀ × X)` and
  the isomorphism of its Borel pair with a Thom pair;
* `TopComb.JoinBorel.exists_bijective_thom`: the Thom isomorphism for `(V × X, V₀ × X)`;
* `TopComb.JoinBorel.discSub`, `TopComb.JoinBorel.sphereSub`: the pair `(DV × X, SV × X)`;
* `TopComb.JoinBorel.isIso_discInclusion`: the inclusion induces isomorphisms;
* `TopComb.JoinBorel.exists_bijective_thom_disc`: the Thom isomorphism for `(DV × X, SV × X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti TopCat Bundle Module

namespace TopComb.JoinBorel

open MilnorJoin

section Thom

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (V : Type) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [ContinuousSMul G V]

/-- The projection `V × X → X` as an equivariant map. -/
def vecProj : EquivariantMap G (V × X) X := ⟨ContinuousMap.snd, fun _ _ ↦ rfl⟩

/-- The invariant subset `V₀ × X` of `V × X`, `V₀ = V ∖ {0}`. -/
def nonzeroSub : SubMulAction G (V × X) where
  carrier := {p | p.1 ≠ 0}
  smul_mem' g p hp := show g • p.1 ≠ 0 from (smul_ne_zero_iff_ne g).2 hp

/-- A numeration of the principal space `EG × X`. -/
def joinNumeration : PrincipalNumeration G (MilnorJoin G × X) :=
  (PrincipalNumeration.nonempty ⟨ContinuousMap.fst, fun _ _ ↦ rfl⟩).some

/-- **The vector bundle** over `X_G = EG ×_G X` with fibre `V`. -/
abbrev vectorBundle : VectorBundleCore ℂ (orbitRel.Quotient G (MilnorJoin G × X)) V ℕ :=
  (joinNumeration G X).bundle V

/-- The homeomorphism `EG ×_G (V × X) ≅ (EG × X) ×_G V`. -/
def swapHomeomorph : Space G (V × X) ≃ₜ orbitRel.Quotient G ((MilnorJoin G × X) × V) where
  toFun := MilnorJoin.onOrbits (G := G)
    (⟨fun z ↦ ((z.1, z.2.2), z.2.1), by fun_prop⟩ :
      C(MilnorJoin G × (V × X), (MilnorJoin G × X) × V))
    fun _ _ ↦ rfl
  invFun := MilnorJoin.onOrbits (G := G)
    (⟨fun z ↦ (z.1.1, (z.2, z.1.2)), by fun_prop⟩ :
      C((MilnorJoin G × X) × V, MilnorJoin G × (V × X)))
    fun _ _ ↦ rfl
  left_inv z := Quotient.inductionOn z fun _ ↦ rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

/-- **The Borel construction of `V × X`** is the total space of the vector bundle over `X_G`. -/
def totalSpaceHomeomorph : Space G (V × X) ≃ₜ TotalSpace V (vectorBundle G X V).Fiber :=
  (swapHomeomorph G X V).trans ((joinNumeration G X).totalHomeomorph V)

variable {G X V} in
/-- The homeomorphism with the total space on the class of a point. -/
theorem totalSpaceHomeomorph_mk (z : MilnorJoin G × (V × X)) :
    totalSpaceHomeomorph G X V (Quotient.mk _ z) =
      (joinNumeration G X).toTotal ((z.1, z.2.2), z.2.1) := rfl

/-- The vector bundle over `X_G` as a real vector bundle. -/
instance vectorBundleReal : VectorBundle ℝ V (vectorBundle G X V).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ V (vectorBundle G X V).Fiber

/-- The map of pairs `((V × X)_G, (V₀ × X)_G) → (E, E₀)` onto the Thom pair. -/
def thomPairHom : pair (nonzeroSub G X V) ⟶ thomPair V (vectorBundle G X V).Fiber :=
  TopPair.ofHom (X := pair (nonzeroSub G X V)) (Y := thomPair V (vectorBundle G X V).Fiber)
    (TopCat.isoOfHomeo (X := of (Space G (V × X)))
      (Y := of (TotalSpace V (vectorBundle G X V).Fiber)) (totalSpaceHomeomorph G X V)).hom
    (ofHom ⟨fun z ↦ ⟨totalSpaceHomeomorph G X V (incl (nonzeroSub G X V) z),
      Quotient.inductionOn z fun z ↦ ((joinNumeration G X).toTotal_mem_zeroSectionCompl
        ((z.1, z.2.1.2), z.2.1.1)).2 z.2.2⟩,
      ((totalSpaceHomeomorph G X V).continuous.comp (incl _).continuous).subtype_mk _⟩)
    rfl

/-- The map onto the Thom pair is an isomorphism. -/
instance isIso_thomPairHom : IsIso (thomPairHom G X V) := by
  have : IsIso (TopPair.Hom.fst (thomPairHom G X V)) :=
    (TopCat.isoOfHomeo (X := of (Space G (V × X)))
      (Y := of (TotalSpace V (vectorBundle G X V).Fiber)) (totalSpaceHomeomorph G X V)).isIso_hom
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ?_
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, rfl⟩ := (totalSpaceHomeomorph G X V).surjective y
  induction z using Quotient.inductionOn with | _ z
  have hz : z.2.1 ≠ 0 := ((joinNumeration G X).toTotal_mem_zeroSectionCompl
    ((z.1, z.2.2), z.2.1)).1 hy
  exact ⟨Quotient.mk _ (z.1, ⟨z.2, hz⟩), Subtype.ext rfl⟩

/-- **The pair `((V × X)_G, (V₀ × X)_G)`** is the Thom pair of the vector bundle over `X_G`. -/
def thomPairIso : pair (nonzeroSub G X V) ≅ thomPair V (vectorBundle G X V).Fiber :=
  asIso (thomPairHom G X V)

/-- The isomorphism with the Thom pair lies over `X_G`. -/
theorem thomPairIso_hom_proj :
    TopPair.Hom.fst (thomPairIso G X V).hom ≫ thomPairProj V (vectorBundle G X V).Fiber =
      ofHom (induced (vecProj G X V)) ≫ 𝟙 (of (Space G X)) := by
  rw [thomPairProj_def]
  exact TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- The Thom map of a complex vector bundle with a countable partition of unity subordinate to
trivializing sets is bijective; the rank zero is allowed. -/
theorem bijective_thomMap_vectorBundle {k : Type} [CommRing k] {u : (thomPair V
      (vectorBundle G X V).Fiber).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      (finrank ℝ V)} (hu : TauCeti.IsThomClass V (vectorBundle G X V).Fiber u) (M : ModuleCat.{0} k)
    {i m : ℕ} (h : i + finrank ℝ V = m) :
    Function.Bijective (thomMap V (vectorBundle G X V).Fiber M (finrank ℝ V) i m h u) := by
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with h₀ | h₀
  · exact hu.bijective_thomMap_of_finrank_eq_zero
      (by rw [finrank_real_eq_two_mul_finrank_complex, h₀]) M h
  · exact TopComb.IsThomClass.bijective_thomMap_of_partition M
      ((joinNumeration G X).isCountablyNumerable_bundle V)
      (by rw [finrank_real_eq_two_mul_finrank_complex]; omega) hu h

/-- **The Thom isomorphism** (T. tom Dieck, *Transformation Groups*, III.(1.10)) for a topological
group `G`, a finite-dimensional complex representation `V` of `G` and a commutative ring `k`: there
is a class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, such that
`Hⁱ_G(X; M) → Hⁱ⁺ʳ_G(V × X, V₀ × X; M)`, `a ↦ pr^*(a) ⌣ t`, is bijective for every `i` and every
`k`-module `M`. -/
theorem exists_bijective_thom (k : Type) [CommRing k] :
    ∃ t : PairCohomology.Group k (pair (nonzeroSub G X V)) (finrank ℝ V),
      ∀ (M : ModuleCat.{0} k) (i m : ℕ) (h : i + finrank ℝ V = m),
        Function.Bijective ((pair (nonzeroSub G X V)).pullbackCup M
          (ofHom (induced (vecProj G X V))) _ i m h t) := by
  obtain ⟨u, hu⟩ :=
    (VectorBundleOrientation.complex V (vectorBundle G X V).Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) k
  refine ⟨TopPair.singularCohomologyMap (thomPairIso G X V).hom _ u, fun M i m h ↦ ?_⟩
  refine (TopPair.bijective_pullbackCup_iff_of_isIso (thomPairIso G X V).hom (𝟙 _)
    (thomPairIso_hom_proj G X V) h u).2 ?_
  have h₁ := bijective_thomMap_vectorBundle G X V hu M h
  rwa [thomMap_def] at h₁

/-! ### Discs and spheres -/

variable (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)

/-- For a representation with invariant norm the invariant subset `DV × X` of `V × X`. -/
def discSub : SubMulAction G (V × X) where
  carrier := {p | ‖p.1‖ ≤ 1}
  smul_mem' g p hp := (hV g p.1).trans_le hp

/-- For a representation with invariant norm the invariant subset `SV × X` of `DV × X`. -/
def sphereSub : SubMulAction G (discSub G X V hV) where
  carrier := {p | ‖p.1.1‖ = 1}
  smul_mem' g p hp := (hV g p.1.1).trans hp

/-- The projection `DV × X → X` as an equivariant map. -/
def discProj : EquivariantMap G (discSub G X V hV) X :=
  (vecProj G X V).comp (Volovikov.subMulActionIncl (discSub G X V hV))

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [ContinuousSMul G V] in
/-- Vectors of the unit sphere are not zero. -/
theorem sphereSub_le (p : discSub G X V hV) (hp : p ∈ sphereSub G X V hV) :
    Volovikov.subMulActionIncl (discSub G X V hV) p ∈ nonzeroSub G X V := fun h ↦ by
  have h₁ : ‖p.1.1‖ = 1 := hp
  have h₂ : p.1.1 = 0 := h
  rw [h₂, norm_zero] at h₁
  exact zero_ne_one h₁

/-- The inclusion `(DV × X, SV × X) → (V × X, V₀ × X)` on Borel constructions. -/
def discInclusion : pair (sphereSub G X V hV) ⟶ pair (nonzeroSub G X V) :=
  inducedPair _ _ (Volovikov.subMulActionIncl (discSub G X V hV)) (sphereSub_le G X V hV)

omit [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [ContinuousSMul G V] [IsTopologicalGroup G]
  [ContinuousSMul G X] [TopologicalSpace G] in
/-- The inclusion `DV × X → V × X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_disc : ∃ e : ContinuousMap.HomotopyEquiv (discSub G X V hV) (V × X),
    e.toFun = (Volovikov.subMulActionIncl (discSub G X V hV)).toContinuousMap := by
  let c : V → ℝ := fun v ↦ (max 1 ‖v‖)⁻¹
  have hc : Continuous c := (continuous_const.max continuous_norm).inv₀ fun v ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖v‖)).ne'
  have hc₁ (v : V) (hv : ‖v‖ ≤ 1) : c v = 1 := by
    change (max 1 ‖v‖)⁻¹ = 1
    rw [max_eq_left hv, inv_one]
  have hr (v : V) : ‖c v • v‖ ≤ 1 := by
    have h₀ : 0 < max 1 ‖v‖ := zero_lt_one.trans_le (le_max_left 1 ‖v‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h₀), inv_mul_le_one₀ h₀]
    exact le_max_right _ _
  let r : C(V × X, discSub G X V hV) := ⟨fun p ↦ ⟨(c p.1 • p.1, p.2), hr p.1⟩, by fun_prop⟩
  let i := (Volovikov.subMulActionIncl (discSub G X V hV)).toContinuousMap
  have h₁ : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun p ↦ Subtype.ext
    (Prod.ext ((congrArg (· • p.1.1) (hc₁ p.1.1 p.2)).trans (one_smul ℝ p.1.1)) rfl)
  refine ⟨⟨i, r, h₁ ▸ .refl _, ⟨⟨⟨fun z ↦ ((((1 - z.1 : ℝ) * c z.2.1 + z.1) • z.2.1), z.2.2),
    by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩⟩, rfl⟩
  · exact Prod.ext (by simp; rfl) rfl
  · exact Prod.ext (by simp) rfl

omit [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [ContinuousSMul G V] [IsTopologicalGroup G]
  [ContinuousSMul G X] [TopologicalSpace G] in
/-- The inclusion `SV × X → V₀ × X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_sphere :
    ∃ e : ContinuousMap.HomotopyEquiv (sphereSub G X V hV) (nonzeroSub G X V),
      ∀ p : sphereSub G X V hV, (e p : V × X) = p.1.1 := by
  let c : nonzeroSub G X V → ℝ := fun p ↦ ‖p.1.1‖⁻¹
  have hp₀ (p : nonzeroSub G X V) : 0 < ‖p.1.1‖ := norm_pos_iff.2 p.2
  have hc : Continuous c := Continuous.inv₀ (by fun_prop) fun p ↦ (hp₀ p).ne'
  have hr (p : nonzeroSub G X V) : ‖c p • p.1.1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hp₀ p)), inv_mul_cancel₀ (hp₀ p).ne']
  let r : C(nonzeroSub G X V, sphereSub G X V hV) :=
    ⟨fun p ↦ ⟨⟨(c p • p.1.1, p.1.2), (hr p).le⟩, hr p⟩, by fun_prop⟩
  let i : C(sphereSub G X V hV, nonzeroSub G X V) :=
    ⟨fun p ↦ ⟨p.1.1, sphereSub_le G X V hV p.1 p.2⟩, by fun_prop⟩
  have h₁ : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun p ↦ Subtype.ext (Subtype.ext
    (Prod.ext ((congrArg (· • p.1.1.1) (show ‖p.1.1.1‖⁻¹ = 1 by
      rw [show ‖p.1.1.1‖ = 1 from p.2, inv_one])).trans (one_smul ℝ p.1.1.1)) rfl))
  have hpos (t : unitInterval) (p : nonzeroSub G X V) : 0 < (1 - t : ℝ) * c p + t := by
    have hc₀ : 0 < c p := inv_pos.2 (hp₀ p)
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact hc₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hc₀.le) h
  refine ⟨⟨i, r, h₁ ▸ .refl _, ⟨⟨⟨fun z ↦ ⟨((((1 - z.1 : ℝ) * c z.2 + z.1) • z.2.1.1), z.2.1.2),
    smul_ne_zero (hpos z.1 z.2).ne' z.2.2⟩, by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩⟩, fun _ ↦ rfl⟩
  · exact Subtype.ext (Prod.ext (by simp; rfl) rfl)
  · exact Subtype.ext (Prod.ext (by simp) rfl)

omit [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The inclusion induces isomorphisms `H*_G(V × X, V₀ × X) ≅ H*_G(DV × X, SV × X)`. -/
theorem isIso_discInclusion {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (discInclusion G X V hV) n) :=
  isIso_inducedPair _ _ R k M _ _ (exists_homotopyEquiv_disc G X V hV)
    (exists_homotopyEquiv_sphere G X V hV) n

/-- **The Thom isomorphism for discs and spheres** (T. tom Dieck, *Transformation Groups*,
III.(1.10)). Let `G` be a topological group, `V` a complex representation of dimension `n` with
invariant norm, `X` a `G`-space and `k` a commutative ring. There is a class
`t ∈ H²ⁿ_G(DV × X, SV × X; k)` such that `Hⁱ_G(X; M) → Hⁱ⁺²ⁿ_G(DV × X, SV × X; M)`,
`a ↦ pr^*(a) ⌣ t`, is bijective for every `i` and every `k`-module `M`. -/
theorem exists_bijective_thom_disc (k : Type) [CommRing k] {r : ℕ} (hr : 2 * finrank ℂ V = r) :
    ∃ t : PairCohomology.Group k (pair (sphereSub G X V hV)) r,
      ∀ (M : ModuleCat.{0} k) (i m : ℕ) (h : i + r = m),
        Function.Bijective ((pair (sphereSub G X V hV)).pullbackCup M
          (ofHom (induced (discProj G X V hV))) _ i m h t) := by
  obtain rfl : finrank ℝ V = r := finrank_real_eq_two_mul_finrank_complex.trans hr
  obtain ⟨t, ht⟩ := exists_bijective_thom G X V k
  refine ⟨TopPair.singularCohomologyMap (discInclusion G X V hV) _ t, fun M i m h ↦ ?_⟩
  have hg : TopPair.Hom.fst (discInclusion G X V hV) ≫ ofHom (induced (vecProj G X V)) =
      ofHom (induced (discProj G X V hV)) ≫ 𝟙 (of (Space G X)) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  have hiso := isIso_discInclusion G X V hV (ModuleCat.of k k) k M m
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp
    ((ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := M) (discInclusion G X V hV) m)).comp (ht M i m h))
  refine (TopPair.pullbackCup_naturality (discInclusion G X V hV) _ _ (𝟙 _) hg h t a).symm.trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ i) a)

end Thom

end TopComb.JoinBorel
