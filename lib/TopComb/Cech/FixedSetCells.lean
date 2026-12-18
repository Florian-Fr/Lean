module

public import TopComb.Cech.FixedSetSmith
public import TopComb.Cech.ManifoldCells

@[expose] public section

/-!
# Fixed cells of maps of prime period on one-point compactifications

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem IV.2.1 (p. 175). For an
action of a finite group on a locally compact Hausdorff space `Z`, the action extends to the
one-point compactification `Z⁺` with `∞` fixed (`Cech.onePoint_continuousConstSMul`), and
`(Z⁺)^G ≅ (Z^G)⁺` (`Cech.fixedPointsOnePointHomeomorph`). For a cyclic group of prime order `p`
acting on a `ℤ_p`-orientable manifold with an invariant cell `U` at a fixed point,
`Ȟʳ(F⁺, F⁺ − U ∩ F; ℤ_p) → Ȟʳ(F⁺, ∞; ℤ_p)` is injective, where `F` is the fixed set and `r` the
dimension of `U ∩ F` (`Cech.injective_extendMap_fixedPoints`); the injectivity passes to open
subsets (`Cech.injective_toInftyMap_subtype`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped OnePoint Pointwise

namespace TopComb.Cech

universe u v

section OnePointFixed

variable {G : Type*} [Group G] {Z : Type u} [TopologicalSpace Z] [MulAction G Z]

/-- **The action on the one-point compactification is by homeomorphisms.** -/
instance onePoint_continuousConstSMul [ContinuousConstSMul G Z] :
    ContinuousConstSMul G (OnePoint Z) :=
  ⟨fun c => (Homeomorph.smul c : Z ≃ₜ Z).onePointCongr.continuous⟩

omit [TopologicalSpace Z] in
theorem infty_mem_fixedPoints_onePoint : (∞ : OnePoint Z) ∈ fixedPoints G (OnePoint Z) :=
  fun _ => rfl

omit [TopologicalSpace Z] in
theorem coe_mem_fixedPoints_onePoint {z : Z} :
    (z : OnePoint Z) ∈ fixedPoints G (OnePoint Z) ↔ z ∈ fixedPoints G Z :=
  forall_congr' fun c => by rw [onePoint_smul_coe, OnePoint.coe_eq_coe]

omit [TopologicalSpace Z] in
/-- The inclusion `Z^G → (Z⁺)^G`. -/
def fixedPointsCoe (z : fixedPoints G Z) : fixedPoints G (OnePoint Z) :=
  ⟨(z.1 : OnePoint Z), coe_mem_fixedPoints_onePoint.2 z.2⟩

theorem isEmbedding_fixedPointsCoe : IsEmbedding (fixedPointsCoe (G := G) (Z := Z)) :=
  (IsEmbedding.subtypeVal.of_comp_iff).1
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)

omit [TopologicalSpace Z] in
theorem range_fixedPointsCoe :
    range (fixedPointsCoe (G := G) (Z := Z)) = {⟨∞, infty_mem_fixedPoints_onePoint⟩}ᶜ := by
  ext ⟨z, hz⟩
  induction z using OnePoint.rec with
  | infty =>
    refine iff_of_false ?_ (by simp)
    rintro ⟨y, hy⟩
    exact OnePoint.coe_ne_infty _ (congrArg Subtype.val hy)
  | coe z =>
    refine iff_of_true ⟨⟨z, coe_mem_fixedPoints_onePoint.1 hz⟩, rfl⟩ ?_
    simp only [mem_compl_iff, mem_singleton_iff, Subtype.mk.injEq]
    exact OnePoint.coe_ne_infty z

variable [T2Space Z] [LocallyCompactSpace Z] [ContinuousConstSMul G Z]

instance compactSpace_fixedPoints_onePoint : CompactSpace (fixedPoints G (OnePoint Z)) :=
  isCompact_iff_compactSpace.mp
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := OnePoint Z)).isCompact

instance locallyCompactSpace_fixedPoints : LocallyCompactSpace (fixedPoints G Z) :=
  (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := Z)).locallyCompactSpace

variable (G Z) in
/-- **The fixed set of the one-point compactification**: `(Z⁺)^G ≅ (Z^G)⁺`. -/
def fixedPointsOnePointHomeomorph : OnePoint (fixedPoints G Z) ≃ₜ fixedPoints G (OnePoint Z) :=
  OnePoint.equivOfIsEmbeddingOfRangeEq _ _ isEmbedding_fixedPointsCoe range_fixedPointsCoe

theorem fixedPointsOnePointHomeomorph_coe (z : fixedPoints G Z) :
    (fixedPointsOnePointHomeomorph G Z z : OnePoint Z) = (z.1 : OnePoint Z) :=
  rfl

theorem fixedPointsOnePointHomeomorph_infty :
    (fixedPointsOnePointHomeomorph G Z ∞ : OnePoint Z) = ∞ :=
  rfl

theorem preimage_fixedPointsOnePointHomeomorph_onePointCompl (U : Set Z) :
    fixedPointsOnePointHomeomorph G Z ⁻¹' (Subtype.val ⁻¹' onePointCompl U) =
      onePointCompl (Subtype.val ⁻¹' U : Set (fixedPoints G Z)) := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true (infty_mem_onePointCompl U) (infty_mem_onePointCompl _)
  | coe z =>
    simp only [mem_preimage, fixedPointsOnePointHomeomorph_coe, coe_mem_onePointCompl]

theorem preimage_fixedPointsOnePointHomeomorph_infty :
    fixedPointsOnePointHomeomorph G Z ⁻¹' (Subtype.val ⁻¹' {∞}) = {∞} := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe z =>
    simp only [mem_preimage, fixedPointsOnePointHomeomorph_coe, mem_singleton_iff,
      OnePoint.coe_ne_infty]

end OnePointFixed

section Collapse

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **Injectivity passes to open subsets**: for open sets `D ⊆ W ⊆ N` of a locally compact
Hausdorff space `Y`, if the extension `Ȟⁱ(Y⁺, Y⁺ − D; M) → Ȟⁱ(Y⁺, Y⁺ − N; M)` is injective, then
so is `Ȟⁱ(W⁺, W⁺ − D; M) → Ȟⁱ(W⁺, ∞; M)` (through the collapse `Y⁺ → W⁺`). -/
theorem injective_toInftyMap_subtype {W D N : Set Y} (hW : IsOpen W) (hD : IsOpen D)
    (hDW : D ⊆ W) (hWN : W ⊆ N) (h : Function.Injective (extendMap M i (hDW.trans hWN)).hom) :
    Function.Injective (toInftyMap M i (Subtype.val ⁻¹' D : Set W)).hom := by
  have hc := continuous_onePointRestrict hW
  have hb := bijective_cohomologyMap_onePointRestrict_onePointCompl M i hW hD hDW
  have hDW' : Function.Injective (extendMap M i hDW).hom := fun x y hxy => h (by
    rw [← extendMap_extendMap_apply M i hDW hWN, hxy, extendMap_extendMap_apply])
  have key : ∀ x : compactCohomology W (Subtype.val ⁻¹' D : Set W) M i,
      (cohomologyMap .rel M i hc (punit_equivariant _)
        (onePointCompl_subset_preimage_onePointRestrict W)).hom
          ((toInftyMap M i (Subtype.val ⁻¹' D : Set W)).hom x) =
        (extendMap M i hDW).hom ((cohomologyMap .rel M i hc (punit_equivariant _)
          (onePointCompl_subset_preimage_compl_onePointTrace W D)).hom x) := fun x =>
    have h₁ : onePointCompl W ⊆ onePointRestrict W ⁻¹' (onePointTrace W D)ᶜ :=
      (onePointCompl_mono hDW).trans (onePointCompl_subset_preimage_compl_onePointTrace W D)
    (cohomologyMap_restrictMap_apply M i hc _ _ h₁ x).trans
      (restrictMap_cohomologyMap_apply M i hc _ _ h₁ x).symm
  intro x y hxy
  have := congrArg (cohomologyMap .rel M i hc (punit_equivariant _)
    (onePointCompl_subset_preimage_onePointRestrict W)).hom hxy
  rw [key, key] at this
  exact hb.1 (hDW' this)

end Collapse

section PrimePeriod

variable {G : Type*} [Group G] [Finite G] {Z : Type u} [TopologicalSpace Z] [T2Space Z]
  [LocallyCompactSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] {p : ℕ} [Fact p.Prime]
  {g : G} (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

omit [Finite G] [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
  [ContinuousConstSMul G Z] in
theorem smul_onePointCompl_subset {U : Set Z} (hU : ∀ c : G, ∀ z ∈ U, c • z ∈ U) (c : G) :
    c • onePointCompl U ⊆ onePointCompl U := by
  rintro _ ⟨z, hz, rfl⟩
  induction z using OnePoint.rec with
  | infty => exact infty_mem_onePointCompl U
  | coe z =>
    change ((c • z : Z) : OnePoint Z) ∈ _
    rw [coe_mem_onePointCompl]
    intro h
    refine coe_mem_onePointCompl.1 hz ?_
    simpa using hU c⁻¹ _ h

include hG hg in
/-- **The fixed cell of a map of prime period** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.2.1, pp. 175–176). Let `G` be cyclic of prime order `p` acting on a
locally compact Hausdorff space `Z`, let `U ⊆ N` be invariant open sets with `U` an `n`-cell,
such that `Ȟᵏ(Z⁺, Z⁺ − N; ℤ_p) = 0` for `k > n` and `Ȟⁿ(Z⁺, Z⁺ − U; ℤ_p) → Ȟⁿ(Z⁺, Z⁺ − N; ℤ_p)` is
bijective, and suppose that `U ∩ Z^G` is an open `r`-cell of `Z^G` with `r < n`. Then
`Ȟʳ((Z^G)⁺, (Z^G)⁺ − U ∩ Z^G; ℤ_p) → Ȟʳ((Z^G)⁺, (Z^G)⁺ − N ∩ Z^G; ℤ_p)` is injective. For `N = Z`
these are the groups `Ȟ(Z⁺, ∞)` and `Ȟ((Z^G)⁺, ∞)` of the book. -/
theorem injective_extendMap_fixedPoints {n r : ℕ} (hrn : r < n) {U N : Set Z}
    (hU : IsOpenCell n U) (hN : IsOpen N) (hUN : U ⊆ N) (hUG : ∀ c : G, ∀ z ∈ U, c • z ∈ U)
    (hNG : ∀ c : G, ∀ z ∈ N, c • z ∈ N)
    (hUF : IsOpenCell r (Subtype.val ⁻¹' U : Set (fixedPoints G Z)))
    (hvan : ∀ k, n < k → Subsingleton (compactCohomology Z N (Smith.fieldCoeff.{0, u} (ZMod p)) k))
    (he : Function.Bijective (extendMap (Smith.fieldCoeff.{0, u} (ZMod p)) n hUN).hom) :
    Function.Injective (extendMap (Smith.fieldCoeff.{0, u} (ZMod p)) r
      (preimage_mono hUN : (Subtype.val ⁻¹' U : Set (fixedPoints G Z)) ⊆ _)).hom := by
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  set e := fixedPointsOnePointHomeomorph G Z
  have hAB := onePointCompl_mono hUN
  have hAc := isClosed_onePointCompl hN
  have hBc := isClosed_onePointCompl hU.isOpen
  have hX : Finitistic (OnePoint Z) := finitistic_of_compactSpace
  have hres : cohomologyMap (G := PUnit.{1}) .rel 𝔽 n
      (continuous_subtype_val :
        Continuous (Subtype.val : fixedPoints G (OnePoint Z) → OnePoint Z)) (fun _ _ => rfl)
      (subset_rfl : (Subtype.val ⁻¹' onePointCompl N :
        Set (fixedPoints G (OnePoint Z))) ⊆ _) = 0 := by
    have : Subsingleton (compactCohomology (fixedPoints G Z) (Subtype.val ⁻¹' U) 𝔽 n) :=
      subsingleton_compactCohomology 𝔽 hUF hrn.ne'
    have hsub := (bijective_cohomologyMap_homeomorph 𝔽 n e
      (preimage_fixedPointsOnePointHomeomorph_onePointCompl U)).1.subsingleton
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    obtain ⟨b, rfl⟩ := he.2 c
    rw [extendMap, cohomologyMap_restrictMap_apply 𝔽 n continuous_subtype_val hAB subset_rfl
      (preimage_mono hAB), ← restrictMap_cohomologyMap_apply 𝔽 n continuous_subtype_val
      (preimage_mono hAB) subset_rfl]
    refine (congrArg (restrictMap 𝔽 n (preimage_mono hAB)).hom
      (@Subsingleton.elim _ hsub _ 0)).trans ?_
    rw [map_zero]
    rfl
  have hinj := injective_fixedPointsCohomologyMap_of_smith (smul_onePointCompl_subset hNG)
    (smul_onePointCompl_subset hUG) hAB hAc hBc 𝔽 hG hg hX hrn
    (fun k _ hk => subsingleton_compactCohomology 𝔽 hU hk) hvan
    ⟨((LinearEquiv.ofBijective _ he).symm.trans (cellEquiv 𝔽 hU)).trans ULift.moduleEquiv⟩
    hres (by rw [cohomologyMap_id_eq_restrict]; exact he.1)
  have hEB := bijective_cohomologyMap_homeomorph 𝔽 r e
    (preimage_fixedPointsOnePointHomeomorph_onePointCompl U)
  have hEA := bijective_cohomologyMap_homeomorph 𝔽 r e
    (preimage_fixedPointsOnePointHomeomorph_onePointCompl N)
  intro x y hxy
  obtain ⟨x, rfl⟩ := hEB.2 x
  obtain ⟨y, rfl⟩ := hEB.2 y
  have key : ∀ z, (extendMap 𝔽 r (preimage_mono hUN :
      (Subtype.val ⁻¹' U : Set (fixedPoints G Z)) ⊆ _)).hom
      ((cohomologyMap .rel 𝔽 r e.continuous (punit_equivariant e)
        (preimage_fixedPointsOnePointHomeomorph_onePointCompl U).ge).hom z) =
      (cohomologyMap .rel 𝔽 r e.continuous (punit_equivariant e)
        (preimage_fixedPointsOnePointHomeomorph_onePointCompl N).ge).hom
        ((cohomologyMap (G := PUnit.{1}) .rel 𝔽 r continuous_id (fun _ _ => rfl)
          (fixedPoints_preimage_subset (G := G) hAB)).hom z) := fun z => by
    rw [extendMap, restrictMap_cohomologyMap_apply,
      cohomologyMap_cohomologyMap_apply 𝔽 r e.continuous continuous_id e.continuous
        (fun _ => rfl)]
    exact (preimage_fixedPointsOnePointHomeomorph_onePointCompl N).ge.trans
      (preimage_mono (preimage_mono hAB))
  rw [key, key] at hxy
  exact congrArg _ (hinj (hEA.1 hxy))

end PrimePeriod

end TopComb.Cech
