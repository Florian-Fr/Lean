module

public import TopComb.Cech.OrientationProper
public import TopComb.Cech.OrientationSubspace
public import TopComb.Cech.OrientationProduct
public import TopComb.Cech.SemifreeThom

/-!
# Two-torsion in the top integral group of a nonorientable manifold

Bredon, *Introduction to Compact Transformation Groups*, the remark after Proposition IV.3.9
(p. 185), the integral part: if a nonorientable `k`-manifold `U` sits as an open set in `A` near
an open `k`-cell `P` of `A` whose class survives in `Ȟᵏ(A⁺, ∞; ℤ₂)`, then `Ȟᵏ(A⁺, ∞; ℤ)` contains
`2`-torsion.

* **Proper maps detect cells** (`Cech.injective_toInftyMap_of_isProperMap`): the square of the
  proof of Proposition IV.3.9 shows that `Ȟᵏ(C⁺, C⁺ − ψ(V); R) → Ȟᵏ(C⁺, ∞; R)` is injective
  for a proper map `ψ : W → C` from a connected `R`-orientable `k`-manifold.
* **Two-torsion** (`Cech.exists_two_torsion_of_not_isOrientable`): let `C` be a connected space,
  locally Euclidean of dimension `k` and not `ℤ`-orientable, openly embedded in a locally compact
  Hausdorff space `X`, and `P ⊆ C` an open `k`-cell with `Ȟᵏ(X⁺, X⁺ − P; ℤ₂) → Ȟᵏ(X⁺, ∞; ℤ₂)`
  injective. The generator of `Ȟᵏ(C⁺, C⁺ − P; ℤ) ≅ ℤ` has a torsion image in `Ȟᵏ(C⁺, ∞; ℤ)`
  (`Cech.isOrientable_of_injective_toInftyMap`), hence so does its image `c ∈ Ȟᵏ(X⁺, ∞; ℤ)`
  under the collapse `X⁺ → C⁺`, while the reduction of `c` mod `2` is not zero. So the order of
  `c` is even, and a multiple of `c` has order `2`.
-/

@[expose] public section

noncomputable section

open Set Topology Function
open scoped OnePoint

namespace TopComb.Cech

universe u v

/-- **Torsion detected mod `2`**: in an abelian group `A`, an element `c` with `m • c = 0` for
some `m ≠ 0` whose image under a homomorphism to a group of exponent `2` is not zero gives an
element of order `2`. -/
theorem exists_two_torsion_of_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (r : A →+ B)
    (hB : ∀ b : B, 2 • b = 0) {c : A} {m : ℤ} (hm : m ≠ 0) (hmc : m • c = 0) (hrc : r c ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ 2 • a = 0 := by
  have hfin : IsOfFinAddOrder c := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m.natAbs, Int.natAbs_pos.2 hm, ?_⟩
    rcases Int.natAbs_eq m with h | h
    · rw [← natCast_zsmul, ← h, hmc]
    · rw [← natCast_zsmul, show (m.natAbs : ℤ) = -m by omega, neg_zsmul, hmc, neg_zero]
  have hpos := hfin.addOrderOf_pos
  set d := addOrderOf c with hd
  rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
  · refine ⟨e • c, fun h0 => ?_, ?_⟩
    · have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    · rw [smul_smul, show 2 * e = d by omega, hd, addOrderOf_nsmul_eq_zero]
  · refine (hrc ?_).elim
    have h1 : c = 2 • ((e + 1) • c) := by
      rw [smul_smul, show 2 * (e + 1) = d + 1 by omega, add_nsmul, hd, addOrderOf_nsmul_eq_zero,
        zero_add, one_nsmul]
    rw [h1, map_nsmul, hB]

/-- In an `𝔽₂`-module, `2 • b = 0`. -/
theorem two_nsmul_eq_zero_of_zmod_two {B : Type*} [AddCommGroup B] [Module (ZMod 2) B] (b : B) :
    2 • b = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]

section Proper

variable {W C : Type u} [TopologicalSpace W] [TopologicalSpace C] [T2Space W] [T2Space C]
  [LocallyCompactSpace C] {R : Type v} [CommRing R] {k : ℕ}

/-- **Proper maps detect cells** (Bredon, *Introduction to Compact Transformation Groups*, the
proof of Proposition IV.3.9, p. 184): let `ψ : W → C` be a proper map from an `R`-orientable
Hausdorff, second countable space `W` that is locally Euclidean of dimension `k` into a locally
compact Hausdorff space `C`, and `V ⊆ W` an open `k`-cell on which `ψ` is an open embedding with
`ψ⁻¹(ψ(V)) = V`. Then `Ȟᵏ(C⁺, C⁺ − ψ(V); R) → Ȟᵏ(C⁺, ∞; R)` is injective. -/
theorem injective_toInftyMap_of_isProperMap [SecondCountableTopology W]
    (hW : IsLocallyEuclidean k W) (hWo : IsOrientable R k W) {ψ : W → C} (hψ : IsProperMap ψ)
    {V : Set W} (hV : IsOpenCell k V) (hψV : IsOpenEmbedding (V.domRestrict ψ))
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    Injective (toInftyMap (Smith.fieldCoeff.{v, u} R) k (ψ '' V)).hom := by
  have := hW.locallyCompactSpace
  set F := Smith.fieldCoeff.{v, u} R
  have hc := continuous_onePointMap_of_isProperMap hψ
  have hbij := bijective_cohomologyMap_onePointMap F k hψ hV.isOpen hψV hpre
  have hsing : ({∞} : Set (OnePoint W)) ⊆ OnePoint.map ψ ⁻¹' {∞} := fun w hw => by
    rw [mem_singleton_iff.1 hw]
    rfl
  have hA : ({∞} : Set (OnePoint W)) ⊆ OnePoint.map ψ ⁻¹' onePointCompl (ψ '' V) :=
    (singleton_infty_subset_onePointCompl V).trans (preimage_onePointMap_onePointCompl hpre).ge
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have key : (toInftyMap F k V).hom ((cohomologyMap .rel F k hc (punit_equivariant _)
      (preimage_onePointMap_onePointCompl hpre).ge).hom z) =
      (cohomologyMap .rel F k hc (punit_equivariant _) hsing).hom
        ((toInftyMap F k (ψ '' V)).hom z) := by
    rw [toInftyMap, toInftyMap, restrictMap_cohomologyMap_apply F k hc
      (singleton_infty_subset_onePointCompl V) (preimage_onePointMap_onePointCompl hpre).ge hA,
      cohomologyMap_restrictMap_apply F k hc (singleton_infty_subset_onePointCompl _) hsing hA]
  rw [hz, map_zero] at key
  have h0 := hWo.injective_toInftyMap hW hV (key.trans (map_zero _).symm)
  exact hbij.1 (h0.trans (map_zero _).symm)

/-- **Mod `2` cells detected through proper maps**: the form of
`Cech.injective_toInftyMap_of_isProperMap` over `𝔽₂`, where every such `W` is orientable. -/
theorem injective_toInftyMap_zmod_two_of_isProperMap [SecondCountableTopology W]
    (hW : IsLocallyEuclidean k W) {ψ : W → C} (hψ : IsProperMap ψ) {V : Set W}
    (hV : IsOpenCell k V) (hψV : IsOpenEmbedding (V.domRestrict ψ))
    (hpre : ψ ⁻¹' (ψ '' V) = V) :
    Injective (toInftyMap (Smith.fieldCoeff.{0, u} (ZMod 2)) k (ψ '' V)).hom :=
  injective_toInftyMap_of_isProperMap hW (isOrientable_zmod_two hW) hψ hV hψV hpre

end Proper

section Cells

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **Open cells inside the image of an open embedding** pull back to open cells. -/
theorem IsOpenCell.preimage_of_isOpenEmbedding {f : Y → X} (hf : IsOpenEmbedding f) {U : Set X}
    (hU : IsOpenCell n U) (hUf : U ⊆ range f) : IsOpenCell n (f ⁻¹' U) := by
  refine ⟨hU.1.preimage hf.continuous, ⟨Homeomorph.trans ?_ (Classical.choice hU.2)⟩⟩
  refine (Set.restrictPreimage_isEmbedding U hf.isEmbedding).toHomeomorphOfSurjective fun p => ?_
  obtain ⟨y, hy⟩ := hUf p.2
  exact ⟨⟨y, show f y ∈ U from hy ▸ p.2⟩, Subtype.ext hy⟩

end Cells

section Torsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] {k : ℕ}

/-- **Two-torsion from a nonorientable piece** (Bredon, *Introduction to Compact Transformation
Groups*, the remark after Proposition IV.3.9, p. 185): let `j : C → X` be an open embedding of a
connected, Hausdorff, second countable space `C`, locally Euclidean of dimension `k` and not
`ℤ`-orientable, into a locally compact Hausdorff space `X`, and let `P` be an open `k`-cell of `C`
such that `Ȟᵏ(X⁺, X⁺ − j(P); ℤ₂) → Ȟᵏ(X⁺, ∞; ℤ₂)` is injective. Then `Ȟᵏ(X⁺, ∞; ℤ)` contains an
element of order `2`. -/
theorem exists_two_torsion_of_not_isOrientable {C : Type u} [TopologicalSpace C] [T2Space C]
    [PreconnectedSpace C] [SecondCountableTopology C] {j : C → X} (hj : IsOpenEmbedding j)
    (hCk : IsLocallyEuclidean k C) (hCo : ¬ IsOrientable ℤ k C) {P : Set C} (hP : IsOpenCell k P)
    (hinj : Injective (toInftyMap (Smith.fieldCoeff.{0, u} (ZMod 2)) k (j '' P)).hom) :
    ∃ c : cohomology PUnit.{1} (OnePoint X) {∞} intCoeff.{u} k, c ≠ 0 ∧ 2 • c = 0 := by
  have := hCk.locallyCompactSpace
  have hjP : IsOpenCell k (j '' P) := hP.image_of_isOpenEmbedding hj
  have hT := preimage_openCollapse_onePointCompl hj.injective P
  have hcont := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hj)
  have hinf : openCollapse ((↑) ∘ j : C → OnePoint X) ∞ = ∞ :=
    openCollapse_of_notMem fun ⟨_, h⟩ => OnePoint.coe_ne_infty _ h
  have hsing : ({∞} : Set (OnePoint X)) ⊆ openCollapse ((↑) ∘ j : C → OnePoint X) ⁻¹' {∞} :=
    fun z hz => by
      rw [mem_singleton_iff.1 hz]
      exact hinf
  -- the collapse `X⁺ → C⁺` on the groups of the cells and on the top groups
  let Φ := cohomologyMap .rel intCoeff.{u} k hcont (punit_equivariant _) hT.ge
  have hΦ : Bijective Φ.hom := bijective_cohomologyMap_openCollapse intCoeff.{u} k hj P hT
  let Ψ := cohomologyMap .rel intCoeff.{u} k hcont (punit_equivariant _) hsing
  have hA : ({∞} : Set (OnePoint X)) ⊆
      openCollapse ((↑) ∘ j : C → OnePoint X) ⁻¹' onePointCompl P :=
    (singleton_infty_subset_onePointCompl (j '' P)).trans hT.ge
  have hsq : ∀ y, (toInftyMap intCoeff.{u} k (j '' P)).hom (Φ.hom y) =
      Ψ.hom ((toInftyMap intCoeff.{u} k P).hom y) := fun y => by
    rw [toInftyMap, toInftyMap, restrictMap_cohomologyMap_apply intCoeff.{u} k hcont
      (singleton_infty_subset_onePointCompl (j '' P)) hT.ge hA,
      cohomologyMap_restrictMap_apply intCoeff.{u} k hcont (singleton_infty_subset_onePointCompl _)
        hsing hA]
  -- `C` is not orientable: the extension from `P` has a kernel
  obtain ⟨y, hy0, hy⟩ : ∃ y, y ≠ 0 ∧ (toInftyMap intCoeff.{u} k P).hom y = 0 := by
    by_contra h
    push Not at h
    exact hCo (isOrientable_of_injective_toInftyMap hCk hP
      ((injective_iff_map_eq_zero _).2 fun y hy => by_contra fun h' => h y h' hy))
  -- a generator `γ` of `Ȟᵏ(C⁺, C⁺ − P; ℤ) ≅ ℤ`
  let e := (cellEquiv intCoeff.{u} hP).trans ULift.moduleEquiv
  let γ := e.symm 1
  have hyγ : y = e y • γ := e.injective (by
    simp [γ])
  have hm : e y ≠ 0 := fun h => hy0 (by rw [hyγ, h, zero_smul])
  -- its image `c` in `Ȟᵏ(X⁺, ∞; ℤ)`
  refine exists_two_torsion_of_map (reductionMap 2 ({∞} : Set (OnePoint X)) k)
    two_nsmul_eq_zero_of_zmod_two hm
    (c := (toInftyMap intCoeff.{u} k (j '' P)).hom (Φ.hom γ)) ?_ ?_
  · rw [hsq, ← map_zsmul, ← map_zsmul, ← hyγ, hy, map_zero]
  · intro h0'
    have h0 := (reductionMap_restrictMap 2 (singleton_infty_subset_onePointCompl (j '' P)) k
      (Φ.hom γ)).symm.trans h0'
    have hgen : Bijective (LinearMap.toSpanSingleton ℤ _ (Φ.hom γ)) := by
      have : ⇑(LinearMap.toSpanSingleton ℤ _ (Φ.hom γ)) = Φ.hom ∘ e.symm := funext fun r => by
        have h1 := e.symm.map_smul r (1 : ℤ)
        rw [smul_eq_mul, mul_one] at h1
        rw [LinearMap.toSpanSingleton_apply, Function.comp_apply, h1,
          Φ.hom.map_smul r (e.symm 1)]
      rw [this]
      exact hΦ.comp e.symm.bijective
    have hb := bijective_smul_reductionMap 2 hjP hgen
    have h1 := hinj (h0.trans (map_zero _).symm)
    exact one_ne_zero (hb.1 (show
      (1 : ZMod 2) • reductionMap 2 (onePointCompl (j '' P)) k (Φ.hom γ) =
        (0 : ZMod 2) • reductionMap 2 (onePointCompl (j '' P)) k (Φ.hom γ) by
      rw [h1, smul_zero, smul_zero]))

end Torsion

end TopComb.Cech
