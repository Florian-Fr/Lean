module

public import TopComb.EulerCharacteristicBundles.AcyclicFibres
public import TopComb.EulerCharacteristicBundles.ProductFormula
public import TopComb.EulerCharacteristic.FiniteFibre
public import TopComb.CompactLie.WeylEuler
public import TopComb.Cech.RationalSpheres
public import TauCeti.Geometry.Manifold.Morse.Inequalities

@[expose] public section

/-!
# The homogeneous space `W/N(T)` has the cohomology of a point modulo large primes

Let `W` be a compact Lie group with maximal torus `T` and normalizer `N = N(T)`.

* `Cech.isAcyclicFor_of_finrank`: a nonempty space whose Čech cohomology with coefficients in a
  field `k` vanishes in positive degrees and is one-dimensional in degree `0` has the cohomology of
  a point.
* `finrank_singularHomology_quotient_maximalTorus`: the homology of `W/T` with coefficients `𝔽_p`
  vanishes in odd degrees, since `W/T` carries a Morse function whose critical points all have
  even index.
* `quotient_normalizer_maximalTorus`: if `p` does not divide the order of the Weyl
  group `N/T`, then `W/N` has the Čech cohomology of a point with coefficients `𝔽_p`. Indeed the
  cohomology of `W/N` embeds in that of `W/T`, hence vanishes in odd degrees, and
  `|N/T| χ(W/N) = χ(W/T) = |N/T|`.
* `exists_torus_isAcyclicFor`: the resulting statement for a compact Lie group in any universe.
-/

noncomputable section

open Set Topology CategoryTheory MulAction Module TauCeti TauCeti.Lie
open scoped Pointwise ContDiff Manifold

universe u v

namespace TopComb

namespace Cech

section Rank

variable (p : ℕ) [Fact p.Prime]

/-- `Ȟ⁰(pt; 𝔽_p)` is one-dimensional. -/
theorem finrank_cohomology_point :
    finrank (ZMod p) (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) =
      1 := by
  have h := le_antisymm (rankENat_cohomology_point_le.{u} p)
    (one_le_rankENat_cohomology_point_field.{u} (ZMod p))
  rw [rankENat, Cardinal.toENat_eq_one] at h
  exact finrank_eq_of_rank_eq (by simpa using h)

variable {p}

/-- **A criterion for the cohomology of a point**: a nonempty space whose cohomology with
coefficients `𝔽_p` is one-dimensional in degree `0` and vanishes in positive degrees has the
cohomology of a point. -/
theorem isAcyclicFor_of_finrank {F : Type u} [TopologicalSpace F] [Nonempty F]
    (h₀ : finrank (ZMod p)
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) = 1)
    (h : ∀ i, 0 < i → Subsingleton
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    IsAcyclicFor (Smith.fieldCoeff.{0, u} (ZMod p)) F := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨x⟩ := ‹Nonempty F›
    have e := (cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{0, u} (ZMod p)) (n := 0)
      (f := fun _ : PUnit.{u + 1} => x) (g := fun _ : F => PUnit.unit) continuous_const
      (fun _ _ => rfl) continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
      (empty_subset _) (empty_subset _) (empty_subset _)).symm.trans
        (cohomologyMap_eq_id .rel _ 0 continuous_const _ (funext fun _ => rfl) (empty_subset _))
    have hmono := mono_of_mono_fac e
    have hinj := (ModuleCat.mono_iff_injective _).1 hmono
    have : Module.Finite (ZMod p)
        (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
      Module.finite_of_finrank_eq_succ h₀
    have : Module.Finite (ZMod p)
        (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
      Module.finite_of_finrank_eq_succ (finrank_cohomology_point p)
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_cohomology_point p).trans h₀.symm)).1 hinj
  · have := h i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have := ModuleCat.subsingleton_of_isZero
      (isZero_cohomology_point.{u} (Smith.fieldCoeff.{0, u} (ZMod p)) j)
    exact (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- **The criterion in terms of the Euler characteristic**: if the cohomology of a nonempty space
`F` of finite type with coefficients `𝔽_p` vanishes in odd degrees and `χ(F) = 1`, then `F` has the
cohomology of a point. -/
theorem isAcyclicFor_of_eulerChar {F : Type u} [TopologicalSpace F] [Nonempty F]
    (hF : CohomologyFG F ∅ intCoeff.{u}) (hχ : eulerChar F ∅ = 1)
    (h : ∀ i, Odd i → Subsingleton
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    IsAcyclicFor (Smith.fieldCoeff.{0, u} (ZMod p)) F := by
  obtain ⟨hfin, n, hn⟩ := gradedFG_cohomology_mod p hF
  rw [eulerChar_eq_mod p hF, gradedEulerChar_eq_sum (n + 1) fun j hj => hn j hj] at hχ
  have heq : ∀ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (finrank (ZMod p)
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) : ℤ) =
      ((finrank (ZMod p)
        (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) : ℕ) : ℤ) := by
    intro i _
    rcases Nat.even_or_odd i with hi | hi
    · rw [hi.neg_one_pow, one_mul]
    · have := h i hi
      rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl heq, ← Nat.cast_sum, Nat.cast_eq_one,
    Finset.sum_range_succ'] at hχ
  have h₀ : 1 ≤ finrank (ZMod p)
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
    have := hfin 0
    have h1 := one_le_rankENat_cohomology_zero_field (ZMod p) (X := F)
    rw [rankENat, ← finrank_eq_rank, map_natCast] at h1
    exact_mod_cast h1
  have hsum : ∑ i ∈ Finset.range n, finrank (ZMod p)
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) (i + 1)) = 0 := by omega
  refine isAcyclicFor_of_finrank (by omega) fun i hi => ?_
  rcases Nat.lt_or_ge n i with hni | hni
  · exact hn i hni
  · have := hfin i
    refine finrank_zero_iff (R := ZMod p).1 ?_
    have := (Finset.sum_eq_zero_iff.1 hsum) (i - 1) (Finset.mem_range.2 (by omega))
    rwa [Nat.sub_add_cancel hi] at this

/-- **Homeomorphic spaces in any two universes have the cohomology of a point together.** -/
theorem IsAcyclicFor.of_homeomorph {F : Type u} [TopologicalSpace F] {F' : Type v}
    [TopologicalSpace F'] (hF : CohomologyFG F ∅ intCoeff.{u}) [Nonempty F]
    (h₁ : eulerChar F ∅ = 1)
    (h : ∀ i, Odd i → Subsingleton
      (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) (e : F' ≃ₜ F) :
    IsAcyclicFor (Smith.fieldCoeff.{0, v} (ZMod p)) F' := by
  have : Nonempty F' := ‹Nonempty F›.map e.symm
  refine isAcyclicFor_of_eulerChar (cohomologyFG_of_homeomorph_univ e preimage_empty hF)
    ((eulerChar_eq_of_homeomorph_univ e preimage_empty).trans h₁) fun i hi => ?_
  have := h i hi
  exact (cohomologyEquivOfHomeomorph e preimage_empty (M := Smith.fieldCoeff.{0, u} (ZMod p))
    (M' := Smith.fieldCoeff.{0, v} (ZMod p))
      (ULift.moduleEquiv.trans ULift.moduleEquiv.symm) i).toEquiv.subsingleton

end Rank

end Cech

/-! ### The orbit spaces of a group under its subgroups -/

section OrbitQuotient

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]

/-- **Left and right orbit spaces of a group**: for `T ≤ N ≤ W` the orbit space of `W` under left
multiplication by the elements of `T`, considered as a subgroup of `N`, is homeomorphic to
`W/T`. -/
def orbitSubgroupOfHomeomorph {N T : Subgroup W} (hTN : T ≤ N) :
    orbitRel.Quotient (T.subgroupOf N) W ≃ₜ W ⧸ T where
  toFun := Quotient.lift (fun w : W => ((w⁻¹ : W) : W ⧸ T)) fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    refine QuotientGroup.eq.2 ?_
    have : ((t : N) : W) ∈ T := t.2
    simpa [Subgroup.smul_def, mul_inv_rev] using T.inv_mem this
  invFun := Quotient.lift (fun w : W => (Quotient.mk (orbitRel (T.subgroupOf N) W) w⁻¹))
    fun a b hab => by
      have hab : a⁻¹ * b ∈ T := QuotientGroup.leftRel_apply.1 hab
      refine Quotient.sound ⟨⟨⟨a⁻¹ * b, hTN hab⟩, hab⟩, ?_⟩
      change (a⁻¹ * b) * b⁻¹ = a⁻¹
      group
  left_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (inv_inv w)
  right_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (inv_inv w)
  continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_inv).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _

/-- The orbit space of `W` under left multiplication by `N` is homeomorphic to `W/N`. -/
def orbitSubgroupHomeomorph (N : Subgroup W) : orbitRel.Quotient N W ≃ₜ W ⧸ N where
  toFun := Quotient.lift (fun w : W => ((w⁻¹ : W) : W ⧸ N)) fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    refine QuotientGroup.eq.2 ?_
    simp [Subgroup.smul_def, mul_inv_rev]
  invFun := Quotient.lift (fun w : W => (Quotient.mk (orbitRel N W) w⁻¹))
    fun a b hab => by
      have hab : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
      refine Quotient.sound ⟨⟨a⁻¹ * b, hab⟩, ?_⟩
      change (a⁻¹ * b) * b⁻¹ = a⁻¹
      group
  left_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (inv_inv w)
  right_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (inv_inv w)
  continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_inv).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _

/-- **Orbit spaces of isomorphic groups**: an isomorphism `e : W ≃ K` of topological groups induces
a homeomorphism from the orbit space of `W` under `e⁻¹(N)` to that of `K` under `N`. -/
def orbitComapHomeomorph {K : Type v} [Group K] [TopologicalSpace K] (e : W ≃ₜ* K)
    (N : Subgroup K) :
    orbitRel.Quotient (N.comap e.toMulEquiv.toMonoidHom) W ≃ₜ orbitRel.Quotient N K where
  toFun := Quotient.lift (fun w : W => Quotient.mk (orbitRel N K) (e w)) fun a b hab => by
    obtain ⟨n, rfl⟩ := hab
    exact Quotient.sound ⟨⟨e n, n.2⟩, (map_mul e (n : W) b).symm⟩
  invFun := Quotient.lift (fun w : K =>
      Quotient.mk (orbitRel (N.comap e.toMulEquiv.toMonoidHom) W) (e.symm w)) fun a b hab => by
    obtain ⟨n, rfl⟩ := hab
    refine Quotient.sound ⟨⟨e.symm n, ?_⟩, (map_mul e.symm (n : K) b).symm⟩
    change e (e.symm n) ∈ N
    rw [e.apply_symm_apply]
    exact n.2
  left_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (e.symm_apply_apply w)
  right_inv q := by
    induction q using Quotient.inductionOn with | h w => ?_
    exact congrArg (Quotient.mk _) (e.apply_symm_apply w)
  continuous_toFun := (continuous_quotient_mk'.comp e.continuous).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp e.symm.continuous).quotient_lift _

/-- An isomorphism `e : W ≃ K` of topological groups restricts to an isomorphism `e⁻¹(T) ≃ T`. -/
def subgroupComapContinuousMulEquiv {K : Type v} [Group K] [TopologicalSpace K] (e : W ≃ₜ* K)
    (T : Subgroup K) : T.comap e.toMulEquiv.toMonoidHom ≃ₜ* T where
  toFun w := ⟨e w, w.2⟩
  invFun t := ⟨e.symm t, show e (e.symm t) ∈ T from (e.apply_symm_apply (t : K)).symm ▸ t.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul e (a : W) b)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

end OrbitQuotient

/-! ### The cohomology of `W/T` and `W/N(T)` -/

section Weyl

open Cech

variable {W : Type} [Group W] [TopologicalSpace W] [CompactSpace W] (p : ℕ) [Fact p.Prime]

/-- **The cohomology of a Euclidean neighbourhood retract with coefficients `𝔽_p`** has the
dimensions of the singular homology with the same coefficients. -/
theorem IsENR.finrank_cohomology_eq_singularHomology {X : Type} [TopologicalSpace X] (h : IsENR X)
    (n : ℕ) : finrank (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} (ZMod p)) n) =
      finrank (ZMod p) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod p))
        n).obj (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of X)) := by
  have := h.isIso_cechToSingular (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p)) n
  rw [(asIso (cechToSingular (TopCat.of X) (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p))
    n)).toLinearEquiv.finrank_eq]
  exact (finrank_singularCohomologyOf_eq (ZMod p) _ n).trans
    ((singularCohomologyDualEquiv (ZMod p) (TopCat.of X) n).finrank_eq.trans
      Subspace.dual_finrank_eq)

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) W] [LieGroup (𝓡 d) ∞ W]
  {T : Subgroup W}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

include d

/-- **The odd homology of `W/T` vanishes** over `𝔽_p`, for a maximal torus `T` of a compact Lie
group `W`. -/
theorem finrank_singularHomology_quotient_maximalTorus (hT : IsMaximalTorus T) {n : ℕ}
    (hn : Odd n) :
    finrank (ZMod p) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod p))
        n).obj (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (W ⧸ T))) = 0 := by
  have : T2Space W := (𝓡 d).t2Space_of_lieGroup ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 d) hT.isTorus.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := 𝓡 d) hT.isTorus.isClosed
  have : IsTopologicalGroup W := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have : IsClosed (T : Set W) := hT.isTorus.isClosed
  obtain ⟨f, hf, -, heven⟩ := exists_isMorse_quotient_maximalTorus (I := 𝓡 d) hT
  rw [hf.finrank_singularHomology_eq_of_forall_ne_add_one (ModuleCat.of (ZMod p) (ZMod p))
    (fun x hx y hy h => by
      have h₁ := heven x hx
      rw [h] at h₁
      exact Nat.not_even_iff_odd.2 (heven y hy).add_one h₁) n, criticalCount_def]
  have : {x ∈ criticalPoints 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) T) f |
      manifoldMorseIndex 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) T) f x = n} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h₁ := heven x hx.1
    rw [hx.2] at h₁
    exact Nat.not_even_iff_odd.2 hn h₁
  rw [this, encard_empty, ENat.toNat_zero, zero_mul]

/-- **The space `W/N(T)` has the cohomology of a point** with coefficients `𝔽_p`, if `p` does not
divide the order of the Weyl group `N(T)/T`: here `W/N(T)` is written as the orbit space of `W`
under left multiplication by `N(T)`, its cohomology vanishes in odd degrees, and its Euler
characteristic is `1`. -/
theorem quotient_normalizer_maximalTorus (hT : IsMaximalTorus T)
    (hp : ¬ p ∣ Nat.card T.normalizerQuotient) :
    CohomologyFG (orbitRel.Quotient (Subgroup.normalizer (T : Set W)) W) ∅ intCoeff.{0} ∧
      Cech.eulerChar (orbitRel.Quotient (Subgroup.normalizer (T : Set W)) W) ∅ = 1 ∧
      ∀ i, Odd i → Subsingleton
        (cohomology PUnit.{1} (orbitRel.Quotient (Subgroup.normalizer (T : Set W)) W) ∅
          (Smith.fieldCoeff.{0, 0} (ZMod p)) i) := by
  have hL := isFiniteDimRealLieGroup_of_lieGroup (𝓡 d) W
  have : T2Space W := (𝓡 d).t2Space_of_lieGroup ∞
  have : IsTopologicalGroup W := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hTc : IsClosed (T : Set W) := hT.isTorus.isClosed
  have hNc := isClosed_normalizer_of_isMaximalTorus (𝓡 d) hT
  let N : Subgroup W := Subgroup.normalizer (T : Set W)
  let T₀ : Subgroup N := T.subgroupOf N
  have hTN : T ≤ N := Subgroup.le_normalizer
  have : Finite (N ⧸ T₀) := hT.finite_normalizerQuotient (I := 𝓡 d)
  have : T₀.Normal := inferInstance
  have : T2Space (W ⧸ T) := inferInstance
  have : T2Space (W ⧸ N) := inferInstance
  let e₀ : orbitRel.Quotient T₀ W ≃ₜ W ⧸ T := orbitSubgroupOfHomeomorph hTN
  let e₁ : orbitRel.Quotient N W ≃ₜ W ⧸ N := orbitSubgroupHomeomorph N
  have : T2Space (orbitRel.Quotient T₀ W) := e₀.symm.t2Space
  have hE₀ : IsENR (W ⧸ T) := (isGENR_of_isPretransitive hL).isENR
  have hE₁ : IsENR (W ⧸ N) := (isGENR_of_isPretransitive hL).isENR
  have hE₀' : IsENR (orbitRel.Quotient T₀ W) := hE₀.of_homeomorph e₀.symm
  have hE₁' : IsENR (orbitRel.Quotient N W) := hE₁.of_homeomorph e₁.symm
  have hfr : ∀ i, finrank (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient T₀ W) ∅
      (Smith.fieldCoeff.{0, 0} (ZMod p)) i) = finrank (ZMod p)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod p))
          i).obj (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (W ⧸ T))) := fun i =>
    (cohomologyEquivOfHomeomorph e₀ preimage_empty (LinearEquiv.refl _ _) i).finrank_eq.trans
      (hE₀.finrank_cohomology_eq_singularHomology p i)
  have hχ₀ : Cech.eulerChar (orbitRel.Quotient T₀ W) ∅ = Nat.card (N ⧸ T₀) := by
    have := finiteCWType_quotient (𝓡 d) hTc
    rw [eulerChar_eq_mod p hE₀'.cohomologyFG]
    refine (finsum_congr fun i => ?_).trans
      ((TauCeti.eulerChar_eq_finsum_finrank_singularHomology (W ⧸ T) (ZMod p)).symm.trans
        (eulerChar_quotient_maximalTorus (𝓡 d) hT))
    rw [hfr]
  have hcard : (Nat.card (N ⧸ T₀) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine ⟨hE₁'.cohomologyFG, ?_, fun i hi => ?_⟩
  · have h := eulerChar_quotient_normal T₀ (V := W) (V₀ := ∅) isClosed_empty (fun n => by simp)
      (fun v _ n hn => by
        have : (n : W) * v = v := hn
        have : n = 1 := Subtype.ext (by simpa using this)
        rw [this]
        exact T₀.one_mem)
      (by rw [image_empty]; exact hE₀'.cohomologyFG) (by rw [image_empty]; exact hE₁'.cohomologyFG)
    rw [image_empty, image_empty, hχ₀] at h
    exact (mul_right_injective₀ hcard (by simpa using h)).symm
  · have h₀ : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient T₀ W) ∅
        (Smith.fieldCoeff.{0, 0} (ZMod p)) i) := by
      have := (gradedFG_cohomology_mod p hE₀'.cohomologyFG).1 i
      refine finrank_zero_iff (R := ZMod p).1 ?_
      rw [hfr, finrank_singularHomology_quotient_maximalTorus (d := d) p hT hi]
    have := Fintype.ofFinite (N ⧸ T₀)
    have hu : IsUnit (Fintype.card (N ⧸ T₀) : ZMod p) := by
      rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, Fintype.card_eq_nat_card]
      exact hp
    have hinj := injective_quotientProjCohomologyMap (G := N ⧸ T₀)
      (X := orbitRel.Quotient T₀ W) (A := ∅) (M := Smith.fieldCoeff.{0, 0} (ZMod p)) (n := i)
      (fun g => by simp) hu
    have h₁ := hinj.subsingleton
    have hq : quotientQuotientHomeomorph W T₀ ⁻¹' (∅ : Set (orbitRel.Quotient N W)) =
        Quotient.mk (orbitRel (N ⧸ T₀) (orbitRel.Quotient T₀ W)) '' ∅ := by
      rw [image_empty, preimage_empty]
    exact (cohomologyEquivOfHomeomorph (quotientQuotientHomeomorph W T₀) hq
      (LinearEquiv.refl _ _) i).symm.toEquiv.subsingleton

end Weyl

open Cech in
/-- **Tori with acyclic normalizer quotient**: a compact Lie group `W` contains closed subgroups
`T ≤ N`, `T` a torus and normal in `N` of finite index, such that for every prime `p` not dividing
the order of `N/T` every space homeomorphic to the orbit space `N\W` has the Čech cohomology of a
point with coefficients `𝔽_p`. One takes for `T` a maximal torus and for `N` its normalizer. -/
theorem exists_torus_isAcyclicFor {W : Type u} [Group W] [TopologicalSpace W] [CompactSpace W]
    (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) :
    ∃ (T N : Subgroup W) (k : ℕ), T ≤ N ∧ IsClosed (T : Set W) ∧ IsClosed (N : Set W) ∧
      Nonempty (T ≃ₜ* (Fin k → Circle)) ∧ (T.subgroupOf N).Normal ∧
      Finite (N ⧸ T.subgroupOf N) ∧ ∀ (p : ℕ) [Fact p.Prime],
        ¬ p ∣ Nat.card (N ⧸ T.subgroupOf N) → ∀ (F : Type v) [TopologicalSpace F],
          Nonempty (F ≃ₜ orbitRel.Quotient N W) →
            IsAcyclicFor (Smith.fieldCoeff.{0, v} (ZMod p)) F := by
  have := hW.isTopologicalGroup
  have := hW.t2Space
  obtain ⟨n, K, hK, ⟨e⟩⟩ := isFiniteDimRealLieGroup_iff_exists_orthogonal.1 hW
  have hKL : TopologicalGroup.IsFiniteDimRealLieGroup K := isFiniteDimRealLieGroup_of_isClosed hK
  have : CompactSpace K := e.toHomeomorph.compactSpace
  obtain ⟨_, d, cs, hL⟩ := hKL
  let _ := cs
  have : LieGroup (𝓡 d) ∞ K := hL
  have : T2Space K := (𝓡 d).t2Space_of_lieGroup ∞
  obtain ⟨T', hT'⟩ := exists_isMaximalTorus (𝓡 d) (G := K)
  let N' : Subgroup K := Subgroup.normalizer (T' : Set K)
  let f : W →* K := e.toMulEquiv.toMonoidHom
  have hf : Continuous f := e.continuous
  have hfs : Function.Surjective f := e.surjective
  have hTN : T'.comap f ≤ N'.comap f := Subgroup.comap_mono Subgroup.le_normalizer
  have hcard : Nat.card (N'.comap f ⧸ (T'.comap f).subgroupOf (N'.comap f)) =
      Nat.card T'.normalizerQuotient := by
    change (T'.comap f).relIndex (N'.comap f) = T'.relIndex N'
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hfs]
  have hfin : Finite T'.normalizerQuotient := hT'.finite_normalizerQuotient (I := 𝓡 d)
  obtain ⟨c⟩ := hT'.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  refine ⟨T'.comap f, N'.comap f, _, hTN, hT'.isTorus.isClosed.preimage hf,
    (isClosed_normalizer_of_isMaximalTorus (𝓡 d) hT').preimage hf,
    ⟨(subgroupComapContinuousMulEquiv e T').trans c⟩, ?_, ?_, ?_⟩
  · exact (Subgroup.normal_subgroupOf_iff_le_normalizer hTN).2 (Subgroup.le_normalizer_comap f)
  · refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    exact Nat.card_pos.ne'
  · rintro p _ hp F _ ⟨e'⟩
    have : Nonempty (orbitRel.Quotient N' K) := ⟨Quotient.mk _ 1⟩
    rw [hcard] at hp
    obtain ⟨h₁, h₂, h₃⟩ := quotient_normalizer_maximalTorus (d := d) p hT' hp
    exact IsAcyclicFor.of_homeomorph h₁ h₂ h₃ (e'.trans (orbitComapHomeomorph e N'))

end TopComb
