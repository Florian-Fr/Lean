module

public import TopComb.Cech.QuotientVanishing
public import TopComb.Cech.FloydEuler
public import TopComb.Cech.FinitisticOrbit
public import TopComb.Cech.SemifreeQuotient
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Integral Čech cohomology of orbit spaces of finite groups above a degree

Bredon, *Introduction to Compact Transformation Groups*, proofs of Proposition III.10.7 (p. 162)
and Theorem III.10.13 (p. 165). Let a finite group act on a paracompact Hausdorff finitistic space
`Y` and let `B ⊆ Y` be closed and invariant.

* **Coefficient sequences.** If `Ȟⁱ(Y, B; ℤ)` and `Ȟⁱ⁺¹(Y, B; ℤ)` vanish, so does
  `Ȟⁱ(Y, B; 𝔽_p)` (`Cech.subsingleton_modCohomology_of_int`); if `Ȟⁱ(Y, B; 𝔽_p) = 0`, then
  `Ȟⁱ(Y, B; ℤ)` is divisible by `p` (`Cech.exists_eq_prime_smul_of_subsingleton`); if
  `Ȟⁱ(Y, B; ℤ)` and `Ȟⁱ⁺¹(Y, B; ℤ)` are finitely generated, `Ȟⁱ(Y, B; 𝔽_p)` is finite
  (`Cech.finite_modCohomology_of_int`).
* **A group `K` of prime order `p`.** If `Ȟⁱ(Y, B; 𝔽_p) = 0` for `i > n`, then
  `Ȟⁱ(Y/K, B/K; 𝔽_p) = 0` for `i > n` (`Cech.subsingleton_quotient_modCohomology_of_finitistic`:
  by Theorem III.7.9, its proof and the sequence of the triple `(Y/K, B/K ∪ Y^K/K, B/K)`). If
  `Ȟⁱ(Y, B; ℤ) = 0` for `i > n`, then `Ȟⁱ(Y/K, B/K; ℤ) = 0` for `i > n`
  (`Cech.subsingleton_quotient_intCohomology_of_card_eq_prime`): it is divisible by `p`, and the
  transfer shows it to be killed by `p`. If moreover every `Ȟⁱ(Y, B; ℤ)` is finitely generated,
  so is every `Ȟⁱ(Y/K, B/K; ℤ)` (`Cech.finite_quotient_intCohomology_of_card_eq_prime`): `p Ȟⁱ`
  lies in the image of the transfer, and the `p`-torsion is the image of the Bockstein map of
  `Ȟⁱ⁻¹(Y/K, B/K; ℤ_p)`, finite by Theorem III.7.10.
* **Finite commutative groups** (`Cech.quotient_induction`): a property of pairs that is invariant
  under homeomorphisms and passes to the orbit spaces of groups of prime order passes to the
  orbit spaces of finite commutative groups, through `Y/G ≅ (Y/Z)/(G/Z)` for `Z` of prime order
  (`Cech.quotOrbitHomeomorph`). Hence `Cech.subsingleton_quotient_intCohomology_of_finitistic`
  and `Cech.finite_quotient_intCohomology_of_finitistic`.

Integral coefficients are `Cech.intCoeff`, `ℤ_p` is `Cech.modCoeff p`, and `𝔽_p` is
`Smith.fieldCoeff (ZMod p)`; finite generation is `Module.Finite ℤ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise CategoryTheory

universe u v

namespace TopComb.Cech

section Coefficients

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y} (p : ℕ) [Fact p.Prime]

/-- **Mod `p` vanishing from integral vanishing**: if `Ȟⁱ(Y, B; ℤ) = 0` and
`Ȟⁱ⁺¹(Y, B; ℤ) = 0`, then `Ȟⁱ(Y, B; 𝔽_p) = 0`, by the coefficient sequence. -/
theorem subsingleton_modCohomology_of_int (i : ℕ)
    (h₀ : Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i))
    (h₁ : Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} (i + 1))) :
    Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have : Subsingleton (cohomology PUnit.{1} Y B (modCoeff.{u} p) i) := by
    refine ⟨fun x y => ?_⟩
    suffices h : ∀ z : cohomology PUnit.{1} Y B (modCoeff.{u} p) i, z = 0 by rw [h x, h y]
    intro z
    obtain ⟨w, hw⟩ := (exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p .rel B i
      z).mp (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact (modCohomologyIso (G := PUnit.{1}) p .rel B i).toLinearEquiv.toEquiv.subsingleton

/-- **Divisibility from mod `p` vanishing**: if `Ȟⁱ(Y, B; 𝔽_p) = 0`, every class of
`Ȟⁱ(Y, B; ℤ)` is divisible by `p`, by the coefficient sequence. -/
theorem exists_eq_prime_smul_of_subsingleton (i : ℕ)
    (h : Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i))
    (z : cohomology PUnit.{1} Y B intCoeff.{u} i) : ∃ w, z = p • w := by
  have : Subsingleton ((Smith.restrictModP p).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i)) := h
  have : Subsingleton (cohomology PUnit.{1} Y B (modCoeff.{u} p) i) :=
    (modCohomologyIso (G := PUnit.{1}) p .rel B i).toLinearEquiv.toEquiv.symm.subsingleton
  obtain ⟨w, hw⟩ := (exact_coefficientMap_mul_reduction (G := PUnit.{1}) p .rel B i z).mp
    (Subsingleton.elim _ _)
  exact ⟨w, by rw [← hw, coefficientMap_mul_apply]⟩

/-- **A finitely generated abelian group killed by `p` is finite.** -/
theorem finite_of_moduleFinite_of_nsmul_eq_zero {W : Type*} [AddCommGroup W] [Module ℤ W]
    [Module.Finite ℤ W] (h : ∀ x : W, p • x = 0) : Finite W :=
  Module.finite_of_fg_torsion W fun x =>
    ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2
      (Fact.out : p.Prime).ne_zero)⟩, (Nat.cast_smul_eq_nsmul ℤ p x).trans (h x)⟩

/-- **`p` kills the groups with coefficients `ℤ_p`.** -/
theorem nsmul_eq_zero_modCoeff (i : ℕ) (x : cohomology PUnit.{1} Y B (modCoeff.{u} p) i) :
    p • x = 0 := by
  let e := (modCohomologyIso (G := PUnit.{1}) p .rel B i).toLinearEquiv.toAddEquiv
  obtain ⟨v, rfl⟩ := e.surjective x
  have hv : (p • v : cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  rw [← map_nsmul e p v]
  change e (p • v : cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) = 0
  rw [hv]
  exact map_zero e

/-- **Finiteness with coefficients `𝔽_p` and `ℤ_p`**: `Ȟⁱ(Y, B; 𝔽_p)` is finite exactly when
`Ȟⁱ(Y, B; ℤ_p)` is a finitely generated abelian group. -/
theorem finite_fieldCoeff_iff (i : ℕ) :
    Finite (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) ↔
      Module.Finite ℤ (cohomology PUnit.{1} Y B (modCoeff.{u} p) i) := by
  let e := (modCohomologyIso (G := PUnit.{1}) p .rel B i).toLinearEquiv.toEquiv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Finite ((Smith.restrictModP p).obj
        (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i)) := h
    have : Finite (cohomology PUnit.{1} Y B (modCoeff.{u} p) i) := Finite.of_equiv _ e
    infer_instance
  · have := finite_of_moduleFinite_of_nsmul_eq_zero p (nsmul_eq_zero_modCoeff (Y := Y) (B := B) p i)
    exact Finite.of_equiv _ e.symm

/-- **Ranks and finiteness**: a vector space over `𝔽_p` is finite exactly when its rank is
finite. -/
theorem finite_iff_rankENat_lt_top {V : Type*} [AddCommGroup V] [Module (ZMod p) V] :
    Finite V ↔ rankENat (ZMod p) V < ⊤ := by
  rw [Cardinal.toENat_lt_top, Module.rank_lt_aleph0_iff]
  exact ⟨fun _ => inferInstance, fun _ => Module.finite_of_finite (ZMod p)⟩

/-- **Finite generation passes to the mod `p` groups**: if `Ȟⁱ(Y, B; ℤ)` and `Ȟⁱ⁺¹(Y, B; ℤ)`
are finitely generated, then `Ȟⁱ(Y, B; 𝔽_p)` is finite, by the coefficient sequence. -/
theorem finite_modCohomology_of_int (i : ℕ)
    (h₀ : Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} i))
    (h₁ : Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} (i + 1))) :
    Finite (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  rw [finite_fieldCoeff_iff]
  have hex := exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p .rel B i
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (bockstein p .rel B i).hom
    (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, hex.linearMap_ker_eq, ← Submodule.map_top]
  exact Module.Finite.fg_top.map _

end Coefficients

section PrimeOrder

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime] (hK : Nat.card K = p)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction K Y]
  [ContinuousConstSMul K Y] (hY : Finitistic Y) {B : Set Y} (hBc : IsClosed B)
  (hB : ∀ g : K, g • B ⊆ B)

include hK hY hBc hB in
/-- **Mod `p` vanishing above a degree passes to `Y/K`** (Bredon, proof of Proposition III.10.7,
p. 162, "by 7.9 and the exact sequence of the triple `(X/K, A/K ∪ X^K/K, A/K)`"): for `K` of
prime order `p` acting on a paracompact Hausdorff finitistic `Y` and `B` closed and invariant, if
`Ȟⁱ(Y, B; 𝔽_p) = 0` for `i > n`, then `Ȟⁱ(Y/K, B/K; 𝔽_p) = 0` for `i > n`. -/
theorem subsingleton_quotient_modCohomology_of_finitistic {n : ℕ}
    (h : ∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have := isCyclic_of_prime_card hK
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  intro i hi
  have hN : ∀ m, n + 1 ≤ m →
      Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) m) :=
    fun m hm => h m (by omega)
  have hσ := subsingleton_smithCohomology_of_finitistic hB .rel _ hK hg hY hN
    (Smith.one_le_prime_sub_one p) le_rfl (n := i) (by omega)
  have : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' (B ∪ fixedPoints K Y))
        (Smith.fieldCoeff.{0, u} (ZMod p)) i) :=
    (smithSigmaOrbitCohomologyIso hB _ hK hg i).toLinearEquiv.symm.toEquiv.subsingleton
  have := subsingleton_fixedPointsCohomology_of_finitistic hB _ hK hg hY hBc hN (n := i)
    (by omega)
  have hx : ∀ z : cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) (Smith.fieldCoeff.{0, u} (ZMod p)) i, z = 0 := fun z => by
    obtain ⟨w, hw⟩ := (exact_orbitTripleProjection_restriction hB _ hBc i z).mp
      (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

include hK hY hBc hB in
/-- **Integral vanishing above a degree passes to `Y/K`** (Bredon, proof of Proposition
III.10.7, p. 162): for `K` of prime order `p` acting on a paracompact Hausdorff finitistic `Y`
and `B` closed and invariant, if `Ȟⁱ(Y, B; ℤ) = 0` for `i > n`, then `Ȟⁱ(Y/K, B/K; ℤ) = 0` for
`i > n`: the mod `p` groups of `(Y/K, B/K)` vanish above `n`, so `Ȟⁱ(Y/K, B/K; ℤ)` is divisible
by `p`, and `p = μ^* π^*` kills it since `Ȟⁱ(Y, B; ℤ) = 0`. -/
theorem subsingleton_quotient_intCohomology_of_card_eq_prime {n : ℕ}
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) intCoeff.{u} i) := by
  have hmod := subsingleton_quotient_modCohomology_of_finitistic hK hY hBc hB (n := n)
    fun i hi => subsingleton_modCohomology_of_int p i (h i hi) (h (i + 1) (by omega))
  intro i hi
  let := Fintype.ofFinite K
  have hcard : Fintype.card K = p := Fintype.card_eq_nat_card.trans hK
  have := h i hi
  have hx : ∀ z : cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) intCoeff.{u} i, z = 0 := fun z => by
    obtain ⟨w, rfl⟩ := exists_eq_prime_smul_of_subsingleton p i (hmod i hi) z
    have e := congrArg (fun φ => φ.hom w)
      (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hB)
    rw [← hcard]
    refine e.symm.trans ?_
    change (transferCohomology intCoeff.{u} i hB).hom
      ((quotientProjCohomologyMap K B intCoeff.{u} i).hom w) = 0
    rw [Subsingleton.elim ((quotientProjCohomologyMap K B intCoeff.{u} i).hom w) 0, map_zero]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

include hK hY hBc hB in
/-- **Finite generation passes to `Y/K`** (Bredon, proof of Theorem III.10.13, p. 165): for `K`
of prime order `p` acting on a paracompact Hausdorff finitistic `Y` and `B` closed and invariant,
if every `Ȟⁱ(Y, B; ℤ)` is finitely generated and `Ȟⁱ(Y, B; ℤ) = 0` for `i > n`, then every
`Ȟⁱ(Y/K, B/K; ℤ)` is finitely generated: `p Ȟⁱ(Y/K, B/K; ℤ)` lies in the image of the transfer
`μ^* : Ȟⁱ(Y, B; ℤ) → Ȟⁱ(Y/K, B/K; ℤ)`, and the kernel of multiplication by `p` is the image of
the Bockstein map of `Ȟⁱ⁻¹(Y/K, B/K; ℤ_p)`, finite by Theorem III.7.10. -/
theorem finite_quotient_intCohomology_of_card_eq_prime {n : ℕ}
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} i))
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i)) (i : ℕ) :
    Module.Finite ℤ (cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) intCoeff.{u} i) := by
  have := isCyclic_of_prime_card hK
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  let := Fintype.ofFinite K
  have hcard : Fintype.card K = p := Fintype.card_eq_nat_card.trans hK
  -- the mod `p` groups of `(Y, B)` have finite total rank
  have hfin : ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
    · refine ENat.sum_lt_top.2 fun j _ => ?_
      exact (finite_iff_rankENat_lt_top p).1
        (finite_modCohomology_of_int p j (hfg j) (hfg (j + 1)))
    · have := subsingleton_modCohomology_of_int p j
        (h j (by simpa using hj)) (h (j + 1) (by simp at hj; omega))
      exact rankENat_eq_zero
  -- hence so do those of `(Y/K, B/K)`, by Theorem III.7.10
  have hq := (floyd_euler hB _ hBc hK hg hY hfin).2.1
  have hmodfin : ∀ j, Module.Finite ℤ (cohomology PUnit.{1} (orbitRel.Quotient K Y)
      (Quotient.mk (orbitRel K Y) '' B) (modCoeff.{u} p) j) := fun j =>
    (finite_fieldCoeff_iff p j).1 ((finite_iff_rankENat_lt_top p).2
      (lt_of_le_of_lt (le_tsum (fun j => rankENat (ZMod p) (cohomology PUnit.{1}
        (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B)
          (Smith.fieldCoeff.{0, u} (ZMod p)) j)) j) hq))
  -- the kernel and the image of multiplication by `p`
  let f := (coefficientMap (G := PUnit.{1}) .rel (Quotient.mk (orbitRel K Y) '' B)
    (p • 𝟙 intCoeff.{u}) i).hom
  let μ := (transferCohomology intCoeff.{u} i hB).hom
  have hfz : ∀ z, f z = μ ((quotientProjCohomologyMap K B intCoeff.{u} i).hom z) := fun z => by
    have e := congrArg (fun φ => φ.hom z)
      (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hB)
    refine (coefficientMap_mul_apply p .rel _ i z).trans ?_
    rw [← hcard]
    exact e.symm
  have hrange : Submodule.map f ⊤ ≤ LinearMap.range μ := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, (hfz z).symm⟩
  have := hfg i
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f
    (Submodule.FG.of_le_of_isNoetherian hrange) ?_⟩
  rw [top_inf_eq]
  rcases i with _ | m
  · have hinj := injective_coefficientMap_mul_zero (G := PUnit.{1}) p .rel
      (Quotient.mk (orbitRel K Y) '' B)
    rw [show LinearMap.ker f = ⊥ from LinearMap.ker_eq_bot.2 hinj]
    exact Submodule.fg_bot
  · rw [(exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p .rel _ m).linearMap_ker_eq,
      ← Submodule.map_top]
    have := hmodfin m
    exact Module.Finite.fg_top.map _

end PrimeOrder

section FiniteGroup

variable {G : Type v} [Group G] {Y : Type u} [MulAction G Y]

/-- **The orbit space of the trivial group**: for a subsingleton group, the orbit map is a
homeomorphism. -/
def orbitMkHomeomorphOfSubsingleton [TopologicalSpace Y] [Subsingleton G] :
    Y ≃ₜ orbitRel.Quotient G Y where
  toFun := orbitMk G Y
  invFun := Quotient.lift id fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    rw [Subsingleton.elim g 1, one_smul]
  left_inv _ := rfl
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h y => rfl
  continuous_toFun := (orbitMk G Y).continuous
  continuous_invFun := continuous_id.quotient_lift _

/-- **`G/Z` acts by homeomorphisms on `Y/Z`**, for `G` commutative acting by homeomorphisms. -/
theorem continuousConstSMul_quotient {G : Type v} [CommGroup G] [MulAction G Y]
    [TopologicalSpace Y] [ContinuousConstSMul G Y] (Z : Subgroup G) :
    ContinuousConstSMul (G ⧸ Z) (orbitRel.Quotient Z Y) := by
  refine ⟨fun a => ?_⟩
  induction a using QuotientGroup.induction_on with
  | H g =>
    refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
    exact (orbitMk Z Y).continuous.comp (continuous_const_smul g)

/-- **`(Y/Z)/(G/Z) ≃ₜ Y/G` carries `(B/Z)/(G/Z)` to `B/G`**, for `B` invariant. -/
theorem preimage_quotOrbitHomeomorph_image {G : Type v} [CommGroup G] [MulAction G Y]
    [TopologicalSpace Y] (Z : Subgroup G) {B : Set Y} (hB : ∀ g : G, g • B ⊆ B) :
    quotOrbitHomeomorph Z ⁻¹' (Quotient.mk (orbitRel G Y) '' B) =
      Quotient.mk (orbitRel (G ⧸ Z) (orbitRel.Quotient Z Y))
        '' (Quotient.mk (orbitRel Z Y) '' B) := by
  ext q
  induction q using Quotient.inductionOn with
  | h ξ =>
    induction ξ using Quotient.inductionOn with
    | h y =>
      rw [mem_preimage]
      refine (mk_mem_image_mk_iff hB).trans ?_
      refine (mk_mem_image_mk_iff (G := Z) fun g => hB g).symm.trans ?_
      exact (mk_mem_image_mk_iff (smul_image_mk_subset Z hB)).symm

/-- **From groups of prime order to finite commutative groups** (Bredon, proof of Proposition
III.10.7, p. 162, "by an induction, we may assume that `K` is cyclic of prime order"): let `P` be
a property of pairs `(Y, B)` invariant under homeomorphisms, which passes from `(Y, B)` to
`(Y/K, B/K)` for every group `K` of prime order acting on a paracompact Hausdorff finitistic `Y`
with `B` closed and invariant. Then it passes from `(Y, B)` to `(Y/G, B/G)` for every finite
commutative group `G`, through `Y/G ≅ (Y/Z)/(G/Z)` for a subgroup `Z` of prime order. -/
theorem quotient_induction (P : ∀ (Y : Type u) [TopologicalSpace Y], Set Y → Prop)
    (hhomeo : ∀ (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
      (B : Set Y) (C : Set Z), e ⁻¹' C = B → P Y B → P Z C)
    (hprime : ∀ (K : Type v) [Group K] [Finite K] (p : ℕ) [Fact p.Prime], Nat.card K = p →
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction K Y]
        [ContinuousConstSMul K Y], Finitistic Y → ∀ B : Set Y, IsClosed B →
          (∀ g : K, g • B ⊆ B) → P Y B →
            P (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B))
    (G : Type v) [CommGroup G] [Finite G] (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (hY : Finitistic Y)
    (B : Set Y) (hBc : IsClosed B) (hB : ∀ g : G, g • B ⊆ B) (hP : P Y B) :
    P (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) := by
  suffices key : ∀ m (G : Type v) [CommGroup G] [Finite G], Nat.card G = m →
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y]
        [ContinuousConstSMul G Y], Finitistic Y → ∀ B : Set Y, IsClosed B →
          (∀ g : G, g • B ⊆ B) → P Y B →
            P (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) from
    key _ G rfl Y hY B hBc hB hP
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm Y _ _ _ _ _ hY B hBc hB hP
  by_cases h1 : m ≤ 1
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.1 (hm ▸ h1)
    refine hhomeo Y _ orbitMkHomeomorphOfSubsingleton B _ ?_ hP
    ext y
    exact mk_mem_image_mk_iff hB
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hm ▸ hpm)
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup G, Nat.card Z = p :=
    ⟨Subgroup.zpowers g, (Nat.card_zpowers g).trans hg⟩
  have hY' := finitistic_orbitRel_quotient (G := Z) hY
  have i₁ := t2Space_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₂ := paracompactSpace_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₃ := continuousConstSMul_quotient (Y := Y) Z
  have hPZ := hprime Z p hZ Y hY B hBc (fun z => hB z) hP
  have hcard : Nat.card (G ⧸ Z) < m := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hZ, hm] at hmul
    have := hp.two_le
    nlinarith
  have hQ := @ih _ hcard (G ⧸ Z) _ _ rfl (orbitRel.Quotient Z Y) _ _ _ _ i₃ hY'
    (Quotient.mk (orbitRel Z Y) '' B) (isClosed_image_mk hBc fun z => hB z)
    (smul_image_mk_subset Z hB) hPZ
  exact hhomeo _ _ (quotOrbitHomeomorph Z) _ _ (preimage_quotOrbitHomeomorph_image Z hB) hQ

variable {G : Type v} [CommGroup G] [Finite G] [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (hY : Finitistic Y) {B : Set Y}
  (hBc : IsClosed B) (hB : ∀ g : G, g • B ⊆ B)

include hY hBc hB in
/-- **Integral vanishing above a degree passes to orbit spaces of finite commutative groups**
(Bredon, proof of Proposition III.10.7, p. 162): for a finite commutative group `G` acting on a
paracompact Hausdorff finitistic `Y` and `B` closed and invariant, if `Ȟⁱ(Y, B; ℤ) = 0` for
`i > n`, then `Ȟⁱ(Y/G, B/G; ℤ) = 0` for `i > n`. -/
theorem subsingleton_quotient_intCohomology_of_finitistic {n : ℕ}
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G Y)
      (Quotient.mk (orbitRel G Y) '' B) intCoeff.{u} i) :=
  quotient_induction (fun Y _ B => ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B
      intCoeff.{u} i))
    (fun _ _ _ _ e _ _ hBC hP i hi => subsingleton_cohomology_of_homeomorph e hBC (hP i hi))
    (fun _ _ _ _ _ hK _ _ _ _ _ _ hY _ hBc hB hP =>
      subsingleton_quotient_intCohomology_of_card_eq_prime hK hY hBc hB hP)
    G Y hY B hBc hB h

include hY hBc hB in
/-- **Finite generation passes to orbit spaces of finite commutative groups** (Bredon, proof of
Theorem III.10.13, p. 165): for a finite commutative group `G` acting on a paracompact Hausdorff
finitistic `Y` and `B` closed and invariant, if every `Ȟⁱ(Y, B; ℤ)` is finitely generated and
`Ȟⁱ(Y, B; ℤ) = 0` for `i > n`, then every `Ȟⁱ(Y/G, B/G; ℤ)` is finitely generated. -/
theorem finite_quotient_intCohomology_of_finitistic {n : ℕ}
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} i))
    (h : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i)) (i : ℕ) :
    Module.Finite ℤ (cohomology PUnit.{1} (orbitRel.Quotient G Y)
      (Quotient.mk (orbitRel G Y) '' B) intCoeff.{u} i) :=
  (quotient_induction (fun Y _ B =>
      (∀ i, Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} i)) ∧
        ∀ i, n < i → Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} i))
    (fun _ _ _ _ e _ _ hBC hP => ⟨fun i =>
      have := hP.1 i
      Module.Finite.equiv (cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e hBC).toLinearEquiv.symm,
      fun i hi => subsingleton_cohomology_of_homeomorph e hBC (hP.2 i hi)⟩)
    (fun _ _ _ _ _ hK _ _ _ _ _ _ hY _ hBc hB hP =>
      ⟨finite_quotient_intCohomology_of_card_eq_prime hK hY hBc hB hP.1 hP.2,
        subsingleton_quotient_intCohomology_of_card_eq_prime hK hY hBc hB hP.2⟩)
    G Y hY B hBc hB ⟨hfg, h⟩).1 i

end FiniteGroup

end TopComb.Cech
