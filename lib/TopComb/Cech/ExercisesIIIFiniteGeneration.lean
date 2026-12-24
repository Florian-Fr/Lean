module

public import TopComb.Cech.ExercisesIIITopVanishing
public import TopComb.Cech.FloydEuler
public import TopComb.Cech.GradedFinite
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finite generation of the Čech cohomology of orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.1 (p. 166), in cohomology
for finitistic spaces: a finite group `G` acts on a finitistic space `X` (paracompact Hausdorff),
`A ⊆ X` is closed and invariant, and `Ȟ*(X, A; ℤ)` is finitely generated (each `Ȟⁱ(X, A; ℤ)` is
finitely generated and they vanish in large degrees, `Cech.IsFGCohomology`); then
`Ȟ*(X/G, A/G; ℤ)` is finitely generated (`Cech.isFGCohomology_quotient`).

* The mod `q` cohomology `Ȟ*(X, A; 𝔽_q)` has finite total rank for every prime `q`, by the
  coefficient sequences (`Cech.tsum_rankENat_lt_top_of_isFGCohomology`).
* For a group of prime order `p`, `Ȟ*(X*, A*; 𝔽_p)` has finite total rank by Theorem III.7.10; for
  `p`-groups by induction on the order; for finite groups through a Sylow `p`-subgroup and the
  subgroup transfer (`Cech.tsum_rankENat_quotient_lt_top`).
* The `q`-torsion of `Ȟⁱ(X*, A*; ℤ)` is the image of the Bockstein map of `Ȟⁱ⁻¹(X*, A*; ℤ_q)`, a
  finite group; and `|G| Ȟⁱ(X*, A*; ℤ)` lies in the image of the transfer `μ^*`, since
  `μ^* π^* = |G|`. An abelian group `B` with finitely generated `q`-torsion for all primes `q`
  and with `N B` finitely generated, `N ≠ 0`, is finitely generated
  (`Cech.module_finite_of_fg_ker_smul`).
* `Ȟⁱ(X*, A*; ℤ) = 0` for `i` large by Exercise III.9
  (`Cech.subsingleton_quotient_cohomology_int_gt`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

section Algebra

variable {B : Type*} [AddCommGroup B] [Module ℤ B]

/-- **Finite generation from torsion and multiples**: if `N ≠ 0`, the `q`-torsion
`ker (q • ·)` of `B` is finitely generated for every prime `q`, and `N B` lies in a finitely
generated subgroup, then `B` is finitely generated. -/
theorem module_finite_of_fg_ker_smul {N : ℕ} (hN : N ≠ 0)
    (hq : ∀ q : ℕ, q.Prime → (LinearMap.ker (LinearMap.lsmul ℤ B (q : ℤ))).FG)
    {S : Submodule ℤ B} (hS : S.FG) (hNS : ∀ z : B, N • z ∈ S) : Module.Finite ℤ B := by
  obtain rfl : ‹Module ℤ B› = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hker : ∀ {N : ℕ}, N ≠ 0 → (LinearMap.ker (LinearMap.lsmul ℤ B (N : ℤ))).FG := by
    intro N hN
    induction N using induction_on_primes with
    | zero => exact absurd rfl hN
    | one =>
      have : LinearMap.ker (LinearMap.lsmul ℤ B ((1 : ℕ) : ℤ)) = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        simpa using hz
      rw [this]
      exact Submodule.fg_bot
    | prime_mul q a hqp ih =>
      refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.lsmul ℤ B (a : ℤ)) ?_ ?_
      · refine Submodule.FG.of_le (hq q hqp) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz' := LinearMap.mem_ker.mp hz
        refine LinearMap.mem_ker.mpr ?_
        rw [LinearMap.lsmul_apply] at hz'
        rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, smul_smul, ← Nat.cast_mul]
        exact hz'
      · refine Submodule.FG.of_le (ih (right_ne_zero_of_mul hN)) inf_le_right
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.lsmul ℤ B (N : ℤ)) ?_ ?_⟩
  · refine Submodule.FG.of_le hS ?_
    rintro _ ⟨z, -, rfl⟩
    rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul]
    exact hNS z
  · rw [top_inf_eq]
    exact hker hN

/-- **Finite subgroups are finitely generated**. -/
theorem fg_of_finite {S : Submodule ℤ B} [Finite S] : S.FG :=
  (Module.Finite.iff_fg (R := ℤ) (N := S)).mp inferInstance

end Algebra

section Definition

/-- **Finitely generated integral Čech cohomology**: `Ȟ*(X, A; ℤ) = ⊕ᵢ Ȟⁱ(X, A; ℤ)` is finitely
generated, that is, every `Ȟⁱ(X, A; ℤ)` is finitely generated and `Ȟⁱ(X, A; ℤ) = 0` for all
large `i`. -/
def IsFGCohomology (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  (∀ i, Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i)) ∧
    ∃ n, ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)

end Definition

section ModRank

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y} (q : ℕ) [Fact q.Prime]

/-- **The `q`-torsion of `Ȟᵏ⁺¹(Y, B; ℤ)`** is the image of the Bockstein map of
`Ȟᵏ(Y, B; ℤ_q)`. -/
theorem ker_lsmul_eq_range_bockstein (k : ℕ) :
    LinearMap.ker (LinearMap.lsmul ℤ (cohomology PUnit.{1} Y B intCoeff.{u} (k + 1)) (q : ℤ)) =
      LinearMap.range (bockstein q .rel B k).hom := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul,
    ← coefficientMap_mul_apply q .rel B (k + 1) z]
  exact exact_bockstein_coefficientMap_mul q .rel B k z

/-- **Finitely generated integral cohomology in degrees `k`, `k + 1`** makes `Ȟᵏ(Y, B; 𝔽_q)`
finite-dimensional, by the coefficient sequence. -/
theorem rankENat_cohomology_lt_top_of_finite (k : ℕ)
    [Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} k)]
    [Module.Finite ℤ (cohomology PUnit.{1} Y B intCoeff.{u} (k + 1))] :
    rankENat (ZMod q) (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) < ⊤ := by
  have : Module.Finite ℤ (cohomology PUnit.{1} Y B (modCoeff.{u} q) k) :=
    module_finite_of_exact (exact_coefficientMap_reduction_bockstein q .rel B k)
  have : Module.Finite ℤ ((Smith.restrictModP q).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k)) :=
    Module.Finite.equiv (modCohomologyIso q .rel B k).toLinearEquiv.symm
  have hfin : Finite ((Smith.restrictModP q).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k)) := by
    refine Module.finite_of_fg_torsion _ fun x => ⟨⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast (Fact.out : q.Prime).ne_zero)⟩, ?_⟩
    change ((q : ℤ) : ZMod q) • x = 0
    rw [Int.cast_natCast, ZMod.natCast_self, zero_smul]
  have : Finite (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) := hfin
  rw [rankENat_eq_finrank]
  exact ENat.natCast_lt_top _

/-- **Finite mod `q` total rank** (Bredon, Exercise III.1): if `Ȟ*(Y, B; ℤ)` is finitely
generated, then `Ȟ*(Y, B; 𝔽_q)` has finite total rank. -/
theorem tsum_rankENat_lt_top_of_isFGCohomology (h : IsFGCohomology Y B) :
    ∑' j, rankENat (ZMod q) (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) j) <
      ⊤ := by
  obtain ⟨hf, n, hn⟩ := h
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
  · refine (ENat.sum_lt_top).mpr fun j _ => ?_
    exact rankENat_cohomology_lt_top_of_finite q j
  · rw [Finset.mem_range, not_lt] at hj
    have := subsingleton_cohomology_mod_of_int q j (hn j (by omega)) (hn (j + 1) (by omega))
    exact rankENat_eq_zero

/-- **Finite `q`-torsion**: if `Ȟᵏ(Y, B; 𝔽_q)` is finite-dimensional, the `q`-torsion of
`Ȟᵏ⁺¹(Y, B; ℤ)` is finite. -/
theorem fg_ker_lsmul_of_rankENat_lt_top (k : ℕ)
    (h : rankENat (ZMod q) (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) < ⊤) :
    (LinearMap.ker (LinearMap.lsmul ℤ (cohomology PUnit.{1} Y B intCoeff.{u} (k + 1))
      (q : ℤ))).FG := by
  have := finiteDimensional_of_rankENat_lt_top h
  have : Finite (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) :=
    Module.finite_of_finite (ZMod q)
  have : Finite ((Smith.restrictModP q).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k)) := this
  have : Finite (cohomology PUnit.{1} Y B (modCoeff.{u} q) k) :=
    Finite.of_equiv _ (modCohomologyIso (G := PUnit.{1}) q .rel B k).toLinearEquiv.toEquiv
  have : Finite (LinearMap.range (bockstein (G := PUnit.{1}) q .rel B k).hom) :=
    (Set.finite_range _).to_subtype
  rw [ker_lsmul_eq_range_bockstein]
  exact fg_of_finite

/-- **No `q`-torsion in degree zero**. -/
theorem ker_lsmul_zero_eq_bot :
    LinearMap.ker (LinearMap.lsmul ℤ (cohomology PUnit.{1} Y B intCoeff.{u} 0) (q : ℤ)) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul,
    ← coefficientMap_mul_apply q .rel B 0 z] at hz
  exact injective_coefficientMap_mul_zero q .rel B (hz.trans (map_zero _).symm)

end ModRank

section Homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : ℕ} [Fact p.Prime]
  {M : ModuleCat.{u} (ZMod p)}

/-- **Ranks along homeomorphisms**. -/
theorem rankENat_cohomology_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : e ⁻¹' B = A) (n : ℕ) :
    rankENat (ZMod p) (cohomology PUnit.{1} Y B M n) =
      rankENat (ZMod p) (cohomology PUnit.{1} X A M n) :=
  rankENat_congr (cohomologyIsoOfHomeomorph .rel M n e hAB).toLinearEquiv

end Homeomorph

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- **Finite total rank passes to the orbit space, `p`-groups of order `m`** (Bredon, Exercise
III.1), by induction on `m` with Theorem III.7.10 for a normal subgroup of order `p`. -/
theorem tsum_rankENat_quotient_lt_top_of_card (m : ℕ) :
    ∀ {P : Type v} [Group P] [Finite P], Nat.card P = m → IsPGroup p P →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction P X]
      [ContinuousConstSMul P X] {A : Set X}, Finitistic X → IsClosed A →
      (∀ g : P, g • A ⊆ A) → ∀ (M : ModuleCat.{u} (ZMod p)),
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) < ⊤ →
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient P X)
        (Quotient.mk (orbitRel P X) '' A) M j) < ⊤ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P _ _ hm hP X _ _ _ _ _ A hX hAc hA M hfin
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · have hAB : quotientHomeomorphOfSubsingleton P X ⁻¹' (Quotient.mk (orbitRel P X) '' A) = A :=
      Set.ext fun x => mk_mem_image_mk_iff hA
    rw [tsum_congr fun j => rankENat_cohomology_of_homeomorph (M := M)
      (quotientHomeomorphOfSubsingleton P X) hAB j]
    exact hfin
  obtain ⟨Z, hZn, hZp⟩ := Smith.exists_normal_subgroup_card_eq_prime hP
  have : Fact (Nat.card Z).Prime := hZp ▸ inferInstance
  obtain ⟨z₀, hz₀⟩ := (isCyclic_of_prime_card (p := Nat.card Z) rfl).exists_generator
  have hZ := (floyd_euler (G := Z) (fun z => hA z) M hAc hZp hz₀ hX hfin).2.1
  have : T2Space (orbitRel.Quotient Z X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient Z X) := paracompactSpace_orbitRel_quotient_of_finite
  have hGZ := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime Z hZp) rfl (hP.to_quotient Z)
    (finitistic_orbitRel_quotient hX) (isClosed_image_mk (G := Z) hAc fun z => hA z)
    (smul_image_mk_subset Z hA) M hZ
  have hAB : quotientQuotientHomeomorph X Z ⁻¹' (Quotient.mk (orbitRel P X) '' A) =
      Quotient.mk _ '' (Quotient.mk (orbitRel Z X) '' A) := by
    ext u
    induction u using Quotient.inductionOn' with | h u =>
    induction u using Quotient.inductionOn' with | h x =>
    exact (mk_mem_image_mk_iff hA).trans ((mk_mem_image_mk_iff (G := Z) fun z => hA z).symm.trans
      (mk_mem_image_mk_iff (smul_image_mk_subset Z hA)).symm)
  rw [tsum_congr fun j => rankENat_cohomology_of_homeomorph (M := M)
    (quotientQuotientHomeomorph X Z) hAB j]
  exact hGZ

end PGroup

section FiniteGroup

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}

/-- **Finite total rank passes to the orbit space** (Bredon, Exercise III.1, mod `p`): for a
finite group `G` acting on a finitistic space `X` and `A` closed and invariant, if
`Ȟ*(X, A; M)` has finite total rank, `M` over `𝔽_p`, then so has `Ȟ*(X/G, A/G; M)`, through a
Sylow `p`-subgroup `P`, since `Ȟ(X/G, A/G) → Ȟ(X/P, A/P)` is injective. -/
theorem tsum_rankENat_quotient_lt_top (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) (p : ℕ) [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))
    (hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) < ⊤) :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) M j) < ⊤ := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP := tsum_rankENat_quotient_lt_top_of_card _ rfl P.isPGroup hX hAc (fun g => hA g) M hfin
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_) hP
  exact OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
    (injective_subgroupQuotientCohomologyMap (P : Subgroup G) M j hA hunit))

/-- **Exercise III.1 in Čech cohomology** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise III.1, p. 166): for a finite group `G` acting on a finitistic space `X` and
`A ⊆ X` closed and invariant, if `Ȟ*(X, A; ℤ)` is finitely generated, then so is
`Ȟ*(X/G, A/G; ℤ)`. -/
theorem isFGCohomology_quotient (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) (h : IsFGCohomology X A) :
    IsFGCohomology (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨n, hn⟩ := h.2
  refine ⟨fun i => ?_, n, subsingleton_quotient_cohomology_int_gt hX hAc hA hn⟩
  have := h.1 i
  refine module_finite_of_fg_ker_smul (B := cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i) (Fintype.card_ne_zero (α := G))
    (fun q hq => ?_) ((Module.Finite.fg_top (R := ℤ)
      (M := cohomology PUnit.{1} X A intCoeff.{u} i)).map
        (transferCohomology intCoeff.{u} i hA).hom)
    fun z => ⟨(quotientProjCohomologyMap G A intCoeff.{u} i).hom z, Submodule.mem_top, ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    rcases i with _ | k
    · rw [ker_lsmul_zero_eq_bot]
      exact Submodule.fg_bot
    · have htot := tsum_rankENat_quotient_lt_top hX hAc hA q _
        (tsum_rankENat_lt_top_of_isFGCohomology q h)
      exact fg_ker_lsmul_of_rankENat_lt_top q k ((le_tsum (fun j => rankENat (ZMod q)
        (cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A)
          (Smith.fieldCoeff.{0, u} (ZMod q)) j)) k).trans_lt htot)
  · have h := congrArg (fun φ => φ.hom z)
      (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hA)
    exact h

end FiniteGroup

end TopComb.Cech
