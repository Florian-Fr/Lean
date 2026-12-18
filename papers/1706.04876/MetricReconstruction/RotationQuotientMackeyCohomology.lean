module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.RepresentationTheory.Homological.ContCohomology.H2ZMod

@[expose] public section

/-!
# A normalizer criterion for nonzero degree-two corestriction

For a normalizer-invariant cocycle with zero pullback on the other Mackey
intersections, restricting its corestriction multiplies its class by the index
in its normalizer.
-/

noncomputable section

open TauCeti TauCeti.ContCohomology
open scoped BigOperators

namespace MetricReconstruction

variable {G : Type*} [Group G] (U : Subgroup G)

private abbrev SelfDoubleCoset := DoubleCoset.Quotient (U : Set G) (U : Set G)

private theorem doubleCoset_out_mem_normalizer_iff {s : G} {d : SelfDoubleCoset U}
    (hs : DoubleCoset.mk U U s = d) : d.out ∈ (Subgroup.normalizer (U : Set G)) ↔ s ∈ (Subgroup.normalizer (U : Set G)) := by
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp (hs.trans (DoubleCoset.out_eq' d).symm)
  have ha' : a ∈ Subgroup.normalizer (U : Set G) := U.le_normalizer ha
  have hb' : b ∈ Subgroup.normalizer (U : Set G) := U.le_normalizer hb
  rw [he]
  constructor
  · intro h
    have hs' := (Subgroup.normalizer (U : Set G)).mul_mem
      ((Subgroup.normalizer (U : Set G)).inv_mem ha')
      ((Subgroup.normalizer (U : Set G)).mul_mem h ((Subgroup.normalizer (U : Set G)).inv_mem hb'))
    have he' : a⁻¹ * ((a * s * b) * b⁻¹) = s := by group
    exact he' ▸ hs'
  · intro h
    exact (Subgroup.normalizer (U : Set G)).mul_mem
      ((Subgroup.normalizer (U : Set G)).mul_mem ha' h) hb'

private theorem normalizer_doubleCoset_eq_iff {a b : (Subgroup.normalizer (U : Set G))} :
    DoubleCoset.mk U U (a : G) = DoubleCoset.mk U U (b : G) ↔
      (QuotientGroup.mk a : (Subgroup.normalizer (U : Set G)) ⧸ U.subgroupOf (Subgroup.normalizer (U : Set G))) =
        (QuotientGroup.mk b : (Subgroup.normalizer (U : Set G)) ⧸ U.subgroupOf (Subgroup.normalizer (U : Set G))) := by
  rw [DoubleCoset.eq, QuotientGroup.eq]
  constructor
  · rintro ⟨l, hl, r, hr, h⟩
    change (a : G)⁻¹ * (b : G) ∈ U
    rw [h, ← mul_assoc, ← mul_assoc]
    exact U.mul_mem ((Subgroup.mem_normalizer_iff''.mp a.property l).mp hl) hr
  · intro h
    change (a : G)⁻¹ * (b : G) ∈ U at h
    exact ⟨1, U.one_mem, _, h, by group⟩

/-- The double cosets represented in the normalizer are indexed by the
left cosets of the original subgroup inside its normalizer. -/
@[no_expose] def normalizerDoubleCosetEquiv :
    ((Subgroup.normalizer (U : Set G)) ⧸ U.subgroupOf (Subgroup.normalizer (U : Set G))) ≃
      {d : DoubleCoset.Quotient (U : Set G) (U : Set G) // d.out ∈ (Subgroup.normalizer (U : Set G))} := by
  let f (x : (Subgroup.normalizer (U : Set G)) ⧸ U.subgroupOf (Subgroup.normalizer (U : Set G))) :
      {d : SelfDoubleCoset U // d.out ∈ (Subgroup.normalizer (U : Set G))} :=
    ⟨DoubleCoset.mk U U (x.out : G), (doubleCoset_out_mem_normalizer_iff U rfl).mpr x.out.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have h' := (normalizer_doubleCoset_eq_iff U).mp (congrArg Subtype.val h)
    simpa only [Quotient.out_eq'] using h'
  · intro d
    let a : (Subgroup.normalizer (U : Set G)) := ⟨d.val.out, d.property⟩
    let x : (Subgroup.normalizer (U : Set G)) ⧸ U.subgroupOf (Subgroup.normalizer (U : Set G)) := QuotientGroup.mk a
    refine ⟨x, Subtype.ext ?_⟩
    change DoubleCoset.mk U U (x.out : G) = d.val
    rw [← DoubleCoset.out_eq' d.val]
    exact (normalizer_doubleCoset_eq_iff U).mpr (Quotient.out_eq' x)

/-- Outside the normalizer of a finite subgroup, the conjugate Mackey intersection
has proper image in the original subgroup. -/
theorem mackeyToH_range_ne_top_of_not_mem_normalizer [Finite U] {s : G}
    (hs : s ∉ Subgroup.normalizer (U : Set G)) :
    (mackeyToH s U U).range ≠ ⊤ := by
  intro hr
  apply hs
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : (⟨u, hu⟩ : U) ∈ (mackeyToH s U U).range :=
      hr.symm ▸ Subgroup.mem_top (⟨u, hu⟩ : U)
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp hu'
    have he : s⁻¹ * (y.val : G) * s = u := by
      simpa only [coe_mackeyToH_apply] using congrArg ((↑) : U → G) hy
    change s * u * s⁻¹ ∈ U
    rw [← he, show s * (s⁻¹ * (y.val : G) * s) * s⁻¹ = (y.val : G) by group]
    exact y.val.property
  · exact (Subgroup.card_map_of_injective (MulAut.conj s).injective).ge

section Cohomology

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable [TopologicalSpace G] [IsTopologicalGroup G] [U.FiniteIndex]
  {M : Type*} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul G M] (hU : IsOpen (U : Set G))

/-- If the Mackey terms are the given class in the normalizer and vanish
elsewhere, restricting its corestriction multiplies it by the normalizer index. -/
theorem explicitRes2_explicitCor2_eq_normalizer_index_smul (x : H2 U M)
    (hfix : ∀ s ∈ (Subgroup.normalizer (U : Set G)), explicitMackeyTerm2 G M U U hU s x = x)
    (hzero : ∀ s ∉ (Subgroup.normalizer (U : Set G)), explicitMackeyTerm2 G M U U hU s x = 0) :
    explicitRes2 G M U (explicitCor2 G M U hU x) = (U.subgroupOf (Subgroup.normalizer (U : Set G))).index • x := by
  classical
  let Q := SelfDoubleCoset U
  let _ := Fintype.ofFinite Q
  have hcard : (Finset.univ.filter (fun d : Q => d.out ∈ (Subgroup.normalizer (U : Set G)))).card =
      (U.subgroupOf (Subgroup.normalizer (U : Set G))).index := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_congr (normalizerDoubleCosetEquiv U).symm
  rw [explicitCor2_mackey G M U U Quotient.out DoubleCoset.out_eq' hU x]
  change (∑ d : Q, explicitMackeyTerm2 G M U U hU d.out x) = _
  calc
    _ = ∑ d : Q, if d.out ∈ (Subgroup.normalizer (U : Set G)) then x else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.out ∈ (Subgroup.normalizer (U : Set G))
      · rw [ite_eq_left hd, hfix d.out hd]
      · rw [ite_eq_right hd, hzero d.out hd]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, hcard]

/-- A class with the normalizer Mackey terms has nonzero corestriction if
the normalizer index does not annihilate it. -/
theorem explicitCor2_ne_zero_of_normalizer_terms (x : H2 U M)
    (hfix : ∀ s ∈ (Subgroup.normalizer (U : Set G)), explicitMackeyTerm2 G M U U hU s x = x)
    (hzero : ∀ s ∉ (Subgroup.normalizer (U : Set G)), explicitMackeyTerm2 G M U U hU s x = 0)
    (hindex : (U.subgroupOf (Subgroup.normalizer (U : Set G))).index • x ≠ 0) : explicitCor2 G M U hU x ≠ 0 := by
  intro hx
  have hz := explicitRes2_explicitCor2_eq_normalizer_index_smul U hU x hfix hzero
  rw [hx, map_zero] at hz
  exact hindex hz.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [U.FiniteIndex] in
private theorem mackeySubgroup_subgroupOf_eq_top {s : G} (hs : s ∈ (Subgroup.normalizer (U : Set G))) :
    (mackeySubgroup s U U).subgroupOf U = ⊤ := by
  apply top_unique
  intro u _
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
  exact ⟨u.property, (Subgroup.mem_normalizer_iff''.mp hs u.val).mp u.property⟩

/-- A normalizing element contributes the original class when the cocycle
is invariant under its conjugation and coefficient action. -/
theorem explicitMackeyTerm2_eq_of_normalizer_cocycle (f : Z2 U M) {s : G} (hs : s ∈ (Subgroup.normalizer (U : Set G)))
    (hfix : ∀ y z : (mackeySubgroup s U U).subgroupOf U,
      s • f.val (mackeyToH s U U y, mackeyToH s U U z) = f.val (y.val, z.val)) :
    explicitMackeyTerm2 G M U U hU s (f : H2 U M) = (f : H2 U M) := by
  let S := (mackeySubgroup s U U).subgroupOf U
  let t : U ⧸ S → U := fun _ => 1
  have htop : S = ⊤ := mackeySubgroup_subgroupOf_eq_top U hs
  let _ : Subsingleton (U ⧸ S) := by rw [htop]; exact QuotientGroup.subsingleton_quotient_top
  have ht (q : U ⧸ S) : (QuotientGroup.mk (t q) : U ⧸ S) = q := Subsingleton.elim _ _
  have hopen := U.isOpen_mackeySubgroup_subgroupOf U hU s
  rw [explicitMackeyTerm2_apply, explicitMap2_mk,
    explicitCor2_eq_transversal U M S t ht hopen, explicitCor2Transversal_mk]
  apply congrArg (fun c : Z2 U M => (c : H2 U M))
  apply Subtype.ext
  funext q
  obtain ⟨y, z⟩ := q
  rw [coe_cocyclesCor2, cochainsCor2_apply, Fintype.sum_subsingleton _ (QuotientGroup.mk (1 : U) : U ⧸ S)]
  simp only [t, lWord_def, inv_one, one_mul, mul_one, one_smul, coe_cocyclesMap2,
    cochainsMap2_apply, DistribSMul.toAddMonoidHom_apply]
  let a : S := ⟨y, htop.symm ▸ Subgroup.mem_top y⟩
  let b : S := ⟨z, htop.symm ▸ Subgroup.mem_top z⟩
  change s • f.val (U.continuousMackeyToH U s a, U.continuousMackeyToH U s b) = _
  simpa only [Subgroup.continuousMackeyToH_apply] using hfix a b

/-- A Mackey term vanishes when the cocycle is zero on the conjugate image
of its intersection subgroup. -/
theorem explicitMackeyTerm2_eq_zero_of_cocycle (f : Z2 U M) (s : G)
    (hzero : ∀ y z : (mackeySubgroup s U U).subgroupOf U,
      f.val (mackeyToH s U U y, mackeyToH s U U z) = 0) :
    explicitMackeyTerm2 G M U U hU s (f : H2 U M) = 0 := by
  let S := (mackeySubgroup s U U).subgroupOf U
  let map := cocyclesMap2 U M S M (U.continuousMackeyToH U s) (DistribSMul.toAddMonoidHom M s)
    ((continuous_const_smul s).congr fun _ => rfl) (smul_continuousMackeyToH_smul G M U U s)
  have hmap : map f = 0 := by
    apply Subtype.ext
    funext q
    obtain ⟨y, z⟩ := q
    simp only [map, coe_cocyclesMap2, cochainsMap2_apply, DistribSMul.toAddMonoidHom_apply]
    change s • f.val (U.continuousMackeyToH U s y, U.continuousMackeyToH U s z) = 0
    rw [Subgroup.continuousMackeyToH_apply, Subgroup.continuousMackeyToH_apply, hzero, smul_zero]
  rw [explicitMackeyTerm2_apply, explicitMap2_mk]
  change explicitCor2 U M S (U.isOpen_mackeySubgroup_subgroupOf U hU s) (map f : H2 S M) = 0
  rw [hmap, QuotientAddGroup.mk_zero, map_zero]

/-- A cocycle invariant on the normalizer, with zero pullbacks on all other
Mackey intersections, has nonzero corestriction if its normalizer multiple does. -/
theorem explicitCor2_ne_zero_of_normalizer_cocycle (f : Z2 U M)
    (hfix : ∀ s ∈ (Subgroup.normalizer (U : Set G)), ∀ y z : (mackeySubgroup s U U).subgroupOf U,
      s • f.val (mackeyToH s U U y, mackeyToH s U U z) = f.val (y.val, z.val))
    (hzero : ∀ s ∉ (Subgroup.normalizer (U : Set G)), ∀ y z : (mackeySubgroup s U U).subgroupOf U,
      f.val (mackeyToH s U U y, mackeyToH s U U z) = 0)
    (hindex : (U.subgroupOf (Subgroup.normalizer (U : Set G))).index • (f : H2 U M) ≠ 0) :
    explicitCor2 G M U hU (f : H2 U M) ≠ 0 :=
  explicitCor2_ne_zero_of_normalizer_terms (M := M) U hU (f : H2 U M)
    (fun _ hs => explicitMackeyTerm2_eq_of_normalizer_cocycle U hU f hs (hfix _ hs))
    (fun s hs => explicitMackeyTerm2_eq_zero_of_cocycle U hU f s (hzero s hs)) hindex

omit [U.FiniteIndex] in
/-- For coefficients over `ZMod p`, a prime-to-`p` subgroup index makes the
normalizer multiple of any nonzero degree-two class nonzero. -/
theorem normalizer_index_nsmul_ne_zero_of_prime_not_dvd {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
    (hindex : ¬ p ∣ U.index) {x : H2 U M} (hx : x ≠ 0) :
    (U.subgroupOf (Subgroup.normalizer (U : Set G))).index • x ≠ 0 := by
  let d := (U.subgroupOf (Subgroup.normalizer (U : Set G))).index
  have hd : ¬ p ∣ d := fun h => hindex (h.trans (Subgroup.relIndex_dvd_index_of_le U.le_normalizer))
  have hcast : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  change d • x ≠ 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  intro h
  have h' := congrArg (fun y : H2 U M => ((d : ZMod p)⁻¹) • y) h
  rw [smul_smul, inv_mul_cancel₀ hcast, one_smul, smul_zero] at h'
  exact hx h'

end Cohomology

end MetricReconstruction
