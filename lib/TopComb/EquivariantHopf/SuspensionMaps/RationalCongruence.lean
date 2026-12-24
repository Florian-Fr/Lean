module

public import TopComb.GCW.HopfTheorem.DegreePullback
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rational congruences between degrees

T. tom Dieck, *Transformation Groups*, p. 130, after II(4.18). Let `G` be a finite group and `D` the
image of the degree homomorphism `[ΣA, Y]⁰_G → ∏ ℤ`, `[f] ↦ (d(f^K))`. If the degrees `d(f^K)`,
`K ≠ 1`, vanish, then `d(f) ≡ 0` modulo `|G|`. By linear algebra there are rational numbers `a_K`,
`K ≠ 1`, such that `∑ a_K d(f^K)` is an integer which is congruent to `d(f)` modulo `|G|`.

* `TopComb.exists_rational_congruence`: the statement from linear algebra.
* `TopComb.SuspensionHopf.exists_rational_congruence`: the congruence for degrees.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-- Let `D` be a subgroup of `ℤ^ι`, `r` an index and `N` an integer such that `N` divides `z_r` for
all `z ∈ D` with `z_i = 0` for `i ≠ r`. There are rational numbers `a_i` with `a_r = 0` such that
for all `z ∈ D` the number `∑ a_i z_i` is an integer and `z_r ≡ ∑ a_i z_i` modulo `N`. -/
theorem exists_rational_congruence {ι : Type*} [Fintype ι] (D : AddSubgroup (ι → ℤ)) (r : ι) (N : ℤ)
    (hD : ∀ z ∈ D, (∀ i, i ≠ r → z i = 0) → N ∣ z r) :
    ∃ a : ι → ℚ, a r = 0 ∧ ∀ z ∈ D, ∃ m : ℤ, (m : ℚ) = ∑ i, a i * z i ∧ z r ≡ m [ZMOD N] := by
  classical
  -- the projection which forgets the coordinate `r`
  let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.pi fun i ↦ if i = r then 0 else LinearMap.proj i
  have hp (z : ι → ℤ) (i : ι) : p z i = if i = r then 0 else z i := by
    change (if i = r then (0 : (ι → ℤ) →ₗ[ℤ] ℤ) else LinearMap.proj i) z = _
    split_ifs <;> rfl
  let D' : Submodule ℤ (ι → ℤ) := D.toIntSubmodule
  let q : D' →ₗ[ℤ] D'.map p := p.submoduleMap D'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (p.submoduleMap_surjective D')
  let l : D'.map p →ₗ[ℤ] ℚ :=
    (Algebra.linearMap ℤ ℚ) ∘ₗ (LinearMap.proj r) ∘ₗ D'.subtype ∘ₗ s
  obtain ⟨φ, hφ⟩ := Module.Baer.extension_property (Module.Baer.of_divisible ℚ)
    (D'.map p).subtype (Submodule.injective_subtype _) l
  refine ⟨fun i ↦ if i = r then 0 else φ (Pi.single i 1), ite_eq_left rfl, fun z hz ↦ ?_⟩
  let v : D'.map p := q ⟨z, hz⟩
  refine ⟨(s v : ι → ℤ) r, ?_, ?_⟩
  · have h1 : ((s v : ι → ℤ) r : ℚ) = φ (p z) := (LinearMap.congr_fun hφ v).symm
    rw [h1, pi_eq_sum_univ' (p z), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hp]
    change _ = (if i = r then 0 else φ (Pi.single i 1)) * (z i : ℚ)
    by_cases h : i = r
    · rw [ite_eq_left h, ite_eq_left h, zero_smul, zero_mul]
    · rw [ite_eq_right h, ite_eq_right h, zsmul_eq_mul, mul_comm]
  · have h1 : p (s v : ι → ℤ) = p z := congrArg Subtype.val (LinearMap.congr_fun hs v)
    refine (Int.modEq_iff_dvd.2 ?_)
    refine hD _ (D.sub_mem (s v).2 hz) fun i hi ↦ ?_
    have h2 := congrFun h1 i
    rw [hp, hp, ite_eq_right hi, ite_eq_right hi] at h2
    exact sub_eq_zero.2 h2

namespace SuspensionHopf

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {A : Type}
  [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {y₀ : Y} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {n : Subgroup G → ℕ}
  {R : Set (Subgroup G)} (P : SuspensionHopf ha y₀ K n R)

omit [T2Space A] in
include P in
/-- The trivial group is its own representative. -/
theorem bot_mem (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) : ⊥ ∈ R := by
  obtain ⟨g, hg⟩ := P.representatives.exists_conj _ h1
  rwa [show mapConjSubgroup g (⊥ : Subgroup G) = ⊥ from Subgroup.map_bot _] at hg

/-- **The rational congruence after tom Dieck II(4.18).** There are rational numbers `a_K`, with
`a_1 = 0`, such that for all pointed `G`-maps `f : ΣA → Y` the number `∑ a_K d(f^K)` is an integer
and `d(f) ≡ ∑ a_K d(f^K)` modulo `|G|`. -/
theorem exists_rational_congruence [Fintype R]
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    ∃ a : R → ℚ, a ⟨⊥, P.bot_mem h1⟩ = 0 ∧ ∀ f : PointedGMap G (GSuspension.pt ha) y₀, ∃ m : ℤ,
      (m : ℚ) = ∑ H, a H * P.degreeVector f.toGMap H ∧
        P.degreeVector f.toGMap ⟨⊥, P.bot_mem h1⟩ ≡ m [ZMOD Nat.card G] := by
  obtain ⟨a, ha0, h⟩ := TopComb.exists_rational_congruence P.degreeSubgroup ⟨⊥, P.bot_mem h1⟩
    (Nat.card G) (by
      rintro _ ⟨f, rfl⟩ hz
      rw [← card_normalizerQuotient_bot (G := G)]
      exact P.dvd_degreeVector f.toGMap ⟨⊥, P.bot_mem h1⟩ fun L hL _ ↦ hz L hL)
  exact ⟨a, ha0, fun f ↦ h _ ⟨f, rfl⟩⟩

/-- The degrees `d(v^L)` for `L ≠ 1` depend only on the restriction of `v` to `ΣA_s`. -/
theorem classDegree_eq_of_restrict [Nontrivial G]
    {v w : PointedGHomotopySet G (GSuspension.pt ha) y₀} (h : restrict ha y₀ v = restrict ha y₀ w)
    {L : R} (hL : L.1 ≠ ⊥) : P.classDegree v L = P.classDegree w L := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  obtain ⟨k, hk⟩ := exists_isGHomotopyOn_of_restrict (PointedGHomotopySet.mk_eq_mk_iff.1 h)
  have hx (x : MulAction.fixedPoints L.1 (GSuspension ha)) : (x : GSuspension ha) ∈
      RelGCWComplex.isotropyIn (X := GSuspension ha) {L : Subgroup G | L ≠ ⊥} :=
    isClosedFamily_ne_bot.mono L.1 hL _ fun l hl ↦ x.2 ⟨l, hl⟩
  refine mapDegree_eq_of_homotopic _ _ ⟨?_⟩
  exact
    { toFun := fun p ↦ ⟨k (p.1, p.2), hk.mem_fixedPoints p.1 (hx p.2) p.2.2⟩
      continuous_toFun := (hk.continuousOn.comp_continuous
        (by fun_prop : Continuous fun p : I × MulAction.fixedPoints L.1 (GSuspension ha) ↦
          (p.1, (p.2 : GSuspension ha))) fun p ↦ ⟨mem_univ _, hx p.2⟩).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (hk.map_zero x (hx x))
      map_one_left := fun x ↦ Subtype.ext (hk.map_one x (hx x)) }

/-- **The rational congruence on `[ΣA_s, Y]⁰_G`.** The degrees `d(u^L)`, `L ≠ 1`, are defined for
`u` in `[ΣA_s, Y]⁰_G`; the number `∑ a_L d(u^L)` is an integer, and it is congruent modulo `|G|` to
the degrees of all extensions of `u` to `ΣA`. -/
theorem exists_rational_congruence_restrict [Fintype R] [Nontrivial G]
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    ∃ δ : PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ → R → ℤ,
      (∀ v (L : R), L.1 ≠ ⊥ → δ (restrict ha y₀ v) L = P.classDegree v L) ∧
      ∃ a : R → ℚ, a ⟨⊥, P.bot_mem h1⟩ = 0 ∧ ∀ u, ∃ m : ℤ, (m : ℚ) = ∑ L, a L * δ u L ∧
        ∀ v, restrict ha y₀ v = u → P.degree h1 v ≡ m [ZMOD Nat.card G] := by
  let s := Function.surjInv P.surjective_restrict
  have hs (u) : restrict ha y₀ (s u) = u := Function.surjInv_eq P.surjective_restrict u
  obtain ⟨a, ha0, h⟩ := P.exists_rational_congruence h1
  refine ⟨fun u ↦ P.classDegree (s u), fun v L hL ↦ P.classDegree_eq_of_restrict (hs _) hL, a, ha0,
    fun u ↦ ?_⟩
  obtain ⟨f, hf⟩ := PointedGHomotopySet.mk_surjective (s u)
  obtain ⟨m, hm, hd⟩ := h f
  refine ⟨m, ?_, fun v hv ↦ ?_⟩
  · change _ = ∑ L, a L * (P.classDegree (s u) L : ℚ)
    rw [← hf]
    exact hm
  refine (P.degree_modEq_of_restrict h1 (hv.trans (hs u).symm)).trans ?_
  rw [← hf]
  exact hd

end SuspensionHopf

end TopComb
