module

public import TopComb.Cech.CircleIsotropy
public import TopComb.Cech.TopDegreeComponents
public import TopComb.Cech.Transfer
public import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
public import TopComb.CechBorel.ProjectiveCircle
public import TopComb.CechBorel.ProjectiveInvolution
public import TopComb.CechBorel.SphereProductDegrees
public import TopComb.EulerCharacteristic.Basic

/-!
# Semifree circle actions on the real projective spaces

A semifree action of `S¹` on `ℝPⁿ` with a fixed point is trivial
(`CechBorel.fixedPoints_realProjectiveSpace_eq_univ`). For even `n` every such action has a fixed
point. This is Exercise VII.15 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 430.

**Proof.** The fixed set `F` of the circle is the fixed set of its subgroups of the orders two and
three.
* Over `ℤ₃` the groups `Ȟⁱ(ℝPⁿ)` embed in `Ȟⁱ(Sⁿ)` by the transfer. If `F` is not connected, then
  the total ranks give `rk Ȟ⁰(F) = 2`, `Ȟⁱ(F) = 0` for `i > 0` and `rk Ȟⁿ(ℝPⁿ; ℤ₃) = 1`. The
  congruence of the Euler characteristics mod 3 gives `n` even and `χ(ℝPⁿ) = 2`, but the ranks over
  `ℤ₂` give `χ(ℝPⁿ) = 1` for even `n` (`CechBorel.preconnectedSpace_fixedPoints_three`).
* By Theorem VII.3.1 for `p = 2` the connected set `F` satisfies `F ∼₂ Pⁿ(1)`, and `Ȟ¹(ℝPⁿ; ℤ₂)` is
  mapped isomorphically to `Ȟ¹(F; ℤ₂)`. Hence the restriction `Ȟⁿ(ℝPⁿ; ℤ₂) → Ȟⁿ(F; ℤ₂)` is not
  zero, and `F = ℝPⁿ`, because `ℝPⁿ` is a connected closed manifold of dimension `n`
  (`CechBorel.fixedPoints_eq_univ_of_preconnected`).

There are free actions of `S¹` on the spaces `ℝP²ᵐ⁺¹`
(`CechBorel.exists_free_circle_action_realProjectiveSpace`), so the fixed point is needed for odd
`n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Involution

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [PreconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
  (hn : 1 ≤ n) (hX : IsLocallyEuclidean n X) (hP : IsCohomologyProjectiveSpace (ZMod 2) X n 1)

include hG hn hX hP in
/-- An involution on a closed manifold `X ∼₂ Pⁿ(1)` of dimension `n` with a nonempty connected fixed
set is trivial. -/
theorem fixedPoints_eq_univ_of_preconnected (hF : (MulAction.fixedPoints G X).Nonempty)
    [PreconnectedSpace (MulAction.fixedPoints G X)] : MulAction.fixedPoints G X = Set.univ := by
  by_contra hne
  have := hX.secondCountableTopology_of_compactSpace
  obtain h0 | ⟨-, -, -, h', n', h4, h5, h6, -, -, h7, h8⟩ :=
    exists_fixed_projective_components hG finitistic_of_compactSpace le_rfl hP
  · exact hF.ne_empty h0
  obtain ⟨x, hx⟩ := hF
  let C : ConnectedComponents (MulAction.fixedPoints G X) := ConnectedComponents.mk ⟨x, hx⟩
  have hC : ∀ D, D = C := fun D => Subsingleton.elim _ _
  have hh : h' C = n := by
    rw [finsum_eq_single _ C fun D hD => absurd (hC D) hD] at h5
    omega
  have h1C : n' C = 1 := le_antisymm (h6 C) (h7 C (by omega))
  obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff (by omega)).1 (h4 C)
  have hbn : DirectSum.of (Cech.CohomologyGroup (ZMod 2) (Cech.componentSet C)) (n' C) b ^ n ≠ 0 :=
    fun h0 => by
      have e := congrFun (hb.1 (a₁ := Pi.single ⟨n, by omega⟩ 1) (a₂ := 0) (by
        dsimp only
        rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (h' C + 1)) (fun j _ hj => by
          rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd (Finset.mem_univ _) h, h0,
          smul_zero]
        simp)) ⟨n, by omega⟩
      rw [Pi.single_eq_same] at e
      exact one_ne_zero e
  have hs := (h8 C (by omega) h1C).2
  revert b
  rw [h1C]
  intro b _ hbn
  obtain ⟨a, rfl⟩ := hs b
  have hA : IsClosed (MulAction.fixedPoints G X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have hzero : ∀ y, groupMap (R := ZMod 2) (continuous_subtype_val : Continuous
      (Subtype.val : MulAction.fixedPoints G X → X)) n y = 0 := fun y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyRestriction_eq_zero_of_ne_univ (Fp.{u} 2) hX hA hne)) y
  refine hbn ?_
  rw [← Cech.cohomologyRingMap_of, ← map_pow]
  refine DFinsupp.ext fun i => (Cech.cohomologyRingMap_apply _ _ i).trans ?_
  by_cases hi : i = n
  · subst hi
    rw [Cech.groupMap_comp continuous_subtype_val continuous_subtype_val, hzero, map_zero]
    rfl
  · rw [DirectSum.ofPow, DirectSum.of_eq_of_ne _ _ _ (by simpa using hi), map_zero]
    rfl

end Involution

section Three

variable {G : Type} [Group G] (hG : Nat.card G = 3) {X : Type u} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
  (hn : 1 ≤ n) (hX : IsLocallyEuclidean n X) (hP : IsCohomologyProjectiveSpace (ZMod 2) X n 1)
  (h₁ : ∀ i, 0 < i → i < n → Subsingleton (Cech.CohomologyGroup (ZMod 3) X i))
  (h₂ : finrank (ZMod 3) (Cech.CohomologyGroup (ZMod 3) X n) ≤ 1)

include hG hn hX hP h₁ h₂ in
/-- An action of a group of order three on a closed manifold `X ∼₂ Pⁿ(1)` of dimension `n` whose
cohomology over `ℤ₃` is that of a point or of `Sⁿ` has a connected fixed set. -/
theorem preconnectedSpace_fixedPoints_three : PreconnectedSpace (MulAction.fixedPoints G X) := by
  by_contra hF
  have hfg := cohomologyFG_of_isLocallyEuclidean hX intCoeff.{u}
  have hbig : ∀ (p : ℕ) [Fact p.Prime], ∀ i > n, Subsingleton (PairGroup (ZMod p) X ∅ i) :=
    fun p _ i hi =>
      subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hX (Fp.{u} p) hi
  have hfd : ∀ i, FiniteDimensional (ZMod 3) (PairGroup (ZMod 3) X ∅ i) := fun i =>
    module_finite_cohomology_of_isLocallyEuclidean hX (Fp.{u} 3) i
  have hfin : Finitistic X := finitistic_of_compactSpace
  have hN := hbig 3
  obtain ⟨hf, hle⟩ := finiteDimensional_and_sum_finrank_fixedPoints_le hG hfin hN
  have hV := fun i (hi : n < i) => subsingleton_fixedPoints hG hfin hN hi
  let x : ℕ → ℕ := fun i => finrank (ZMod 3) (PairGroup (ZMod 3) X ∅ i)
  let f : ℕ → ℕ := fun i =>
    finrank (ZMod 3) (PairGroup (ZMod 3) (MulAction.fixedPoints G X) ∅ i)
  have hx0 : x 0 = 1 := finrank_zero_eq_one_of_connectedSpace
  have hf0 : 2 ≤ f 0 := by
    have h := two_le_rankENat_cohomology_zero_of_not_preconnected.{u} 3 hF
    exact_mod_cast h.trans_eq (rankENat_eq_finrank
      (M := PairGroup (ZMod 3) (MulAction.fixedPoints G X) ∅ 0))
  -- the ranks
  have hsum : ∀ w : ℕ → ℤ, ∑ i ∈ Finset.range (n + 1), w i * (x i : ℤ) = w 0 + w n * x n := by
    intro w
    rw [Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hn) fun i hi h0 =>
      ?_, hx0, Nat.cast_one, mul_one]
    have := h₁ i (Nat.pos_of_ne_zero h0) (Finset.mem_range.1 hi)
    rw [show x i = 0 from finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have h1 : ∑ i ∈ Finset.range (n + 1), f i ≤ 1 + x n := by
    have h := hle 0
    rw [← Finset.range_eq_Ico] at h
    have h' := hsum fun _ => 1
    simp only [one_mul] at h'
    exact h.trans (by exact_mod_cast h'.le)
  rw [Finset.sum_range_succ'] at h1
  have hxn : x n = 1 := by
    have : x n ≤ 1 := h₂
    omega
  have hf1 : ∀ i ∈ Finset.range n, f (i + 1) = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega)
  have hf0' : f 0 = 2 := by omega
  -- the Euler characteristics
  have hχF : gradedEulerChar (ZMod 3)
      (fun j => (fixedPointsCohomology G X 3 (Fp.{u} 3) ∅ j : Type u)) = 2 := by
    refine (gradedEulerChar_eq_sum (k := ZMod 3)
      (V := fun j => PairGroup (ZMod 3) (MulAction.fixedPoints G X) ∅ j) (n + 1)
        fun j hj => hV j (by omega)).trans ?_
    change ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (f j : ℤ) = 2
    rw [Finset.sum_range_succ', hf0', Finset.sum_eq_zero fun i hi => by
      rw [hf1 i hi, Nat.cast_zero, mul_zero]]
    norm_num
  have hχX : gradedEulerChar (ZMod 3)
      (fun j => (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 3) j : Type u)) = 1 + (-1) ^ n := by
    refine (gradedEulerChar_eq_sum (k := ZMod 3)
      (V := fun j => PairGroup (ZMod 3) X ∅ j) (n + 1) fun j hj => hN j (by omega)).trans ?_
    refine (hsum fun j => (-1) ^ j).trans ?_
    rw [hxn, pow_zero, Nat.cast_one, mul_one]
  have hχ2 : gradedEulerChar (ZMod 2)
      (fun j => (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j : Type u)) =
        ∑ j ∈ Finset.range (n + 1), (-1) ^ j := by
    refine (gradedEulerChar_eq_sum (k := ZMod 2)
      (V := fun j => PairGroup (ZMod 2) X ∅ j) (n + 1) fun j hj => hbig 2 j (by omega)).trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (hP.hasDegrees le_rfl j).2
    simp only [mul_one, Multiset.map_id'] at h
    rw [Multiset.count_eq_one_of_mem (Multiset.nodup_range _)
      (Multiset.mem_range.2 (Finset.mem_range.1 hj))] at h
    exact (congrArg (fun m : ℕ => (-1 : ℤ) ^ j * m) h).trans (by simp)
  have hχ : gradedEulerChar (ZMod 2)
      (fun j => (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 2) j : Type u)) = 1 + (-1) ^ n :=
    ((eulerChar_eq_mod 2 hfg).symm.trans (eulerChar_eq_mod 3 hfg)).trans hχX
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ three_ne_zero)
  have : Fact (Nat.card G).Prime := ⟨hG ▸ Nat.prime_three⟩
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hsumfin : ∑' j, rankENat (ZMod 3) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} 3) j) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
    · refine ENat.sum_lt_top.2 fun j _ => ?_
      have := hfd j
      exact (rankENat_eq_finrank (M := PairGroup (ZMod 3) X ∅ j)).trans_lt (ENat.natCast_lt_top _)
    · have := hN j (by simpa using hj)
      exact rankENat_eq_zero
  have hmod := floyd_euler_modEq (p := 3) (smul_empty_subset (G := G) (X := X)) (Fp.{u} 3)
    isClosed_empty hG hg hfin hsumfin
  rw [hχF, hχX] at hmod
  rcases Nat.even_or_odd n with he | ho
  · rw [hχ2, he.neg_one_pow, neg_one_geom_sum,
      ite_eq_right (by simpa [Nat.even_add_one] using he)] at hχ
    norm_num at hχ
  · rw [ho.neg_one_pow] at hmod
    exact absurd hmod (by decide)

end Three

section Circle

open TauCeti Metric

variable {n : ℕ}

/-- Over `ℤ₃` the cohomology of `ℝPⁿ` embeds in that of `Sⁿ`. -/
theorem cohomology_three_realProjectiveSpace (hn : 1 ≤ n) :
    (∀ i, 0 < i → i < n → Subsingleton (Cech.CohomologyGroup (ZMod 3) (RealProjectiveSpace n) i)) ∧
      finrank (ZMod 3) (Cech.CohomologyGroup (ZMod 3) (RealProjectiveSpace n) n) ≤ 1 := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let f : S → RealProjectiveSpace n := RealProjectiveSpace.mk n
  have hf : Continuous f := RealProjectiveSpace.continuous_mk n
  have hinj : ∀ i, Function.Injective (groupMap (R := ZMod 3) hf i) := fun i => by
    let π : S → MulAction.orbitRel.Quotient ℤˣ S := Quotient.mk (MulAction.orbitRel ℤˣ S)
    have hπ : Continuous π := continuous_quotient_mk'
    have key : ∀ (B : Set (MulAction.orbitRel.Quotient ℤˣ S)) (_ : B = π '' ∅)
        (h : (∅ : Set S) ⊆ π ⁻¹' B), Function.Injective (Cech.cohomologyMap (G := PUnit.{1})
          .rel (Fp.{0} 3) i hπ (fun _ _ => rfl) h).hom := by
      rintro B rfl h
      exact injective_quotientProjCohomologyMap (G := ℤˣ) (X := S) (A := ∅)
        (M := Fp.{0} 3) (n := i) smul_empty_subset (by simp; decide)
    have h1 : Function.Injective (groupMap (R := ZMod 3) hπ i) :=
      key ∅ (Set.image_empty _).symm (Set.empty_subset _)
    intro y y' h
    let e := antipodalOrbitHomeomorph n
    refine (bijective_groupMap_homeomorph e i).1 (h1 ?_)
    have h2 := fun z => Cech.groupMap_comp (R := ZMod 3) hπ e.continuous hf (n := i) z
    exact (h2 y).symm.trans (h.trans (h2 y'))
  have hS := isModCohomologySphere_sphere 3 (E := EuclideanSpace ℝ (Fin (n + 1)))
    finrank_euclideanSpace_fin (n := n) (by omega)
  refine ⟨fun i h0 hi => ?_, ?_⟩
  · have := subsingleton_of_isModCohomologySphere hS (j := i) (by omega) (by omega)
    exact (hinj i).subsingleton
  · have h1 := hS n
    rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
    have : FiniteDimensional (ZMod 3) (Cech.CohomologyGroup (ZMod 3) S n) :=
      finiteDimensional_of_rankENat_lt_top (h1.trans_lt (ENat.natCast_lt_top _))
    have h2 : finrank (ZMod 3) (Cech.CohomologyGroup (ZMod 3) S n) = 1 := by
      exact_mod_cast (rankENat_eq_finrank (M := Cech.CohomologyGroup (ZMod 3) S n)).symm.trans h1
    exact (LinearMap.finrank_le_finrank_of_injective (hinj n)).trans h2.le

variable [MulAction Circle (RealProjectiveSpace n)] [ContinuousSMul Circle (RealProjectiveSpace n)]

/-- The points fixed by the `m`-th roots of unity, `m ≥ 2`, in a semifree action of the circle. -/
theorem fixedPoints_circleRoots_of_semifree {X : Type*} [MulAction Circle X]
    (hfree : ∀ x ∉ MulAction.fixedPoints Circle X, ∀ g : Circle, g • x = x → g = 1) {m : ℕ}
    [NeZero m] (hm : 2 ≤ m) :
    MulAction.fixedPoints (Cech.circleRoots m) X = MulAction.fixedPoints Circle X := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx g => hx g
  by_contra h
  have : Nontrivial (Cech.circleRoots m) := by
    have := Cech.finite_circleRoots (NeZero.pos m)
    exact Finite.one_lt_card_iff_nontrivial.1 (by rwa [card_circleRoots])
  obtain ⟨g, hg⟩ := exists_ne (1 : Cech.circleRoots m)
  exact hg (Subtype.ext (hfree x h g (hx g)))

/-- **Semifree circle actions on `ℝPⁿ`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise VII.15, p. 430): a semifree action of `S¹` on `ℝPⁿ` which has a fixed point is trivial. For
even `n` every semifree action of `S¹` on `ℝPⁿ` is trivial. -/
theorem fixedPoints_realProjectiveSpace_eq_univ
    (hfree : ∀ x ∉ MulAction.fixedPoints Circle (RealProjectiveSpace n), ∀ g : Circle,
      g • x = x → g = 1)
    (hF : (MulAction.fixedPoints Circle (RealProjectiveSpace n)).Nonempty ∨ Even n) :
    MulAction.fixedPoints Circle (RealProjectiveSpace n) = Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Set.eq_univ_of_forall fun x g => Subsingleton.elim _ _
  have hP := isCohomologyProjectiveSpace_realProjectiveSpace hn
  have hX := isLocallyEuclidean_realProjectiveSpace n
  have h2 := fixedPoints_circleRoots_of_semifree hfree (m := 2) le_rfl
  have h3 := fixedPoints_circleRoots_of_semifree hfree (m := 3) (by omega)
  have : ContinuousConstSMul (Cech.circleRoots 2) (RealProjectiveSpace n) :=
    ⟨fun g => continuous_const_smul (g : Circle)⟩
  have hne : (MulAction.fixedPoints Circle (RealProjectiveSpace n)).Nonempty := by
    refine hF.elim id fun he => ?_
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, ← h2] at h
    exact Nat.not_odd_iff_even.2 he (odd_of_fixedPoints_eq_empty (card_circleRoots 2)
      finitistic_of_compactSpace hP h)
  have : ContinuousConstSMul (Cech.circleRoots 3) (RealProjectiveSpace n) :=
    ⟨fun g => continuous_const_smul (g : Circle)⟩
  obtain ⟨h₁, h₂⟩ := cohomology_three_realProjectiveSpace hn
  have hc := preconnectedSpace_fixedPoints_three (card_circleRoots 3) hn hX hP h₁ h₂
  rw [h3, ← h2] at hc
  rw [← h2] at hne ⊢
  exact fixedPoints_eq_univ_of_preconnected (card_circleRoots 2) hn hX hP hne

end Circle

section FreeAction

open TauCeti Metric

variable (m : ℕ)

/-- The unitary scalar action of the circle on the unit sphere of `ℝ²ᵐ⁺² ≅ ℂᵐ⁺¹`. -/
theorem exists_circle_sphere :
    ∃ ρ : Circle → sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))) 1,
    Continuous (fun x : Circle × _ => ρ x.1 x.2) ∧ (∀ x, ρ 1 x = x) ∧
      (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) ∧ (∀ g x, ρ (-g) x = -ρ g x) ∧
        (∀ g x, ρ g (-x) = -ρ g x) ∧ ∀ g x, ρ g x = x → g = 1 := by
  let E := EuclideanSpace ℂ (Fin (m + 1))
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ _
  have hE : finrank ℝ E = 2 * m + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    ring
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1 + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr
  refine ⟨fun g x => ⟨L ((g : ℂ) • L.symm x.1), ?_⟩, ?_, fun x => ?_, fun g h x => ?_,
    fun g x => ?_, fun g x => ?_, fun g x h => ?_⟩
  · rw [mem_sphere_zero_iff_norm, L.norm_map, norm_smul, Circle.norm_coe, one_mul,
      L.symm.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.2
  · exact (L.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
      (L.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp [mul_smul])
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · have h1 : (g : ℂ) • L.symm x.1 = L.symm x.1 :=
      L.injective ((congrArg Subtype.val h).trans (L.apply_symm_apply _).symm)
    have hx : L.symm x.1 ≠ 0 := fun h0 => by
      have h2 := mem_sphere_zero_iff_norm.1 x.2
      rw [← L.symm.norm_map, h0, norm_zero] at h2
      exact zero_ne_one h2
    refine Circle.ext (sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hx))
    rw [sub_smul, h1, Circle.coe_one, one_smul, sub_self]

/-- **A free action of `S¹` on `ℝP²ᵐ⁺¹`**: the scalar action on the unit sphere of `ℂᵐ⁺¹` induces an
action of `S¹/{±1} ≅ S¹` on the orbit space of the antipodal map. -/
theorem exists_free_circle_action_realProjectiveSpace :
    ∃ (_ : MulAction Circle (RealProjectiveSpace (2 * m + 1)))
      (_ : ContinuousSMul Circle (RealProjectiveSpace (2 * m + 1))),
      ∀ (x : RealProjectiveSpace (2 * m + 1)) (g : Circle), g • x = x → g = 1 := by
  obtain ⟨ρ, hρ, h1, hmul, hneg, hodd, hfree⟩ := exists_circle_sphere m
  let q := RealProjectiveSpace.mk (2 * m + 1)
  have hsq : ∀ g : Circle, ∃ h : Circle, h * h = g := fun g => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective g
    exact ⟨Circle.exp (t / 2), by rw [← Circle.exp_add, add_halves]⟩
  choose r hr using hsq
  have hroot : ∀ g h : Circle, g * g = h * h → g = h ∨ g = -h := fun g h e => by
    have e' : (g : ℂ) * g = h * h := by exact_mod_cast congrArg (Subtype.val) e
    rcases mul_self_eq_mul_self_iff.1 e' with e | e
    · exact Or.inl (Circle.ext e)
    · exact Or.inr (Circle.ext (e.trans (Circle.coe_neg h).symm))
  let σ : Circle → RealProjectiveSpace (2 * m + 1) → RealProjectiveSpace (2 * m + 1) := fun g =>
    RealProjectiveSpace.lift _ (fun x => q (ρ (r g) x)) fun x => by
      rw [hodd]
      exact RealProjectiveSpace.mk_neg _ _
  have key : ∀ h x, σ (h * h) (q x) = q (ρ h x) := fun h x => by
    refine (RealProjectiveSpace.lift_mk _ _ _ x).trans ?_
    rcases hroot _ _ (hr (h * h)) with e | e
    · rw [e]
    · rw [e, hneg]
      exact RealProjectiveSpace.mk_neg _ _
  let _ : MulAction Circle (RealProjectiveSpace (2 * m + 1)) :=
    { smul := σ
      one_smul := fun x => by
        induction x using RealProjectiveSpace.inductionOn with
        | h x =>
          have := key 1 x
          rw [one_mul, h1] at this
          exact this
      mul_smul := fun a b x => by
        induction x using RealProjectiveSpace.inductionOn with
        | h x =>
          change σ (a * b) (q x) = σ a (σ b (q x))
          rw [← hr a, ← hr b, mul_mul_mul_comm, key, key, key, hmul] }
  refine ⟨inferInstance, ⟨?_⟩, fun x g h => ?_⟩
  · let p : Circle × sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))) 1 →
        Circle × RealProjectiveSpace (2 * m + 1) := fun x => (x.1 * x.1, q x.2)
    have hq : Continuous q := RealProjectiveSpace.continuous_mk _
    have hp : Continuous p :=
      (continuous_fst.mul continuous_fst).prodMk (hq.comp continuous_snd)
    have hps : Function.Surjective p := fun ⟨g, x⟩ => by
      obtain ⟨y, rfl⟩ := RealProjectiveSpace.mk_surjective _ x
      exact ⟨(r g, y), Prod.ext (hr g) rfl⟩
    refine (hp.isClosedMap.isQuotientMap hp hps).continuous_iff.2 ?_
    exact (hq.comp hρ).congr fun x => (key x.1 x.2).symm
  · induction x using RealProjectiveSpace.inductionOn with
    | h x =>
      rw [← hr g] at h ⊢
      have h' : q (ρ (r g) x) = q x := (key _ _).symm.trans h
      rcases (RealProjectiveSpace.mk_eq_mk_iff _ _ _).1 h' with h' | h'
      · rw [hfree _ _ h', one_mul]
      · have h2 := hfree (-r g) x (by rw [hneg, h', neg_neg])
        rw [← neg_mul_neg, h2, one_mul]

end FreeAction

end TopComb.CechBorel
