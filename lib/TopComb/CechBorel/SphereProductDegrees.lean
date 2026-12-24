module

public import TopComb.BorelCech.CircleProjectiveRing
public import TopComb.CechBorel.DualitySpheres
public import TopComb.CechBorel.OddPrimeProducts

@[expose] public section

/-!
# Fixed point sets of `ℤ₃` in products of two spheres: degrees of the cohomology

Let the group `G` of order 3 act on the finitistic paracompact Hausdorff space `X` with the mod 3
cohomology ring of `Sⁿ × Sᵐ`.

* `Cech.HasDegrees p Y s`: for the multiset `s` of natural numbers, `dim Ȟⁱ(Y; ℤ_p)` is the
  multiplicity of `i` in `s`;
* `CechBorel.sphereProduct_of_point_add_projectivePlane`: if the fixed point set is
  `point + P²(q)`, `q ≥ 1`, then `n`, `m` and `q` are even and `q < min(n, m)`;
* `CechBorel.sphereProduct_of_point_add_sphere`: if the fixed point set is `point + S^q`, then
  `n = m` is odd, `q` is even and `q < n`.

They are consequences of Theorem VII.9.1 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (p. 416).
-/

noncomputable section

open Set Module CategoryTheory MulAction
open scoped Pointwise

namespace TopComb

universe u

namespace Cech

variable (p : ℕ) [Fact p.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The degrees of the cohomology**: `dim Ȟⁱ(Y; ℤ_p)` is the multiplicity of `i` in the finite
multiset `s`, for all `i`. -/
def HasDegrees (Y : Type u) [TopologicalSpace Y] (s : Multiset ℕ) : Prop :=
  ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) ∧
    finrank (ZMod p) (CohomologyGroup (ZMod p) Y i) = s.count i

variable {p} {s t : Multiset ℕ}

theorem HasDegrees.unique (hs : HasDegrees p Y s) (ht : HasDegrees p Y t) : s = t :=
  Multiset.ext.2 fun i => (hs i).2.symm.trans (ht i).2

theorem HasDegrees.nontrivial (hs : HasDegrees p Y s) {i : ℕ} (hi : i ∈ s) :
    Nontrivial (CohomologyGroup (ZMod p) Y i) := by
  have := (hs i).1
  refine (finrank_pos_iff (R := ZMod p)).1 ?_
  rw [(hs i).2]
  exact Multiset.count_pos.2 hi

theorem HasDegrees.nonempty (hs : HasDegrees p Y s) (h : s ≠ 0) : Nonempty Y := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero h
  by_contra hY
  have := not_nonempty_iff.1 hY
  have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (∅ : Set Y) .rel
    (Smith.fieldCoeff.{0, u} (ZMod p)) i
  exact not_subsingleton_iff_nontrivial.2 (hs.nontrivial hi) this

theorem HasDegrees.subsingleton (hs : HasDegrees p Y s) {i : ℕ} (hi : i ∉ s) :
    Subsingleton (CohomologyGroup (ZMod p) Y i) := by
  have := (hs i).1
  refine (finrank_zero_iff (R := ZMod p)).1 ?_
  rw [(hs i).2]
  exact Multiset.count_eq_zero.2 hi

/-- The degrees of a space from the ranks with values in `ℕ ∪ {∞}`. -/
theorem hasDegrees_of_rankENat (h : ∀ i, rankENat (ZMod p) (CohomologyGroup (ZMod p) Y i) =
    (s.count i : ℕ∞)) : HasDegrees p Y s := fun i => by
  have h1 := h i
  have h2 : FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) := by
    refine Module.rank_lt_aleph0_iff.1 (Cardinal.toENat_lt_top.1 ?_)
    exact h1.trans_lt (ENat.natCast_lt_top _)
  exact ⟨h2, by
    exact_mod_cast (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Y i)).symm.trans h1⟩

theorem HasDegrees.rankENat_eq (hs : HasDegrees p Y s) (i : ℕ) :
    rankENat (ZMod p) (CohomologyGroup (ZMod p) Y i) = (s.count i : ℕ∞) := by
  have := (hs i).1
  exact (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Y i)).trans (congrArg _ (hs i).2)

theorem IsModCohomologySphere.hasDegrees {q : ℕ} (h : IsModCohomologySphere p Y q) :
    HasDegrees p Y {0, q} :=
  hasDegrees_of_rankENat fun i => (h i).trans (by
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [add_comm])

theorem IsModCohomologyDisk.hasDegrees (h : IsModCohomologyDisk p Y ∅ 0) :
    HasDegrees p Y {0} :=
  hasDegrees_of_rankENat fun i => (h i).trans (by rw [Multiset.count_singleton])

theorem IsCohomologySphereProduct.hasDegrees {n m : ℕ}
    (h : IsCohomologySphereProduct (ZMod p) Y n m) : HasDegrees p Y {0, n, m, n + m} := fun i =>
  ⟨(h.finrank_eq i).1, (h.finrank_eq i).2.trans (by
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    ring)⟩

theorem IsCohomologyProjectiveSpace.hasDegrees {h q : ℕ} (hq : 1 ≤ q)
    (hP : IsCohomologyProjectiveSpace (ZMod p) Y h q) :
    HasDegrees p Y ((Multiset.range (h + 1)).map (· * q)) := fun i => by
  obtain ⟨a, hb⟩ := (isTruncatedPolynomial_iff hq).1 hP
  obtain ⟨hf, e⟩ := finrank_of_homogeneous_basis (d := fun j : Fin (h + 1) => (j : ℕ) * q)
    (fun j => degreePart_pow_same (R := ZMod p) a j) hb i
  refine ⟨hf, e.trans ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => if j * q = i then 1 else 0), Multiset.count_map,
    ← Finset.card_filter]
  simp only [eq_comm (a := i)]
  rfl

theorem hasDegrees_projectivePlane {q : ℕ} (hq : 1 ≤ q)
    (hP : IsCohomologyProjectiveSpace (ZMod p) Y 2 q) : HasDegrees p Y {0, q, 2 * q} := by
  have h : (Multiset.range (2 + 1)).map (· * q) = {0, q, 2 * q} := by
    ext i
    simp only [Multiset.range_succ, Multiset.map_cons, Multiset.range_zero, Multiset.cons_zero,
      Multiset.map_singleton, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, zero_mul, one_mul]
    ring
  exact h ▸ hP.hasDegrees hq

theorem HasDegrees.preconnectedSpace (hs : HasDegrees p Y s) (h : s.count 0 ≤ 1) :
    PreconnectedSpace Y := by
  by_contra h1
  have h2 := (two_le_rankENat_cohomology_zero_of_not_preconnected p h1).trans_eq (hs.rankENat_eq 0)
  have h3 : 2 ≤ s.count 0 := by exact_mod_cast h2
  omega

/-- The degrees of a disjoint union of two open and closed parts. -/
theorem HasDegrees.of_isClopen [T2Space Y] [ParacompactSpace Y]
    [∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) Y ∅ i)] {D : Set Y} (hD : IsClopen D)
    (hs : HasDegrees p D s) (ht : HasDegrees p ↥Dᶜ t) : HasDegrees p Y (s + t) := fun i =>
  ⟨inferInstance, (finrank_eq_add_compl hD i).trans (by
    rw [Multiset.count_add]
    exact congrArg₂ (· + ·) (hs i).2 (ht i).2)⟩

theorem HasDegrees.of_homeomorph (e : X ≃ₜ Y) (hs : HasDegrees p X s) : HasDegrees p Y s :=
  hasDegrees_of_rankENat fun i => (congrArg Cardinal.toENat (cohomologyIsoOfHomeomorph .rel
    (Smith.fieldCoeff.{0, u} (ZMod p)) i e preimage_empty).toLinearEquiv.rank_eq).trans
      (hs.rankENat_eq i)

/-- The property `X ∼ Sⁿ × Sᵐ` is invariant under homeomorphisms. -/
theorem IsCohomologySphereProduct.of_homeomorph {k : Type} [Field k] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {n m : ℕ}
    (h : IsCohomologySphereProduct k Y n m) : IsCohomologySphereProduct k X n m := by
  obtain ⟨a, b, hb, ha, hb'⟩ := h
  let f := cohomologyRingMap (R := k) e.continuous
  have hf : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.2
      ⟨cohomologyRingMap (R := k) e.symm.continuous, fun x => ?_, fun x => ?_⟩
    · exact (BorelCech.cohomologyRingMap_comp_eq _ _ continuous_id e.apply_symm_apply x).trans
        (BorelCech.cohomologyRingMap_eq_self _ (fun _ => rfl) x)
    · exact (BorelCech.cohomologyRingMap_comp_eq _ _ continuous_id e.symm_apply_apply x).trans
        (BorelCech.cohomologyRingMap_eq_self _ (fun _ => rfl) x)
  have h1 := fun (i : ℕ) (x : CohomologyGroup k Y i) =>
    (cohomologyRingMap_of e.continuous i x).symm
  refine ⟨groupMap (R := k) e.continuous n a, groupMap (R := k) e.continuous m b, ?_, ?_, ?_⟩
  · have h2 := hf.comp hb
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp h2
    simp only [Function.comp_apply, f, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (c j • ·) ?_
    rw [h1, h1]
    fin_cases j
    exacts [map_one f, rfl, rfl, map_mul f _ _]
  · rw [h1, ← map_mul, ha]
    split_ifs
    exacts [rfl, map_zero f]
  · rw [h1, ← map_mul, hb']
    split_ifs
    exacts [rfl, map_zero f]

/-- The product of the unit spheres `Sⁿ × Sᵐ` is a cohomology product of the spheres of dimensions
`m` and `n`. -/
theorem isCohomologySphereProduct_spheres_swap (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    IsCohomologySphereProduct (ZMod p) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m n :=
  (isCohomologySphereProduct_spheres p m n).of_homeomorph (Homeomorph.prodComm _ _)

end Cech

namespace CechBorel

open Cech

variable {G : Type} [Group G] (hG : Nat.card G = 3) {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X) {n m : ℕ}

include hG hX

/-- The cohomology of the fixed point set is finite-dimensional. -/
theorem finiteDimensional_fixedPoints_sphereProduct
    (h : IsCohomologySphereProduct (ZMod 3) X n m) (i : ℕ) :
    FiniteDimensional (ZMod 3) (PairGroup (ZMod 3) (fixedPoints G X) ∅ i) :=
  have := fun i => (h.finrank_eq i).1
  (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX fun _ hi => h.subsingleton hi).1 i

/-- **Actions of `ℤ₃` with fixed point set `point + P²(q)`**: let the group `G` of order 3 act on
the finitistic space `X ∼₃ Sⁿ × Sᵐ`, `n ≤ m`, with fixed point set `F ∼₃ point + P²(q)`, `q ≥ 1`.
Then `n`, `m` and `q` are even and `q < n` (cf. G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.9.1 (3) (p. 416)). -/
theorem sphereProduct_of_point_add_projectivePlane (hnm : n ≤ m)
    (h : IsCohomologySphereProduct (ZMod 3) X n m) {q : ℕ} (hq : 1 ≤ q)
    {D : Set (fixedPoints G X)} (hD : IsClopen D) (h1 : IsModCohomologyDisk 3 ↥Dᶜ ∅ 0)
    (h2 : IsCohomologyProjectiveSpace (ZMod 3) D 2 q) :
    Even n ∧ Even m ∧ Even q ∧ q < n := by
  have := finiteDimensional_fixedPoints_sphereProduct hG hX h
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc := h1.hasDegrees
  have hd := hasDegrees_projectivePlane hq h2
  have hF := HasDegrees.of_isClopen hD hd hc
  have : ConnectedSpace ↥Dᶜ := h1.connectedSpace
  have hne : (fixedPoints G X).Nonempty := ⟨_, (Classical.arbitrary ↥Dᶜ).1.2⟩
  have : Nonempty (fixedPoints G X) := hne.to_subtype
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl := Nat.le_zero.1 hnm
    have h3 := subsingleton_fixedPoints hG hX (N := 0) (fun i hi => h.subsingleton hi)
      (i := q) (by omega)
    exact absurd h3 (not_subsingleton_iff_nontrivial.2 (hF.nontrivial (by simp)))
  rcases fixedPoints_sphereProduct hG (by norm_num) hX hnm hm h with
    ⟨a, -, b, -, -, -, h3⟩ | ⟨-, -, a, ha, -, -, h3⟩ | ⟨hn, hm, a, ha, han, hae, C, hC, h3, h4⟩ |
      ⟨a, b, hab, C, hC, h3, h4⟩ | ⟨-, -, a, -, h3⟩ | ⟨-, -, -, a, -, -, C, hC, h3, h4⟩ |
      ⟨-, -, -, a, ha, -, -, h3⟩
  · have e := hF.unique h3.hasDegrees
    have e1 := congrArg Multiset.sum e
    have e2 : 2 * q ∈ ({0, a, b, a + b} : Multiset ℕ) := e ▸ by simp
    simp at e1 e2
    omega
  · have e := hF.unique (h3.hasDegrees ha)
    have e1 := congrArg Multiset.sum e
    have e2 : 2 * q ∈ (Multiset.range (3 + 1)).map (· * a) := e ▸ by simp
    simp [Multiset.range_succ] at e1 e2
    omega
  · have e := congrArg Multiset.sum (hF.unique (HasDegrees.of_isClopen hC
      (hasDegrees_projectivePlane ha h4) h3.hasDegrees))
    simp at e
    obtain rfl : q = a := by omega
    exact ⟨hn, hm, hae, han⟩
  · exfalso
    have hCd := h3.hasDegrees
    have e := hF.unique (HasDegrees.of_isClopen hC h3.hasDegrees h4.hasDegrees)
    have e1 := congrArg Multiset.sum e
    have e2 : 2 * q ∈ ({0, a} + {0, b} : Multiset ℕ) := e ▸ by simp
    simp at e1 e2
    have ha : a ≠ 0 := by omega
    have hC1 : PreconnectedSpace C := hCd.preconnectedSpace (by simp [ha.symm])
    have hD1 : PreconnectedSpace D := hd.preconnectedSpace (by
      simp [(show 0 ≠ q by omega), (show 0 ≠ 2 * q by omega)])
    have hCn : C.Nonempty := nonempty_coe_sort.1 (nonempty_of_isModCohomologySphere h3)
    have hC1 := isPreconnected_iff_preconnectedSpace.2 hC1
    have hD1 := isPreconnected_iff_preconnectedSpace.2 hD1
    have hD2 : IsPreconnected Dᶜ := isPreconnected_iff_preconnectedSpace.2 inferInstance
    have key : C = D ∨ C = Dᶜ := by
      obtain ⟨x, hx⟩ := hCn
      by_cases hxD : x ∈ D
      · exact .inl ((hC1.subset_isClopen hD ⟨x, hx, hxD⟩).antisymm
          (hD1.subset_isClopen hC ⟨x, hxD, hx⟩))
      · exact .inr ((hC1.subset_isClopen hD.compl ⟨x, hx, hxD⟩).antisymm
          (hD2.subset_isClopen hC ⟨x, hxD, hx⟩))
    rcases key with rfl | rfl
    · simpa using congrArg Multiset.card (hd.unique hCd)
    · simpa using congrArg Multiset.card (hc.unique hCd)
  · simpa using congrArg Multiset.card (hF.unique h3.hasDegrees)
  · simpa using congrArg Multiset.card
      (hF.unique (HasDegrees.of_isClopen hC h4.hasDegrees h3.hasDegrees))
  · simpa using congrArg Multiset.card (hF.unique (h3.hasDegrees ha))

/-- **Actions of `ℤ₃` with fixed point set `point + S^q`**: let the group `G` of order 3 act on
the finitistic space `X ∼₃ Sⁿ × Sᵐ`, `n ≤ m`, with fixed point set `F ∼₃ point + S^q`. Then
`n = m` is odd, `q` is even and `q < n` (cf. G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.9.1 (6) (p. 416)). -/
theorem sphereProduct_of_point_add_sphere (hnm : n ≤ m)
    (h : IsCohomologySphereProduct (ZMod 3) X n m) {q : ℕ}
    {D : Set (fixedPoints G X)} (hD : IsClopen D) (h1 : IsModCohomologyDisk 3 ↥Dᶜ ∅ 0)
    (h2 : IsModCohomologySphere 3 D q) : n = m ∧ Odd n ∧ Even q ∧ q < n := by
  have := finiteDimensional_fixedPoints_sphereProduct hG hX h
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF := HasDegrees.of_isClopen hD h2.hasDegrees h1.hasDegrees
  have : ConnectedSpace ↥Dᶜ := h1.connectedSpace
  have hne : (fixedPoints G X).Nonempty := ⟨_, (Classical.arbitrary ↥Dᶜ).1.2⟩
  have : Nonempty (fixedPoints G X) := hne.to_subtype
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl := Nat.le_zero.1 hnm
    have hK := fun i (hi : 0 < i) => h.subsingleton hi
    have hK' := fun i (hi : 0 < i) => subsingleton_fixedPoints hG hX (N := 0) hK hi
    have := fun i => (h.finrank_eq i).1
    have hq : q = 0 := by
      by_contra hq
      exact absurd (hK' q (by omega)) (not_subsingleton_iff_nontrivial.2 (hF.nontrivial (by simp)))
    subst hq
    have h3 := evenRank_sub_oddRank_dvd hG hX (K := 1) (fun i hi => hK i (by omega))
      fun i hi => hK' i (by omega)
    have e1 : ∀ i, cohomologyRank 3 X i = _ := fun i => (h.hasDegrees i).2
    have e2 : ∀ i, cohomologyRank 3 (fixedPoints G X) i = _ := fun i => (hF i).2
    simp [evenRank, oddRank, e1, e2] at h3
  rcases fixedPoints_sphereProduct hG (by norm_num) hX hnm hm h with
    ⟨a, -, b, -, -, -, h3⟩ | ⟨-, -, a, ha, -, -, h3⟩ | ⟨-, -, a, ha, -, -, C, hC, h3, h4⟩ |
      ⟨a, b, -, C, hC, h3, h4⟩ | ⟨-, -, a, -, h3⟩ | ⟨-, hnm, hn, a, han, hae, C, hC, h3, h4⟩ |
      ⟨-, -, -, a, ha, -, -, h3⟩
  · simpa using congrArg Multiset.card (hF.unique h3.hasDegrees)
  · simpa using congrArg Multiset.card (hF.unique (h3.hasDegrees ha))
  · simpa using congrArg Multiset.card (hF.unique (HasDegrees.of_isClopen hC
      (hasDegrees_projectivePlane ha h4) h3.hasDegrees))
  · simpa using congrArg Multiset.card
      (hF.unique (HasDegrees.of_isClopen hC h3.hasDegrees h4.hasDegrees))
  · simpa using congrArg Multiset.card (hF.unique h3.hasDegrees)
  · have e := congrArg Multiset.sum
      (hF.unique (HasDegrees.of_isClopen hC h4.hasDegrees h3.hasDegrees))
    simp at e
    exact ⟨hnm, hn, e ▸ hae, e ▸ han⟩
  · have e := hF.unique (hasDegrees_projectivePlane ha h3)
    have e1 := congrArg Multiset.sum e
    have e2 : q ∈ ({0, a, 2 * a} : Multiset ℕ) := e ▸ by simp
    simp at e1 e2
    omega

end CechBorel

end TopComb
