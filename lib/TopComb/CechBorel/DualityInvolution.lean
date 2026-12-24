module

public import TopComb.CechBorel.DualityProducts

/-!
# Involutions on cohomology products of two spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.8.1 (p. 410): the mod 2
cohomology ring of the fixed point set `F ≠ ∅` of an involution on a finitistic space with the mod 2
cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`, is that of

1. `S^q × S^r` with `q ≤ n`, `r ≤ m`, or
2. `P²(q) # −P²(q)` with `q ≤ n`, or
3. `P³(q)` with `q < n`, or
4. the disjoint union of a point and `P²(q)` with `q < n`, or
5. the disjoint union of `S^q` and `S^r` with `q, r ≤ m`, or
6. `S^q`

(`CechBorel.involution_sphereProduct`). The proof follows the ranks: the total rank of `F` is even
and at most four, by Theorems III.7.9 and III.7.10. If it is two, then `F` is a cohomology sphere.
If it is four, then `X` is totally nonhomologous to zero; for `n ≥ 1` the components of `F` are
Poincaré duality spaces by Theorem VII.6.1, and connected Poincaré duality spaces of total rank at
most four are classified in `TopComb.CechBorel.DualityClassification`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

namespace Cech

section Constants

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y]

/-- If `Ȟ⁰(Y; k)` has dimension one, then the classes of degree zero are the constants. -/
theorem exists_smul_one_eq_of_finrank_eq_one [Nonempty Y]
    (h : finrank k (PairGroup k Y ∅ 0) = 1) (y : PairGroup k Y ∅ 0) :
    ∃ c : k, y = c • one PUnit.{1} Y k := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (one_ne_zero_of_nonempty (k := k) (Y := Y))).1
    h y
  exact ⟨c, hc.symm⟩

theorem finrank_zero_eq_one_of_connectedSpace [T2Space Y] [ConnectedSpace Y] :
    finrank k (PairGroup k Y ∅ 0) = 1 :=
  finrank_eq_one (one PUnit.{1} Y k) (one_ne_zero_of_nonempty (k := k) (Y := Y))
    exists_smul_one_eq_of_connectedSpace

/-- If `Ȟ⁰(Y; k)` has dimension one and the other groups vanish, then all classes are constants. -/
theorem exists_eq_algebraMap [Nonempty Y] (h : finrank k (PairGroup k Y ∅ 0) = 1)
    (h' : ∀ i, 0 < i → Subsingleton (PairGroup k Y ∅ i)) (y : CohomologyRing k Y) :
    ∃ c : k, y = algebraMap k _ c := by
  obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one h (y 0)
  refine ⟨c, Eq.trans ?_ (DirectSum.algebraMap_apply _ _ c).symm⟩
  refine DFinsupp.ext fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact hc.trans (DirectSum.of_eq_same (β := CohomologyGroup k Y) 0 _).symm
  · have := h' i hi
    exact Subsingleton.elim (α := PairGroup k Y ∅ i) _ _

/-- A nonempty space of total rank one is acyclic. -/
theorem finrank_of_totalRank_one [Nonempty Y] {N : ℕ}
    (hfin : ∀ i, FiniteDimensional k (PairGroup k Y ∅ i))
    (hN : ∀ i > N, Subsingleton (PairGroup k Y ∅ i)) (h : totalRank k Y N = 1) (i : ℕ) :
    finrank k (PairGroup k Y ∅ i) = if i = 0 then 1 else 0 := by
  obtain ⟨q, -, e⟩ := exists_eq_ite_of_sum_eq_one (h := fun i => finrank k (PairGroup k Y ∅ i))
    (fun i hi => by have := hN i hi; exact finrank_zero_of_subsingleton) h
  have h0 : finrank k (PairGroup k Y ∅ 0) ≠ 0 := fun h =>
    one_ne_zero_of_nonempty (k := k) (Y := Y)
      (@Subsingleton.elim _ (finrank_zero_iff.1 h) _ _)
  obtain rfl : q = 0 := by
    by_contra hq
    exact h0 ((e 0).trans (ite_eq_right (Ne.symm hq)))
  exact e i

theorem totalRank_of_isEmpty [IsEmpty Y] (N : ℕ) : totalRank k Y N = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have : Subsingleton (PairGroup k Y ∅ i) :=
      subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) ∅ .rel (Smith.fieldCoeff.{0, u} k) i
    exact finrank_zero_of_subsingleton

end Constants

end Cech

namespace CechBorel

open TopComb.Cech

attribute [local instance] fixedAction

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] (hX : Finitistic X)
  {n m : ℕ} (hnm : n ≤ m) (h : IsCohomologySphereProduct (ZMod 2) X n m)

include hG hX hnm h in
/-- **Open and closed parts of total rank two** of the fixed point set are cohomology spheres of
dimension at most `m`. -/
theorem exists_sphere_part (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X))
    {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D)
    (hr : totalRank (ZMod 2) D (n + m) = 2) : ∃ q ≤ m, IsModCohomologySphere 2 D q := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hne : Nonempty D := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [totalRank_of_isEmpty] at hr
    omega
  obtain ⟨q, -, hq⟩ := exists_isModCohomologySphere 2 (Y := D) (N := n + m)
    (finiteDimensional_of_isClopen hD) (fun i hi => subsingleton_of_isClopen hD
      (subsingleton_fixedPoints hG hX hN hi)) hr
  refine ⟨q, ?_, hq⟩
  by_contra hqm
  obtain ⟨a, b, hb, -, -⟩ := h
  have hs := subsingleton_of_low_degrees hG hX hT hb hN hnm hD (Set.nonempty_coe_sort.1 hne)
    (fun i hi him => by
      have e := hq i
      rw [ite_eq_right hi.ne', ite_eq_right (by omega)] at e
      exact rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 e)) (by omega : 0 < q)
  have e := hq q
  rw [ite_eq_right (by omega), ite_eq_left rfl] at e
  exact absurd ((rankENat_eq_zero (k := ZMod 2) (A := CohomologyGroup (ZMod 2) D q)).symm.trans e)
    (by simp)

include hG hX h in
/-- **The case `n = 0 < m`**: the fixed point set splits along the two components of `X` into two
parts of total rank two. -/
theorem exists_parts_of_zero (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) (hn : n = 0)
    (hm : 0 < m) (x : MulAction.fixedPoints G X)
    (hr : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 4) :
    ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ totalRank (ZMod 2) D (n + m) = 2 ∧
      totalRank (ZMod 2) ↥Dᶜ (n + m) = 2 := by
  subst hn
  have hN := fun i (hi : i > 0 + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hC : IsClopen (connectedComponent (x : X)) :=
    isClopen_connectedComponent_of_finite (k := ZMod 2) (x : X)
  have h2 : finrank (ZMod 2) (PairGroup (ZMod 2) X ∅ 0) = 2 := by
    rw [(h.finrank_eq 0).2, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  have : ConnectedSpace (connectedComponent (x : X)) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have h1 : finrank (ZMod 2) (PairGroup (ZMod 2) (connectedComponent (x : X)) ∅ 0) = 1 :=
    finrank_zero_eq_one_of_connectedSpace
  have h1' : finrank (ZMod 2) (PairGroup (ZMod 2) ↥(connectedComponent (x : X))ᶜ ∅ 0) = 1 := by
    have := finrank_eq_add_compl (k := ZMod 2) hC 0
    omega
  obtain ⟨a, b, hb, -, -⟩ := h
  -- parts of `F` in subspaces of `X` with `Ȟ⁰ = ℤ₂`
  have key : ∀ (E : Set X), finrank (ZMod 2) (PairGroup (ZMod 2) E ∅ 0) = 1 →
      IsClopen (Subtype.val ⁻¹' E : Set (MulAction.fixedPoints G X)) →
      totalRank (ZMod 2) ↥(Subtype.val ⁻¹' E : Set (MulAction.fixedPoints G X)) (0 + m) ≤ 2 := by
    intro E hE hEc
    by_cases hne : (Subtype.val ⁻¹' E : Set (MulAction.fixedPoints G X)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have : Nonempty E := ⟨⟨y, hy⟩⟩
      have hval : Continuous (Subtype.val : MulAction.fixedPoints G X → X) := continuous_subtype_val
      have hvalE : Continuous (Subtype.val : E → X) := continuous_subtype_val
      have hvalD : Continuous (Subtype.val : (Subtype.val ⁻¹' E :
        Set (MulAction.fixedPoints G X)) → MulAction.fixedPoints G X) := continuous_subtype_val
      let r : (Subtype.val ⁻¹' E : Set (MulAction.fixedPoints G X)) → E := fun y => ⟨y.1.1, y.2⟩
      have hrc : Continuous r := (hval.comp hvalD).subtype_mk _
      obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one hE (groupMap hvalE 0 a)
      have hfin := fun i => finiteDimensional_of_isClopen (k := ZMod 2) hEc i
      refine totalRank_le_two hG hX hT hb hN hEc ⟨y, hy⟩ (c := c) ?_
        fun i hi => subsingleton_fixedPoints hG hX hN hi
      have e₁ := groupMap_comp (R := ZMod 2) hvalD hval (hval.comp hvalD) a
      have e₂ := groupMap_comp (R := ZMod 2) hrc hvalE (hval.comp hvalD) a
      refine e₁.symm.trans (e₂.trans ?_)
      rw [hc, map_smul, groupMap_one]
    · have : IsEmpty ↥(Subtype.val ⁻¹' E : Set (MulAction.fixedPoints G X)) :=
        ⟨fun y => hne ⟨y.1, y.2⟩⟩
      rw [totalRank_of_isEmpty]
      exact Nat.zero_le 2
  have hD : IsClopen (Subtype.val ⁻¹' connectedComponent (x : X) :
      Set (MulAction.fixedPoints G X)) := hC.preimage continuous_subtype_val
  have k₁ := key _ h1 hD
  have k₂ := key _ h1' hD.compl
  have k₃ := (totalRank_eq_add_compl (k := ZMod 2) hD (0 + m)).symm.trans hr
  have k₄ : totalRank (ZMod 2) ↥(Subtype.val ⁻¹' connectedComponent (x : X) :
      Set (MulAction.fixedPoints G X))ᶜ (0 + m) ≤ 2 := k₂
  exact ⟨_, hD, by omega, by omega⟩

include hG hX hnm h in
/-- **The connected case**: for `n ≥ 1` a connected fixed point set of total rank four has the
cohomology ring of `S^q × S^r`, `P³(q)` or `P²(q) # −P²(q)`. -/
theorem connected_case (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) (hn : 1 ≤ n)
    [ConnectedSpace (MulAction.fixedPoints G X)]
    (hr : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 4) :
    (∃ q ≤ n, ∃ r ≤ m, IsCohomologySphereProduct (ZMod 2) (MulAction.fixedPoints G X) q r) ∨
    (∃ q, 1 ≤ q ∧ q ≤ n ∧ IsCohomologyProjectiveSum (ZMod 2) (MulAction.fixedPoints G X) q) ∨
    ∃ q, 1 ≤ q ∧ q < n ∧ IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) 3 q := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  have hle := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).2
  have hPX := h.isPoincareDualityPair hn (hn.trans hnm)
  obtain ⟨x⟩ : Nonempty (MulAction.fixedPoints G X) := inferInstance
  -- `F` is a Poincaré duality space
  obtain ⟨-, s, hs, hP, -, -⟩ :=
    isPoincareDualityPair_fixedPoints hG hX hPX (smul_empty_subset (G := G)) hT x
  have hx : connectedComponent x = Set.univ :=
    Set.eq_univ_of_univ_subset
      (isPreconnected_univ.subset_connectedComponent (Set.mem_univ x))
  have hF : IsPoincareDualityPair (ZMod 2) (MulAction.fixedPoints G X) ∅ s :=
    IsPoincareDualityPair.of_homeomorph (Y := connectedComponent x) hP
      ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _))
  have hrs : ∑ i ∈ Finset.range (s + 1),
      finrank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i) = 4 := by
    refine Eq.trans ?_ hr
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    have := hF.subsingleton i (by simpa using hi)
    exact finrank_zero_of_subsingleton
  obtain ⟨q, q', hq, hqq, e, hcases⟩ := classification_of_finrank_four hF
    finrank_zero_eq_one_of_connectedSpace hrs
  -- the degrees
  have hqN : q + q' ≤ n + m := by
    by_contra hlt
    have := hV (q + q') (by omega)
    have e' := e (q + q')
    rw [finrank_zero_of_subsingleton, ite_eq_left (rfl : q + q' = q + q')] at e'
    omega
  have hsum : ∀ j, ∑ i ∈ Finset.Ico j (n + m + 1),
      finrank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ i) =
        (((if j ≤ q + q' then 1 else 0) + if j ≤ q' then 1 else 0) + if j ≤ q then 1 else 0) +
          if j ≤ 0 then 1 else 0 := fun j => by
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite,
      sum_Ico_ite]
    simp only [hqN, (by omega : q' ≤ n + m), (by omega : q ≤ n + m), Nat.zero_le, and_true]
  have hq'm : q' ≤ m := by
    by_contra hlt
    have h₁ := hle (m + 1)
    rw [hsum, h.sum_Ico] at h₁
    split_ifs at h₁ <;> omega
  have hqn : q ≤ n := by
    by_contra hlt
    have h₁ := hle (n + 1)
    rw [hsum, h.sum_Ico] at h₁
    split_ifs at h₁ <;> omega
  rcases hcases with hcase | hcase | ⟨rfl, hcase⟩
  · exact Or.inl ⟨q, hqn, q', hq'm, hcase⟩
  · refine Or.inr (Or.inr ⟨q, hq, ?_, hcase⟩)
    by_contra hlt
    obtain ⟨a, b, hb, ha2, -⟩ := h
    rw [ite_eq_right (by omega)] at ha2
    obtain ⟨hlow, hsq⟩ := hcase.low_degrees (by omega) hq hn (not_lt.1 hlt)
    have hid : ∀ y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X),
        cohomologyRingMap (R := ZMod 2) continuous_id y = y := fun y =>
      DFinsupp.ext fun i => (cohomologyRingMap_apply _ y i).trans (groupMap_id _ _)
    refine false_of_low_degrees hG hX hT hb hN hn (hn.trans hnm) ha2
      (f := id) continuous_id (C := PUnit.{u + 1}) (g := fun _ => x) continuous_const
      (fun y y' hy _ => (hid y).symm.trans (hy.trans (hid y')))
      exists_algebraMap_eq_of_connectedSpace (fun y => ?_) hlow hsq
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_point y
    exact ⟨c, hc.symm⟩
  · exact Or.inr (Or.inl ⟨q, hq, hqn, hcase⟩)

include hG hX hnm h in
/-- **The case of a component of total rank three**: for `n ≥ 1` it is a cohomology projective plane
`P²(q)`, `q < n`, and the rest of the fixed point set is acyclic. -/
theorem projective_component_case (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) (hn : 1 ≤ n)
    (x : MulAction.fixedPoints G X)
    (h₃ : totalRank (ZMod 2) (connectedComponent x) (n + m) = 3)
    (h₁ : totalRank (ZMod 2) ↥(connectedComponent x)ᶜ (n + m) = 1) :
    IsClopen (connectedComponent x) ∧ IsModCohomologyDisk 2 ↥(connectedComponent x)ᶜ ∅ 0 ∧
      ∃ q, 1 ≤ q ∧ q < n ∧ IsCohomologyProjectiveSpace (ZMod 2) (connectedComponent x) 2 q := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  have hPX := h.isPoincareDualityPair hn (hn.trans hnm)
  obtain ⟨hD, s, hs, hP, -, -⟩ :=
    isPoincareDualityPair_fixedPoints hG hX hPX (smul_empty_subset (G := G)) hT x
  have hP : IsPoincareDualityPair (ZMod 2) (connectedComponent x) ∅ s := hP
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hrs : ∑ i ∈ Finset.range (s + 1),
      finrank (ZMod 2) (PairGroup (ZMod 2) (connectedComponent x) ∅ i) = 3 := by
    refine Eq.trans ?_ h₃
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    have := hP.subsingleton i (by simpa using hi)
    exact finrank_zero_of_subsingleton
  obtain ⟨q, hq, -, hcase⟩ := isCohomologyProjectiveSpace_of_finrank_three hP
    finrank_zero_eq_one_of_connectedSpace hrs
  -- the complement is acyclic
  have hne : Nonempty ↥(connectedComponent x)ᶜ := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [totalRank_of_isEmpty] at h₁
    omega
  have hfC := fun i => finiteDimensional_of_isClopen (k := ZMod 2) hD.compl i
  have e := finrank_of_totalRank_one hfC
    (fun i hi => subsingleton_of_isClopen hD.compl (hV i hi)) h₁
  refine ⟨hD, fun i => ?_, q, hq, ?_, hcase⟩
  · exact (rankENat_eq_finrank (M := PairGroup (ZMod 2) ↥(connectedComponent x)ᶜ ∅ i)).trans
      (congrArg _ (e i))
  by_contra hlt
  obtain ⟨a, b, hb, ha2, -⟩ := h
  rw [ite_eq_right (by omega)] at ha2
  obtain ⟨hlow, hsq⟩ := hcase.low_degrees le_rfl hq hn (not_lt.1 hlt)
  exact false_of_low_degrees hG hX hT hb hN hn (hn.trans hnm) ha2
    (f := (Subtype.val : connectedComponent x → _)) continuous_subtype_val
    (g := (Subtype.val : ↥(connectedComponent x)ᶜ → _)) continuous_subtype_val
    (fun y y' hy hy' => ext_partMap hD hy hy') exists_algebraMap_eq_of_connectedSpace
    (exists_eq_algebraMap ((e 0).trans (ite_eq_left rfl)) fun i hi =>
      finrank_zero_iff.1 ((e i).trans (ite_eq_right hi.ne'))) hlow hsq

include hG hX hnm h in
/-- **Theorem VII.8.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 410). Let `X`
be a finitistic paracompact Hausdorff space with the mod 2 cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`,
and let the group `G` of order two act on `X` with fixed point set `F ≠ ∅`. Then the mod 2
cohomology ring of `F` is that of one of the following spaces:

1. `S^q × S^r`, `0 ≤ q ≤ n`, `0 ≤ r ≤ m`;
2. `P²(q) # −P²(q)`, `1 ≤ q ≤ n`: it is generated by `u`, `v` of degree `q` with `u v = 0` and
   `u² = −v² ≠ 0`;
3. `P³(q)`, `1 ≤ q < n`;
4. the disjoint union of a point and `P²(q)`, `1 ≤ q < n`;
5. the disjoint union of `S^q` and `S^r`, `0 ≤ q ≤ m`, `0 ≤ r ≤ m`;
6. `S^q`.

In the cases 4 and 5 there is a decomposition of `F` into two open and closed parts with the
cohomology of the summands. -/
theorem involution_sphereProduct [Nonempty (MulAction.fixedPoints G X)] :
    (∃ q ≤ n, ∃ r ≤ m, IsCohomologySphereProduct (ZMod 2) (MulAction.fixedPoints G X) q r) ∨
    (∃ q, 1 ≤ q ∧ q ≤ n ∧ IsCohomologyProjectiveSum (ZMod 2) (MulAction.fixedPoints G X) q) ∨
    (∃ q, 1 ≤ q ∧ q < n ∧
      IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) 3 q) ∨
    (∃ q, 1 ≤ q ∧ q < n ∧ ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk 2 ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod 2) D 2 q) ∨
    (∃ q ≤ m, ∃ r ≤ m, ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
      IsModCohomologySphere 2 D q ∧ IsModCohomologySphere 2 ↥Dᶜ r) ∨
    ∃ q, IsModCohomologySphere 2 (MulAction.fixedPoints G X) q := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  obtain ⟨hf, hle⟩ := finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  obtain ⟨x⟩ := ‹Nonempty (MulAction.fixedPoints G X)›
  have : Nonempty (MulAction.fixedPoints G X) := ⟨x⟩
  -- the total rank of the fixed point set is two or four
  have h₀ : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) ≤ 4 := by
    have := hle 0
    rw [← Finset.range_eq_Ico] at this
    exact this.trans h.totalRank_eq.le
  have h₁ := totalRank_pos (k := ZMod 2) (Y := MulAction.fixedPoints G X) (n + m)
  have h₂ := totalRank_fixedPoints_modEq hG hX hN
  rw [h.totalRank_eq] at h₂
  have h₂' : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) % 2 = 0 := h₂
  by_cases hr2 : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 2
  · obtain ⟨q, -, hq⟩ := exists_isModCohomologySphere 2 hf hV hr2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq⟩))))
  have hr : totalRank (ZMod 2) (MulAction.fixedPoints G X) (n + m) = 4 := by omega
  have hT : TotallyNonhomologous (G := G) 2 (∅ : Set X) :=
    (sum_finrank_fixed_eq_iff 2 hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX (n + m) hN).1
      (hr.trans h.totalRank_eq.symm)
  have hfive : (∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
      totalRank (ZMod 2) D (n + m) = 2 ∧ totalRank (ZMod 2) ↥Dᶜ (n + m) = 2) →
      ∃ q ≤ m, ∃ r ≤ m, ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
        IsModCohomologySphere 2 D q ∧ IsModCohomologySphere 2 ↥Dᶜ r := by
    rintro ⟨D, hD, h₁, h₂⟩
    obtain ⟨q, hq, hq'⟩ := exists_sphere_part hG hX hnm h hT hD h₁
    obtain ⟨r, hr, hr'⟩ := exists_sphere_part hG hX hnm h hT hD.compl h₂
    exact ⟨q, hq, r, hr, D, hD, hq', hr'⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hfive ?_)))))
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hone : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y],
          totalRank (ZMod 2) Y (n + m) = 1 := fun {Y} _ _ _ => by
        rw [hn, hm, totalRank, Finset.sum_range_one]
        exact finrank_zero_eq_one_of_connectedSpace
      rcases exists_decomposition_of_finrank_four hr with hc | hD | ⟨y, hy, -⟩
      · rw [hone] at hr
        omega
      · exact hD
      · have : ConnectedSpace (connectedComponent y) :=
          isConnected_iff_connectedSpace.1 isConnected_connectedComponent
        rw [hone] at hy
        omega
    · exact exists_parts_of_zero hG hX h hT hn hm x hr
  · rcases exists_decomposition_of_finrank_four hr with hc | hD | ⟨y, hy, hy'⟩
    · rcases connected_case hG hX hnm h hT hn hr with hc | hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hfive hD)))))
    · obtain ⟨hD, hd, q, hq, hqn, hP⟩ := projective_component_case hG hX hnm h hT hn y hy hy'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, hqn, _, hD, hd, hP⟩)))

end CechBorel

end TopComb
