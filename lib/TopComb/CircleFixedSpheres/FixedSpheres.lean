module

public import TopComb.CircleFixedSpheres.FixedPairs
public import TopComb.ClassifyingSpaces.CircleActions.EulerComplexes

/-!
# The fixed points of a circle action on a cohomology sphere

Let the circle `G = S¹` act on a space `X` with the cohomology of `Sⁿ`, coefficients in a field `K`.
Suppose that the restriction of the Borel cohomology to the fixed point set `X^G` is an isomorphism
after inverting `t ∈ H²(BG; K)`.

* `TopComb.CircleEuler.isEmpty_or_sphereAction`: `X^G` is empty or a cohomology sphere of a
  dimension `r ≤ n` with `n - r` even. So the hypotheses `TopComb.CircleEuler.SphereAction` of the
  theory of Euler classes hold without an assumption on `X^G`;
* `TopComb.CircleEuler.isEmpty_or_sphereAction_of_complex`: this applies to `S¹`-complexes of
  finite dimension with finitely many isotropy groups, if `K` has characteristic zero. The number of
  cells is arbitrary;
* `TopComb.CircleEuler.sphereAction_of_complex_of_ne_zero`: a nonzero class of `H̃ʳ(X^G; K)`
  determines the dimension of the fixed sphere.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.23), p. 202, for `p = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction Set Module

namespace TopComb.CircleEuler

open CircleBorel

variable {K : Type} [Field K]

section Recognition

variable {Y : Type} [TopologicalSpace Y]

/-- A nonempty space whose Betti numbers have the sum two is a cohomology sphere. -/
theorem exists_isSphere_of_finrank_eq_two [Nonempty Y]
    [FiniteDimensional K (CohomologyRing K (TopCat.of Y))]
    (h : finrank K (CohomologyRing K (TopCat.of Y)) = 2) : ∃ r, IsSphere K Y r := by
  have hf (i : ℕ) : FiniteDimensional K (OrdinaryGroup K Y i) :=
    GradedDimensions.finite_component (V := OrdinaryGroup K Y) i
  obtain ⟨N, hN⟩ := GradedDimensions.exists_subsingleton_of_finite (k := K)
    (V := OrdinaryGroup K Y)
  have hb := (GradedDimensions.finite_and_finrank_eq hN hf).2.symm.trans h
  have hs (i : ℕ) (hi : finrank K (OrdinaryGroup K Y i) = 0) : Subsingleton (OrdinaryGroup K Y i) :=
    finrank_zero_iff.1 hi
  have h0 : 0 < finrank K (OrdinaryGroup K Y 0) := by
    have : Nontrivial (OrdinaryGroup K Y 0) := ⟨_, _, Volovikov.singularCohomologyZeroOne_ne_zero
      (F := K) (X := TopCat.of Y) (Classical.arbitrary Y)⟩
    exact finrank_pos
  rw [Finset.sum_range_succ'] at hb
  by_cases h2 : finrank K (OrdinaryGroup K Y 0) = 2
  · have hz : ∑ i ∈ Finset.range N, finrank K (OrdinaryGroup K Y (i + 1)) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hz
    refine ⟨0, h2, fun h ↦ absurd h (lt_irrefl 0), fun j hj _ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases hjn : j < N
    · exact hs _ (hz j (Finset.mem_range.2 hjn))
    · exact hN _ (by omega)
  · have hz : ∑ i ∈ Finset.range N, finrank K (OrdinaryGroup K Y (i + 1)) = 1 := by omega
    obtain ⟨r, hr, hr1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hr] at hz
    have hz' : ∑ i ∈ (Finset.range N).erase r, finrank K (OrdinaryGroup K Y (i + 1)) = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff] at hz'
    refine ⟨r + 1, ?_, fun _ ↦ by omega, fun j hj hjr ↦ ?_⟩
    · rw [ite_eq_right r.succ_ne_zero]
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      by_cases hjn : j < N
      · exact hs _ (hz' j (Finset.mem_erase.2 ⟨fun e ↦ hjr (congrArg _ e), Finset.mem_range.2 hjn⟩))
      · exact hN _ (by omega)

/-- The dimension of a cohomology sphere is determined by a nonzero reduced class. -/
theorem IsSphere.eq_of_reduced_ne_zero {n r : ℕ} (h : IsSphere K Y n) {u : Reduced K Y r}
    (hu : u ≠ 0) : r = n := by
  by_contra hr
  have := h.subsingleton_reduced hr
  exact hu (Subsingleton.elim _ _)

/-- An empty space has no nonzero reduced class. -/
theorem nonempty_of_reduced_ne_zero {r : ℕ} {u : Reduced K Y r} (hu : u ≠ 0) : Nonempty Y := by
  by_contra hY
  have := not_nonempty_iff.1 hY
  have : Subsingleton (OrdinaryGroup K Y r) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K (ModuleCat.of K K) (TopCat.of Y) r)
  exact hu (Subsingleton.elim _ _)

/-- The Betti numbers of a cohomology sphere have the sum two. -/
theorem IsSphere.sum_finrank {n : ℕ} (h : IsSphere K Y n) :
    ∑ i ∈ Finset.range (n + 1), finrank K (OrdinaryGroup K Y i) = 2 := by
  cases n with
  | zero => rw [Finset.sum_range_one, h.1, ite_eq_left rfl]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', h.1, ite_eq_right n.succ_ne_zero,
      h.2.1 n.succ_pos, Finset.sum_eq_zero fun i hi ↦ ?_]
    rw [Finset.mem_range] at hi
    have := h.2.2 (i + 1) i.succ_pos (by omega)
    exact finrank_zero_of_subsingleton

end Recognition

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] {n : ℕ}

/-- The total cohomology of the fixed points of a circle action on a cohomology sphere has dimension
two, if there is a fixed point. -/
theorem IsSphere.finrank_fixedSet (h : IsSphere K X n) (hF : (fixedPoints Circle X).Nonempty)
    (hloc : IsCircleLocalIso K (fixedSetSubMulAction Circle X)) :
    FiniteDimensional K (CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X))) ∧
      finrank K (CohomologyRing K (TopCat.of (fixedSetSubMulAction Circle X))) = 2 := by
  have hf := h.finiteDimensional
  have hfB (i : ℕ) : FiniteDimensional K (BorelGroup K X i) := (dimension_borel hf i).1
  have hinj := h.injective_chernCup hF
  have hb (i : ℕ) (hi : n ≤ i) : Function.Bijective (chernCup K X i) := by
    have := h.subsingleton_above (show n < i + 2 by omega)
    exact ⟨hinj i, fun y ↦ (exact_chernCup_toFiber K X i y).1 (Subsingleton.elim _ _)⟩
  have h₂ (i : ℕ) := exact_toFiber_gysinDelta K X (i + 1) i rfl
  have h₃ (i : ℕ) := exact_gysinDelta_chernCup K X i
  have hshift (x : CohomologyRing K (TopCat.of (Base X))) :
      baseClass K X * x = GysinRanks.shift (chernCup K X) x := by
    refine PairCohomology.directSum_ext_apply (K := K)
      (AddMonoidHom.mulLeft (baseClass K X)) (GysinRanks.shift (chernCup K X)).toAddMonoidHom
      (fun n z ↦ ?_) x
    exact (cohomologyOf_chernCup z).symm.trans (GysinRanks.shift_lof n z).symm
  have hk := (fixedSpecialization_of_localIso hloc).2
  have hd := GysinRanks.finrank_specialization (r := n + 1) (c := chernCup K X)
    (Θ := (fixedSpecialization K X).toLinearMap) (fixedSpecialization_of_localIso hloc).1
    (fun x ↦ (hk x).trans (exists_congr fun z ↦ by rw [sub_mul, one_mul, hshift]))
    (fun _ _ y hi ↦ fixedSpecialization_parity K y hi) fun i hi ↦ hb i (by omega)
  refine ⟨hd.1, hd.2.trans ?_⟩
  have ht := (GysinRanks.tfae (exact_chernCup_toFiber K X) h₂ h₃ (fun _ ↦ injective_toFiber K X)
    (surjective_toFiber_zero K X) fun i ↦ h.subsingleton_above).out 1 2
  rw [ht.1 (fun j ↦ ?_) (n + 1) n.lt_succ_self, h.sum_finrank]
  cases j with
  | zero => exact surjective_toFiber_zero K X
  | succ j => exact (GysinRanks.surjective_iff_injective h₂ h₃ j).2 (hinj j)

/-- **The fixed points of a circle action on a cohomology sphere** (P. A. Smith), in singular
cohomology and under the hypotheses of the localization theorem: the fixed point set is empty or a
cohomology sphere of a dimension `r ≤ n` with `n - r` even, where `n` is the dimension of `X`. -/
theorem isEmpty_or_sphereAction (h : IsSphere K X n)
    (hloc : IsCircleLocalIso K (fixedSetSubMulAction Circle X)) :
    fixedPoints Circle X = ∅ ∨ ∃ r ≤ n, SphereAction K X n r ∧ Even (n - r) := by
  rcases (fixedPoints Circle X).eq_empty_or_nonempty with hF | hF
  · exact .inl hF
  have : Nonempty (fixedSetSubMulAction Circle X) := hF.to_subtype
  obtain ⟨hfin, h2⟩ := h.finrank_fixedSet hF hloc
  obtain ⟨r, hr⟩ := exists_isSphere_of_finrank_eq_two h2
  have hS : SphereAction K X n r := ⟨h, hr, hloc⟩
  exact .inr ⟨r, hS.le, hS, hS.even_sub⟩

end Fixed

section Complex

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (L : GCWComplex Circle (univ : Set X)) (K) [CharZero K] {d : ℕ} (hd : L.skeletonLT d = univ)
  (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) {n : ℕ}

include L hd hfin

/-- **The fixed points of an** `S¹`**-complex which is a cohomology sphere.** Let `X` be an
`S¹`-complex of finite dimension with finitely many isotropy groups and with the cohomology of `Sⁿ`,
coefficients in a field of characteristic zero. Then `X^G` is empty or a cohomology sphere of a
dimension `r ≤ n` with `n - r` even, and the hypotheses for the theory of Euler classes hold. -/
theorem isEmpty_or_sphereAction_of_complex (hX : IsSphere K X n) :
    fixedPoints Circle X = ∅ ∨ ∃ r ≤ n, SphereAction K X n r ∧ Even (n - r) :=
  isEmpty_or_sphereAction hX (isCircleLocalIso_of_complex L K hd hfin)

/-- A nonzero reduced class of degree `r` on the fixed point set shows that the fixed point set is a
cohomology sphere of dimension `r`. -/
theorem sphereAction_of_complex_of_ne_zero (hX : IsSphere K X n) {r : ℕ}
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) : SphereAction K X n r := by
  rcases isEmpty_or_sphereAction_of_complex K L hd hfin hX with hF | ⟨m, -, h, -⟩
  · obtain ⟨x⟩ := nonempty_of_reduced_ne_zero hu
    exact (hF ▸ x.2 : (x : X) ∈ (∅ : Set X)).elim
  · obtain rfl := h.fixed.eq_of_reduced_ne_zero hu
    exact h

end Complex

end TopComb.CircleEuler
