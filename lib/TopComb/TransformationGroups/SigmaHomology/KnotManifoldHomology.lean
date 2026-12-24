module

public import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology
public import TopComb.TransformationGroups.KnotManifoldKnot
public import TopComb.TransformationGroups.KnotSpaceConverse

/-!
# The homology of the knot manifolds `M^{2n+1}(Σ)`

The remarks of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
on Theorem V.11.5 (p. 291). Let `A ⊂ S³` be a tame knot, let `M` be the amenable `O(n)`-space over
`D⁴`, `n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `S³ - A` and `O(n)/O(n - 2)`
in the interior, and let `N` be the double covering of `S³` branched along `A`.

* `TopComb.isLocallyEuclidean_knotSpace`: `M` is a closed `(2n + 1)`-manifold.
* `TopComb.finite_and_odd_cohomology_knotSpace`: `Hⁿ⁺¹(M; ℤ)` is finite of odd order.
* `TopComb.nonempty_homology_knotSpace_equiv`: `H_n(M) ≅ Hⁿ⁺¹(M) ≅ H²(N) ≅ H₁(N)` for odd `n`.
* `TopComb.homology_knotSpace_of_odd`: the other homology groups of `M` for odd `n`.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech Metric CategoryTheory

namespace TopComb

section Ball

variable
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (1 + 2))) (1 + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 1)) 1)
  (hflat : ∀ a ∈ A, IsLocallyFlatAt 1 A a) (eA : A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] in
include eA in
/-- A knot is a mod 2 cohomology 1-sphere. -/
theorem isModCohomologySphere_knot : IsModCohomologySphere 2 A 1 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (isModCohomologySphere_sphere 2 finrank_euclideanSpace_fin one_ne_zero).of_homeomorph eA.symm

include oB hA oA hflat eA in
/-- **The double covering of `S³` branched along a tame knot** is a closed 3-manifold `N` with
`Ȟ¹(N; ℤ₂) = 0`. -/
theorem isLocallyEuclidean_and_subsingleton_branched {N : Type} [TopologicalSpace N]
    [CompactSpace N] {q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1}
    (hq : IsBranchedDoubleCover q A) :
    T2Space N ∧ IsLocallyEuclidean 3 N ∧
      Subsingleton (cohomology PUnit.{1} N ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) := by
  have : IsNoetherian (ZMod 2) (Smith.fieldCoeff.{0, 0} (ZMod 2)) :=
    inferInstanceAs (IsNoetherian (ZMod 2) (ULift.{0} (ZMod 2)))
  have hpre (d : ℕ) (hd : 0 < d) :
      PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ _ _)
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d + 1)
  have := hpre (1 + 2) (by omega)
  have := hpre 1 one_pos
  have : PreconnectedSpace A := eA.symm.surjective.denseRange.preconnectedSpace eA.symm.continuous
  let c := closedBallCollar (EuclideanSpace ℝ (Fin (1 + 2 + 1)))
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (1 + 2 + 1)))
  let _ := (nonempty_chartedSpace_interior_closedBallCollar (1 + 2 + 1)).some
  have hAn : Nonempty A := ⟨eA.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨a⟩ := id hAn
  obtain ⟨S, h, hS⟩ := c.exists_gramFamily_values hA oB oA one_ne_zero (LocallyConstant.const A 1)
  have hu (a : A) : IsUnit (c.knotDegree hA oB oA h a) := by
    rw [hS]
    exact isUnit_one
  obtain ⟨F, -⟩ := homeomorph_of_isBranchedDoubleCover oB hA oA eA hq
    (c.isBranchedDoubleCover_proj oB hA oA h hu)
  let e := F.trans (c.rootsHomeomorph S)
  obtain ⟨φ, -⟩ := c.exists_knotChart oB hA oA le_rfl h hu (hflat a a.2)
  obtain ⟨x, hx, hxj⟩ := c.exists_notMem_range hA φ one_ne_zero
  have hAB : c.bottom '' A ⊆ range c.bottom := image_subset_range _ _
  have : CompactSpace ↥(range c.bottom) :=
    isCompact_iff_compactSpace.1 c.isClosed_range_bottom.isCompact
  have : CompactSpace (Subtype.val ⁻¹' range c.bottom : Set φ.Compl) :=
    isCompact_iff_compactSpace.1
      (c.isClosed_range_bottom.preimage continuous_subtype_val).isCompact
  have hB₂ := c.isAcyclicPair_compl_boundary (M := Smith.fieldCoeff.{0, 0} (ZMod 2)) φ hx hxj
    (hasSphereCohomology_unitSphere (by omega))
  have hA₂ := c.isAcyclicPair_compl_knot (M := Smith.fieldCoeff.{0, 0} (ZMod 2)) hA φ hx hxj
    one_ne_zero (hasSphereCohomology_of_homeomorph eA.symm
      (hasSphereCohomology_unitSphere one_ne_zero))
  have hV : IsOpenCell 3 φ.rootsCell := φ.isOpenCell_roots le_rfl h
  have hQ : IsClosed (ParallelPairs.zeros (GramSpace.offDiag S (range c.bottom)) ℝ ∩
      (φ.rootsCell)ᶜ) :=
    (ParallelPairs.isClosed_zeros _ _).inter hV.isOpen.isClosed_compl
  have hy : KnotChart.rootsPoint hAB h hx ∈
      ParallelPairs.zeros (GramSpace.offDiag S (range c.bottom)) ℝ ∩ (φ.rootsCell)ᶜ :=
    ⟨KnotChart.rootsPoint_mem hAB h hx, hxj⟩
  have hQ₂ := φ.isAcyclicPair_rootsPoint hAB h hx hxj hA₂
  have h₂ := (ParallelPairs.isAcyclicPair_real
    (φ.isAcyclicPair_boundary_zeros hAB h hx hxj hB₂ hA₂)).of_homeomorph φ.rootsHomeomorph
      φ.rootsHomeomorph_preimage
  have h₃ := isAcyclicPair_compl_mod_two hQ hy hQ₂ h₂ 1
  have h₄ : Subsingleton (cohomology PUnit.{1} ↥(φ.rootsCell)ᶜ ∅
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) := by
    have he : (Subtype.val ⁻¹' {KnotChart.rootsPoint hAB h hx} : Set ↥(φ.rootsCell)ᶜ) =
        {⟨KnotChart.rootsPoint hAB h hx, hy.2⟩} := by
      ext z
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he] at h₃
    exact (pointedCohomologyEquiv (Smith.fieldCoeff.{0, 0} (ZMod 2))
      (⟨KnotChart.rootsPoint hAB h hx, hy.2⟩ : ↥(φ.rootsCell)ᶜ)
      one_ne_zero).symm.toEquiv.subsingleton
  have h₅ := subsingleton_cohomology_cell (Smith.fieldCoeff.{0, 0} (ZMod 2)) hV (i := 1)
    (by decide)
  refine ⟨e.symm.t2Space, (isLocallyEuclidean_roots_of_flat oB hA oA le_rfl hflat h hu).homeomorph
    e.symm, ?_⟩
  have h₆ : Subsingleton (cohomology PUnit.{1} (ParallelPairs (GramSpace.offDiag S
      (range c.bottom)) ℝ) ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := (exact_closedPair₁ _ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1
      hV.isOpen.isClosed_compl z).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  exact (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1 e.symm
    preimage_empty).toLinearEquiv.toEquiv.subsingleton

variable {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (1 + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s)

include oB hA oA hflat eA hn hs in
/-- **The knot manifolds are closed manifolds**: for a tame knot `A ⊂ S³` the space
`M = M^{2n+1}(A)` is compact, locally Euclidean of dimension `2n + 1`, and a mod 2 cohomology
`(2n + 1)`-sphere. -/
theorem isLocallyEuclidean_knotSpace : CompactSpace M ∧ IsLocallyEuclidean (2 * n + 1) M ∧
    IsModCohomologySphere 2 M (2 * n + 1) := by
  let c := closedBallCollar (EuclideanSpace ℝ (Fin (1 + 2 + 1)))
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (1 + 2 + 1)))
  let _ := (nonempty_chartedSpace_interior_closedBallCollar (1 + 2 + 1)).some
  have hw : wildPoints 1 A ≠ A := by
    have h : (eA.symm ⟨EuclideanSpace.single 0 1, by simp⟩ : A).1 ∈ A := Subtype.coe_prop _
    exact fun he => (he.symm ▸ h : _ ∈ wildPoints 1 A).2 (hflat _ h)
  have hS := isModCohomologySphere_knotSpace oB hA oA hn s hs hw one_ne_zero
    (isModCohomologySphere_knot eA)
  have hc : CompactSpace M := by
    obtain ⟨S, h, ⟨θ, -⟩, hu⟩ := id hs
    exact θ.toHomeomorph.symm.compactSpace
  have hloc (x : M) : ∃ m, IsLocallyEuclideanAt x m := by
    obtain ⟨S, hS⟩ := (c.isLocallySmooth_iff oB hA oA hn s).2 ⟨fun a => hflat a a.2, hs⟩ x
    exact hS.exists_isLocallyEuclideanAt (isFiniteDimRealLieGroup_orthogonalGroup n)
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt hloc).2
  exact ⟨hc, isLocallyEuclidean_of_isModCohomologySphere hloc hS, hS⟩

include oB hA oA hflat eA hn hs in
/-- **`Hⁿ⁺¹(M^{2n+1}(Σ); ℤ)` is finite of odd order** (Bredon, *Introduction to Compact
Transformation Groups*, the proof of Theorem V.11.5 (p. 291)): `M` is a closed manifold and, by
Theorem V.11.2, a mod 2 cohomology `(2n + 1)`-sphere. -/
theorem finite_and_odd_cohomology_knotSpace :
    Finite (cohomology PUnit.{1} M ∅ intCoeff.{0} (n + 1)) ∧
      Odd (Nat.card (cohomology PUnit.{1} M ∅ intCoeff.{0} (n + 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hl, hS⟩ := isLocallyEuclidean_knotSpace oB hA oA hflat eA hn s hs
  exact finite_and_odd_cohomology hl (hS.subsingleton_of_ne (by omega) (by omega))
    (hS.subsingleton_of_ne (by omega) (by omega))

include oB hA oA hflat eA hn hs in
/-- **The middle homology of the knot manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Theorem V.11.5 (p. 291)): for odd `n` and the double covering `N` of `S³`
branched along the tame knot `A`, `H_n(M; ℤ) ≅ Hⁿ⁺¹(M; ℤ) ≅ H²(N; ℤ) ≅ H₁(N; ℤ)`. Here `H_*` is
singular homology and `H^*` is Čech cohomology. -/
theorem nonempty_homology_knotSpace_equiv (ho : Odd n) {N : Type} [TopologicalSpace N]
    [CompactSpace N] {q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1}
    (hq : IsBranchedDoubleCover q A) :
    Nonempty (IntegralHomology n M ≃+ cohomology PUnit.{1} M ∅ intCoeff.{0} (n + 1)) ∧
    Nonempty (cohomology PUnit.{1} M ∅ intCoeff.{0} (n + 1) ≃+
      cohomology PUnit.{1} N ∅ intCoeff.{0} 2) ∧
    Nonempty (cohomology PUnit.{1} N ∅ intCoeff.{0} 2 ≃+ IntegralHomology 1 N) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hl, hS⟩ := isLocallyEuclidean_knotSpace oB hA oA hflat eA hn s hs
  obtain ⟨-, ⟨e⟩, -⟩ := cohomology_knotSpace_of_odd oB hA oA hn hflat eA s hs ho hq
  obtain ⟨_, hN, hN₁⟩ := isLocallyEuclidean_and_subsingleton_branched oB hA oA hflat eA hq
  obtain ⟨e₁⟩ := nonempty_cohomology_equiv_integralHomology hl
    (hS.subsingleton_of_ne one_ne_zero (by omega)) (p := n + 1) (q := n) (by omega)
  exact ⟨⟨e₁.symm⟩, ⟨e.toAddEquiv⟩, nonempty_cohomology_equiv_integralHomology hN hN₁ rfl⟩

include oB hA oA hflat eA hn hs in
/-- **The homology of the knot manifolds for odd `n`**: `H₀(M; ℤ) ≅ ℤ ≅ H_{2n+1}(M; ℤ)`, the group
`H_n(M; ℤ)` is finite of odd order, and `H_i(M; ℤ) = 0` for `i ≠ 0, n, 2n + 1`. -/
theorem homology_knotSpace_of_odd (ho : Odd n) :
    Nonempty (IntegralHomology 0 M ≃+ ℤ) ∧ Nonempty (IntegralHomology (2 * n + 1) M ≃+ ℤ) ∧
    (Finite (IntegralHomology n M) ∧ Odd (Nat.card (IntegralHomology n M))) ∧
    ∀ i, i ≠ 0 → i ≠ n → i ≠ 2 * n + 1 → Subsingleton (IntegralHomology i M) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hl, hS⟩ := isLocallyEuclidean_knotSpace oB hA oA hflat eA hn s hs
  obtain ⟨N, _, q, _, -, -, hq⟩ := exists_isBranchedDoubleCover oB hA oA hflat eA
  obtain ⟨hv, -, ⟨e⟩⟩ := cohomology_knotSpace_of_odd oB hA oA hn hflat eA s hs ho hq
  have hd {p q : ℕ} (h : p + q = 2 * n + 1) := nonempty_cohomology_equiv_integralHomology hl
    (hS.subsingleton_of_ne one_ne_zero (by omega)) h
  obtain ⟨hf, hodd⟩ := finite_and_odd_cohomology_knotSpace oB hA oA hflat eA hn s hs
  refine ⟨?_, ?_, ?_, fun i hi hi' hi'' => ?_⟩
  · obtain ⟨f⟩ := hd (p := 2 * n + 1) (q := 0) (by omega)
    exact ⟨f.symm.trans e.toAddEquiv⟩
  · obtain ⟨f⟩ := hd (p := 0) (q := 2 * n + 1) (by omega)
    have := hS.preconnectedSpace (by omega)
    have := nonempty_of_isModCohomologySphere hS
    have : ConnectedSpace M := ⟨this⟩
    obtain ⟨f'⟩ := nonempty_intCohomology_zero_equiv (X := M)
    exact ⟨f.symm.trans f'.toAddEquiv⟩
  · obtain ⟨f⟩ := hd (p := n + 1) (q := n) (by omega)
    exact ⟨Finite.of_equiv _ f.toEquiv, Nat.card_congr f.toEquiv ▸ hodd⟩
  · rcases Nat.lt_or_ge (2 * n + 1) i with h | h
    · exact subsingleton_integralHomology_of_lt hl h
    · obtain ⟨f⟩ := hd (p := 2 * n + 1 - i) (q := i) (by omega)
      have := hv (2 * n + 1 - i) (by omega) (by omega) (by omega)
      exact f.symm.toEquiv.subsingleton

end Ball

end TopComb
