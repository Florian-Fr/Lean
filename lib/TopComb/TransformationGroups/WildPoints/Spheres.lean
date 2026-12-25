module

public import TopComb.Homotopy.ManifoldCWType
public import TopComb.TransformationGroups.KnotManifoldTheorem
public import TopComb.TransformationGroups.WildPoints.PairConnectivity
public import TopComb.TransformationGroups.WildPoints.Shells

/-!
# Knot manifolds with at most one wild point are spheres

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.11.4
(p. 290), for one wild point. Let `A ⊂ S^{k+2}` be a closed oriented `k`-manifold, `k ≥ 1`, that is
an integral cohomology sphere and is locally flat off one point `w`, let `n ≥ 2` be even, and let
`M = M^{2n+k}(A)` be the amenable `O(n)`-space over `D^{k+3}`. Then `M ≈ S^{2n+k}`
(`TopComb.nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints`).

The space `M` is a manifold off the point over `w`. The complement `V` of this point is simply
connected, and it is contractible, since `M` is a cohomology sphere
(`TopComb.contractibleSpace_compl_singleton`). The parts of `M` over the shells around `w` are
simply connected, so `V ≈ ℝ^{2n+k}` by
`TopComb.nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends`, and `M` is the one-point
compactification of `V`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Module TauCeti TopComb.Cech Metric Topology TopologicalSpace

open scoped Manifold

namespace TopComb

open AlexanderDuality

/-- **The complement of a point in a cohomology sphere**: let `M` be a compact Hausdorff space with
the integral cohomology of `S^d`, `d ≥ 1`, and let the complement of `m₀ ∈ M` be a simply
connected `d`-manifold. Then this complement is contractible. No condition is imposed on `M` near
`m₀`. -/
theorem contractibleSpace_compl_singleton {M : Type} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] {d : ℕ} (hd : d ≠ 0) (hM : IsIntCohomologySphere M d)
    (m₀ : M) [ChartedSpace (EuclideanSpace ℝ (Fin d)) ({m₀}ᶜ : Set M)]
    [SimplyConnectedSpace ({m₀}ᶜ : Set M)] : ContractibleSpace ({m₀}ᶜ : Set M) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) ({m₀}ᶜ : Set M)
  have := cwType_of_chartedSpace (𝓡 d) ({m₀}ᶜ : Set M)
  have := hM.preconnectedSpace hd
  obtain ⟨x⟩ : Nonempty ({m₀}ᶜ : Set M) := inferInstance
  obtain ⟨o⟩ : Nonempty (HomologicalOrientation ({m₀}ᶜ : Set M) (EuclideanSpace ℝ (Fin d)) d) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    obtain ⟨z⟩ := exists_localOrientation_of_chart (E := EuclideanSpace ℝ (Fin (d + 1))) x hE
    exact ⟨.ofSimplyConnectedSpace (E := EuclideanSpace ℝ (Fin (d + 1))) x z⟩
  -- the homology of the complement
  have hH (q : ℕ) (hq : q ≠ 0) : Subsingleton
      (singularHomology intModule q (TopCat.of ({m₀}ᶜ : Set M))) := by
    rcases lt_or_ge d q with hdq | hqd
    · exact subsingleton_integralHomology_of_lt (X := ({m₀}ᶜ : Set M))
        isLocallyEuclidean_of_chartedSpace hdq
    · have hb := bijective_duality o hE intModule (Z := TopCat.of M)
        (j := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (C := {m₀})
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal
        (by
          change (range Subtype.val)ᶜ = _
          rw [Subtype.range_coe, compl_compl]) (d - q) q (by omega)
      have : Subsingleton (cohomology PUnit.{1} M {m₀} intModule (d - q)) := by
        by_cases hp : d - q = 0
        · rw [hp]
          exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty m₀) _
        · have := hM.subsingleton_intModule hp (by omega)
          exact (pointedCohomologyEquiv intModule m₀ hp).toEquiv.subsingleton
      exact hb.2.subsingleton
  refine contractibleSpace_of_subsingleton_homotopyGroup x fun q => ?_
  exact ((isNConnected_iff_forall_subsingleton_singularHomology_of_simplyConnectedSpace
    (le_add_left le_rfl)).2 fun j hj _ => hH j (by omega)).subsingleton_homotopyGroup le_rfl x

/-- A set `Z` as a subset of a larger subspace. -/
theorem simplyConnectedSpace_preimage_val {X : Type*} [TopologicalSpace X] {V Z : Set X}
    (hZ : Z ⊆ V) [SimplyConnectedSpace Z] : SimplyConnectedSpace (Subtype.val ⁻¹' Z : Set V) :=
  ((IsEmbedding.subtypeVal.homeomorphImage (Subtype.val ⁻¹' Z : Set V)).trans
    (.setCongr (by rw [Subtype.image_preimage_coe, inter_eq_right.2 hZ])))
    |>.toHomotopyEquiv.simplyConnectedSpace

section KnotSpace

variable {k : ℕ}
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
  {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s)

include hs

omit [T2Space M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] in
/-- The knot spaces over the closed ball are compact and second countable. -/
theorem compactSpace_and_secondCountableTopology_knotSpace :
    CompactSpace M ∧ SecondCountableTopology M := by
  obtain ⟨S, -, ⟨θ, -⟩, -⟩ := hs
  have : SecondCountableTopology (GramSpace hn S) :=
    inferInstanceAs (SecondCountableTopology (Subtype _))
  exact ⟨θ.toHomeomorph.symm.compactSpace, θ.toHomeomorph.secondCountableTopology⟩

omit [T2Space M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] in
/-- Over a point of `A` there is exactly one point of the knot space. -/
theorem existsUnique_proj_eq_bottom {w : sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1}
    (hw : w ∈ A) : ∃! m : M, s.proj m = (closedBallCollar _).bottom w := by
  obtain ⟨q, hq⟩ := s.homeo.surjective ((closedBallCollar _).bottom w)
  obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
  refine ⟨m, hq, fun m' hm' => ?_⟩
  obtain ⟨S, h, ⟨θ, hθ⟩, -⟩ := hs
  have key (m : M) (hm : s.proj m = (closedBallCollar _).bottom w) :
      Pullback.snd _ (θ m) = (0 : FramePair n) := by
    have h₁ : (pairGram (Pullback.snd _ (θ m))).1 = 0 := by
      rw [GramSpace.pairGram_snd, show Pullback.fst _ (θ m) = _ from (hθ m).trans hm]
      exact h.zero _ ⟨w, hw, rfl⟩
    have h₂ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h₁
    exact Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h₂.1))
      (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h₂.2))
  exact θ.injective (Pullback.ext (((hθ m').trans hm').trans ((hθ m).trans hq).symm)
    ((key m' hm').trans (key m hq).symm))

include oB hA oA hn

/-- **Knot manifolds with at most one wild point are spheres** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.11.4 (p. 290), for at most one wild point): let `A ⊂ S^{k+2}`,
`k ≥ 1`, be a closed oriented `k`-manifold that is an integral cohomology `k`-sphere and is locally
flat at all points except possibly one, and let `n ≥ 2` be even. Then the amenable space
`M^{2n+k}(A)` is homeomorphic to `S^{2n+k}`. -/
theorem nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints
    (hw : (wildPoints k A).Subsingleton) (hk : k ≠ 0) (he : Even n)
    (hAs : IsIntCohomologySphere A k) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n + k + 1))) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAn := nonempty_coe_sort.1 (nonempty_of_isModCohomologySphere (hAs.isModCohomologySphere 2))
  have := hAs.preconnectedSpace hk
  obtain ⟨w, hwA, hw'⟩ : ∃ w ∈ A, wildPoints k A ⊆ {w} := by
    rcases (wildPoints k A).eq_empty_or_nonempty with h | ⟨w, hw₁⟩
    · exact ⟨_, hAn.some_mem, h ▸ empty_subset _⟩
    · exact ⟨w, hw₁.1, fun x hx => hw hx hw₁⟩
  -- a second point of `A`
  obtain ⟨a, ha, haw⟩ : ∃ a ∈ A, a ≠ w := by
    by_contra! h
    have : Subsingleton A := ⟨fun x y => Subtype.ext ((h x x.2).trans (h y y.2).symm)⟩
    have : Nonempty A := ⟨⟨w, hwA⟩⟩
    exact hk ((isLocallyEuclidean_of_chartedSpace (n := k) (X := A)).eq
      isLocallyEuclidean_zero_of_subsingleton)
  have hne : wildPoints k A ≠ A := fun h => haw (hw' (h.ge ha))
  have hM := isIntCohomologySphere_knotSpace oB hA oA hn s hs hne hk he hAs
  obtain ⟨_, _⟩ := compactSpace_and_secondCountableTopology_knotSpace oB hA oA hn s hs
  obtain ⟨m₀, hm₀, hm₀'⟩ := existsUnique_proj_eq_bottom oB hA oA hn s hs hwA
  have hr₀ : 0 < ‖a.1 - w.1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => haw (Subtype.ext h))
  let r₀ := ‖a.1 - w.1‖
  let δ : M → ℝ := fun m => ‖(s.proj m).1 - w.1‖
  have hδ : Continuous δ := by
    have := s.continuous_proj
    fun_prop
  have hδ₀ (m : M) : m ≠ m₀ ↔ 0 < δ m := by
    refine ⟨fun hm => norm_pos_iff.2 fun h => hm (hm₀' m (Subtype.ext ?_)), ?_⟩
    · rw [closedBallCollar_bottom]
      exact sub_eq_zero.1 h
    · rintro h rfl
      refine h.ne' (norm_eq_zero.2 ?_)
      rw [hm₀, closedBallCollar_bottom, sub_self]
  have hshell {J : Set ℝ} (hJo : IsOpen J) (hJ : J.OrdConnected) (h0 : J ⊆ Ioi 0) {ρ : ℝ}
      (hρ : ρ ∈ J) (hρ₀ : ρ ≤ r₀) : SimplyConnectedSpace (Subtype.val ⁻¹' (δ ⁻¹' J) :
        Set ({m₀}ᶜ : Set M)) :=
    have : SimplyConnectedSpace (δ ⁻¹' J) :=
      simplyConnectedSpace_knotSpace_shell oB hA oA hn s hs hwA hw' hJo hJ h0 ha hρ hρ₀
    simplyConnectedSpace_preimage_val fun m hm => (hδ₀ m).2 (h0 hm)
  -- the complement of the point over `w`
  have hV : SimplyConnectedSpace ({m₀}ᶜ : Set M) := by
    have h := simplyConnectedSpace_knotSpace_shell oB hA oA hn s hs hwA hw' isOpen_Ioi
      ordConnected_Ioi subset_rfl ha (ρ := r₀) hr₀ le_rfl
    rwa [show {m : M | ‖(s.proj m).1 - w.1‖ ∈ Ioi 0} = {m₀}ᶜ from
      Set.ext fun m => (hδ₀ m).symm] at h
  have hloc : IsLocallyEuclidean (2 * n + k) ({m₀}ᶜ : Set M) := by
    have hj : IsOpenEmbedding (Subtype.val : ({m₀}ᶜ : Set M) → M) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    have : IsNoetherian ℤ intCoeff.{0} := inferInstanceAs (IsNoetherian ℤ (ULift.{0} ℤ))
    obtain ⟨-, U, p, hU, -, -⟩ := exists_compl_cell_knotSpace oB hA oA hn s hs hne hk
      (hAs.hasSphereCohomology hk) fun Z _ _ _ w h =>
        ParallelPairs.isAcyclicPair_euclideanSpace_of_even (by omega) he h
    obtain ⟨φ, hφ, rfl⟩ := hU.exists_isOpenEmbedding
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * n + k))) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ m₀ := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin (2 * n + k)))
      by_contra! h
      exact hxy (hφ.injective ((h x).trans (h y).symm))
    refine .of_preconnectedSpace (fun m => ?_) (x₀ := ⟨φ x, hx⟩)
      (.of_map hj ⟨φ, hφ, mem_range_self x⟩)
    obtain ⟨d, hd⟩ := exists_isLocallyEuclideanAt_knotSpace oB hA oA hn s hs hw' (m := m.1)
      fun h => m.2 (hm₀' _ (Subtype.ext (h.trans (closedBallCollar_bottom _ w).symm)))
    exact ⟨d, .of_map hj hd⟩
  let _ := (nonempty_chartedSpace_of_isLocallyEuclidean hloc).some
  have := contractibleSpace_compl_singleton (by omega) hM m₀
  have hδV : Continuous fun v : ({m₀}ᶜ : Set M) => δ v := hδ.comp continuous_subtype_val
  have hP : IsEndFamily (V := ({m₀}ᶜ : Set M)) (fun r => {v | δ v < r}) (fun r => {v | δ v ≤ r})
      r₀ :=
    { pos := hr₀
      isOpen := fun r _ => isOpen_lt hδV continuous_const
      isClosed := fun r _ => isClosed_le hδV continuous_const
      subset := fun r _ v (hv : δ v < r) => hv.le
      subset_of_lt := fun s r _ hsr _ v (hv : δ v ≤ s) => hv.trans_lt hsr
      exists_mem := fun r _ v (hv : δ v < r) => by
        obtain ⟨t, ht, htr⟩ := exists_between hv
        exact ⟨t, ⟨((hδ₀ v).1 v.2).trans ht, htr⟩, ht⟩
      isCompact_compl := fun r hr => by
        refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
        convert (isClosed_le continuous_const hδ : IsClosed {m | r ≤ δ m}).isCompact using 1
        ext m
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact not_lt.1 hv
        · intro hm
          exact ⟨⟨m, (hδ₀ m).2 (hr.1.trans_le hm)⟩, not_lt.2 hm, rfl⟩
      exists_notMem := fun v => by
        obtain ⟨t, ht, htv⟩ := exists_between (lt_min ((hδ₀ v).1 v.2) hr₀)
        exact ⟨t, ⟨ht, htv.trans_le (min_le_right _ _)⟩,
          not_lt.2 (htv.le.trans (min_le_left _ _))⟩ }
  have hset {Z Z' : Set ({m₀}ᶜ : Set M)} (h : ∀ v, v ∈ Z ↔ v ∈ Z')
      (hZ : SimplyConnectedSpace Z') : SimplyConnectedSpace Z := by
    rwa [Set.ext h]
  obtain ⟨e⟩ := nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends (n := 2 * n + k)
    (by omega) hP
    (fun t ht => hset (fun v => (not_le : ¬δ v ≤ t ↔ t < δ v))
      (hshell isOpen_Ioi ordConnected_Ioi (Ioi_subset_Ioi ht.1.le) (ρ := r₀) ht.2 le_rfl))
    (fun t r ht htr hr => by
      obtain ⟨ρ, h₁, h₂⟩ := exists_between htr
      exact hset (Z' := Subtype.val ⁻¹' (δ ⁻¹' Ioo t r))
        (fun v => and_congr_left' (not_le : ¬δ v ≤ t ↔ t < δ v))
        (hshell isOpen_Ioo ordConnected_Ioo (fun x hx => ht.trans hx.1) (ρ := ρ) ⟨h₁, h₂⟩
          (h₂.trans hr).le))
  -- the one-point compactification
  have hf : IsEmbedding (Subtype.val ∘ e) := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfr : range (Subtype.val ∘ e) = {m₀}ᶜ := by
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq m₀ _ hf hfr).symm.trans
    (onePointEquivSphereOfFinrankEq (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]))⟩

end KnotSpace

end TopComb
