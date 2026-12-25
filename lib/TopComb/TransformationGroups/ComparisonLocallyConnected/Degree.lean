module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.Index.EquivHopf.ManifoldComparison
public import TopComb.Index.EquivHopf.OrbitPieces
public import TopComb.TransformationGroups.ComparisonLocallyConnected.PartitionedExtension
public import TopComb.TransformationGroups.CylinderData
public import TopComb.TransformationGroups.HomotopyDimension

/-!
# Comparison of degrees for locally connected fixed sets

Let a finite group `G` act by homeomorphisms on a closed connected oriented topological manifold `M`
and on a sphere `S` of the same dimension, and let `φ, ψ : M → S` be equivariant maps which are
equivariantly homotopic on a closed invariant subset `N`. For the isotropy group `H` of each point
outside `N` let the points of type `(H)` outside `N` form a set of dimension at most `n(H)`, and let
`S^H` be locally and globally `k`-connected for each `k < n(H)`. Then the degrees of `φ` and `ψ`
differ by a linear combination of the sizes of the orbits outside `N`. This is Theorem 2.1 of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 32), with
the condition on the target given there. The sets `S^H` need not be neighborhood retracts.

The map from the cylinder to the ball which is used here is not equivariant. On the translates of a
slice it is given by translation with representatives of the cosets of the isotropy group, and this
suffices for the count of its zeros.

* `TopComb.LocallyConnectedComparison.localDegree_translate`,
  `TopComb.LocallyConnectedComparison.localDegree_eq_sum_card_mul`: the count.
* `TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index`: the difference of the
  degrees.
* `TopComb.LocallyConnectedComparison.degree_modEq_of_dvd_index`: the congruence.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval
open TauCeti.HomologicalOrientation TopComb.EquivHopf

namespace TopComb.LocallyConnectedComparison

section Count

variable {M N E V : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V N] {n : ℕ}
  (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N V n)
  (hE : finrank ℝ E = n) (hV : finrank ℝ V = n) (f₀ : C(M, N)) {y : N}

include hV in
/-- Let `T` and `L` be homeomorphisms of the source and the target such that `L ∘ f₀ ∘ T⁻¹` has the
same local degree at the fixed point `y` of `L` as `f₀`, and let this degree be nonzero. Then the
translation of `f₀` by `T` and `L` preserves the contribution of each open piece of the source. -/
theorem localDegree_translate {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace E P]
    (j : C(P, M)) (hj : IsOpenEmbedding j) (T : M ≃ₜ M) (L : N ≃ₜ N) (hy : L y = y)
    (he : o.localDegree o' hE ((L : C(N, N)).comp (f₀.comp (T.symm : C(M, M)))) y =
      o.localDegree o' hE f₀ y) (h : o.localDegree o' hE f₀ y ≠ 0) :
    (o.comap (T.isOpenEmbedding.comp hj)).localDegree o' hE ((L : C(N, N)).comp (f₀.comp j)) y =
      (o.comap hj).localDegree o' hE (f₀.comp j) y := by
  let ℓ := o'.localDegree o' hV (L : C(N, N)) y
  have hc {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q]
      (u : HomologicalOrientation Q E n) (k : C(Q, N)) :
      u.localDegree o' hE ((L : C(N, N)).comp k) y = u.localDegree o' hE k y * ℓ := by
    simpa only [hy, ℓ] using
      TopComb.OrientationCalculus.localDegree_comp_homeomorph u o' o' hE hV hV k L y
  have htot := o.localDegree_comap_comp o' hE hV (j := (T : C(M, M))) T.isOpenEmbedding
    ((L : C(N, N)).comp (f₀.comp (T.symm : C(M, M)))) (y := y) (fun x _ => T.surjective x)
  have heq : ((L : C(N, N)).comp (f₀.comp (T.symm : C(M, M)))).comp (T : C(M, M)) =
      (L : C(N, N)).comp f₀ :=
    ContinuousMap.ext fun x => congrArg (fun z => L (f₀ z)) (T.symm_apply_apply x)
  rw [heq, hc, he] at htot
  rw [← comap_comap o T.isOpenEmbedding hj, hc]
  rcases eq_or_eq_neg hE o (o.comap T.isOpenEmbedding) with hT | hT
  · rw [hT] at htot ⊢
    have hl : ℓ = 1 := mul_left_cancel₀ h (htot.trans (mul_one _).symm)
    rw [hl, mul_one]
  · rw [hT, localDegree_neg_left _ _ _ hV, neg_mul] at htot
    have hl : ℓ = -1 := mul_left_cancel₀ h ((neg_eq_iff_eq_neg.mp htot).trans (mul_neg_one _).symm)
    rw [hT, comap_neg, localDegree_neg_left _ _ _ hV, hl, mul_neg_one, neg_neg]

include hV in
/-- **Counting pieces which are translates.** Let the compact fibre of `F` over `y` be partitioned
by the translates `T i a (Q i)` of open sets, let `F (T i a x) = L i a (f₀ x)` for `x ∈ Q i`, and
let `F`, `f₀` and all maps `L i a ∘ f₀ ∘ (T i a)⁻¹` have the same local degree at `y`. This degree
is a linear combination of the numbers of translates of the sets `Q i`. -/
theorem localDegree_eq_sum_card_mul {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (T : ∀ i, A i → M ≃ₜ M) (L : ∀ i, A i → N ≃ₜ N) (hy : ∀ i a, L i a y = y)
    (F : C(M, N)) (hF : o.localDegree o' hE F y = o.localDegree o' hE f₀ y)
    (he : ∀ i a, o.localDegree o' hE
      ((L i a : C(N, N)).comp (f₀.comp ((T i a).symm : C(M, M)))) y = o.localDegree o' hE f₀ y)
    (hc : IsCompact (F ⁻¹' {y})) (Q : ι → Set M) (hQ : ∀ i, IsOpen (Q i))
    (hT : ∀ i a, ∀ x ∈ Q i, F (T i a x) = L i a (f₀ x))
    (hp : ∀ x ∈ F ⁻¹' {y}, ∃! b : Σ i, A i, (T b.1 b.2).symm x ∈ Q b.1) :
    ∃ c : ι → ℤ, o.localDegree o' hE F y = ∑ i, (Fintype.card (A i) : ℤ) * c i := by
  by_cases hz : o.localDegree o' hE f₀ y = 0
  · exact ⟨0, by simp [hF, hz]⟩
  let U (i : ι) : TopologicalSpace.Opens M := ⟨_, hQ i⟩
  let j (i : ι) : C(U i, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (i : ι) : IsOpenEmbedding (j i) := (U i).isOpen.isOpenEmbedding_subtypeVal
  let k (b : Σ i, A i) : C(U b.1, M) := (T b.1 b.2 : C(M, M)).comp (j b.1)
  have hk (b : Σ i, A i) : IsOpenEmbedding (k b) :=
    (T b.1 b.2).isOpenEmbedding.comp (hj b.1)
  have hm (x : M) (b : Σ i, A i) : x ∈ range (k b) ↔ (T b.1 b.2).symm x ∈ Q b.1 := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ((T b.1 b.2).symm_apply_apply u.1).symm ▸ u.2
    · exact fun h => ⟨⟨_, h⟩, (T b.1 b.2).apply_symm_apply x⟩
  refine ⟨fun i => (o.comap (hj i)).localDegree o' hE (f₀.comp (j i)) y, ?_⟩
  rw [localDegree_eq_sum_open o hE hk o' hV F hc (fun x hx =>
    (existsUnique_congr (hm x)).mpr (hp x hx)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcomp : F.comp (k ⟨i, a⟩) = (L i a : C(N, N)).comp (f₀.comp (j i)) :=
    ContinuousMap.ext fun x => hT i a x x.2
  rw [hcomp]
  exact localDegree_translate o o' hE hV f₀ (j i) (hj i) (T i a) (L i a) (hy i a) (he i a) hz

end Count

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] {G : Type*} [Group G] [Finite G] [MulAction G M]
  [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)

include hφ hψ

/-- **Counting the zeros by orbits.** Let `F, f₀ : M × [0, 1] → V` be maps with the ends `φ` and
`ψ`, let the zeros of `F` be partitioned by the translates `g Q i` of open sets, indexed by the
cosets of subgroups `H i`, and let `F (g x) = g f₀ (x)` for `x ∈ Q i` and the chosen representatives
`g`. The degrees of `φ` and `ψ` differ by a linear combination of the indices of the groups `H i`.
-/
theorem exists_degree_sub_eq_sum_index_of_translates (F f₀ : C(M × I, V))
    (h0 : ∀ x, F (x, 0) = (φ x : V)) (h1 : ∀ x, F (x, 1) = (ψ x : V))
    (h0' : ∀ x, f₀ (x, 0) = (φ x : V)) (h1' : ∀ x, f₀ (x, 1) = (ψ x : V))
    {ι : Type*} [Fintype ι] (H : ι → Subgroup G) (Q : ι → Set (M × I)) (hQ : ∀ i, IsOpen (Q i))
    (hT : ∀ i (q : G ⧸ H i), ∀ p ∈ Q i,
      F (q.out • p.1, p.2) = radialHomeomorph (Homeomorph.smul q.out) (f₀ p))
    (hp : ∀ p, F p = 0 → ∃! b : Σ i, G ⧸ H i, (b.2.out⁻¹ • p.1, p.2) ∈ Q b.1) :
    ∃ c : ι → ℤ, o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (H i).index := by
  classical
  let : ∀ i, Fintype (G ⧸ H i) := fun _ => Fintype.ofFinite _
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  have hne (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)
  -- the zeros lie in the interior of the cylinder
  have hin (p : M × I) (hz : F p = 0) : p ∈ range (cylι M) := by
    obtain ⟨x, t⟩ := p
    rw [mem_range_cylι]
    exact ⟨fun ht => hne (φ x) ((h0 x).symm.trans
        (by rwa [show t = 0 from Subtype.ext ht] at hz)),
      fun ht => hne (ψ x) ((h1 x).symm.trans
        (by rwa [show t = 1 from Subtype.ext ht] at hz))⟩
  let u : C(M × ioo, M × I) := ⟨cylι M, continuous_cylι M⟩
  have hZ : IsCompact ((F.comp u) ⁻¹' {0}) :=
    (isOpenEmbedding_cylι M).isInducing.isCompact_preimage'
      (isClosed_singleton.preimage F.continuous).isCompact hin
  let T (g : G) : M × ioo ≃ₜ M × ioo := (Homeomorph.smul g).prodCongr (Homeomorph.refl _)
  let L (g : G) : V ≃ₜ V := radialHomeomorph (Homeomorph.smul g)
  have hP : finrank ℝ (E × ℝ) = m + 1 + 1 := by rw [finrank_prod, hE, finrank_self]
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hV
  obtain ⟨s, hs, heq⟩ := localDegree_cylinder_eq o hE oP hP oV oS
  -- translation does not change the ends of the cylinder
  have hTr (g : G) : oP.localDegree oV hP
      ((L g : C(V, V)).comp ((f₀.comp u).comp ((T g).symm : C(M × ioo, M × ioo)))) 0 =
      oP.localDegree oV hP (f₀.comp u) 0 := by
    let R : C(M × I, V) := (L g : C(V, V)).comp (f₀.comp
      ⟨fun p => (g⁻¹ • p.1, p.2), by fun_prop⟩)
    have hS (χ : C(M, sphere (0 : V) 1)) (hχ : ∀ (g : G) x, χ (g • x) = g • χ x) (x : M) :
        L g (χ (g⁻¹ • x) : V) = χ x := by
      have h1 := radialHomeomorph_smul (Homeomorph.smul g) zero_le_one (χ (g⁻¹ • x))
      rw [one_smul, one_smul] at h1
      change radialHomeomorph (Homeomorph.smul g) (χ (g⁻¹ • x) : V) = χ x
      rw [h1]
      exact congrArg Subtype.val ((hχ g _).symm.trans (congrArg χ (smul_inv_smul g x)))
    refine (heq φ ψ R (fun x => ?_) (fun x => ?_)).trans (heq φ ψ f₀ h0' h1').symm
    · exact (congrArg (L g) (h0' _)).trans (hS φ hφ x)
    · exact (congrArg (L g) (h1' _)).trans (hS ψ hψ x)
  obtain ⟨c, hd⟩ := localDegree_eq_sum_card_mul oP oV hP hV (f₀.comp u)
    (fun i (q : G ⧸ H i) => T q.out) (fun _ q => L q.out) (fun _ q => radialHomeomorph_zero _)
    (F.comp u) ((heq φ ψ F h0 h1).trans (heq φ ψ f₀ h0' h1').symm) (fun _ q => hTr q.out) hZ
    (fun i => cylι M ⁻¹' Q i) (fun i => (hQ i).preimage (continuous_cylι M))
    (fun i q p h => hT i q _ h) (fun p hz => hp _ hz)
  rw [heq φ ψ F h0 h1] at hd
  refine ⟨fun i => s * c i, ?_⟩
  calc
    _ = s * (s * (o.degree oS hE ψ - o.degree oS hE φ)) := by rcases hs with rfl | rfl <;> ring
    _ = _ := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      ring

variable {N : Set M} (hc : IsClosed N) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (n : OrbitType G → ℕ)
  (hd : ∀ x ∉ N, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set M)
    (n (orbitTypeOf G x)))
  (hy : ∀ x ∉ N, IsLocallyConnBelow (n (orbitTypeOf G x))
    (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
    IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))

include hc hH h₀ h₁ hd hy

attribute [local instance] homotopyAction

/-- **The difference of the degrees** (Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Theorem 2.1′, p. 32). Let `φ` and `ψ` be equivariant maps from a closed
connected oriented topological manifold to a sphere of the same dimension, with a finite group
acting by homeomorphisms on both sides, and let them be equivariantly homotopic on the closed
invariant set `N`. For the isotropy group `H` of each point outside `N` let the points of type `(H)`
outside `N` form a set of dimension at most `n(H)`, and let the fixed set of `H` in the sphere be
locally and globally `k`-connected for each `k < n(H)`. Then the degrees differ by a linear
combination of the sizes of orbits outside `N`. -/
theorem exists_degree_sub_eq_sum_index :
    ∃ (k : ℕ) (a : Fin k → M) (c : Fin k → ℤ), (∀ i, a i ∉ N) ∧
      o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (stabilizer G (a i)).index := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have : ContinuousConstSMul G (M × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨f, fe, f0, f1, -⟩ := exists_cylinder_data hc hN φ ψ hφ hψ H hH h₀ h₁
  have hst (p : M × I) := stabilizer_homotopyAction G p
  have hty (p : M × I) : orbitTypeOf G p = orbitTypeOf G p.1 := congrArg OrbitType.mk (hst p)
  obtain ⟨F, F₀, k, a, Q, hF, hF₀, ha, hQ, hT, hp⟩ :=
    exists_map_translated_along_slices n (isClosed_cylinderDataSet hc)
      (cylinderDataSet_invariant hN) (fun p hp => by
        rw [hst, hty]
        have := (IsEmbedding.subtypeVal (p := (· ∈ (pointsOfType G (stabilizer G p.1) \ N :
          Set M)))).metrizableSpace
        have h := (hd p.1 fun h => hp (Or.inl h)).prod_Icc_of_paracompact 0 1
        let j (q : ↥(pointsOfType G (stabilizer G p.1) \ cylinderDataSet N : Set (M × I))) :
            ↥(pointsOfType G (stabilizer G p.1) \ N : Set M) × I :=
          (⟨q.1.1, (hty q.1).symm.trans q.2.1, fun h => q.2.2 (Or.inl h)⟩, q.1.2)
        have hj : IsEmbedding j := (IsEmbedding.of_comp_iff
          (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).1 IsEmbedding.subtypeVal
        exact hj.hasCoveringDimLE h)
      (fun p hp => by rw [hst, hty]; exact hy p.1 fun h => hp (Or.inl h)) f fe
  have hs (x : M) : (x, 0) ∈ cylinderDataSet N := Or.inr (Or.inl rfl)
  have he (x : M) : (x, 1) ∈ cylinderDataSet N := Or.inr (Or.inr rfl)
  obtain ⟨c, h⟩ := exists_degree_sub_eq_sum_index_of_translates o hE oS φ ψ hφ hψ F F₀
    (fun x => (hF ⟨_, hs x⟩).trans (congrArg Subtype.val (f0 x)))
    (fun x => (hF ⟨_, he x⟩).trans (congrArg Subtype.val (f1 x)))
    (fun x => (hF₀ ⟨_, hs x⟩).trans (congrArg Subtype.val (f0 x)))
    (fun x => (hF₀ ⟨_, he x⟩).trans (congrArg Subtype.val (f1 x)))
    (fun i => stabilizer G (a i)) Q hQ hT hp
  refine ⟨k, fun i => (a i).1, c, fun i h => ha i (Or.inl h), h.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hst]

/-- **Comparison of degrees** (Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Theorem 2.1, p. 32). Under the hypotheses of `exists_degree_sub_eq_sum_index` the
degrees are congruent modulo every number which divides the sizes of all orbits outside `N`. -/
theorem degree_modEq_of_dvd_index (d : ℕ) (hdiv : ∀ x ∉ N, d ∣ (stabilizer G x).index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] := by
  obtain ⟨k, a, c, ha, h⟩ :=
    exists_degree_sub_eq_sum_index o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁ n hd hy
  rw [Int.modEq_iff_dvd, h]
  exact Finset.dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hdiv _ (ha i))) _

end TopComb.LocallyConnectedComparison
