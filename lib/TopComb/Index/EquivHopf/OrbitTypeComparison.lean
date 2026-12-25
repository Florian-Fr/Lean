module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.Sphere
public import TopComb.Index.EquivHopf.ConeExtension
public import TopComb.Index.EquivHopf.ManifoldComparison
public import TopComb.Index.EquivHopf.OrbitPieces
public import TopComb.TransformationGroups.CylinderData
public import TopComb.TransformationGroups.MixedPieces
public import TopComb.TransformationGroups.StratumCover
public import TopComb.TransformationGroups.StratumExtension
public import TopComb.TransformationGroups.TrivialFixed

/-!
# Comparison of degrees with a dimension bound for each orbit type

Let a finite group `G` act by homeomorphisms on a closed connected oriented topological manifold `M`
and on a sphere `S` of the same dimension. Two equivariant maps `φ, ψ : M → S` which are
equivariantly homotopic on a closed invariant subset `N` have degrees which differ by a linear
combination of the sizes of the orbits outside `N`. The hypothesis compares, for each orbit type
`(H)` outside `N`, the dimension of the set of the points of this type with the connectivity of
`S^H`. This is Theorem 2.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (p. 32), for targets whose fixed sets are Euclidean neighborhood retracts.

* `TopComb.EquivHopf.exists_ball_map_orbitType_partition`: an equivariant map into the ball whose
  zeros are partitioned into compact pieces indexed by the cosets of isotropy groups.
* `TopComb.EquivHopf.exists_degree_sub_eq_sum_index`: the difference of the degrees.
* `TopComb.EquivHopf.degree_modEq_of_dvd_index`: the congruence modulo a common divisor of the sizes
  of the orbits.
* `TopComb.EquivHopf.degree_modEq_card`: the case of a free action outside `N`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction Pointwise TauCeti unitInterval

namespace TopComb.EquivHopf

/-- A closed invariant neighbourhood of a closed set inside a given invariant open set. -/
theorem exists_invariant_closed_nhds {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
    [NormalSpace X] [MulAction G X] [ContinuousConstSMul G X] {A R : Set X} (ha : IsClosed A)
    (hr : IsOpen R) (har : A ⊆ R) (hir : ∀ g : G, ∀ x ∈ R, g • x ∈ R) :
    ∃ W : Set X, IsClosed W ∧ A ⊆ interior W ∧ W ⊆ R ∧ ∀ g : G, ∀ x ∈ W, g • x ∈ W := by
  obtain ⟨O, ho, hao, hor⟩ := normal_exists_closure_subset ha hr har
  refine ⟨⋃ g : G, (fun x => g • x) ⁻¹' closure O, isClosed_iUnion_of_finite fun g =>
    isClosed_closure.preimage (continuous_const_smul g), hao.trans (interior_maximal
    (fun x hx => mem_iUnion.mpr ⟨1, by simpa using subset_closure hx⟩) ho), fun x hx => ?_,
    fun g x hx => ?_⟩
  · obtain ⟨g, hg⟩ := mem_iUnion.mp hx
    simpa using hir g⁻¹ _ (hor hg)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨k * g⁻¹, ?_⟩
    change (k * g⁻¹) • (g • x) ∈ closure O
    rw [mul_smul, inv_smul_smul]
    exact hk

/-- **An equivariant map into the ball with partitioned zeros.** Let the points outside `A` of the
orbit type `(H)` form a set of dimension at most `n(H) + 1`, and let the fixed set of `H` in the
sphere be a Euclidean neighborhood retract connected below `n(H)`. An equivariant map from `A` to
the sphere extends to an equivariant map `P` from `X` to the ball, and the zeros of `P` are
partitioned into finitely many families of compact sets, each indexed by the cosets of the isotropy
group of a point outside `A` and permuted by `G` accordingly. -/
theorem exists_ball_map_orbitType_partition {G X V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (n : OrbitType G → ℕ) {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x) + 1))
    (hy : ∀ x ∉ A, IsENR (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (f : C(A, sphere (0 : V) 1)) (he : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (P : C(X, V)) (k : ℕ) (a : Fin k → X) (K : ∀ i, G ⧸ stabilizer G (a i) → Set X),
      (∀ x, ‖P x‖ ≤ 1) ∧ (∀ x : A, P x = (f x : V)) ∧
      (∀ (g : G) x, P (g • x) = radialHomeomorph (Homeomorph.smul g) (P x)) ∧
      (∀ i, a i ∉ A) ∧ (∀ i q, IsCompact (K i q)) ∧ (∀ i q, K i q ⊆ P ⁻¹' {0}) ∧
      (∀ i (g : G) x, g • x ∈ K i ↑g ↔ x ∈ K i ↑(1 : G)) ∧
      ∀ x ∈ P ⁻¹' {0}, ∃! b : Σ i, G ⧸ stabilizer G (a i), x ∈ K b.1 b.2 := by
  have hsub {C : Set X} (hAC : A ⊆ C) (x : X) (hx : x ∉ C) :
      HasCoveringDimLE (pointsOfType G (stabilizer G x) \ C : Set X) (n (orbitTypeOf G x) + 1) :=
    (IsEmbedding.inclusion (sdiff_subset_sdiff_right hAC)).hasCoveringDimLE
      (hd x fun h => hx (hAC h))
  -- extend to a closed neighbourhood `W` of `A`
  obtain ⟨R, hr, har, hir, v, hvG, hva⟩ := exists_equivariant_extension_near_of_orbitTypes ha hi
    (fun t => n t + 1) hd (fun x hx => (hy x hx).1) f he
  obtain ⟨W, hw, haw', hwr, hwi⟩ := exists_invariant_closed_nhds ha hr har hir
  have haw := haw'.trans interior_subset
  -- cover the complement of `W` and extend to the frontiers
  obtain ⟨k, a, U, haU, hu, hcov, hstab, huniq, hb, hj, hbDim⟩ :=
    exists_cover_small_frontier_orbitTypes ha hi
      (isOpen_interior (s := W)).isClosed_compl.isCompact n hd
  let B := ⋃ i, (univ : Set G) • frontier (U i)
  let w : C(W, sphere (0 : V) 1) := v.comp ⟨inclusion hwr, continuous_inclusion _⟩
  obtain ⟨hiS, s, hsG, hsw⟩ := exists_equivariant_extension_union_of_orbitTypes hw hwi hb hj n
    (fun x hx => (IsEmbedding.inclusion (inter_subset_inter_right _
      (sdiff_subset_sdiff_right haw))).hasCoveringDimLE (hbDim x fun h => hx.2 (haw h)))
    (fun x hx => hy x fun h => hx.2 (haw h)) w (fun g x => hvG g (inclusion hwr x))
  have hS : IsClosed (W ∪ B) := hw.union hb
  have has : A ⊆ W ∪ B := haw.trans subset_union_left
  -- extend to a neighbourhood and then radially
  obtain ⟨T, ht, hst, hit, t, htG, hts⟩ := exists_equivariant_extension_near_of_orbitTypes hS hiS
    (fun t => n t + 1) (hsub has) (fun x hx => (hy x (fun h => hx (has h))).1) s hsG
  obtain ⟨P, hP, hp, hpt, -⟩ := exists_equivariant_cone_extension hS hiS ht hit hst t htG
  have hps (x : ↥(W ∪ B)) : P x = (s x : V) := (hpt x).trans (congrArg Subtype.val (hts x))
  have hnz (x : X) (hx : P x = 0) (hx' : x ∈ W ∪ B) : False := by
    have hh : ‖P x‖ = 1 := (congrArg norm (hps ⟨x, hx'⟩)).trans
      (mem_sphere_zero_iff_norm.mp (s _).2)
    simp [hx] at hh
  have hiZ (g : G) (x : X) (hx : x ∈ P ⁻¹' {0}) : g • x ∈ P ⁻¹' {0} := by
    change P (g • x) = 0
    rw [hP, show P x = 0 from hx, radialHomeomorph_zero]
  obtain ⟨K, hc, hs, heq, hp'⟩ := exists_compact_coset_pieces (fun i => stabilizer G (a i))
    U hu hstab huniq (isClosed_singleton.preimage P.continuous).isCompact hiZ
    (fun x hx => hcov (fun h => hnz x hx (Or.inl (interior_subset h))))
    (disjoint_left.mpr (fun x hx h => hnz x hx (Or.inr h)))
  exact ⟨P, k, a, K, hp, fun x => (hps (inclusion has x)).trans (congrArg Subtype.val
    ((hsw (inclusion haw x)).trans (hva x))), hP, fun i h => haU i (haw' h), hc, hs, heq, hp'⟩

section Degree

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] {G : Type*} [Group G] [Finite G] [MulAction G M]
  [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem val_ne_zero (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
  norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)

/-- **Counting the zeros by orbits.** Let `F : M × [0, 1] → V` be a map which is equivariant for
homeomorphisms of `V` fixing `0`, and whose zeros are partitioned into compact pieces indexed by the
cosets of finitely many subgroups. The degrees of the two ends differ by a linear combination of the
indices of these subgroups. -/
theorem exists_degree_sub_eq_sum_index_of_partition
    (φ ψ : C(M, sphere (0 : V) 1)) (F : C(M × I, V)) (h0 : ∀ x, F (x, 0) = (φ x : V))
    (h1 : ∀ x, F (x, 1) = (ψ x : V)) (L : G → V ≃ₜ V) (hL : ∀ g, L g 0 = 0)
    (he : ∀ (g : G) x t, F (g • x, t) = L g (F (x, t)))
    {ι : Type*} [Fintype ι] (H : ι → Subgroup G) (K : ∀ i, G ⧸ H i → Set (M × I))
    (hc : ∀ i a, IsCompact (K i a)) (hs : ∀ i a, K i a ⊆ F ⁻¹' {0})
    (hK : ∀ i (g : G) x t, (g • x, t) ∈ K i (g : G ⧸ H i) ↔ (x, t) ∈ K i (↑(1 : G)))
    (hp : ∀ p, F p = 0 → ∃! b : Σ i, G ⧸ H i, p ∈ K b.1 b.2) :
    ∃ c : ι → ℤ, o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (H i).index := by
  classical
  let : ∀ i, Fintype (G ⧸ H i) := fun _ => Fintype.ofFinite _
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  -- the zeros lie in the interior of the cylinder
  have hin (p : M × I) (hz : F p = 0) : p ∈ range (cylι M) := by
    obtain ⟨x, t⟩ := p
    rw [mem_range_cylι]
    exact ⟨fun ht => val_ne_zero (φ x) ((h0 x).symm.trans
        (by rwa [show t = 0 from Subtype.ext ht] at hz)),
      fun ht => val_ne_zero (ψ x) ((h1 x).symm.trans
        (by rwa [show t = 1 from Subtype.ext ht] at hz))⟩
  let f := F.comp (⟨cylι M, continuous_cylι M⟩ : C(M × ioo, M × I))
  have hZ : IsCompact (f ⁻¹' {0}) :=
    (isOpenEmbedding_cylι M).isInducing.isCompact_preimage'
      (isClosed_singleton.preimage F.continuous).isCompact hin
  have hcK (i : ι) (a : G ⧸ H i) : IsCompact (cylι M ⁻¹' K i a) :=
    (isOpenEmbedding_cylι M).isInducing.isCompact_preimage' (hc i a) fun p hp' => hin p (hs i a hp')
  let T (g : G) : M × ioo ≃ₜ M × ioo := (Homeomorph.smul g).prodCongr (Homeomorph.refl _)
  let D (i : ι) := cylι M ⁻¹' K i (↑(1 : G))
  have hp' (p : M × ioo) (hz : p ∈ f ⁻¹' {0}) :
      ∃! b : Σ i, G ⧸ H i, p ∈ cylι M ⁻¹' K b.1 b.2 := hp _ hz
  have hD (i : ι) : IsClosed ((f ⁻¹' {0}) \ D i) := by
    let J := {b : Σ i, G ⧸ H i // b ≠ ⟨i, ↑(1 : G)⟩}
    have hd : (f ⁻¹' {0}) \ D i = (f ⁻¹' {0}) ∩ ⋃ b : J, cylι M ⁻¹' K b.val.1 b.val.2 := by
      ext p
      constructor
      · rintro ⟨hz, hn⟩
        obtain ⟨b, hb, _⟩ := hp' p hz
        exact ⟨hz, mem_iUnion.mpr ⟨⟨b, by rintro rfl; exact hn hb⟩, hb⟩⟩
      · rintro ⟨hz, hu⟩
        obtain ⟨b, hb⟩ := mem_iUnion.mp hu
        exact ⟨hz, fun hm => b.property ((hp' p hz).unique hb hm)⟩
    rw [hd]
    exact hZ.isClosed.inter (isClosed_iUnion_of_finite fun b => (hcK _ _).isClosed)
  have hm (i : ι) (a : G ⧸ H i) (p : M × ioo) :
      (T a.out).symm p ∈ D i ↔ p ∈ cylι M ⁻¹' K i a := by
    have ht (q : M × ioo) : T a.out q ∈ cylι M ⁻¹' K i a ↔ q ∈ D i := by
      have h := hK i a.out q.1 (cylι M q).2
      rwa [show (↑a.out : G ⧸ H i) = a from Quotient.out_eq a] at h
    rw [← ht, Homeomorph.apply_symm_apply]
  have hP : finrank ℝ (E × ℝ) = m + 1 + 1 := by rw [finrank_prod, hE, finrank_self]
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hV
  obtain ⟨c, hd⟩ := localDegree_eq_sum_card_mul oP oV hP hV f
    (fun i (a : G ⧸ H i) => T a.out) (fun _ a => L a.out)
    (fun _ a p => he a.out p.1 _) (fun _ a => hL a.out) hZ D hD
    (fun p hz => (existsUnique_congr (fun (b : Σ i, G ⧸ H i) => hm b.1 b.2 p)).mpr (hp' p hz))
  obtain ⟨s, hs, heq⟩ := localDegree_cylinder_eq o hE oP hP oV oS
  unfold f at hd
  rw [heq φ ψ F h0 h1] at hd
  refine ⟨fun i => s * c i, ?_⟩
  calc
    _ = s * (s * (o.degree oS hE ψ - o.degree oS hE φ)) := by rcases hs with rfl | rfl <;> ring
    _ = _ := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      ring

variable [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hc : IsClosed N) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)

include hφ hψ hc hH h₀ h₁

attribute [local instance] homotopyAction

/-- **The difference of the degrees** (Kushkuley and Balanov, Theorem 2.1′, p. 32). Let `φ` and `ψ`
be equivariant maps from a closed connected oriented topological manifold to a sphere of the same
dimension, with a finite group acting by homeomorphisms on both sides, and let them be equivariantly
homotopic on the closed invariant set `N`. For each orbit type `(H)` outside `N` let the points of
this type outside `N` form a set of dimension at most `n(H)`, and let the fixed set of `H` in the
sphere be a Euclidean neighborhood retract connected below `n(H)`. Then the degrees differ by a
linear combination of the sizes of orbits outside `N`. -/
theorem exists_degree_sub_eq_sum_index (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ N, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set M)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∉ N, IsENR (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) :
    ∃ (k : ℕ) (a : Fin k → M) (c : Fin k → ℤ), (∀ i, a i ∉ N) ∧
      o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (stabilizer G (a i)).index := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have : ContinuousConstSMul G (M × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨f, fe, f0, f1, fN⟩ := exists_cylinder_data hc hN φ ψ hφ hψ H hH h₀ h₁
  have hst (p : M × I) := stabilizer_homotopyAction G p
  have hty (p : M × I) : orbitTypeOf G p = orbitTypeOf G p.1 := congrArg OrbitType.mk (hst p)
  obtain ⟨F, k, a, K, -, hF, he, ha, hK, hs, hq, hp⟩ :=
    exists_ball_map_orbitType_partition n (isClosed_cylinderDataSet hc)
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
  have h0 (x : M) : F (x, 0) = (φ x : V) :=
    (hF ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (congrArg Subtype.val (f0 x))
  have h1 (x : M) : F (x, 1) = (ψ x : V) :=
    (hF ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (congrArg Subtype.val (f1 x))
  obtain ⟨c, h⟩ := exists_degree_sub_eq_sum_index_of_partition o hE oS φ ψ F h0 h1
    (fun g : G => radialHomeomorph (Homeomorph.smul g)) (fun _ => radialHomeomorph_zero _)
    (fun g x t => he g (x, t)) (fun i => stabilizer G (a i)) K hK hs
    (fun i g x t => hq i g (x, t)) hp
  refine ⟨k, fun i => (a i).1, c, fun i h => ha i (Or.inl h), h.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hst]

/-- **Comparison of degrees** (Kushkuley and Balanov, Theorem 2.1, p. 32). Under the hypotheses of
`exists_degree_sub_eq_sum_index` the degrees are congruent modulo every number which divides the
sizes of all orbits outside `N`. -/
theorem degree_modEq_of_dvd_index (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ N, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set M)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∉ N, IsENR (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (d : ℕ) (hdiv : ∀ x ∉ N, d ∣ (stabilizer G x).index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] := by
  obtain ⟨k, a, c, ha, h⟩ :=
    exists_degree_sub_eq_sum_index o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁ n hd hy
  rw [Int.modEq_iff_dvd, h]
  exact Finset.dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hdiv _ (ha i))) _

/-- **The case of a free action outside `N`** (Kushkuley and Balanov, Corollary 2.4, p. 37). The
degrees are congruent modulo the order of the group. -/
theorem degree_modEq_card (hf : ∀ x ∉ N, stabilizer G x = ⊥) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have hM : HasCoveringDimLE M (m + 1) :=
    coveringDim_le_iff.mp ((coveringDim_eq_of_chartedSpace (X := M) (E := E)).trans
      (congrArg Nat.cast hE)).le
  let e := fixedSubMulActionBotHomeomorph G (sphere (0 : V) 1)
  refine degree_modEq_of_dvd_index o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁ (fun _ => m + 1)
    (fun x _ => IsEmbedding.subtypeVal.hasCoveringDimLE hM) (fun x hx => ?_) _
    (fun x hx => by rw [hf x hx, Subgroup.index_bot])
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  rw [hf x hx]
  exact ⟨IsENR.of_homeomorph (Or.inr (isEuclideanNeighborhoodRetract_sphere V (by omega))) e.symm,
    (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank (by omega))⟩

end Degree

end TopComb.EquivHopf
