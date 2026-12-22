module

public import TopComb.Index.EquivHopf.Additivity
public import TopComb.Index.EquivHopf.OrbitIndex
public import TopComb.Index.EquivHopf.Relative
public import TopComb.Index.EquivHopf.ManifoldOrientation

/-!
# Chapter 1, §1.1.4. Orientation and degree

We use integral singular homology. The local degree is taken at a target value, the local
index at an isolated point of the source fibre. The orientations on the boundary in
Lemma 1.9 are induced by the connecting homomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set Topology TauCeti TopComb.EquivHopf TopComb.BoundaryDegree

namespace KushkuleyBalanov

variable {M N E F : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

/-- The orientation class around a compact set in `Hₙ(M, M ∖ K; ℤ)`. -/
abbrev fundamentalClassAround {K : Set M} (hK : IsCompact K) := o.fundamentalClassOn hE hK

/-- A degree over a compact set. This formulation also makes sense when local degrees
on different components disagree, in which case no integer satisfies the equation. -/
def HasDegreeOver (f : C(M, N)) {K : Set N} (hK : IsCompact K) (hf : IsCompact (f ⁻¹' K))
    (d : ℤ) : Prop :=
  localHomologyMap Rℤ f (subset_refl _) n (fundamentalClassAround o hE hf) =
    d • fundamentalClassAround o' hF hK

theorem hasDegreeOver_iff (f : C(M, N)) {K : Set N} (hK : IsCompact K)
    (hf : IsCompact (f ⁻¹' K)) (d : ℤ) :
    HasDegreeOver o o' hE hF f hK hf d ↔ ∀ y ∈ K, o.localDegree o' hE f y = d := by
  unfold HasDegreeOver fundamentalClassAround
  constructor
  · intro hd y hy
    have h := o.localHomologyRestriction_localHomologyMap_fundamentalClassOn o' hE f hf hy
    rw [hd, map_zsmul, o'.localHomologyRestriction_fundamentalClassOn hF hK hy] at h
    exact o'.zsmul_left_injective hF y h.symm
  · intro h
    refine localHomology_ext_of_isCompact Rℤ hF hK fun y hy => ?_
    rw [o.localHomologyRestriction_localHomologyMap_fundamentalClassOn o' hE f hf hy,
      h y hy, map_zsmul, o'.localHomologyRestriction_fundamentalClassOn hF hK hy]

theorem hasDegreeOver_degree [PreconnectedSpace N] {f : C(M, N)} (hf : IsProperMap f)
    {K : Set N} (hK : IsCompact K) :
    HasDegreeOver o o' hE hF f hK (hf.isCompact_preimage hK) (o.degree o' hE f) :=
  o.localHomologyMap_fundamentalClassOn_preimage o' hE hF hf hK

include hF in
/-- Even without global properness, the local degrees are locally constant along a compact
set with compact inverse image. A difference of orientation classes that vanishes at a point
vanishes along a neighbourhood of it, by continuity of local homology. -/
theorem isLocallyConstant_localDegree_on (f : C(M, N)) {K : Set N}
    (hK : IsCompact K) (hf : IsCompact (f ⁻¹' K)) :
    IsLocallyConstant (fun y : K => o.localDegree o' hE f y) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  let d := o.localDegree o' hE f y
  let a := localHomologyMap Rℤ f (subset_refl _) n (o.fundamentalClassOn hE hf) -
    d • o'.fundamentalClassOn hF hK
  have h (z : K) : localHomologyRestriction Rℤ (singleton_subset_iff.mpr z.property) n a = 0 ↔
      o.localDegree o' hE f z = d := by
    unfold a
    rw [map_sub, sub_eq_zero,
      o.localHomologyRestriction_localHomologyMap_fundamentalClassOn o' hE f hf z.property,
      map_zsmul, o'.localHomologyRestriction_fundamentalClassOn hF hK z.property]
    exact (o'.zsmul_left_injective hF z).eq_iff
  obtain ⟨U, hU, b, hb⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq Rℤ n a
  have hy := (h y).2 rfl
  rw [← hb, localHomologyRestriction_comp_apply] at hy
  have hUy := nhdsSet_mono (singleton_subset_iff.mpr y.property) hU
  obtain ⟨V, hV, hVU, hv⟩ :=
    exists_mem_nhdsSet_localHomologyRestriction_eq_zero Rℤ n hUy b hy
  rw [nhdsSet_singleton] at hV
  filter_upwards [continuous_subtype_val.continuousAt (x := y) hV] with z hz
  apply (h z).mp
  rw [← hb, localHomologyRestriction_comp_apply,
    ← localHomologyRestriction_comp_apply Rℤ (singleton_subset_iff.mpr (show z.val ∈ V from hz))
      hVU, hv, map_zero]

/-- There is a unique degree over a compact connected set with compact inverse image. -/
theorem existsUnique_hasDegreeOver (f : C(M, N)) {K : Set N}
    (hK : IsCompact K) (hf : IsCompact (f ⁻¹' K)) (hc : IsConnected K) :
    ∃! d : ℤ, HasDegreeOver o o' hE hF f hK hf d := by
  obtain ⟨y, hy⟩ := hc.nonempty
  have := isConnected_iff_connectedSpace.mp hc
  refine ⟨o.localDegree o' hE f y, ?_, fun e he => ?_⟩
  · apply (hasDegreeOver_iff _ _ _ _ _ _ _ _).mpr
    have h := isLocallyConstant_localDegree_on o o' hE hF f hK hf
    exact fun z hz => h.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨y, hy⟩
  · exact ((hasDegreeOver_iff _ _ _ _ _ _ _ _).mp he y hy).symm

/-- Degree over a compact connected set with compact inverse image. -/
def degreeOver (f : C(M, N)) {K : Set N} (hK : IsCompact K)
    (hf : IsCompact (f ⁻¹' K)) (hc : IsConnected K) : ℤ :=
  (existsUnique_hasDegreeOver o o' hE hF f hK hf hc).exists.choose

theorem degreeOver_eq_iff (f : C(M, N)) {K : Set N} (hK : IsCompact K)
    (hf : IsCompact (f ⁻¹' K)) (hc : IsConnected K) (d : ℤ) :
    degreeOver o o' hE hF f hK hf hc = d ↔ HasDegreeOver o o' hE hF f hK hf d := by
  have h := existsUnique_hasDegreeOver o o' hE hF f hK hf hc
  exact ⟨fun hd => hd ▸ h.exists.choose_spec, h.unique h.exists.choose_spec⟩

theorem degreeOver_eq_degree [PreconnectedSpace N] {f : C(M, N)} (hf : IsProperMap f)
    {K : Set N} (hK : IsCompact K) (hc : IsConnected K) :
    degreeOver o o' hE hF f hK (hf.isCompact_preimage hK) hc = o.degree o' hE f :=
  (degreeOver_eq_iff _ _ _ _ _ _ _ _ _).mpr (hasDegreeOver_degree o o' hE hF hf hK)

/-- The degree around zero of a map to a punctured inner product space. -/
def degreeZero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = n + 1)]
    (oS : HomologicalOrientation (Metric.sphere (0 : V) 1) (EuclideanSpace ℝ (Fin n)) n)
    (f : C(M, ({0}ᶜ : Set V))) : ℤ :=
  o.degree oS hE ((radial V).comp f)

section Boundary

variable {X Y B D : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {ι : M → X} {κ : N → Y}
  (hι : IsOpenEmbedding ι) (hc : IsCollared (Subtype.val : ((range ι)ᶜ : Set X) → X))
  (hκ : IsOpenEmbedding κ) (hd : IsCollared (Subtype.val : ((range κ)ᶜ : Set Y) → Y))
  [ChartedSpace B ((range ι)ᶜ : Set X)] [ChartedSpace D ((range κ)ᶜ : Set Y)]
  [CompactSpace ((range ι)ᶜ : Set X)] [CompactSpace ((range κ)ᶜ : Set Y)]

/-- The orientation convention for Lemma 1.9 can always be realized. -/
theorem exists_inducedBoundaryOrientation
    (o : HomologicalOrientation M E (n + 1)) (hE : finrank ℝ E = n + 1)
    (hB : finrank ℝ B = n) :
    ∃ oB : HomologicalOrientation ((range ι)ᶜ : Set X) B n,
      oB.fundamentalClass hB = inducedBoundaryClass o hE hι hc :=
  exists_orientation_fundamentalClass_eq hB (isFundamentalClass_inducedBoundaryClass o hE hι hc)

/-- Lemma 1.9. Relative and boundary degrees agree. The target interior is connected.
The two boundaries may have several components. -/
theorem lemma_1_9 [ConnectedSpace N] [Nonempty ((range κ)ᶜ : Set Y)]
    (o : HomologicalOrientation M E (n + 1)) (hE : finrank ℝ E = n + 1)
    (o' : HomologicalOrientation N F (n + 1)) (hF : finrank ℝ F = n + 1)
    (oB : HomologicalOrientation ((range ι)ᶜ : Set X) B n) (hB : finrank ℝ B = n)
    (oD : HomologicalOrientation ((range κ)ᶜ : Set Y) D n) (hD : finrank ℝ D = n)
    (hb : oB.fundamentalClass hB = inducedBoundaryClass o hE hι hc)
    (hd' : oD.fundamentalClass hD = inducedBoundaryClass o' hF hκ hd)
    (f : C(X, Y)) (hf : f ⁻¹' range κ ⊆ range ι) :
    relativeDegree o hE hι hc o' hF hκ hd f hf = oB.degree oD hB (onBoundary f hf) :=
  (degree_onBoundary hι hc hκ hd f hf o hE o' hF oB hB oD hD hb hd').symm

end Boundary

section Additivity

variable {ι : Type*} [Fintype ι] {P : ι → Type}
  [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] [∀ i, ChartedSpace E (P i)]
  {j : ∀ i, C(P i, M)} (hj : ∀ i, IsOpenEmbedding (j i))

include hF in
/-- Lemma 1.10 at a point. A partition by open pieces need only be disjoint on the fibre. -/
theorem lemma_1_10_local (f : C(M, N)) {y : N} (hc : IsCompact (f ⁻¹' {y}))
    (hp : ∀ x ∈ f ⁻¹' {y}, ∃! i, x ∈ range (j i)) :
    o.localDegree o' hE f y = ∑ i, (o.comap (hj i)).localDegree o' hE (f.comp (j i)) y :=
  localDegree_eq_sum_open o hE hj o' hF f hc hp

/-- Lemma 1.10. Degree over a compact set is additive over a finite open partition of its
inverse image. No finiteness hypothesis on the fibres is needed. -/
theorem lemma_1_10 (f : C(M, N)) {K : Set N} (hK : IsCompact K) (hf : IsCompact (f ⁻¹' K))
    (hp : ∀ x ∈ f ⁻¹' K, ∃! i, x ∈ range (j i)) (d : ι → ℤ)
    (hd : ∀ i, HasDegreeOver (o.comap (hj i)) o' hE hF (f.comp (j i)) hK
      (isCompact_piece hj hf hp i) (d i)) :
    HasDegreeOver o o' hE hF f hK hf (∑ i, d i) := by
  rw [hasDegreeOver_iff]
  intro y hy
  have hs := preimage_mono (f := f) (singleton_subset_iff.mpr hy)
  have hc := hf.of_isClosed_subset (isClosed_singleton.preimage f.continuous) hs
  rw [localDegree_eq_sum_open o hE hj o' hF f hc (fun x hx => hp x (hs hx))]
  exact Finset.sum_congr rfl fun i _ =>
    (hasDegreeOver_iff _ _ _ _ _ _ _ _).mp (hd i) y hy

/-- Lemma 1.10 for the integer degree over a connected set. -/
theorem lemma_1_10_sum (f : C(M, N)) {K : Set N} (hK : IsCompact K) (hf : IsCompact (f ⁻¹' K))
    (hc : IsConnected K) (hp : ∀ x ∈ f ⁻¹' K, ∃! i, x ∈ range (j i)) :
    degreeOver o o' hE hF f hK hf hc = ∑ i,
      degreeOver (o.comap (hj i)) o' hE hF (f.comp (j i)) hK (isCompact_piece hj hf hp i) hc := by
  rw [degreeOver_eq_iff]
  refine lemma_1_10 o o' hE hF hj f hK hf hp _ fun i => ?_
  exact (degreeOver_eq_iff _ _ _ _ _ _ _ hc _).mp rfl

end Additivity

include hF in
/-- Lemma 1.11. The degree of a homeomorphism is a unit in the integers. -/
theorem lemma_1_11 [ConnectedSpace M] [ConnectedSpace N] (e : M ≃ₜ N) :
    o.degree o' hE e = 1 ∨ o.degree o' hE e = -1 :=
  degree_homeomorph o o' hE hF e

/-- Lemma 1.12. Multiplicativity of degree under composition of proper maps. -/
theorem lemma_1_12 [PreconnectedSpace N] {P G : Type} [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
    (o'' : HomologicalOrientation P G n) (hG : finrank ℝ G = n)
    {g : C(N, P)} {f : C(M, N)} (hg : IsProperMap g) (hf : IsProperMap f) :
    o.degree o'' hE (g.comp f) = o'.degree o'' hF g * o.degree o' hE f :=
  o.degree_comp o' o'' hE hF hG hg hf

section Equivariance

variable [ConnectedSpace M] [ConnectedSpace N] {G : Type*} [Group G]
  [MulAction G M] [ContinuousConstSMul G M] [MulAction G N] [ContinuousConstSMul G N]

/-- Remark 1.1(a). An equivariant map of nonzero degree forces the two orientation
homomorphisms to be equal. -/
theorem remark_1_1_a {f : C(M, N)} (hf : IsProperMap f)
    (he : ∀ g : G, ∀ x, f (g • x) = g • f x) (hn : ¬ Concordant o o' hE hF G) :
    o.degree o' hE f = 0 :=
  degree_eq_zero_of_not_concordant o o' hE hF hf he hn

/-- Remark 1.1(b). A finite orbit fibre contributes the local index times the index of
the stabilizer. The action need not be free. -/
theorem remark_1_1_b {f : C(M, N)} (hf : IsProperMap f)
    (he : ∀ g : G, ∀ x, f (g • x) = g • f x) (hc : Concordant o o' hE hF G)
    {q : M} {y : N} (hq : f ⁻¹' {y} = MulAction.orbit G q)
    (hfin : (MulAction.orbit G q).Finite) :
    o.degree o' hE f = (Nat.card (G ⧸ MulAction.stabilizer G q) : ℤ) * o.localIndex o' f q :=
  degree_eq_card_orbit_mul o o' hE hF hf he hc hq hfin

end Equivariance

section Products

variable [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
  {Z W G H : Type} [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z] [CompactSpace Z]
  [TopologicalSpace W] [T2Space W] [ConnectedSpace W] [CompactSpace W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H W]
  {p : ℕ} (oZ : HomologicalOrientation Z G p) (hG : finrank ℝ G = p)
  (oW : HomologicalOrientation W H p) (hH : finrank ℝ H = p)

attribute [local instance] TopComb.EquivHopf.prodModel

/-- Lemma 1.13. The ordered cross product gives the product fundamental class. -/
theorem lemma_1_13_fundamentalClass (h : finrank ℝ (E × G) = n + p) :
    (prodOrientation hE hG o oZ).fundamentalClass h =
      intCross (o.fundamentalClass hE) (oZ.fundamentalClass hG) :=
  fundamentalClass_prodOrientation hE hG o oZ h

/-- Lemma 1.13. The degree of a product map is the product of degrees. -/
theorem lemma_1_13 (f : C(M, N)) (g : C(Z, W)) :
    (prodOrientation hE hG o oZ).degree (prodOrientation hF hH o' oW)
      (by rw [Module.finrank_prod, hE, hG]) (f.prodMap g) =
        o.degree o' hE f * oZ.degree oW hG g :=
  degree_prodMap hE hG o oZ hF hH o' oW f g

/-- Lemma 1.13, cylinder convention. Write the interval coordinate last and orient the
cylinder so that its boundary class is the end at one minus the end at zero. -/
theorem lemma_1_13_cylinder :
    ∃ oP : HomologicalOrientation (M × ioo) (E × ℝ) (n + 1),
      inducedBoundaryClass oP (by rw [Module.finrank_prod, hE, Module.finrank_self])
        (isOpenEmbedding_cylι M) (isCollared_cylBdry M) =
        o.mapFundamentalClass hE (end₁ M) - o.mapFundamentalClass hE (end₀ M) := by
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  have hP : finrank ℝ (E × ℝ) = n + 1 := by rw [Module.finrank_prod, hE, Module.finrank_self]
  have hi := isOpenEmbedding_cylι M
  have hc := isCollared_cylBdry M
  obtain ⟨c, he⟩ := exists_singularHomologyδ_eq (M := M) (k := n) (relClass oP hP hi hc)
  have hβ : inducedBoundaryClass oP hP hi hc = _ := he
  have hfund := isFundamentalClass_inducedBoundaryClass oP hP hi hc
  rw [hβ] at hfund
  obtain ⟨u, hu, hcu⟩ := eq_zsmul_fundamentalClass_of_isFundamentalClass o hE
    (isFundamentalClass_of_sub hfund)
  rw [hcu] at hβ
  simp only [HomologicalOrientation.mapFundamentalClass_def]
  rcases hu with rfl | rfl
  · refine ⟨oP, ?_⟩
    rw [one_smul] at hβ
    exact hβ
  · refine ⟨-oP, ?_⟩
    have hneg : inducedBoundaryClass (-oP) hP hi hc = - inducedBoundaryClass oP hP hi hc := by
      unfold inducedBoundaryClass relClass
      rw [HomologicalOrientation.fundamentalClassRel_neg, map_neg]
      rfl
    rw [hneg, hβ, neg_one_zsmul]
    erw [map_neg, map_neg, neg_sub, neg_sub_neg]
    rfl

end Products

end KushkuleyBalanov
