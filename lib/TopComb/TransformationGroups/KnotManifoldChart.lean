module

public import TopComb.TransformationGroups.KnotSpaceFundamental
public import TopComb.TransformationGroups.KnotManifoldGram
public import TopComb.Cech.ManifoldCells

/-!
# Linear charts at the points of the knot

Let `S : X → C` be a family of Gram matrices with the strata `A ⊆ B ⊆ X`, and let `W(S)` be the
`O(n)`-space over `X` of Section V.10 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972). A linear chart at a point of `A` (`TopComb.KnotChart`) is an open
embedding `j : ℝᵏ × C → X` which carries `ℝᵏ × 0` to `A` and `|w| = r` to `B`, with an equivariant
map `μ : ℝᵏ × (ℝⁿ × ℝⁿ) → ℝⁿ × ℝⁿ` such that `μ(u, F)` has the Gram matrix `S(j(u, γ(F)))`.

* `TopComb.BoundaryCollar.exists_knotChart`: over a point of `A` at which `A` is locally flat, an
  amenable `O(n)`-space has a linear chart.
* `TopComb.KnotChart.isOpenEmbedding_total`: the map `(u, F) ↦ (j(u, γ(F)), μ(u, F))` is an open
  embedding of `ℝᵏ × ℝⁿ × ℝⁿ` onto the part of `W(S)` over the range of `j`.
* `TopComb.KnotChart.isOpenCell_total`, `TopComb.KnotChart.isOpenCell_interior`,
  `TopComb.KnotChart.isOpenCell_boundary`, `TopComb.KnotChart.isOpenCell_knot`: the intersections of
  the range of `j` with `X - B`, `B` and `A`, and its preimage in `W(S)`, are open cells of the
  dimensions `k + 3`, `k + 2`, `k` and `k + 2n`.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **The range of an open embedding of a real vector space of dimension `d`** is an open
`d`-cell. -/
theorem isOpenCell_range_of_finrank {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {d : ℕ} (hE : finrank ℝ E = d) {φ : E → X}
    (hφ : IsOpenEmbedding φ) : IsOpenCell d (range φ) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  have h := isOpenCell_range (hφ.comp e.toHomeomorph.isOpenEmbedding)
  rwa [e.toHomeomorph.surjective.range_comp] at h

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- **Linear charts of a family of Gram matrices** at the points of `A`. -/
structure KnotChart (n : ℕ) (S : C(X, gramCone)) (B A : Set X) (k : ℕ) where
  /-- The chart of the base. -/
  j : C(EuclideanSpace ℝ (Fin k) × gramCone, X)
  /-- The equivariant map of the vectors. -/
  μ : C(EuclideanSpace ℝ (Fin k) × FramePair n, FramePair n)
  isOpenEmbedding_j : IsOpenEmbedding j
  mem_iff : ∀ t, j t ∈ A ↔ t.2.1 = 0
  mem_boundary_iff : ∀ t, j t ∈ B ↔ ‖t.2.1.2‖ = t.2.1.1
  μ_smul : ∀ (g : orthogonalGroup (Fin n) ℝ) u M, μ (u, g • M) = g • μ (u, M)
  pairGram_μ : ∀ u M, pairGram (μ (u, M)) = S (j (u, ⟨pairGram M, pairGram_mem M⟩))

namespace KnotChart

variable {S : C(X, gramCone)} {B A : Set X} {k : ℕ} (φ : KnotChart n S B A k)

/-- The Gram matrix of a pair as a point of the cone. -/
def gram (M : FramePair n) : gramCone := ⟨pairGram M, pairGram_mem M⟩

theorem isProperMap_gram : IsProperMap (gram : FramePair n → gramCone) :=
  isProperMap_of_comp_of_inj (continuous_pairGram.subtype_mk _) continuous_subtype_val
    isProperMap_pairGram Subtype.val_injective

/-! ### The chart of `W(S)` -/

section Total

variable (hn : 2 ≤ n)

/-- **The chart of `W(S)`**, `(u, F) ↦ (j(u, γ(F)), μ(u, F))`. -/
def total (p : EuclideanSpace ℝ (Fin k) × FramePair n) : GramSpace hn S :=
  GramSpace.mk (φ.j (p.1, gram p.2)) (φ.μ p) (φ.pairGram_μ p.1 p.2)

theorem continuous_total : Continuous (φ.total hn) :=
  GramSpace.continuous_mk (φ.j.continuous.comp (continuous_fst.prodMk
    (isProperMap_gram.continuous.comp continuous_snd))) φ.μ.continuous _

/-- The orbit types of `F` and `μ(u, F)` agree. -/
theorem coneStructure_eq (h : IsGramFamily B A S) (u : EuclideanSpace ℝ (Fin k))
    (M : FramePair n) : coneStructure n (S (φ.j (u, gram M)) : ℝ × ℂ) =
      coneStructure n (pairGram M) := by
  have h₁ := φ.mem_iff (u, gram M)
  have h₂ := φ.mem_boundary_iff (u, gram M)
  rw [← h.knotStructure_eq]
  unfold knotStructure
  split_ifs with hA hB
  · exact (coneStructure_zero (p := pairGram M) (congrArg Prod.fst (h₁.1 hA))).symm
  · refine (coneStructure_boundary (lt_of_le_of_ne ?_ fun h₀ => hA (h₁.2 ?_)) (h₂.1 hB)).symm
    · exact (norm_nonneg _).trans (pairGram_mem M)
    · exact Prod.ext h₀.symm (norm_le_zero_iff.1 ((pairGram_mem M).trans h₀.symm.le))
  · exact (coneStructure_interior
      (lt_of_le_of_ne (pairGram_mem M) fun h₀ => hB (h₂.2 h₀))).symm

include hn in
/-- **`F` and `μ(u, F)` have the same isotropy group.** -/
theorem stabilizer_μ (h : IsGramFamily B A S) (u : EuclideanSpace ℝ (Fin k)) (M : FramePair n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (φ.μ (u, M)) =
      stabilizer (orthogonalGroup (Fin n) ℝ) M := by
  have hle : stabilizer (orthogonalGroup (Fin n) ℝ) M ≤
      stabilizer (orthogonalGroup (Fin n) ℝ) (φ.μ (u, M)) := fun g hg => by
    rw [mem_stabilizer_iff] at hg ⊢
    rw [← φ.μ_smul, hg]
  have hmk : orbitTypeOf (orthogonalGroup (Fin n) ℝ) (φ.μ (u, M)) =
      orbitTypeOf (orthogonalGroup (Fin n) ℝ) M := by
    rw [orbitTypeOf_framePair hn, orbitTypeOf_framePair hn, φ.pairGram_μ]
    exact φ.coneStructure_eq h u M
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hmk
  refine eq_of_le_of_map_conj_eq ?_ hle ha
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem injective_total (h : IsGramFamily B A S) : Injective (φ.total hn) := by
  rintro ⟨u, M⟩ ⟨u', M'⟩ hp
  have h₁ : (u, gram M) = (u', gram M') :=
    φ.isOpenEmbedding_j.injective (congrArg (Pullback.fst _) hp)
  obtain ⟨rfl, h₂⟩ := Prod.mk.inj h₁
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_pairGram_eq (congrArg Subtype.val h₂)
  have h₃ : φ.μ (u, M) = φ.μ (u, g • M) := congrArg (Pullback.snd _) hp
  rw [φ.μ_smul] at h₃
  have h₄ : g ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (φ.μ (u, M)) := h₃.symm
  rw [φ.stabilizer_μ hn h] at h₄
  exact Prod.ext rfl (mem_stabilizer_iff.1 h₄).symm

theorem range_total : range (φ.total hn) = Pullback.fst _ ⁻¹' range φ.j := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, rfl⟩) ?_
  rintro p ⟨⟨u, q⟩, hq⟩
  have hM : pairGram (gramSection hn q) = q := pairGram_gramSection hn q.2
  have hq' : gram (gramSection hn q) = q := Subtype.ext hM
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := φ.μ (u, gramSection hn q))
    (M' := Pullback.snd _ p) (by
      rw [φ.pairGram_μ, GramSpace.pairGram_snd, ← hq]
      exact congrArg (fun t => (S (φ.j (u, t)) : ℝ × ℂ)) hq')
  refine ⟨(u, g • gramSection hn q), Pullback.ext ?_ ((φ.μ_smul _ _ _).trans hg)⟩
  refine Eq.trans ?_ hq
  exact congrArg (fun t => φ.j (u, t)) (Subtype.ext ((pairGram_smul g _).trans hM))

/-- **The chart of `W(S)` is an open embedding** onto the part of `W(S)` over the range of `j`. -/
theorem isOpenEmbedding_total [T2Space X] (h : IsGramFamily B A S) :
    IsOpenEmbedding (φ.total hn) := by
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have hmem (p) : φ.total hn p ∈ Pullback.fst _ ⁻¹' range φ.j := ⟨_, rfl⟩
  let f : EuclideanSpace ℝ (Fin k) × FramePair n →
      (Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S)) := fun p => ⟨φ.total hn p, hmem p⟩
  have hf : Continuous f := (φ.continuous_total hn).subtype_mk _
  let g : (Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S)) → range φ.j :=
    fun p => ⟨Pullback.fst _ p.1, p.2⟩
  have hg : Continuous g :=
    ((Pullback.fst _).continuous.comp continuous_subtype_val).subtype_mk _
  have hgf : IsProperMap (g ∘ f) := by
    have h₁ : IsProperMap (Prod.map id gram :
        EuclideanSpace ℝ (Fin k) × FramePair n → EuclideanSpace ℝ (Fin k) × gramCone) :=
      isProperMap_id.prodMap isProperMap_gram
    exact φ.isOpenEmbedding_j.isEmbedding.toHomeomorph.isProperMap.comp h₁
  have hfp : IsProperMap f := isProperMap_of_comp_of_t2 hf hg hgf
  have hfi : Injective f := fun p q hpq => φ.injective_total hn h (congrArg Subtype.val hpq)
  have hfs : Surjective f := fun p => by
    obtain ⟨q, hq⟩ := (φ.range_total hn).ge p.2
    exact ⟨q, Subtype.ext hq⟩
  have hfe : IsClosedEmbedding f := .of_continuous_injective_isClosedMap hf hfi hfp.isClosedMap
  have hfo : IsOpenEmbedding f := ⟨hfe.isEmbedding, by rw [hfs.range_eq]; exact isOpen_univ⟩
  exact (φ.isOpenEmbedding_j.isOpen_range.preimage
    (Pullback.fst _).continuous).isOpenEmbedding_subtypeVal.comp hfo

/-- **The part of `W(S)` over the range of `j` is an open cell** of dimension `k + 2n`. -/
theorem isOpenCell_total [T2Space X] (h : IsGramFamily B A S) :
    IsOpenCell (2 * n + k) (Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S)) := by
  rw [← φ.range_total hn]
  refine isOpenCell_range_of_finrank ?_ (φ.isOpenEmbedding_total hn h)
  rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  ring

end Total

/-! ### The cells of the base -/

/-- The map `(w, s) ↦ (|w| + eˢ, w)` onto the interior of the cone. -/
def coneInterior (p : ℂ × ℝ) : gramCone :=
  ⟨(‖p.1‖ + Real.exp p.2, p.1), le_add_of_nonneg_right (Real.exp_pos _).le⟩

theorem range_coneInterior : range coneInterior = {q : gramCone | ‖q.1.2‖ = q.1.1}ᶜ := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩ h
    have h' : ‖p.1‖ = ‖p.1‖ + Real.exp p.2 := h
    linarith [Real.exp_pos p.2]
  · intro h
    have h₀ : 0 < q.1.1 - ‖q.1.2‖ := sub_pos.2 (lt_of_le_of_ne q.2 h)
    refine ⟨(q.1.2, Real.log (q.1.1 - ‖q.1.2‖)), Subtype.ext (Prod.ext ?_ rfl)⟩
    change ‖q.1.2‖ + Real.exp _ = _
    rw [Real.exp_log h₀]
    ring

theorem isOpenEmbedding_coneInterior : IsOpenEmbedding coneInterior := by
  have hc : Continuous coneInterior := Continuous.subtype_mk (by fun_prop) _
  refine ⟨.of_comp (g := fun q : gramCone => (q.1.2, q.1.1 - ‖q.1.2‖)) hc (by fun_prop) ?_, ?_⟩
  · convert (IsEmbedding.id.prodMap Real.isOpenEmbedding_exp.isEmbedding :
      IsEmbedding (Prod.map (id : ℂ → ℂ) Real.exp)) using 1
    funext p
    exact Prod.ext rfl (add_sub_cancel_left _ _)
  · rw [range_coneInterior]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl

/-- **The part of the range of `j` off `B` is an open cell** of dimension `k + 3`. -/
theorem isOpenCell_interior : IsOpenCell (k + 3) (range φ.j \ B) := by
  have h := isOpenCell_range_of_finrank (d := k + 3) (by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex,
      finrank_self]) (φ.isOpenEmbedding_j.comp ((IsOpenEmbedding.id
        (X := EuclideanSpace ℝ (Fin k))).prodMap isOpenEmbedding_coneInterior))
  convert h using 1
  rw [range_comp, range_prodMap, range_id, range_coneInterior]
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨t, ⟨trivial, fun h => ht ((φ.mem_boundary_iff t).2 h)⟩, rfl⟩
  · rintro ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨⟨t, rfl⟩, fun h => ht ((φ.mem_boundary_iff t).1 h)⟩

/-- **The part of the range of `j` in `B` is an open cell** of `B` of dimension `k + 2`. -/
theorem isOpenCell_boundary : IsOpenCell (k + 2) (Subtype.val ⁻¹' range φ.j : Set B) := by
  let ι : EuclideanSpace ℝ (Fin k) × ℂ → EuclideanSpace ℝ (Fin k) × gramCone :=
    fun q => (q.1, ⟨(‖q.2‖, q.2), le_refl ‖q.2‖⟩)
  have hι : IsEmbedding ι := .of_comp (g := fun t : EuclideanSpace ℝ (Fin k) × gramCone =>
    (t.1, t.2.1.2)) (by fun_prop) (by fun_prop) IsEmbedding.id
  let e : EuclideanSpace ℝ (Fin k) × ℂ → B := fun q => ⟨φ.j (ι q), (φ.mem_boundary_iff _).2 rfl⟩
  have hr : range e = Subtype.val ⁻¹' range φ.j := by
    ext b
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨ι q, rfl⟩
    · rintro ⟨t, ht⟩
      have h₁ : ‖t.2.1.2‖ = t.2.1.1 := (φ.mem_boundary_iff t).1 (ht ▸ b.2)
      refine ⟨(t.1, t.2.1.2), Subtype.ext (Eq.trans ?_ ht)⟩
      exact congrArg φ.j (Prod.ext rfl (Subtype.ext (Prod.ext h₁ rfl)))
  rw [← hr]
  refine isOpenCell_range_of_finrank (by
    rw [finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex]) ⟨?_, ?_⟩
  · exact .of_comp ((φ.j.continuous.comp hι.continuous).subtype_mk _) continuous_subtype_val
      (φ.isOpenEmbedding_j.isEmbedding.comp hι)
  · rw [hr]
    exact φ.isOpenEmbedding_j.isOpen_range.preimage continuous_subtype_val

/-- **The part of the range of `j` in `A` is an open cell** of `A` of dimension `k`. -/
theorem isOpenCell_knot : IsOpenCell k (Subtype.val ⁻¹' range φ.j : Set A) := by
  let ι : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × gramCone :=
    fun u => (u, ⟨0, by simp [gramCone]⟩)
  have hι : IsEmbedding ι := .of_comp (g := Prod.fst) (by fun_prop) (by fun_prop) IsEmbedding.id
  let e : EuclideanSpace ℝ (Fin k) → A := fun u => ⟨φ.j (ι u), (φ.mem_iff _).2 rfl⟩
  have hr : range e = Subtype.val ⁻¹' range φ.j := by
    ext b
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨ι q, rfl⟩
    · rintro ⟨t, ht⟩
      have h₁ : t.2.1 = 0 := (φ.mem_iff t).1 (ht ▸ b.2)
      refine ⟨t.1, Subtype.ext (Eq.trans ?_ ht)⟩
      exact congrArg φ.j (Prod.ext rfl (Subtype.ext h₁.symm))
  rw [← hr]
  refine isOpenCell_range_of_finrank finrank_euclideanSpace_fin ⟨?_, ?_⟩
  · exact .of_comp ((φ.j.continuous.comp hι.continuous).subtype_mk _) continuous_subtype_val
      (φ.isOpenEmbedding_j.isEmbedding.comp hι)
  · rw [hr]
    exact φ.isOpenEmbedding_j.isOpen_range.preimage continuous_subtype_val

/-- The centre of the chart is a point of `A`. -/
theorem center_mem : φ.j (0, ⟨0, by simp [gramCone]⟩) ∈ A := (φ.mem_iff _).2 rfl

end KnotChart

/-! ### Existence -/

namespace BoundaryCollar

variable {B : Type} [TopologicalSpace B] (c : BoundaryCollar B X) [T2Space X] {A : Set B} {k : ℕ}
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (hn : 2 ≤ n)

include oB oA hA hn in
/-- **Linear charts of amenable spaces** at the points where `A` is locally flat. -/
theorem exists_knotChart {S : C(X, gramCone)}
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (hu : ∀ a, IsUnit (c.knotDegree hA oB oA h a)) {a : A} (ha : IsLocallyFlatAt k A (a : B)) :
    ∃ φ : KnotChart n S (range c.bottom) (c.bottom '' A) k, c.bottom a ∈ range φ.j := by
  have hbot := c.isClosedEmbedding_bottom.isEmbedding
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have hSa : (S (c.bottom a)).1.1 = 0 := h.zero _ ⟨a, a.2, rfl⟩
  let p : GramSpace hn S := GramSpace.mk (c.bottom a) 0 (by
    rw [pairGram_zero]
    exact Prod.ext hSa.symm (norm_le_zero_iff.1 ((S (c.bottom a)).2.trans hSa.le)).symm)
  have hs : c.IsAmenable hA oB oA hn (gramSpaceOver hn S (h.knotStructure_eq (n := n))) :=
    ⟨S, h, ⟨EquivariantHomeomorph.refl _ _, fun _ => rfl⟩, hu⟩
  obtain ⟨F, hF⟩ := c.exists_isLinearSlice_of_isLocallyFlatAt hn oB hA oA _ hs ha (w := p) rfl
  have hfix (g : orthogonalGroup (Fin n) ℝ) : g • p = p := Pullback.ext rfl (smul_zero g)
  obtain ⟨m, ρ, κ, h₀, hi⟩ := exists_gramChart hn hfix hF
  let eB : B ≃ₜ ↥(range c.bottom) := hbot.toHomeomorph
  let eA : A ≃ₜ ↥(c.bottom '' A) := hbot.homeomorphImage A
  have hdB (b : ↥(range c.bottom)) : IsLocallyEuclideanAt b (k + 2) := by
    have h₁ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin (k + 2)))
      (eB.symm b)
    rw [finrank_euclideanSpace_fin] at h₁
    simpa using h₁.map eB.isOpenEmbedding
  have ha' : c.bottom a ∈ c.bottom '' A := ⟨a, a.2, rfl⟩
  have hdA : IsLocallyEuclideanAt (⟨c.bottom a, ha'⟩ : ↥(c.bottom '' A)) k := by
    have h₁ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k)) a
    rw [finrank_euclideanSpace_fin] at h₁
    exact h₁.map eA.isOpenEmbedding
  obtain ⟨Ψ, hΨ₀, hΨg⟩ := κ.exists_homeomorph hn h (image_subset_range _ _) ha' hdA hdB h₀ hi
  obtain ⟨j, μ, hj, hjA, hjB, hj₀, hμ, hμS⟩ := κ.exists_coneChart hn h Ψ hΨ₀ hΨg
  exact ⟨⟨j, μ, hj, hjA, hjB, hμ, hμS⟩, _, hj₀.trans h₀⟩

end BoundaryCollar

end TopComb
