module

public import TopComb.EuclideanTelescopes.OpenCells
public import TopComb.TransformationGroups.WildPoints.CellEngulfing

/-!
# Contractible manifolds which are Euclidean spaces

Let `V` be a contractible `n`-manifold, `n ≥ 5`, with a family of open neighbourhoods `P r` of
infinity and closed sets `C r ⊇ P r`, `0 < r < r₀`, with `C s ⊆ P r` for `s < r`, that decrease to
the empty set, such that the pairs `(V - C s, P r - C s)`, `s < r`, are 2-connected. Then `V`
is homeomorphic to `ℝⁿ` (`TopComb.nonempty_homeomorph_euclideanSpace_of_ends`). This is a form of
the characterization of `ℝⁿ` by contractibility and simple connectivity at infinity due to
J. Stallings, *The piecewise-linear structure of Euclidean space*, Proc. Cambridge Philos. Soc. 58
(1962), and, for topological manifolds, to L. C. Siebenmann, *On detecting Euclidean space
homotopically among topological manifolds*, Invent. Math. 6 (1968). The proof here uses the
engulfing theorem of Newman.
-/

@[expose] public section

open Set Metric Topology

namespace TopComb

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Engulfing

/-- **Neighbourhoods of infinity**: open subsets `P r`, `0 < r < r₀`, of a space `V`, with compact
complements, with `P r = ⋃_{s < r} P s` and with empty intersection, and closed sets `C r ⊇ P r`
with `C s ⊆ P r` for `s < r`. -/
structure IsEndFamily {V : Type*} [TopologicalSpace V] (P C : ℝ → Set V) (r₀ : ℝ) : Prop where
  pos : 0 < r₀
  isOpen : ∀ r ∈ Ioo 0 r₀, IsOpen (P r)
  isClosed : ∀ r ∈ Ioo 0 r₀, IsClosed (C r)
  subset : ∀ r ∈ Ioo 0 r₀, P r ⊆ C r
  subset_of_lt : ∀ s r, 0 < s → s < r → r < r₀ → C s ⊆ P r
  exists_mem : ∀ r ∈ Ioo 0 r₀, ∀ x ∈ P r, ∃ s ∈ Ioo 0 r, x ∈ P s
  isCompact_compl : ∀ r ∈ Ioo 0 r₀, IsCompact (P r)ᶜ
  exists_notMem : ∀ x, ∃ r ∈ Ioo 0 r₀, x ∉ P r

namespace IsEndFamily

variable {V : Type*} [TopologicalSpace V] {P C : ℝ → Set V} {r₀ : ℝ}
  (h : IsEndFamily P C r₀)

include h

theorem mono {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < r₀) : P s ⊆ P r := by
  rcases hsr.eq_or_lt with rfl | hsr
  exacts [subset_rfl, (h.subset s ⟨hs, hsr.trans hr⟩).trans (h.subset_of_lt s r hs hsr hr)]

theorem mono' {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < r₀) : C s ⊆ C r := by
  rcases hsr.eq_or_lt with rfl | hsr
  exacts [subset_rfl, (h.subset_of_lt s r hs hsr hr).trans (h.subset r ⟨hs.trans hsr, hr⟩)]

/-- A compact subset of `P r` lies in some `P s`, `s₀ < s < r`. -/
theorem exists_subset {r s₀ : ℝ} (hr : r ∈ Ioo 0 r₀) (hs₀ : s₀ < r) {Q : Set V}
    (hQ : IsCompact Q) (hQP : Q ⊆ P r) : ∃ s ∈ Ioo 0 r, s₀ < s ∧ Q ⊆ P s := by
  obtain ⟨m, hm₀, hmr⟩ := exists_between (max_lt hr.1 hs₀)
  have : Nonempty (Ioo m r) := (nonempty_Ioo.2 hmr).to_subtype
  have hpos (s : Ioo m r) : 0 < s.1 := (le_max_left _ _).trans_lt (hm₀.trans s.2.1)
  obtain ⟨s, hs⟩ := hQ.elim_directed_cover (fun s : Ioo m r => P s)
    (fun s => h.isOpen s ⟨hpos s, s.2.2.trans hr.2⟩) (fun x hx => by
      obtain ⟨s, hs, hxs⟩ := h.exists_mem r hr x (hQP hx)
      obtain ⟨t, ht, htr⟩ := exists_between (max_lt hs.2 hmr)
      exact mem_iUnion.2 ⟨⟨t, (le_max_right _ _).trans_lt ht, htr⟩,
        h.mono hs.1 ((le_max_left _ _).trans ht.le) (htr.trans hr.2) hxs⟩)
    (directed_of_isDirected_le fun s t hst => h.mono (hpos s) hst (t.2.2.trans hr.2))
  exact ⟨s, ⟨hpos s, s.2.2⟩, (le_max_right _ _).trans_lt (hm₀.trans s.2.1), hs⟩

/-- A compact set is disjoint from some `P r`. -/
theorem exists_disjoint {K : Set V} (hK : IsCompact K) : ∃ r ∈ Ioo 0 r₀, K ⊆ (P r)ᶜ := by
  have : Nonempty (Ioo 0 r₀) := (nonempty_Ioo.2 h.pos).to_subtype
  obtain ⟨r, hr⟩ := hK.elim_directed_cover (fun r : Ioo 0 r₀ => (C r)ᶜ)
    (fun r => (h.isClosed r r.2).isOpen_compl) (fun x _ => by
      obtain ⟨r, hr, hx⟩ := h.exists_notMem x
      obtain ⟨s, hs, hsr⟩ := exists_between hr.1
      exact mem_iUnion.2 ⟨⟨s, hs, hsr.trans hr.2⟩,
        fun hx' => hx (h.subset_of_lt s r hs hsr hr.2 hx')⟩)
    fun a b => ⟨⟨min a.1 b.1, lt_min a.2.1 b.2.1, (min_le_left _ _).trans_lt a.2.2⟩,
      compl_subset_compl.2 (h.mono' (lt_min a.2.1 b.2.1) (min_le_left _ _) a.2.2),
      compl_subset_compl.2 (h.mono' (lt_min a.2.1 b.2.1) (min_le_right _ _) b.2.2)⟩
  exact ⟨r, r.2, hr.trans (compl_subset_compl.2 (h.subset r r.2))⟩

theorem sigmaCompactSpace : SigmaCompactSpace V := by
  have hk (k : ℕ) : r₀ / (k + 2) ∈ Ioo 0 r₀ :=
    ⟨div_pos h.pos (by positivity), div_lt_self h.pos (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])⟩
  refine isSigmaCompact_univ_iff.1 (eq_univ_of_forall (fun x => ?_) ▸
    isSigmaCompact_iUnion_of_isCompact _ fun k => h.isCompact_compl _ (hk k))
  obtain ⟨r, hr, hx⟩ := h.exists_notMem x
  obtain ⟨k, hkr⟩ := exists_nat_gt (r₀ / r)
  refine mem_iUnion.2 ⟨k, fun hx' => hx (h.mono (hk k).1 ?_ hr.2 hx')⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hr.1] at hkr
  nlinarith [hr.1]

end IsEndFamily

/-- Connectivity of the pair `(X - C, U - C)` is invariant under homeomorphisms of `X`. -/
theorem newmanConnectivity_compl_image {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {C U : Set X} {p : ℕ} (hc : NewmanConnectivity (Cᶜ : Set X) (Subtype.val ⁻¹' U) p) :
    NewmanConnectivity ((h '' C)ᶜ : Set X) (Subtype.val ⁻¹' (h '' U)) p := by
  let e : (Cᶜ : Set X) ≃ₜ ((h '' C)ᶜ : Set X) := h.subtype fun x => by
    rw [mem_compl_iff, mem_compl_iff, h.injective.mem_set_image]
  convert hc.image e using 1
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨⟨y, fun hyC => x.2 ⟨y, hyC, hyx⟩⟩, hy, Subtype.ext hyx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, rfl⟩

variable {V : Type*} [MetricSpace V] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [ContractibleSpace V] {P C : ℝ → Set V} {r₀ : ℝ}

/-- **An open cell and a neighbourhood of infinity cover the manifold**: in the situation of
`TopComb.nonempty_homeomorph_euclideanSpace_of_ends`, for each `r` the manifold `V` is the union
of an open cell and the image of `P r` under a homeomorphism of `V`. -/
theorem exists_cell_union_end (hn : 5 ≤ n) (hP : IsEndFamily P C r₀)
    (hc : ∀ s r, 0 < s → s < r → r < r₀ →
      NewmanConnectivity ((C s)ᶜ : Set V) (Subtype.val ⁻¹' P r) 2)
    {r : ℝ} (hr : r ∈ Ioo 0 r₀) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → V) (H : V ≃ₜ V), IsOpenEmbedding u ∧
      range u ∪ H '' P r = univ := by
  classical
  obtain ⟨s₀, hs₀, hs₀r⟩ := exists_between hr.1
  have hs₀' : s₀ ∈ Ioo 0 r₀ := ⟨hs₀, hs₀r.trans hr.2⟩
  choose j hj hj₀ using exists_openEmbedding_euclidean_at (n := n) (M := V)
  have hjo (i : V) : IsOpen (j i '' ball 0 1) := (hj i).isOpenMap _ isOpen_ball
  obtain ⟨t, ht⟩ := (hP.isCompact_compl s₀ hs₀').elim_finite_subcover
    (fun i => j i '' ball 0 1) hjo fun x _ =>
      mem_iUnion.2 ⟨x, 0, mem_ball_self one_pos, hj₀ x⟩
  suffices h : ∀ q : Finset V, ∃ (u : EuclideanSpace ℝ (Fin n) → V) (H : V ≃ₜ V),
      IsOpenEmbedding u ∧ (⋃ i ∈ t \ q, j i '' ball 0 1)ᶜ ⊆ range u ∪ H '' P r by
    obtain ⟨u, H, hu, hH⟩ := h t
    refine ⟨u, H, hu, eq_univ_of_univ_subset (subset_trans (fun x _ => ?_) hH)⟩
    simp
  intro q
  induction q using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ : Nonempty V := inferInstance
    refine ⟨j x, Homeomorph.refl V, hj x, fun y hy => .inr ⟨y, ?_, rfl⟩⟩
    refine hP.mono hs₀ hs₀r.le hr.2 (by_contra fun hy' => hy ?_)
    simpa using ht hy'
  | insert a q _ ih =>
    obtain ⟨u, H, hu, hH⟩ := ih
    let F : Set V := (⋃ i ∈ t \ insert a q, j i '' ball 0 1)ᶜ
    have hF : IsClosed F := (isOpen_biUnion fun i _ => hjo i).isClosed_compl
    have hFc : F ⊆ range u ∪ (H '' P r ∪ j a '' ball 0 1) := by
      intro x hx
      by_cases hxa : x ∈ j a '' ball 0 1
      · exact .inr (.inr hxa)
      refine (hH fun hx' => hx ?_).imp id .inl
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
      refine mem_iUnion₂.2 ⟨i, ?_, hxi⟩
      have hia : i ≠ a := by
        rintro rfl
        exact hxa hxi
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hi ⊢
      exact ⟨hi.1, not_or.2 ⟨hia, hi.2⟩⟩
    have hU : IsOpen (H '' P r) := H.isOpenMap _ (hP.isOpen r hr)
    -- the compact part of `F`
    have hG : IsCompact (F ∩ H '' (P s₀)ᶜ) :=
      ((hP.isCompact_compl s₀ hs₀').image H.continuous).inter_left hF
    obtain ⟨B, B', hB, hB', hBu, hB'c, hGB⟩ := exists_compact_pair_subsets_of_open_cover hG
      hu.isOpen_range (hU.union (hjo a)) (inter_subset_left.trans hFc)
    obtain ⟨C₂, C₃, hC₂, -, hC₂U, hC₃, hB'C⟩ := exists_compact_pair_subsets_of_open_cover hB'
      hU (hjo a) hB'c
    have hcl : H '' C s₀ ⊆ H '' P r :=
      image_mono (hP.subset_of_lt s₀ r hs₀ hs₀r hr.2)
    obtain ⟨v, G, hv, hG'⟩ := exists_cell_union_engulfing hn hu (hj a) hB hBu
      ((H.isClosedMap _ (hP.isClosed s₀ hs₀')).union hC₂.isClosed) hU (union_subset hcl hC₂U)
      (fun Q hQ hQU => by
        obtain ⟨s, hs, hs₀s, hQs⟩ := hP.exists_subset hr hs₀r
          ((hC₂.union hQ).image H.symm.continuous) (by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨y, hy, rfl⟩ := union_subset hC₂U hQU hx
            rwa [H.symm_apply_apply])
        have hQs' : C₂ ∪ Q ⊆ H '' C s := fun x hx =>
          ⟨H.symm x, hP.subset s ⟨hs.1, hs.2.trans hr.2⟩ (hQs (mem_image_of_mem _ hx)),
            H.apply_symm_apply x⟩
        exact ⟨H '' C s, H.isClosedMap _ (hP.isClosed s ⟨hs.1, hs.2.trans hr.2⟩),
          union_subset (union_subset (image_mono (hP.mono' hs₀ hs₀s.le
            (hs.2.trans hr.2))) (subset_union_left.trans hQs')) (subset_union_right.trans hQs'),
          image_mono (hP.subset_of_lt s r hs.1 hs.2 hr.2),
          newmanConnectivity_compl_image H (hc s r hs.1 hs.2 hr.2)⟩)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    refine ⟨v, H.trans G, hv, fun x hx => ?_⟩
    have hx' : x ∈ B ∪ (H '' C s₀ ∪ C₂) ∪ j a '' closedBall 0 1 := by
      by_cases hxs : x ∈ H '' P s₀
      · exact .inl (.inr (.inl (image_mono (hP.subset s₀ hs₀') hxs)))
      · have hxs' : x ∈ H '' (P s₀)ᶜ := by rwa [image_compl_eq H.bijective]
        rcases hGB ⟨hx, hxs'⟩ with hxB | hxB
        · exact .inl (.inl hxB)
        · rcases hB'C hxB with hxC | hxC
          · exact .inl (.inr (.inr hxC))
          · exact .inr (image_mono ball_subset_closedBall (hC₃ hxC))
    refine (hG' hx').imp id fun h => ?_
    rwa [← image_comp] at h

/-- **Contractible manifolds which are Euclidean spaces.** Let `V` be a contractible `n`-manifold,
`n ≥ 5`, with neighbourhoods of infinity `P r ⊆ C r`, `0 < r < r₀`, such that the pairs
`(V - C s, P r - C s)` are 2-connected for `s < r`. Then `V` is homeomorphic to `ℝⁿ`. -/
theorem nonempty_homeomorph_euclideanSpace_of_ends (hn : 5 ≤ n) (hP : IsEndFamily P C r₀)
    (hc : ∀ s r, 0 < s → s < r → r < r₀ →
      NewmanConnectivity ((C s)ᶜ : Set V) (Subtype.val ⁻¹' P r) 2) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ V) := by
  have := hP.sigmaCompactSpace
  refine nonempty_homeomorph_of_forall_compact_subset_cell fun K hK => ?_
  obtain ⟨r, hr, hKr⟩ := hP.exists_disjoint hK
  obtain ⟨u, H, hu, huH⟩ := exists_cell_union_end hn hP hc hr
  refine ⟨H.symm ∘ u, H.symm.isOpenEmbedding.comp hu, fun x hx => ?_⟩
  rcases huH ▸ mem_univ (H x) with ⟨y, hy⟩ | ⟨y, hy, hyx⟩
  · exact ⟨y, by rw [Function.comp_apply, hy, H.symm_apply_apply]⟩
  · exact absurd (H.injective hyx ▸ hy) (hKr hx)

end TopComb
