module

public import TopComb.AntipodalCoincidence.FineMap
public import TopComb.AntipodalCoincidence.Labeling
public import TopComb.AntipodalCoincidence.Reduction
public import TopComb.Index.TopologicalHall

@[expose] public section

/-!
# Rainbow points of cross-disjoint coverings of spheres

**Theorem** (`TopComb.AntipodalCoincidence.exists_rainbow`). Let `d ≥ 1`, let `C` be a set of at
least `d + 1` colors and let `A_i^{(j)} ⊆ Sᵈ` (`j ∈ C`, `i ∈ [M + 1]`) be closed with
`A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and `⋃_i A_i^{(j)} = Sᵈ` for every `j`. Then there are
`⌊d/2⌋ + 2` pairwise different indices `i`, pairwise different colors `π i` and a point `z` with
`z ∈ A_i^{(π i)}` for all of them.

With `C = [d + 3]` this is Corollary 3.3 of arXiv:2509.07247 as printed, for every `d ≥ 1`
(`⌈(d + 3)/2⌉ = ⌊d/2⌋ + 2`); `d + 1` of the colors suffice. With all colors equal it is the closed
case of Theorem A of Chase–Chornomaz–Moran–Yehudayoff (arXiv:2311.01599):
`exists_common_point_of_antipodeFree_cover`.

Proof. Restrict to `d + 1` colors and refine the family so that the unions `U_p = ⋃_j A'^{(j)}_p`
are antipode-free (`exists_antipodeFree_refinement`); they are then `ε`-far from their antipodes
(`exists_antipodal_sep`). Take fine colored data at a scale `δ` below `ε / 2` and below the
separation `η` of the finitely many patterns `(p_k, j_k)_{k < ⌊d/2⌋+2}` with
`⋂_k A'^{(j_k)}_{p_k} = ∅` (`exists_sep_of_iInter_eq_empty`); here the data come from the
boundary of the crosspolytope (`nonempty_fineColoredMap_cross`). Label each vertex `v` by an index
`p` with `w v ∈ A'^{(col v)}_p`. The label sets of the supports of `c x` and `c (-x)` are disjoint,
so some face carries `⌊d/2⌋ + 2` labels (`exists_card_image_label_ge_of_disjoint`, from the
antipodal coincidence theorem); its vertices carry different colors, lie within `δ < η` of each
other, so their pattern has a common point `z`, and `ρ` maps the indices to pairwise different
indices of `A`.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

open Examples TopologicalHall

/-! ### A retraction of the crosspolytope boundary onto the sphere -/

theorem card_le_of_mem_crossCx {n : ℕ} {σ : Finset (Fin n ⊕ Fin n)} (hσ : σ ∈ crossCx n) :
    σ.card ≤ n := by
  obtain ⟨-, hd⟩ := hσ
  rw [← card_toLeft_add_card_toRight, ← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The vector `(P(i, +) - P(i, -))_i` of a point of `|∂◇|`. -/
def crossVec {d : ℕ} (P : (crossCx (d + 1)).Realization) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i => P.1 (Sum.inl i) - P.1 (Sum.inr i)

theorem continuous_crossVec {d : ℕ} : Continuous (crossVec (d := d)) := by
  unfold crossVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hc := continuous_realization_coe (crossCx (d + 1))
  exact ((continuous_apply _).comp hc).sub ((continuous_apply _).comp hc)

theorem crossVec_ne_zero {d : ℕ} (P : (crossCx (d + 1)).Realization) : crossVec P ≠ 0 := by
  intro h0
  have hface := support_mem _ P
  obtain ⟨l, hl⟩ := CarrierExtension.support_nonempty P
  have hpos := Realization.pos_of_mem_support _ P hl
  obtain ⟨-, hd⟩ := hface
  rcases l with i | i
  · have hr : P.1 (Sum.inr i) = 0 := by
      by_contra h
      exact Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 hl)
        (Finset.mem_toRight.2 (Finsupp.mem_support_iff.2 h))
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) h0
    simp only [crossVec, hr, sub_zero, PiLp.zero_apply] at this
    linarith
  · have hl' : P.1 (Sum.inl i) = 0 := by
      by_contra h
      exact Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 h))
        (Finset.mem_toRight.2 hl)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) h0
    simp only [crossVec, hl', zero_sub, PiLp.zero_apply, neg_eq_zero] at this
    linarith

/-- The radial retraction `|∂◇_{d+1}| → Sᵈ`. -/
def crossRetract (d : ℕ) : C((crossCx (d + 1)).Realization, Sphere d) where
  toFun P := ⟨‖crossVec P‖⁻¹ • crossVec P, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (crossVec_ne_zero P))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_crossVec.norm.inv₀ fun P => norm_ne_zero_iff.2 (crossVec_ne_zero P)).smul
      continuous_crossVec

theorem crossRetract_crossPoint {d : ℕ} (y : Sphere d) : crossRetract d (crossPoint y) = y := by
  have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  set c := (∑ i, |sphereVec y i|)⁻¹
  have hc : 0 < c := by
    have : 0 < ∑ i, |sphereVec y i| := by
      obtain ⟨i, hi⟩ : ∃ i, sphereVec y i ≠ 0 := by
        by_contra! h
        exact sphereVec_ne_zero y (funext h)
      exact lt_of_lt_of_le (abs_pos.2 hi)
        (single_le_sum (f := fun i => |sphereVec y i|) (fun i _ => abs_nonneg _) (mem_univ i))
    positivity
  have hv : crossVec (crossPoint y) = c • y.1 := by
    ext i
    simp only [crossVec, crossPoint_val, crossCoord, Sum.elim_inl, Sum.elim_inr,
      PiLp.smul_apply, smul_eq_mul]
    have : crossNormalize (sphereVec y) i = c * y.1 i := rfl
    rw [this]
    rcases le_total 0 (c * y.1 i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  apply Subtype.ext
  change ‖crossVec (crossPoint y)‖⁻¹ • crossVec (crossPoint y) = y.1
  rw [hv, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- Fine colored data on `Sᵈ` at every scale, from the boundary of the crosspolytope. -/
theorem nonempty_fineColoredMap_cross (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (FineColoredMap d δ) :=
  nonempty_fineColoredMap_of_chart (crossCx (d + 1)) (fun _ hσ => card_le_of_mem_crossCx hσ)
    ⟨crossPoint, continuous_crossPoint⟩ (crossRetract d) crossRetract_crossPoint hδ

/-! ### Separation of closed sets with empty intersection -/

/-- Closed sets `B_0, …, B_{t-1}`, `t > 0`, of a compact metric space with empty intersection:
points `y_k ∈ B_k` are never all within a fixed `η > 0` of each other. This is the metric form of
`TopComb.FineSubdivision.exists_sep_of_embedding`. -/
theorem exists_sep_of_iInter_eq_empty {X : Type*} [MetricSpace X] [CompactSpace X] {t : ℕ}
    (ht : 0 < t) (B : Fin t → Set X) (hB : ∀ k, IsClosed (B k)) (hempty : ⋂ k, B k = ∅) :
    ∃ η > 0, ∀ y : Fin t → X, (∀ k, y k ∈ B k) → ∃ k l, η ≤ dist (y k) (y l) := by
  classical
  have hne : (univ : Finset (Fin t × Fin t)).Nonempty := ⟨(⟨0, ht⟩, ⟨0, ht⟩), mem_univ _⟩
  let g : (Fin t → X) → ℝ := fun y => univ.sup' hne fun kl => dist (y kl.1) (y kl.2)
  have hg : Continuous g := Continuous.finset_sup'_apply hne fun kl _ =>
    (continuous_apply kl.1).dist (continuous_apply kl.2)
  let Y : Set (Fin t → X) := Set.pi univ B
  have hY : IsCompact Y := (isClosed_set_pi fun k _ => hB k).isCompact
  rcases Y.eq_empty_or_nonempty with hYe | hYne
  · refine ⟨1, one_pos, fun y hy => absurd (show y ∈ Y from fun k _ => hy k) ?_⟩
    rw [hYe]; exact Set.notMem_empty y
  obtain ⟨y₀, hy₀, hmin⟩ := hY.exists_isMinOn hYne hg.continuousOn
  have hpos : 0 < g y₀ := by
    by_contra! h
    have hall : ∀ k, y₀ k = y₀ ⟨0, ht⟩ := fun k =>
      dist_le_zero.1 (le_trans (le_sup' (fun kl : Fin t × Fin t => dist (y₀ kl.1) (y₀ kl.2))
        (mem_univ (k, ⟨0, ht⟩))) h)
    have : y₀ ⟨0, ht⟩ ∈ ⋂ k, B k := Set.mem_iInter.2 fun k => hall k ▸ hy₀ k (mem_univ k)
    rw [hempty] at this
    exact this
  refine ⟨g y₀, hpos, fun y hy => ?_⟩
  have hgy : g y₀ ≤ g y := isMinOn_iff.1 hmin y fun k _ => hy k
  obtain ⟨kl, -, hkl⟩ := exists_mem_eq_sup' hne fun kl : Fin t × Fin t => dist (y kl.1) (y kl.2)
  exact ⟨kl.1, kl.2, hgy.trans_eq hkl⟩

/-- Negation is an isometry of the sphere. -/
theorem dist_neg_neg_sphere {d : ℕ} (a b : Sphere d) : dist (-a) (-b) = dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  exact dist_neg_neg _ _

/-! ### The theorem -/

/-- **Rainbow points of cross-disjoint coverings** (Corollary 3.3 of arXiv:2509.07247 for
`C = [d + 3]`). Let `d ≥ 1`, let `C` have at least `d + 1` elements and let `A_i^{(j)} ⊆ Sᵈ`
(`j ∈ C`, `i ∈ [M + 1]`) be closed with `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and
`⋃_i A_i^{(j)} = Sᵈ` for every `j`. Then there are a set `S` of `⌊d/2⌋ + 2` indices, colors `π i`
pairwise different on `S` and a point `z` with `z ∈ A_i^{(π i)}` for all `i ∈ S`. -/
theorem exists_rainbow {d M : ℕ} (hd : 1 ≤ d) {C : Type} [Fintype C]
    (hC : d + 1 ≤ Fintype.card C) (A : C → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i)
    (hcross : ∀ i j ℓ, j ≠ ℓ → ∀ y, y ∈ A j i → -y ∉ A ℓ i) :
    ∃ S : Finset (Fin (M + 1)), S.card = d / 2 + 2 ∧ ∃ π : Fin (M + 1) → C, Set.InjOn π S ∧
      ∃ z, ∀ i ∈ S, z ∈ A (π i) i := by
  classical
  set t := d / 2 + 2 with ht
  have ht0 : 0 < t := by omega
  -- `d + 1` of the colors
  obtain ⟨emb⟩ : Nonempty (Fin (d + 1) ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hC)
  let A₀ : Fin (d + 1) → Fin (M + 1) → Set (Sphere d) := fun j i => A (emb j) i
  -- antipode-free refinement
  obtain ⟨N, A', ρ, hA'c, hsub, hcov', hfree, hrain⟩ := exists_antipodeFree_refinement A₀
    (fun j i => hA _ i) (fun j y => hcov _ y)
    (fun i j ℓ hjl y => hcross i _ _ (fun h => hjl (emb.injective h)) y)
  let U : Fin (N + 1) → Set (Sphere d) := fun p => ⋃ j, A' j p
  have hU : ∀ p, IsClosed (U p) := fun p => isClosed_iUnion_of_finite fun j => hA'c j p
  have hUfree : ∀ p, ∀ x ∈ U p, -x ∉ U p := by
    intro p x hx hn
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.1 hn
    exact hfree p j ℓ x hj hℓ
  obtain ⟨ε, hε, hsep⟩ := exists_antipodal_sep U hU hUfree
  -- separation of the patterns with empty intersection
  have hpat : ∀ P : Fin t → Fin (N + 1) × Fin (d + 1), ∃ η > 0,
      (⋂ k, A' (P k).2 (P k).1) = ∅ → ∀ y : Fin t → Sphere d,
        (∀ k, y k ∈ A' (P k).2 (P k).1) → ∃ k l, η ≤ dist (y k) (y l) := by
    intro P
    by_cases h : (⋂ k, A' (P k).2 (P k).1) = ∅
    · obtain ⟨η, hη, h'⟩ := exists_sep_of_iInter_eq_empty ht0 (fun k => A' (P k).2 (P k).1)
        (fun k => hA'c _ _) h
      exact ⟨η, hη, fun _ => h'⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  obtain ⟨η, hη, hsepP⟩ := FineSubdivision.exists_pos_forall_of_antitone
    (fun η (P : Fin t → Fin (N + 1) × Fin (d + 1)) => (⋂ k, A' (P k).2 (P k).1) = ∅ →
      ∀ y : Fin t → Sphere d, (∀ k, y k ∈ A' (P k).2 (P k).1) → ∃ k l, η ≤ dist (y k) (y l))
    (fun _ _ _ hle h hP y hy => let ⟨k, l, hkl⟩ := h hP y hy; ⟨k, l, hle.trans hkl⟩) hpat
  -- fine colored data
  set δ := min (ε / 2) η
  have hδ : 0 < δ := lt_min (by positivity) hη
  obtain ⟨D⟩ := nonempty_fineColoredMap_cross d hδ
  -- labels
  have hlab : ∀ v, ∃ p, D.w v ∈ A' (D.col v) p := fun v => hcov' _ _
  choose lab hlab using hlab
  have hdisj : ∀ x, Disjoint ((D.c x).1.support.image lab) ((D.c (-x)).1.support.image lab) := by
    intro x
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    obtain ⟨v', hv', hvv'⟩ := mem_image.1 hp'
    have h1 : D.w v ∈ U (lab v) := Set.mem_iUnion.2 ⟨_, hlab v⟩
    have h2 : D.w v' ∈ U (lab v) := Set.mem_iUnion.2 ⟨_, hvv' ▸ hlab v'⟩
    have hs := hsep _ _ h1 _ h2
    have hd1 := D.dist_point x v hv
    have hd2 := D.dist_point (-x) v' hv'
    have htri : dist (D.w v) (-D.w v') ≤ dist (D.w v) x + dist (D.w v') (-x) := by
      calc dist (D.w v) (-D.w v') ≤ dist (D.w v) x + dist x (-D.w v') := dist_triangle _ _ _
        _ = dist (D.w v) x + dist (D.w v') (-x) := by
          rw [← dist_neg_neg_sphere x, neg_neg, dist_comm (-x)]
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨τ, hτ, hcard⟩ := exists_card_image_label_ge_of_disjoint hd D.T D.c lab hdisj
  -- `t` vertices of `τ` with different labels
  obtain ⟨L, hLτ, hLcard⟩ := Finset.exists_subset_card_eq hcard
  let pk : Fin t → Fin (N + 1) := fun k => (L.equivFin.symm (finCongr hLcard.symm k)).1
  have hpk : Function.Injective pk := fun a b h =>
    (finCongr hLcard.symm).injective (L.equivFin.symm.injective (Subtype.ext h))
  have hvk : ∀ k, ∃ v ∈ τ, lab v = pk k := fun k =>
    mem_image.1 (hLτ (L.equivFin.symm (finCongr hLcard.symm k)).2)
  choose vk hvkτ hvklab using hvk
  have hcolk : Function.Injective fun k => D.col (vk k) := by
    intro a b h
    have hv : vk a = vk b := D.col_injOn τ hτ (hvkτ a) (hvkτ b) h
    exact hpk (by rw [← hvklab a, ← hvklab b, hv])
  -- the pattern has a common point
  let P : Fin t → Fin (N + 1) × Fin (d + 1) := fun k => (pk k, D.col (vk k))
  have hmem : ∀ k, D.w (vk k) ∈ A' (P k).2 (P k).1 := fun k => by
    simp only [P, ← hvklab k]
    exact hlab (vk k)
  obtain ⟨z, hz⟩ : (⋂ k, A' (P k).2 (P k).1).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨k, l, hkl⟩ := hsepP P h (fun k => D.w (vk k)) hmem
    have h1 := D.dist_face τ hτ _ (hvkτ k) _ (hvkτ l)
    have h2 : δ ≤ η := min_le_right _ _
    linarith
  have hzk : ∀ k, z ∈ A' (D.col (vk k)) (pk k) := fun k => Set.mem_iInter.1 hz k
  -- back to the original indices
  let f : Fin t → Fin (M + 1) := fun k => ρ (pk k)
  have hf : Function.Injective f := by
    intro a b h
    by_contra hab
    exact hab (hpk (hrain z _ _ _ _ (hzk a) (hzk b) (fun h' => hab (hcolk h')) h))
  have : Nonempty (Fin t) := ⟨⟨0, ht0⟩⟩
  let π : Fin (M + 1) → C := fun i => emb (D.col (vk (Function.invFun f i)))
  have hπ : ∀ k, π (f k) = emb (D.col (vk k)) := fun k => by
    simp only [π, Function.leftInverse_invFun hf k]
  refine ⟨univ.image f, by rw [Finset.card_image_of_injective _ hf, card_univ, Fintype.card_fin], π,
    ?_, z, ?_⟩
  · rintro _ hi _ hj h
    obtain ⟨a, -, rfl⟩ := mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨b, -, rfl⟩ := mem_image.1 (Finset.mem_coe.1 hj)
    rw [hπ, hπ] at h
    rw [hcolk (emb.injective h)]
  · intro i hi
    obtain ⟨k, -, rfl⟩ := mem_image.1 hi
    rw [hπ]
    exact hsub _ _ (hzk k)

/-- **Antipode-free closed covers** (Chase, Chornomaz, Moran, Yehudayoff, arXiv:2311.01599,
Theorem A, closed sets). Let `d ≥ 1` and let `B_0, …, B_M` be closed subsets of `Sᵈ` covering it,
none containing a pair of antipodal points. Then `⌊d/2⌋ + 2` of them have a common point. -/
theorem exists_common_point_of_antipodeFree_cover {d M : ℕ} (hd : 1 ≤ d)
    (B : Fin (M + 1) → Set (Sphere d)) (hB : ∀ i, IsClosed (B i)) (hcov : ∀ y, ∃ i, y ∈ B i)
    (hfree : ∀ i y, y ∈ B i → -y ∉ B i) :
    ∃ S : Finset (Fin (M + 1)), S.card = d / 2 + 2 ∧ ∃ z, ∀ i ∈ S, z ∈ B i := by
  obtain ⟨S, hS, -, -, z, hz⟩ := exists_rainbow hd (C := Fin (d + 1)) (by simp)
    (fun _ i => B i) (fun _ i => hB i) (fun _ y => hcov y) fun i _ _ _ y hy => hfree i y hy
  exact ⟨S, hS, z, hz⟩

end TopComb.AntipodalCoincidence
