module

public import TopComb.Unknot.Lemma20

@[expose] public section

/-!
# The δ-lemma: Zeeman's wedge exists

`TopComb.wedgeCond_of_cell` discharges the interface `TopComb.WedgeCond` of a Zeeman step. The
inputs are:
* the remaining polyhedron `V = Y_{k+1}` is a finite union of non-vertical simplices;
* the cell condition `σ ∩ V ⊆ a·∂τ` holds (points of `σ` in `V` lie on facets through `c₀`);
* the step is sunny (points of `σ \ V` are not overshadowed by `V`);
* `σ` lies strictly above `lo`.

The key estimate is `TopComb.exists_delta_simplex`, for a single simplex `S` of `V`. One barycentric
coordinate `α_{l₀}` vanishes wherever `S` touches `A` (`TopComb.exists_coord_vanishing`, by
averaging). Then `α_{l₀} ≤ C (g − h_S)` on the polytope where `S` lies below `A`, by comparison at
the vertices of a triangulation. No general position is used.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousAffineMap_apply_sum {ι : Type*} (φ : F →ᴬ[ℝ] ℝ) (t : Finset ι) (w : ι → ℝ)
    (z : ι → F) (hw : ∑ i ∈ t, w i = 1) : φ (∑ i ∈ t, w i • z i) = ∑ i ∈ t, w i * φ (z i) := by
  rw [← Finset.affineCombination_eq_linear_combination t z w hw]
  have := Finset.map_affineCombination t z w hw φ.toAffineMap
  rw [ContinuousAffineMap.coe_toAffineMap] at this
  rw [this, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  rfl

/-- **Averaging.** Nonnegative affine functions on a convex set, one of which vanishes at each
point, include one that vanishes everywhere on it. -/
theorem exists_coord_vanishing {m : ℕ} (f : Fin (m + 1) → F →ᴬ[ℝ] ℝ) {F₀ : Set F}
    (hF₀ : Convex ℝ F₀) (hnn : ∀ y ∈ F₀, ∀ l, 0 ≤ f l y) (hzero : ∀ y ∈ F₀, ∃ l, f l y = 0) :
    ∃ l, ∀ y ∈ F₀, f l y = 0 := by
  by_contra h
  push Not at h
  choose z hz hne using h
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hw : ∑ _l : Fin (m + 1), (1 : ℝ) / (m + 1) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hc : ∑ l, ((1 : ℝ) / (m + 1)) • z l ∈ F₀ :=
    hF₀.sum_mem (fun _ _ => by positivity) hw fun l _ => hz l
  obtain ⟨l, hl⟩ := hzero _ hc
  rw [continuousAffineMap_apply_sum _ _ _ _ hw] at hl
  have hpos : 0 < (1 : ℝ) / (m + 1) * f l (z l) :=
    mul_pos (by positivity) (lt_of_le_of_ne (hnn _ (hz l) l) (hne l).symm)
  have hle : (1 : ℝ) / (m + 1) * f l (z l) ≤ ∑ j, (1 : ℝ) / (m + 1) * f l (z j) :=
    Finset.single_le_sum (f := fun j => (1 : ℝ) / (m + 1) * f l (z j))
      (fun j _ => mul_nonneg (by positivity) (hnn _ (hz j) l)) (Finset.mem_univ l)
  linarith

variable {m : ℕ}

/-- **The δ-estimate for one simplex.** Let `S = conv s` be non-vertical, and suppose every point
of `A ∩ S` lies on a facet of `A` through `c₀`. Then for some `δ > 0`, every point of `S` in the
δ-wedge lies on `A`. -/
theorem exists_delta_simplex [FiniteDimensional ℝ F] {c : Fin (m + 2) → F × ℝ}
    (hc : AffineIndependent ℝ fun i => (c i).1) {f : Fin (m + 2) → F →ᴬ[ℝ] ℝ} {g : F →ᴬ[ℝ] ℝ}
    (hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap (fun i => (c i).1) w) = w i)
    (hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap (fun i => (c i).1) w) = (simplexBaryMap c w).2)
    (hgraph : ∀ q : F × ℝ, q ∈ convexHull ℝ (range c) ↔ q.1 ∈ projHull c ∧ q.2 = g q.1)
    (hfnn : ∀ y ∈ projHull c, ∀ i, 0 ≤ f i y)
    {d : ℕ} {s : Fin (d + 1) → F × ℝ} (hs : AffineIndependent ℝ fun j => (s j).1)
    (hcell : ∀ q ∈ convexHull ℝ (range c), q ∈ convexHull ℝ (range s) →
      ∃ l : Fin (m + 1), f l.succ q.1 = 0) :
    ∃ δ > 0, ∀ q ∈ wedge c δ, q ∈ convexHull ℝ (range s) → q.2 = g q.1 := by
  classical
  obtain ⟨gs, -, hsgraph⟩ := exists_graph hs
  set u : F →ᴬ[ℝ] ℝ := g - gs with hu
  have hu_apply : ∀ y, u y = g y - gs y := fun y => by
    simp [hu, ContinuousAffineMap.sub_apply]
  set P : Set F := projHull c ∩ projHull s ∩ {y | ∀ _i : Unit, (-u) y ≤ 0} with hPdef
  have hmemP : ∀ y, y ∈ P ↔ y ∈ projHull c ∧ y ∈ projHull s ∧ 0 ≤ u y := by
    intro y
    show (y ∈ projHull c ∧ y ∈ projHull s) ∧ (∀ _i : Unit, (-u) y ≤ 0) ↔ _
    simp only [ContinuousAffineMap.neg_apply, neg_nonpos, forall_const, and_assoc]
  have hP : IsConvexCell P :=
    ((isCell_projHull hc).inter (isCell_projHull hs).1).inter
      (TauCeti.isConvexPolyhedron_setOf_forall fun _ : Unit => -u)
  set F₀ : Set F := P ∩ u ⁻¹' {0} with hF₀def
  have hF₀ : Convex ℝ F₀ :=
    hP.1.convex.inter ((convex_singleton (0 : ℝ)).affine_preimage u.toAffineMap)
  have hzero : ∀ y ∈ F₀, ∃ l : Fin (m + 1), f l.succ y = 0 := by
    rintro y ⟨hyP, hy0⟩
    obtain ⟨hyc, hys, -⟩ := (hmemP y).1 hyP
    have hy0' : u y = 0 := hy0
    rw [hu_apply, sub_eq_zero] at hy0'
    refine hcell (y, g y) ((hgraph _).2 ⟨hyc, rfl⟩) ?_
    rw [hsgraph]
    exact ⟨hys, hy0'⟩
  obtain ⟨l₀, hl₀⟩ := exists_coord_vanishing (fun l : Fin (m + 1) => f l.succ) hF₀
    (fun y hy l => hfnn y ((hmemP y).1 hy.1).1 l.succ) hzero
  -- comparison at the vertices of a triangulation of `P`
  obtain ⟨K, hKf, hKP⟩ := hP.isCompactPolyhedron
  set Vt : Set F := ⋃ t ∈ K.faces, (t : Set F) with hVtdef
  have hVt : Vt.Finite := hKf.biUnion fun t _ => t.finite_toSet
  have hVtP : ∀ v ∈ Vt, v ∈ P := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := mem_iUnion₂.1 hv
    rw [← hKP]
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨t, ht, subset_convexHull ℝ _ hvt⟩
  set C : ℝ := 1 + ∑ v ∈ hVt.toFinset, |f l₀.succ v| / u v with hCdef
  have hterm : ∀ v ∈ hVt.toFinset, 0 ≤ |f l₀.succ v| / u v := fun v hv =>
    div_nonneg (abs_nonneg _) ((hmemP v).1 (hVtP v (hVt.mem_toFinset.1 hv))).2.2
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg hterm)
  have hfC : ∀ v ∈ Vt, f l₀.succ v ≤ C * u v := by
    intro v hv
    have huv := ((hmemP v).1 (hVtP v hv)).2.2
    rcases huv.eq_or_lt with h0 | hpos
    · have := hl₀ v ⟨hVtP v hv, h0.symm⟩
      rw [this, ← h0, mul_zero]
    · have hle : |f l₀.succ v| / u v ≤ C := by
        have := Finset.single_le_sum hterm (hVt.mem_toFinset.2 hv)
        linarith
      calc f l₀.succ v ≤ |f l₀.succ v| := le_abs_self _
        _ = |f l₀.succ v| / u v * u v := by field_simp
        _ ≤ C * u v := mul_le_mul_of_nonneg_right hle hpos.le
  have hfCP : ∀ y ∈ P, f l₀.succ y ≤ C * u y := by
    intro y hy
    rw [← hKP] at hy
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    have key := le_on_convexHull (s := t)
      (f := (f l₀.succ).toAffineMap - C • u.toAffineMap) (c := 0) (fun v hv => by
        have := hfC v (mem_iUnion₂.2 ⟨t, ht, hv⟩)
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
          ContinuousAffineMap.coe_toAffineMap, smul_eq_mul]
        linarith) y hyt
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at key
    linarith
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hCpos : 0 < C := by linarith
  refine ⟨1 / (2 * (m + 1) * C), by positivity, fun q hq hqs => ?_⟩
  have hδ : (0 : ℝ) < 1 / (2 * (m + 1) * C) := by positivity
  obtain ⟨hy, hq2, hlow⟩ := (mem_wedge_iff_heights hδ hf hg).1 hq
  rw [hsgraph] at hqs
  obtain ⟨hys, hqs2⟩ := hqs
  have huy : u q.1 = g q.1 - q.2 := by rw [hu_apply, hqs2]
  have hyP : q.1 ∈ P := (hmemP _).2 ⟨hy, hys, by rw [huy]; linarith⟩
  have h1 := hfCP q.1 hyP
  have h2 := hlow l₀
  rw [wedgeLow_apply] at h2
  have h3 : u q.1 ≤ 1 / (2 * (m + 1) * C) * (m + 1) * (C * u q.1) := by
    have hnn := mul_nonneg (le_of_lt hδ) hm1.le
    calc u q.1 ≤ 1 / (2 * (m + 1) * C) * (m + 1) * f l₀.succ q.1 := by rw [huy]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hnn
  have h4 : 1 / (2 * (m + 1) * C) * (m + 1) * (C * u q.1) = u q.1 / 2 := by
    field_simp
  rw [h4] at h3
  have hu0 : 0 ≤ u q.1 := ((hmemP _).1 hyP).2.2
  linarith

/-- **The δ-lemma.** A Zeeman step satisfies the wedge condition if:
* the remaining polyhedron `V` is a finite union of non-vertical simplices;
* `σ = conv c` lies strictly above `lo`;
* the cell condition holds: points of `σ` in `V` lie on facets through `c 0`;
* the step is sunny: points of `σ \ V` are not overshadowed by `V`. -/
theorem wedgeCond_of_cell [FiniteDimensional ℝ F] {Q : Set F} {lo : ℝ} {c : Fin (m + 2) → F × ℝ}
    (hc : AffineIndependent ℝ fun i => (c i).1) {V : Set (F × ℝ)} (hV : IsNonverticalPoly Q V)
    (hAlo : ∀ q ∈ convexHull ℝ (range c), lo < q.2)
    (hcell : ∀ w ∈ modelSimplex (m + 1), simplexBaryMap c w ∈ V → ∃ l : Fin (m + 1), w l.succ = 0)
    (hsunny : ∀ q ∈ convexHull ℝ (range c), q ∉ V → ∀ p ∈ V, p.1 = q.1 → p.2 ≤ q.2) :
    WedgeCond Q lo c V := by
  classical
  set p : Fin (m + 2) → F := fun i => (c i).1 with hp
  obtain ⟨f, hf0, -, -⟩ := hc.exists_continuousAffineMap_apply_affineCombination
  have hf : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → ∀ i, f i (simplexBaryMap p w) = w i :=
    fun w hw i => by rw [simplexBaryMap_eq_affineCombination p hw]; exact hf0 w hw i
  obtain ⟨g, hgv, hgraph0⟩ := exists_graph hc
  have hg : ∀ w : Fin (m + 2) → ℝ, ∑ j, w j = 1 → g (simplexBaryMap p w) = (simplexBaryMap c w).2 := by
    intro w hw
    rw [simplexBaryMap_eq_affineCombination p hw, snd_simplexBaryMap]
    have := Finset.map_affineCombination Finset.univ p w hw g.toAffineMap
    rw [ContinuousAffineMap.coe_toAffineMap] at this
    rw [this, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, p, hgv, smul_eq_mul]
  have hgraph : ∀ q : F × ℝ, q ∈ convexHull ℝ (range c) ↔ q.1 ∈ projHull c ∧ q.2 = g q.1 :=
    fun q => by rw [hgraph0]; rfl
  have hcoord : ∀ y ∈ projHull c, ∃ β ∈ modelSimplex (m + 1), ∀ i, f i y = β i := by
    intro y hy
    rw [projHull, ← simplexBaryMap_image_modelSimplex] at hy
    obtain ⟨β, hβ, rfl⟩ := hy
    exact ⟨β, hβ, hf β hβ.2⟩
  have hfnn : ∀ y ∈ projHull c, ∀ i, 0 ≤ f i y := fun y hy i => by
    obtain ⟨β, hβ, hβf⟩ := hcoord y hy
    rw [hβf]
    exact hβ.1 i
  have hfle : ∀ y ∈ projHull c, ∀ i, f i y ≤ 1 := fun y hy i => by
    obtain ⟨β, hβ, hβf⟩ := hcoord y hy
    rw [hβf, ← hβ.2]
    exact Finset.single_le_sum (fun j _ => hβ.1 j) (Finset.mem_univ i)
  have hcellf : ∀ q ∈ convexHull ℝ (range c), q ∈ V → ∃ l : Fin (m + 1), f l.succ q.1 = 0 := by
    intro q hq hqV
    rw [← simplexBaryMap_image_modelSimplex] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨l, hl⟩ := hcell w hw hqV
    exact ⟨l, by rw [fst_simplexBaryMap, hf w hw.2, hl]⟩
  obtain ⟨n, d, s, hs, -, rfl⟩ := hV
  have hδS : ∀ i, ∃ δ > 0, ∀ q ∈ wedge c δ, q ∈ convexHull ℝ (range (s i)) → q.2 = g q.1 :=
    fun i => exists_delta_simplex hc hf hg hgraph hfnn (hs i) fun q hq hqs =>
      hcellf q hq (mem_iUnion.2 ⟨i, hqs⟩)
  choose δs hδs hWs using hδS
  -- the height margin of `σ` above `lo`
  have hAc : IsCompact (convexHull ℝ (range c)) :=
    (finite_range c).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨a₀, ha₀, hmin⟩ := hAc.exists_isMinOn ⟨c 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    continuous_snd.continuousOn
  set ε := a₀.2 - lo with hε
  have hεpos : 0 < ε := sub_pos.2 (hAlo a₀ ha₀)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨δ, hδpos, hδε, hδi⟩ : ∃ δ > 0, δ ≤ ε / (2 * (m + 1)) ∧ ∀ i, δ ≤ δs i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨ε / (2 * (m + 1)), by positivity, le_rfl, fun i => hn.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δs
      exact ⟨min (ε / (2 * (m + 1))) (δs i₀), lt_min (by positivity) (hδs i₀), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hi₀ i)⟩
  have hW : ∀ δ' > 0, ∀ q : F × ℝ, q ∈ wedge c δ' ↔
      q.1 ∈ projHull c ∧ q.2 ≤ g q.1 ∧ ∀ l, wedgeLow f g δ' l q.1 ≤ q.2 :=
    fun δ' hδ' q => mem_wedge_iff_heights hδ' hf hg
  have hmono : ∀ i, wedge c δ ⊆ wedge c (δs i) := by
    intro i q hq
    obtain ⟨h1, h2, h3⟩ := (hW δ hδpos q).1 hq
    refine (hW _ (hδs i) q).2 ⟨h1, h2, fun l => ?_⟩
    have := h3 l
    rw [wedgeLow_apply] at this ⊢
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hδi i) hm1.le)
      (hfnn _ h1 l.succ)
    linarith
  have hgA : ∀ y ∈ projHull c, lo + ε ≤ g y := by
    intro y hy
    have := hmin ((hgraph (y, g y)).2 ⟨hy, rfl⟩)
    simp only [mem_ofPred_eq] at this
    linarith
  have hWlo : ∀ q ∈ wedge c δ, lo < q.2 := by
    intro q hq
    obtain ⟨h1, -, h3⟩ := (hW δ hδpos q).1 hq
    have h0 := h3 0
    rw [wedgeLow_apply] at h0
    have h4 : δ * (m + 1) * f (0 : Fin (m + 1)).succ q.1 ≤ ε / 2 := by
      have hf1 := hfle _ h1 (0 : Fin (m + 1)).succ
      have hf0 := hfnn _ h1 (0 : Fin (m + 1)).succ
      calc δ * (m + 1) * f (0 : Fin (m + 1)).succ q.1 ≤ δ * (m + 1) * 1 :=
            mul_le_mul_of_nonneg_left hf1 (by positivity)
        _ ≤ ε / (2 * (m + 1)) * (m + 1) * 1 := by gcongr
        _ = ε / 2 := by field_simp
    have := hgA _ h1
    linarith
  refine ⟨δ, hδpos, fun q hq => (hWlo q hq).le, ?_⟩
  rintro q ⟨hq, hqb | ⟨-, p', hp'V, hp1, hp2⟩⟩
  · exact absurd hqb.2 (hWlo q hq).ne'
  · obtain ⟨h1, h2, h3⟩ := (hW δ hδpos q).1 hq
    have ha' : (q.1, g q.1) ∈ convexHull ℝ (range c) := (hgraph _).2 ⟨h1, rfl⟩
    by_cases hpg : g q.1 ≤ p'.2
    · by_cases ha'V : (q.1, g q.1) ∈ ⋃ i, convexHull ℝ (range (s i))
      · obtain ⟨l, hl⟩ := hcellf _ ha' ha'V
        have := h3 l
        rw [wedgeLow_apply] at this
        simp only at hl
        rw [hl, mul_zero, sub_zero] at this
        exact (hgraph q).2 ⟨h1, le_antisymm h2 this⟩
      · have := hsunny _ ha' ha'V p' hp'V hp1.symm
        have hp'eq : p' = (q.1, g q.1) := Prod.ext hp1.symm (le_antisymm this hpg)
        exact absurd (hp'eq ▸ hp'V) ha'V
    · push Not at hpg
      exfalso
      have hp'W : p' ∈ wedge c δ := by
        refine (hW δ hδpos p').2 ⟨hp1 ▸ h1, hp1 ▸ hpg.le, fun l => ?_⟩
        rw [← hp1]
        exact (h3 l).trans hp2
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp'V
      have := hWs i p' (hmono i hp'W) hi
      rw [← hp1] at this
      linarith

/-- **Zeeman's Lemma 20** (column form). Let `Q = conv e` be a simplex and `P = Q × [lo, top]`.
Let `X ⊆ P` lie strictly above the base, and let `X = Y 0 ⊇ … ⊇ Y N = {pt}` be a linear sunny
collapse sequence (`TopComb.IsSunnySeq`) through finite unions of non-vertical simplices over `Q`.
Then `P ↘ X`. -/
theorem collapses_column [FiniteDimensional ℝ F] {n : ℕ} {e : Fin (n + 1) → F}
    (he : AffineIndependent ℝ e) {lo top : ℝ} {X : Set (F × ℝ)}
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X) {pt : F × ℝ} (hYN : Y N = {pt})
    (hpoly : ∀ k ≤ N, IsNonverticalPoly (convexHull ℝ (range e)) (Y k)) :
    Collapses {q | q.1 ∈ convexHull ℝ (range e) ∧ lo ≤ q.2 ∧ q.2 ≤ top} X := by
  have hYX : ∀ k ≤ N, Y k ⊆ X := fun k hk => hY0 ▸ hseq.antitone (Nat.zero_le k) hk
  refine collapses_column_of_wedge he hXlo hXtop hseq hY0 hYN hpoly fun k hk => ?_
  have hσ := hseq.simplex_subset hk
  refine wedgeCond_of_cell (hseq.nonvertical k hk) (hpoly (k + 1) hk)
    (fun q hq => hXlo q (hYX k hk.le (hσ hq))) (hseq.cell k hk) fun q hq hqV p hp hp1 => ?_
  exact hseq.sunny k hk q (hσ hq) hqV p (hseq.antitone (Nat.le_succ k) hk hp) hp1

end TopComb
