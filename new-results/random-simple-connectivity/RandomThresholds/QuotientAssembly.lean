import RandomThresholds.ConeMultiplicity

/-! # Finite assembly of actual flag cocycle repair -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

/-- Deterministic geometric properties needed for the rectangle argument.
Each is a statement about the actual graph. -/
structure RectangleGood {n : ℕ} (G : SimpleGraph (Fin n)) (R B : Finset (Fin n))
    (Lr Lc Lb Ur Kc D Uf Df M : ℕ) : Prop where
  pairLower : ∀ z ∈ R, ∀ w ∈ R, Lr ≤ (commonColumns B G.Adj z w).card
  pairUpper : ∀ z ∈ R, ∀ w ∈ R, z ≠ w → (commonColumns B G.Adj z w).card ≤ Ur
  columnLower : ∀ x ∈ B, Lb ≤ (columnRows R G.Adj x).card
  columnUpper : ∀ x ∈ B, (columnRows R G.Adj x).card ≤ Kc
  coneLower : ∀ z ∈ R, ∀ w ∈ R, ∀ v ∈ R, z ≠ w → z ≠ v → w ≠ v →
    Lc ≤ (coneRows R B G.Adj z w v).card
  commonRow : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (commonRowsForEdge R G s(x,y)).Nonempty
  commonRowUpper : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (commonRowsForEdge R G s(x,y)).card ≤ D
  fullCodegree : ∀ z ∈ R, ∀ x ∈ B, (commonNeighborLabels G z x).card ≤ Uf
  fullDegree : ∀ z ∈ R, (neighborLabels G z).card ≤ Df
  observedUpper : (observedEdges (crossingPairs R B) G).card ≤ M

/-- Actual large inconsistent finite-table prediction with all its predicted
bad edges absent. This exceptional event is independent of the group in
which the cocycle is being considered. -/
def badTableEvent {n q : ℕ} (R B : Finset (Fin n)) (zero : Fin q)
    (M K : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ z ∈ largeInconsistentCandidates R B zero (observedEdges (crossingPairs R B) G) M K,
        ∀ e ∈ inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G) z.1 z.2,
          e ∉ G.edgeSet}

/-- If the finite-table exceptional event does not occur and the actual
rectangle geometry is good, every flat cocycle in any embeddable alphabet
has a global gauge with at most E bad ordered edges. -/
theorem finite_rectangle_global_repair {n q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (hd : Disjoint R B)
    (hcover : R ∪ B = univ) (hR : R.Nonempty)
    (a : Fin n → Fin n → Γ) (enc : Γ ↪ Fin q) (dec : Fin q → Γ)
    (hdec : ∀ g, dec (enc g) = g) (zero : Fin q)
    (Lr Lc Lb Ur Kc D Uf Df M K J E : ℕ)
    (hgood : RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M)
    (hbad : G ∉ badTableEvent R B zero M K)
    (hflat : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      a x y*a y z = a x z)
    (hprod : 0 < Lb*Lr*Lc)
    (hJ : (Lc+9*Kc*Ur)*(2*D^2*K) ≤ Lb*Lr*Lc*J)
    (hE : 2*Uf*J+2*R.card*Df ≤ E) :
    ∃ g : Fin n → Γ, (badColumnEdges G univ (gaugeCross a g g)).card ≤ E := by
  let T := inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G)
        (fun x y => enc ((dec x)⁻¹*dec y))
        (rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x)))
  have ht : T.card < K := by
    by_contra! hn
    apply hbad
    exact ⟨_,flat_rectangle_large_mem G R B hd a enc dec hdec zero M K hgood.observedUpper hn,
      flat_rectangle_avoids_tests G R B hd a enc dec hdec zero hflat⟩
  have hD : ∀ e ∈ T, (commonRowsForEdge R G e).card ≤ D := by
    intro e he
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    exact hgood.commonRowUpper _ hx _ hy (mem_filter.mp hxy).2.1
  have hV := rectangleViolations_inconsistent_bound G R B hd a enc dec hdec zero D hD
  have hV' : rectangleViolations R B G.Adj a ≤ 2*D^2*K :=
    hV.trans (Nat.mul_le_mul_left _ ht.le)
  obtain ⟨r,c,hrepair⟩ := two_stage_majority_repair R B G.Adj a Lr Lc Lb Ur Kc hR
    hgood.pairLower hgood.pairUpper hgood.columnLower hgood.columnUpper hgood.coneLower
  have hJ' : (badCrossEdges R B G.Adj (gaugeCross a r c)).card ≤ J :=
    Nat.le_of_mul_le_mul_left
      (hrepair.trans ((Nat.mul_le_mul_left _ hV').trans hJ)) hprod
  let g := extendRectangleGauge R r c
  have hbadCross : (badCrossEdges R B G.Adj (gaugeCross a g g)).card ≤ J := by
    rw [← extended_gauge_cross R B hd a r c G.Adj]
    exact hJ'
  have hbadCol := badColumnEdges_bound G R B hd (gaugeCross a g g) Uf
    (gauge_preserves_flat G a g hflat) hgood.commonRow hgood.fullCodegree
  refine ⟨g,(all_bad_edges_bound G R B hcover (gaugeCross a g g) Df hgood.fullDegree).trans ?_⟩
  exact (Nat.add_le_add_right (hbadCol.trans (Nat.mul_le_mul_left _ hbadCross)) _).trans hE

/-- Actual common-column and common-row sets are the population-restricted
joint-neighbor sets used in the probability estimates. -/
theorem commonColumns_eq_rootNeighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (z w : Fin n) :
    commonColumns B G.Adj z w = rootNeighborsIn B {z,w} G := by
  ext x
  simp [commonColumns,rootNeighborsIn]

theorem columnRows_eq_rootNeighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (x : Fin n) :
    columnRows R G.Adj x = rootNeighborsIn R {x} G := by
  ext z
  simp [columnRows,rootNeighborsIn,adj_comm]

theorem commonRowsForEdge_eq_rootNeighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (x y : Fin n) :
    commonRowsForEdge R G s(x,y) = rootNeighborsIn R {x,y} G := by
  ext z
  simp [commonRowsForEdge,rootNeighborsIn,Sym2.toFinset_mk_eq,adj_comm]

/-- Every observed cross edge is one of the column-row incidences. -/
theorem observedCross_count_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (R B : Finset (Fin n)) (K : ℕ)
    (hK : ∀ x ∈ B, (columnRows R G.Adj x).card ≤ K) :
    (observedEdges (crossingPairs R B) G).card ≤ B.card*K := by
  let F := B.sigma fun x => columnRows R G.Adj x
  let f : Sigma (fun _ : Fin n => Fin n) → Sym2 (Fin n) := fun x => s(x.2,x.1)
  have hsub : observedEdges (crossingPairs R B) G ⊆ F.image f := by
    intro e he
    obtain ⟨he,hG⟩ := mem_filter.mp he
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨hz,hx⟩ := mem_product.mp hxy
    exact mem_image.mpr ⟨⟨xy.2,xy.1⟩,mem_sigma.mpr
      ⟨hx,mem_filter.mpr ⟨hz,(mem_edgeSet G).mp hG⟩⟩,rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  change (B.sigma _).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ _x ∈ B, K := sum_le_sum hK
    _ = _ := by simp

/-- Predetermined finite bad events covering a failure of actual rectangle
geometry. These are all events under the actual graph law. -/
def rectangleGeometryBadEvents {n : ℕ} (p : unitInterval) (R B : Finset (Fin n))
    (_Lr Lc _Lb Ur Kc D : ℕ) : Fin 9 → Set (SimpleGraph (Fin n))
  | 0 => {G | ∃ U ∈ R.powersetCard 1, ((rootNeighborsIn B U G).card : ℝ) ≤ (p:ℝ)*B.card/4}
  | 1 => {G | ∃ U ∈ R.powersetCard 2, ((rootNeighborsIn B U G).card : ℝ) ≤ (p:ℝ)^2*B.card/4}
  | 2 => {G | ∃ U ∈ R.powersetCard 2, Ur ≤ (rootNeighborsIn B U G).card}
  | 3 => {G | ∃ U ∈ B.powersetCard 1, ((rootNeighborsIn R U G).card : ℝ) ≤ (p:ℝ)*R.card/4}
  | 4 => {G | ∃ U ∈ B.powersetCard 1, Kc ≤ (rootNeighborsIn R U G).card}
  | 5 => {G | ∃ U ∈ B.powersetCard 2, D ≤ (rootNeighborsIn R U G).card}
  | 6 => {G | ∃ U ∈ B.powersetCard 2, (rootNeighborsIn R U G).card = 0}
  | 7 => {G | ∃ z ∈ R, ∃ w ∈ R, ∃ v ∈ R,
      z ≠ w ∧ z ≠ v ∧ w ≠ v ∧ (coneRows R B G.Adj z w v).card < Lc}
  | 8 => {G | ¬ degreeCodegreeGood p G}

/-- Avoiding these nine rectangular events implies every actual
finite geometric hypothesis of the cocycle repair theorem. -/
theorem rectangleGeometry_of_noBad {n : ℕ} (p : unitInterval)
    (R B : Finset (Fin n)) (hd : Disjoint R B)
    (Lr Lc Lb Ur Kc D Uf Df M : ℕ)
    (hLr : (Lr:ℝ) ≤ (p:ℝ)^2*B.card/4)
    (hLb : (Lb:ℝ) ≤ (p:ℝ)*R.card/4)
    (hUf : ⌈8*(n:ℝ)*(p:ℝ)^2⌉₊ ≤ Uf)
    (hDf : ⌈8*(n:ℝ)*(p:ℝ)⌉₊ ≤ Df)
    (hM : B.card*Kc ≤ M)
    (G : SimpleGraph (Fin n))
    (h : ∀ j : Fin 9, G ∉ rectangleGeometryBadEvents p R B Lr Lc Lb Ur Kc D j) :
    RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp only [rectangleGeometryBadEvents,Set.mem_ofPred_eq,not_exists,not_and,not_le,not_not] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hcU : ∀ x ∈ B, (columnRows R G.Adj x).card ≤ Kc := by
    intro x hx
    rw [columnRows_eq_rootNeighborsIn]
    exact (h4 {x} (mem_powersetCard.mpr ⟨by simp [singleton_subset_iff,hx],by simp⟩)).le
  refine ⟨?_,?_,?_,hcU,?_,?_,?_,?_,?_,(observedCross_count_bound G R B Kc hcU).trans hM⟩
  · intro z hz w hw
    rw [commonColumns_eq_rootNeighborsIn]
    by_cases he : z = w
    · subst w
      have hp2 : (p:ℝ)^2 ≤ p := by nlinarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
      have hh := h0 {z} (mem_powersetCard.mpr ⟨by simp [singleton_subset_iff,hz],by simp⟩)
      have hmul := mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg (α := ℝ) B.card)
      have hreal : (Lr:ℝ) ≤ (rootNeighborsIn B {z} G).card := by linarith
      simpa using (show Lr ≤ (rootNeighborsIn B {z} G).card by exact_mod_cast hreal)
    · have hmem : {z,w} ∈ R.powersetCard 2 := mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff,hz,hw],card_pair he⟩
      exact_mod_cast hLr.trans (h1 {z,w} hmem).le
  · intro z hz w hw he
    rw [commonColumns_eq_rootNeighborsIn]
    exact (h2 {z,w} (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hz,hw],card_pair he⟩)).le
  · intro x hx
    rw [columnRows_eq_rootNeighborsIn]
    exact_mod_cast hLb.trans (h3 {x} (mem_powersetCard.mpr ⟨by simp [singleton_subset_iff,hx],by simp⟩)).le
  · intro z hz w hw v hv hzw hzv hwv
    exact Nat.le_of_not_gt (fun hn => h7 z hz w hw v hv hzw hzv hwv hn)
  · intro x hx y hy he
    rw [commonRowsForEdge_eq_rootNeighborsIn]
    exact card_pos.mp (Nat.pos_of_ne_zero (h6 {x,y}
      (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy],card_pair he⟩)))
  · intro x hx y hy he
    rw [commonRowsForEdge_eq_rootNeighborsIn]
    exact (h5 {x,y} (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy],card_pair he⟩)).le
  · intro z hz x hx
    have he : z ≠ x := fun h => (Finset.disjoint_left.mp hd hz) (h.symm ▸ hx)
    exact (h8.2 z x he).le.trans hUf
  · intro z hz
    exact (h8.1 z).le.trans hDf

/-- Explicit finite probability bound for each of the nine geometric events. -/
def rectangleGeometryBounds {n : ℕ} (p : unitInterval) (R B : Finset (Fin n))
    (C : Fin 3 → Finset (Fin n)) (m Ur Kc D : ℕ) : Fin 9 → ℝ
  | 0 => (R.card.choose 1 : ℝ)*Real.exp (-(p:ℝ)*B.card/4)
  | 1 => (R.card.choose 2 : ℝ)*Real.exp (-(p:ℝ)^2*B.card/4)
  | 2 => (R.card.choose 2 : ℝ)*Real.exp (2*(B.card:ℝ)*(p:ℝ)^2)/2^Ur
  | 3 => (B.card.choose 1 : ℝ)*Real.exp (-(p:ℝ)*R.card/4)
  | 4 => (B.card.choose 1 : ℝ)*Real.exp (2*(R.card:ℝ)*(p:ℝ))/2^Kc
  | 5 => (B.card.choose 2 : ℝ)*Real.exp (2*(R.card:ℝ)*(p:ℝ)^2)/2^D
  | 6 => (B.card.choose 2 : ℝ)*Real.exp (-(p:ℝ)^2*R.card)
  | 7 => (∑ j : Fin 3, (R.card.choose 2 : ℝ)*Real.exp (-(p:ℝ)^2*(C j).card/4)) +
        (R.card:ℝ)^3 * Real.exp (-((1-(1-(p:ℝ))^m)^3)*(R.card-3:ℕ)/4)
  | 8 => ((n:ℝ)+(n:ℝ)^2)*Real.exp (-(n:ℝ)*(p:ℝ)^2)

/-- Exact finite union bound for the actual geometric good event. -/
theorem rectangleGeometry_failure_bound {n : ℕ} (p : unitInterval) (hn : 4 ≤ n)
    (R B : Finset (Fin n)) (hd : Disjoint R B)
    (C : Fin 3 → Finset (Fin n)) (hC : ∀ j, C j ⊆ B)
    (hCd : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j))
    (m Lr Lc Lb Ur Kc D Uf Df M : ℕ)
    (hLr : (Lr:ℝ) ≤ (p:ℝ)^2*B.card/4)
    (hLb : (Lb:ℝ) ≤ (p:ℝ)*R.card/4)
    (hUf : ⌈8*(n:ℝ)*(p:ℝ)^2⌉₊ ≤ Uf)
    (hDf : ⌈8*(n:ℝ)*(p:ℝ)⌉₊ ≤ Df)
    (hM : B.card*Kc ≤ M)
    (hm : ∀ j, (m:ℝ) ≤ (p:ℝ)^2*(C j).card/4)
    (hLc : (Lc:ℝ) ≤ (1-(1-(p:ℝ))^m)^3*(R.card-3:ℕ)/4) :
    (flagGraphLaw n p).real {G | ¬ RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M} ≤
      ∑ j : Fin 9, rectangleGeometryBounds p R B C m Ur Kc D j := by
  let E := rectangleGeometryBadEvents p R B Lr Lc Lb Ur Kc D
  have hsub : {G : SimpleGraph (Fin n) | ¬ RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M} ⊆
      ⋃ j : Fin 9, E j := by
    intro G hG
    by_contra hn
    apply hG
    exact rectangleGeometry_of_noBad p R B hd Lr Lc Lb Ur Kc D Uf Df M
      hLr hLb hUf hDf hM G (fun j hj => hn (Set.mem_iUnion.mpr ⟨j,hj⟩))
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  apply sum_le_sum
  intro j hj
  fin_cases j
  · simpa [E,rectangleGeometryBadEvents,rectangleGeometryBounds] using uniform_rootNeighborsIn_lower_tail p B R hd.symm 1
  · exact uniform_rootNeighborsIn_lower_tail p B R hd.symm 2
  · exact uniform_rootNeighborsIn_upper_tail p B R hd.symm 2 Ur
  · simpa [E,rectangleGeometryBadEvents,rectangleGeometryBounds] using uniform_rootNeighborsIn_lower_tail p R B hd 1
  · simpa [E,rectangleGeometryBadEvents,rectangleGeometryBounds] using uniform_rootNeighborsIn_upper_tail p R B hd 1 Kc
  · exact uniform_rootNeighborsIn_upper_tail p R B hd 2 D
  · exact uniform_rootNeighborsIn_empty p R B hd 2
  · exact uniform_cone_lower_tail p R B hd C hC hCd m Lc hm hLc
  · exact degreeCodegreeGood_failure_bound n p hn

/-- Uniform finite probability bound for the actual global repair property.
The exceptional event is independent of the alphabet/group realization. -/
theorem global_repair_failure_bound {n q : ℕ} (p : unitInterval) (hn : 4 ≤ n)
    (R B : Finset (Fin n)) (hd : Disjoint R B)
    (C : Fin 3 → Finset (Fin n)) (hC : ∀ j, C j ⊆ B)
    (hCd : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j))
    (zero : Fin q) (m Lr Lc Lb Ur Kc D Uf Df M K : ℕ)
    (hLr : (Lr:ℝ) ≤ (p:ℝ)^2*B.card/4)
    (hLb : (Lb:ℝ) ≤ (p:ℝ)*R.card/4)
    (hUf : ⌈8*(n:ℝ)*(p:ℝ)^2⌉₊ ≤ Uf)
    (hDf : ⌈8*(n:ℝ)*(p:ℝ)⌉₊ ≤ Df)
    (hM : B.card*Kc ≤ M)
    (hm : ∀ j, (m:ℝ) ≤ (p:ℝ)^2*(C j).card/4)
    (hLc : (Lc:ℝ) ≤ (1-(1-(p:ℝ))^m)^3*(R.card-3:ℕ)/4) :
    (flagGraphLaw n p).real {G | ¬ RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M ∨
      G ∈ badTableEvent R B zero M K} ≤
      (∑ j : Fin 9, rectangleGeometryBounds p R B C m Ur Kc D j) +
        (q:ℝ)^(q*q+M)*Real.exp (-(p:ℝ)*K) := by
  have he : {G : SimpleGraph (Fin n) | ¬ RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M ∨
      G ∈ badTableEvent R B zero M K} =
      {G | ¬ RectangleGood G R B Lr Lc Lb Ur Kc D Uf Df M} ∪ badTableEvent R B zero M K := by rfl
  rw [he]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · exact rectangleGeometry_failure_bound p hn R B hd C hC hCd m Lr Lc Lb Ur Kc D Uf Df M
      hLr hLb hUf hDf hM hm hLc
  · exact finite_table_consistency_probability p R B hd zero M K

end RandomThresholds
