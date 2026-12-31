import RandomThresholds.GraphBlockTails

/-!
# Chordless squares surviving adaptive exceptional sets

A deterministic incidence bound, combined with the simultaneous degree/codegree
estimate, applies to every exceptional vertex set, including one chosen after the
random graph and the merger quotient are exposed.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators
namespace RandomThresholds
open TopComb.RandomGraph

open scoped Classical in
/-- The increasing-labelled induced-square roots counted by squareCount. -/
def squareCopies {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard 4 univ).filter (fun S => G ∈ cpEvent squarePattern S)

theorem squareCopies_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (squareCopies G).card = squareCount G := by
  classical
  unfold squareCopies squareCount copyCount
  simp only [Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- In the finite four-cycle, each fixed vertex has two distinct neighbors
with the opposite vertex in their common neighborhood. -/
theorem squarePattern_arrangement (i : Fin 4) :
    ∃ j k l : Fin 4, j ≠ k ∧ squarePattern.Adj i j ∧ squarePattern.Adj i k ∧
      squarePattern.Adj j l ∧ squarePattern.Adj k l ∧
      ({i,j,k,l} : Finset (Fin 4)) = univ := by
  have h : ∀ i : Fin 4, ∃ j k l : Fin 4, j ≠ k ∧ squarePattern.Adj i j ∧
      squarePattern.Adj i k ∧ squarePattern.Adj j l ∧ squarePattern.Adj k l ∧
      ({i,j,k,l} : Finset (Fin 4)) = univ := by decide
  exact h i

/-- Every induced square through v has an actual ordered neighbor pair,
and a common neighbor of that pair, whose four labels recover the square. -/
theorem squareCopy_arrangement {n : ℕ} (G : SimpleGraph (Fin n))
    {S : Finset (Fin n)} (hS : S ∈ squareCopies G) {v : Fin n} (hv : v ∈ S) :
    ∃ a b x : Fin n, a ≠ b ∧ a ∈ neighborLabels G v ∧ b ∈ neighborLabels G v ∧
      x ∈ commonNeighborLabels G a b ∧ ({v,a,b,x} : Finset (Fin n)) = S := by
  classical
  have hs' := (mem_filter.mp hS).1
  have hsize := (mem_powersetCard.mp hs').2
  let e := (S.orderEmbOfFin hsize).toEmbedding
  have hmap : univ.map e = S := map_orderEmbOfFin S hsize
  have hv' : v ∈ univ.map e := by rw [hmap]; exact hv
  obtain ⟨i,_,hi⟩ := mem_map.mp hv'
  have hInd : Induced squarePattern G e := by
    have h := (mem_filter.mp hS).2
    rw [cpEvent_eq squarePattern hsize] at h
    exact h
  obtain ⟨j,k,l,hjk,hij,hik,hjl,hkl,hall⟩ := squarePattern_arrangement i
  refine ⟨e j,e k,e l, fun h => hjk (e.injective h), ?_, ?_, ?_, ?_⟩
  · rw [mem_neighborLabels, ← hi]
    exact (hInd i j).mpr hij
  · rw [mem_neighborLabels, ← hi]
    exact (hInd i k).mpr hik
  · exact (mem_commonNeighborLabels G (e j) (e k) (e l)).mpr ⟨(hInd j l).mpr hjl,(hInd k l).mpr hkl⟩
  · rw [← hi, ← hmap, ← hall]
    simp

open scoped Classical in
/-- Candidate triples representing incident squares, using two distinct
neighbors of v followed by their common neighbor. -/
def incidentTriples {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset ((Fin n × Fin n) × Fin n) :=
  (((neighborLabels G v).product (neighborLabels G v)).filter (fun a => a.1 ≠ a.2)).biUnion
    (fun ab => (commonNeighborLabels G ab.1 ab.2).map
      ⟨fun x => (ab,x), fun _ _ h => congrArg Prod.snd h⟩)

/-- Deterministic bound on the number of induced squares incident to a label. -/
theorem squareCopies_incidence_bound {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (D C : ℕ) (hD : (neighborLabels G v).card ≤ D)
    (hC : ∀ a b, a ≠ b → (commonNeighborLabels G a b).card ≤ C) :
    ((squareCopies G).filter (fun S => v ∈ S)).card ≤ D^2*C := by
  classical
  let A := (((neighborLabels G v).product (neighborLabels G v)).filter (fun ab => ab.1 ≠ ab.2))
  let B := incidentTriples G v
  let f (t : (Fin n × Fin n) × Fin n) : Finset (Fin n) := {v,t.1.1,t.1.2,t.2}
  have hcover : (squareCopies G).filter (fun S => v ∈ S) ⊆ B.image f := by
    intro S hS
    obtain ⟨a,b,x,hab,ha,hb,hx,hS'⟩ :=
      squareCopy_arrangement G (mem_filter.mp hS).1 (mem_filter.mp hS).2
    refine mem_image.mpr ⟨((a,b),x), ?_, hS'⟩
    unfold B incidentTriples
    exact mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,
      mem_map.mpr ⟨x,hx,rfl⟩⟩
  have hA : A.card ≤ D^2 := by
    refine (card_filter_le _ _).trans ?_
    exact (card_product (neighborLabels G v) (neighborLabels G v)).le.trans
      (by rw [pow_two]; exact Nat.mul_le_mul hD hD)
  calc
    _ ≤ (B.image f).card := card_le_card hcover
    _ ≤ B.card := card_image_le
    _ ≤ ∑ ab ∈ A, (commonNeighborLabels G ab.1 ab.2).card := by
      unfold B incidentTriples
      refine card_biUnion_le.trans_eq ?_
      exact Finset.sum_congr rfl fun ab _ => card_map _
    _ ≤ ∑ _ab ∈ A, C := Finset.sum_le_sum fun ab hab => hC ab.1 ab.2 (mem_filter.mp hab).2
    _ = A.card*C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hA

open scoped Classical in
/-- Induced square roots hit by an arbitrary exceptional set U. -/
def squareCopiesHit {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (squareCopies G).filter (fun S => (S ∩ U).Nonempty)

/-- The simultaneous degree/codegree bound gives a deterministic robust
incidence estimate for every (possibly adaptively selected) U. -/
theorem squareCopiesHit_bound {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (D C : ℕ) (hD : ∀ v, (neighborLabels G v).card ≤ D)
    (hC : ∀ a b, a ≠ b → (commonNeighborLabels G a b).card ≤ C) :
    (squareCopiesHit G U).card ≤ U.card*D^2*C := by
  classical
  have hsub : squareCopiesHit G U ⊆ U.biUnion (fun v => (squareCopies G).filter (fun S => v ∈ S)) := by
    intro S hS
    obtain ⟨v,hv⟩ := (mem_filter.mp hS).2
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
      mem_filter.mpr ⟨(mem_filter.mp hS).1,(mem_inter.mp hv).1⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ U, D^2*C := Finset.sum_le_sum fun v _ => squareCopies_incidence_bound G v D C (hD v) hC
    _ = _ := by simp [mul_assoc]


/-- Under the simultaneous degree/codegree goodness event, an adaptive U
hits at most 729 |U| n³p⁴ of the counted chordless squares. -/
theorem squareCopiesHit_good_bound {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hgood : degreeCodegreeGood p G)
    (hnp2 : 1 ≤ (n : ℝ)*(p : ℝ)^2) :
    ((squareCopiesHit G U).card : ℝ) ≤ 729*(U.card : ℝ)*(n : ℝ)^3*(p : ℝ)^4 := by
  let D := ⌈8*(n : ℝ)*(p : ℝ)⌉₊
  let C := ⌈8*(n : ℝ)*(p : ℝ)^2⌉₊
  have hD : ∀ v, (neighborLabels G v).card ≤ D := fun v => (hgood.1 v).le
  have hC : ∀ a b, a ≠ b → (commonNeighborLabels G a b).card ≤ C :=
    fun a b hab => (hgood.2 a b hab).le
  have hnp : 1 ≤ (n : ℝ)*(p : ℝ) := hnp2.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)] : (p : ℝ)^2 ≤ p)
    (Nat.cast_nonneg _))
  have hDb : (D : ℝ) ≤ 9*(n : ℝ)*(p : ℝ) := by
    dsimp [D]
    have hh := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 8*(n:ℝ)) p.2.1)
    linarith
  have hCb : (C : ℝ) ≤ 9*(n : ℝ)*(p : ℝ)^2 := by
    dsimp [C]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*(n:ℝ)*(p:ℝ)^2 by positivity)
    linarith
  have h := squareCopiesHit_bound G U D C hD hC
  calc
    _ ≤ (U.card : ℝ)*(D : ℝ)^2*(C : ℝ) := by exact_mod_cast h
    _ ≤ (U.card : ℝ)*(9*(n : ℝ)*(p : ℝ))^2*(9*(n : ℝ)*(p : ℝ)^2) := by gcongr
    _ = _ := by ring

/-- A graph with the actual lower square count and degree/codegree bounds has
a chordless square surviving every exceptional set of size at most 10^-7 n. -/
theorem robust_square_exists {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hU : (U.card : ℝ) ≤ (n : ℝ)/10000000)
    (hgood : degreeCodegreeGood p G) (hnp2 : 1 ≤ (n : ℝ)*(p : ℝ)^2)
    (hcount : (n : ℝ)^4*(p : ℝ)^4/3072 ≤ squareCount G) :
    ∃ S ∈ squareCopies G, Disjoint S U := by
  classical
  by_contra! hbad
  have hsub : squareCopies G ⊆ squareCopiesHit G U := by
    intro S hS
    refine mem_filter.mpr ⟨hS,Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro hEmpty
    exact hbad S hS (Finset.disjoint_iff_inter_eq_empty.mpr hEmpty)
  have hh := squareCopiesHit_good_bound p G U hgood hnp2
  have hcard : (squareCopies G).card ≤ (squareCopiesHit G U).card := card_le_card hsub
  have hpos : 0 < (n : ℝ)^4*(p : ℝ)^4 := by
    have hn : 0 < (n : ℝ) := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn (pow_nonneg p.2.1 2)
      linarith
    have hp : 0 < (p : ℝ) := by
      by_contra! hp
      have hp0 : (p : ℝ) = 0 := le_antisymm hp p.2.1
      rw [hp0] at hnp2
      norm_num at hnp2
    positivity
  have hb : (n : ℝ)^4*(p : ℝ)^4/3072 ≤ 729*(U.card : ℝ)*(n : ℝ)^3*(p : ℝ)^4 := by
    refine hcount.trans ?_
    rw [← squareCopies_card G]
    exact (by exact_mod_cast hcard : ((squareCopies G).card : ℝ) ≤ (squareCopiesHit G U).card).trans hh
  have hc : 729*(U.card : ℝ)*(n : ℝ)^3*(p : ℝ)^4 ≤
      729*((n : ℝ)/10000000)*(n : ℝ)^3*(p : ℝ)^4 := by gcongr
  have hd : (n : ℝ)^4*(p : ℝ)^4/3072 ≤
      (729/10000000 : ℝ)*((n : ℝ)^4*(p : ℝ)^4) := by
    convert hb.trans hc using 1; ring
  nlinarith

/-- Unconditional whp robustness of chordless squares under an arbitrary
exceptional set of at most a fixed small fraction of the original labels. -/
theorem whp_robust_square_supply {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    WHP (scaledParam 3 c) (fun n G => ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ (n : ℝ)/10000000 → ∃ S ∈ squareCopies G, Disjoint S U) := by
  have hgood := (degreeCodegreeGood_whp hc hc1).and (whp_squareCount_lower hc hc1)
  have hz := whp_iff_tendsto_zero.mp hgood
  have hnp : Tendsto (fun n : ℕ => (n : ℝ)*(scaledParam 3 c n : ℝ)^2) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ)<1/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (h.const_mul_atTop (show 0 < c^2 by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (scaled_flag_np_sq hc.le hc1 hn).symm
  apply whp_iff_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hnp.eventually_ge_atTop 1] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  change ¬ (degreeCodegreeGood (scaledParam 3 c n) G ∧
    (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/3072 ≤ squareCount G)
  intro hb
  exact hG (fun U hU => robust_square_exists (scaledParam 3 c n) G U hU hb.1 hn hb.2)


/-- The robust root supply can also avoid an exceptional set of square roots.
This is the exact last deterministic counting step after proving the local
rooted-certificate first moment. Neither U nor bad must be independent of G. -/
theorem robust_square_exists_avoiding_bad {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (bad : Finset (Finset (Fin n)))
    (hU : (U.card : ℝ) ≤ (n : ℝ)/10000000)
    (hbad : (bad.card : ℝ) ≤ (n : ℝ)^4*(p : ℝ)^4/6144)
    (hgood : degreeCodegreeGood p G) (hnp2 : 1 ≤ (n : ℝ)*(p : ℝ)^2)
    (hcount : (n : ℝ)^4*(p : ℝ)^4/3072 ≤ squareCount G) :
    ∃ S ∈ squareCopies G, Disjoint S U ∧ S ∉ bad := by
  classical
  by_contra! h
  have hsub : squareCopies G ⊆ squareCopiesHit G U ∪ bad := by
    intro S hS
    by_cases hD : Disjoint S U
    · exact mem_union.mpr (Or.inr (h S hS hD))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hS,
        Finset.nonempty_iff_ne_empty.mpr fun hE => hD (Finset.disjoint_iff_inter_eq_empty.mpr hE)⟩))
  have hcard : (squareCopies G).card ≤ (squareCopiesHit G U).card+bad.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hmass : (n : ℝ)^4*(p : ℝ)^4/3072 ≤
      ((squareCopiesHit G U).card : ℝ)+(bad.card : ℝ) := by
    refine hcount.trans ?_
    rw [← squareCopies_card G]
    exact_mod_cast hcard
  have hh := squareCopiesHit_good_bound p G U hgood hnp2
  have hu' : 729*(U.card : ℝ)*(n : ℝ)^3*(p : ℝ)^4 ≤
      729*((n : ℝ)/10000000)*(n : ℝ)^3*(p : ℝ)^4 := by gcongr
  have hp : 0 < (n : ℝ)^4*(p : ℝ)^4 := by
    have hn : 0 < (n : ℝ) := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn (pow_nonneg p.2.1 2)
      linarith
    have hp : 0 < (p : ℝ) := by
      by_contra! hp
      have hp0 : (p : ℝ)=0 := le_antisymm hp p.2.1
      rw [hp0] at hnp2
      norm_num at hnp2
    positivity
  have hlast : (n : ℝ)^4*(p : ℝ)^4/3072 ≤
      (729/10000000+1/6144 : ℝ)*((n : ℝ)^4*(p : ℝ)^4) := by
    convert hmass.trans (add_le_add (hh.trans hu') hbad) using 1; ring
  nlinarith


/-- High-probability robust supply even when a second adaptive exceptional set
of root squares is discarded. -/
theorem whp_robust_square_supply_avoiding_bad {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    WHP (scaledParam 3 c) (fun n G => ∀ U : Finset (Fin n), ∀ bad : Finset (Finset (Fin n)),
      (U.card : ℝ) ≤ (n : ℝ)/10000000 →
      (bad.card : ℝ) ≤ (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 →
      ∃ S ∈ squareCopies G, Disjoint S U ∧ S ∉ bad) := by
  have hgood := (degreeCodegreeGood_whp hc hc1).and (whp_squareCount_lower hc hc1)
  have hz := whp_iff_tendsto_zero.mp hgood
  have hnp : Tendsto (fun n : ℕ => (n : ℝ)*(scaledParam 3 c n : ℝ)^2) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ)<1/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (h.const_mul_atTop (show 0 < c^2 by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (scaled_flag_np_sq hc.le hc1 hn).symm
  apply whp_iff_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hnp.eventually_ge_atTop 1] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  change ¬ (degreeCodegreeGood (scaledParam 3 c n) G ∧
    (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/3072 ≤ squareCount G)
  intro hb
  exact hG (fun U bad hU hbad =>
    robust_square_exists_avoiding_bad (scaledParam 3 c n) G U bad hU hbad hb.1 hn hb.2)

end RandomThresholds
