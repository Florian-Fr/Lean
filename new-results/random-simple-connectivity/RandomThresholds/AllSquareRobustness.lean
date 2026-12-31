import RandomThresholds.SquareRobustness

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
/-- All four-element subsets inducing a four-cycle, over all labellings. -/
def allSquareCopies {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard 4 univ).filter (fun S => ∃ e : Fin 4 ↪ Fin n, univ.map e = S ∧ Induced squarePattern G e)

/-- Every induced square through v has an actual ordered neighbor pair,
and a common neighbor of that pair, whose four labels recover the square. -/
theorem allSquareCopy_arrangement {n : ℕ} (G : SimpleGraph (Fin n))
    {S : Finset (Fin n)} (hS : S ∈ allSquareCopies G) {v : Fin n} (hv : v ∈ S) :
    ∃ a b x : Fin n, a ≠ b ∧ a ∈ neighborLabels G v ∧ b ∈ neighborLabels G v ∧
      x ∈ commonNeighborLabels G a b ∧ ({v,a,b,x} : Finset (Fin n)) = S := by
  classical
  obtain ⟨e,hmap,hInd⟩ := (mem_filter.mp hS).2
  have hv' : v ∈ univ.map e := by rw [hmap]; exact hv
  obtain ⟨i,_,hi⟩ := mem_map.mp hv'
  obtain ⟨j,k,l,hjk,hij,hik,hjl,hkl,hall⟩ := squarePattern_arrangement i
  refine ⟨e j,e k,e l, fun h => hjk (e.injective h), ?_, ?_, ?_, ?_⟩
  · rw [mem_neighborLabels, ← hi]
    exact (hInd i j).mpr hij
  · rw [mem_neighborLabels, ← hi]
    exact (hInd i k).mpr hik
  · exact (mem_commonNeighborLabels G (e j) (e k) (e l)).mpr ⟨(hInd j l).mpr hjl,(hInd k l).mpr hkl⟩
  · rw [← hi, ← hmap, ← hall]
    simp

/-- Deterministic bound on the number of induced squares incident to a label. -/
theorem allSquareCopies_incidence_bound {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (D C : ℕ) (hD : (neighborLabels G v).card ≤ D)
    (hC : ∀ a b, a ≠ b → (commonNeighborLabels G a b).card ≤ C) :
    ((allSquareCopies G).filter (fun S => v ∈ S)).card ≤ D^2*C := by
  classical
  let A := (((neighborLabels G v).product (neighborLabels G v)).filter (fun ab => ab.1 ≠ ab.2))
  let B := incidentTriples G v
  let f (t : (Fin n × Fin n) × Fin n) : Finset (Fin n) := {v,t.1.1,t.1.2,t.2}
  have hcover : (allSquareCopies G).filter (fun S => v ∈ S) ⊆ B.image f := by
    intro S hS
    obtain ⟨a,b,x,hab,ha,hb,hx,hS'⟩ :=
      allSquareCopy_arrangement G (mem_filter.mp hS).1 (mem_filter.mp hS).2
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
def allSquareCopiesHit {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (allSquareCopies G).filter (fun S => (S ∩ U).Nonempty)

/-- The simultaneous degree/codegree bound gives a deterministic robust
incidence estimate for every (possibly adaptively selected) U. -/
theorem allSquareCopiesHit_bound {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (D C : ℕ) (hD : ∀ v, (neighborLabels G v).card ≤ D)
    (hC : ∀ a b, a ≠ b → (commonNeighborLabels G a b).card ≤ C) :
    (allSquareCopiesHit G U).card ≤ U.card*D^2*C := by
  classical
  have hsub : allSquareCopiesHit G U ⊆ U.biUnion (fun v => (allSquareCopies G).filter (fun S => v ∈ S)) := by
    intro S hS
    obtain ⟨v,hv⟩ := (mem_filter.mp hS).2
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
      mem_filter.mpr ⟨(mem_filter.mp hS).1,(mem_inter.mp hv).1⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ U, D^2*C := Finset.sum_le_sum fun v _ => allSquareCopies_incidence_bound G v D C (hD v) hC
    _ = _ := by simp [mul_assoc]


/-- Under the simultaneous degree/codegree goodness event, an adaptive U
hits at most 729 |U| n³p⁴ of the counted chordless squares. -/
theorem allSquareCopiesHit_good_bound {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hgood : degreeCodegreeGood p G)
    (hnp2 : 1 ≤ (n : ℝ)*(p : ℝ)^2) :
    ((allSquareCopiesHit G U).card : ℝ) ≤ 729*(U.card : ℝ)*(n : ℝ)^3*(p : ℝ)^4 := by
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
  have h := allSquareCopiesHit_bound G U D C hD hC
  calc
    _ ≤ (U.card : ℝ)*(D : ℝ)^2*(C : ℝ) := by exact_mod_cast h
    _ ≤ (U.card : ℝ)*(9*(n : ℝ)*(p : ℝ))^2*(9*(n : ℝ)*(p : ℝ)^2) := by gcongr
    _ = _ := by ring


/-- Uniform incidence control for every adaptive exceptional set. -/
theorem whp_allSquareCopiesHit_bound {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    WHP (scaledParam 3 c) (fun n G => ∀ U : Finset (Fin n),
      ((allSquareCopiesHit G U).card : ℝ) ≤ 729*(U.card : ℝ)*(n:ℝ)^3*(scaledParam 3 c n:ℝ)^4) := by
  have hz := whp_iff_tendsto_zero.mp (degreeCodegreeGood_whp hc hc1)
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
  change ¬ degreeCodegreeGood (scaledParam 3 c n) G
  intro hb
  exact hG (fun U=>allSquareCopiesHit_good_bound (scaledParam 3 c n) G U hb hn)

/-- Among all three-element vertex subsets, those meeting U have cardinal
at most |U| n². This bounds absent triangles too, without independence. -/
theorem tripleCopiesHit_bound {n : ℕ} (U : Finset (Fin n)) :
    ((powersetCard 3 (univ : Finset (Fin n))).filter fun S => (S ∩ U).Nonempty).card ≤ U.card*n^2 := by
  classical
  let F (v : Fin n) := ((univ : Finset (Fin n)).product univ).image (fun ab => ({v,ab.1,ab.2} : Finset (Fin n)))
  have hsub : ((powersetCard 3 (univ : Finset (Fin n))).filter fun S => (S ∩ U).Nonempty) ⊆ U.biUnion F := by
    intro S hS
    obtain ⟨v,hv⟩ := (mem_filter.mp hS).2
    have hcard := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hvS := (mem_inter.mp hv).1
    have hrest : (S.erase v).card=2 := by rw [card_erase_of_mem hvS,hcard]
    obtain ⟨a,b,hab,hrest'⟩ := Finset.card_eq_two.mp hrest
    refine mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,mem_image.mpr ⟨(a,b),by simp,?_⟩⟩
    rw [←Finset.insert_erase hvS,hrest']
  calc
    _ ≤ (U.biUnion F).card := card_le_card hsub
    _ ≤ ∑ v ∈ U,(F v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ U,n^2 := Finset.sum_le_sum fun v _=>by
      unfold F
      exact card_image_le.trans (by simp [pow_two])
    _ = _ := by simp

end RandomThresholds
