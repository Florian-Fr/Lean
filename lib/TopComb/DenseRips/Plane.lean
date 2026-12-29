module

public import TopComb.DenseRips.Square
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact lattice thresholds in the plane

For short edges the complex is identified with a sup-norm or a taxicab
complex. Convexity gives the overlap with the general dimension bound.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve PreAbstractSimplicialComplex
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def changeGrid (p q : ℝ≥0∞) : grid p 2 ≃ grid q 2 where
  toFun x := ⟨WithLp.toLp _ (fun i => x.val i), x.property⟩
  invFun x := ⟨WithLp.toLp _ (fun i => x.val i), x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fact (1 ≤ p)] in
private theorem relabel_plane {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {K : PreAbstractSimplicialComplex (grid p 2)} {edge : grid p 2 → grid p 2 → Prop}
    (hm : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, edge i j) {t : ℝ}
    (h : ∀ x y, edge x y ↔ dist (changeGrid p q x) (changeGrid p q y) ≤ t)
    (hc : ContractibleSpace (Poly (vietorisRipsLe (grid q 2) t))) :
    ContractibleSpace (Poly K) := by
  classical
  let f := (changeGrid p q).symm.toEmbedding
  have he : (vietorisRipsLe (grid q 2) t).map f = K := by
    refine SetLike.ext fun s => ?_
    rw [mem_map_iff, hm]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hu.1.image _, fun x hx y hy => (h _ _).mpr ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hu.2 a ha b hb
    · rintro ⟨hs, he⟩
      refine ⟨s.image (changeGrid p q), ⟨hs.image _, ?_⟩, ?_⟩
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact (h _ _).mp (he _ ha _ hb)
      · simp [Finset.image_image, f, Function.comp_def]
  rw [← he]
  exact (relabelHomeomorph _ f).symm.contractibleSpace

private theorem unit_range (hp : p ≠ ∞) {K : PreAbstractSimplicialComplex (grid p 2)}
    {edge : grid p 2 → grid p 2 → Prop}
    (hm : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, edge i j)
    (hl : ∀ x y, dist x y ≤ 2 ^ p.toReal⁻¹ → edge x y)
    (hu : ∀ x y, edge x y → dist x y < 2) : ContractibleSpace (Poly K) := by
  refine relabel_plane hm ?_ ((grid_top 2 1).2.mpr le_rfl)
  intro x y
  constructor
  · intro h
    rw [Subtype.dist_eq, PiLp.dist_eq_iSup]
    refine ciSup_le fun i => ?_
    change dist (x.val i) (y.val i) ≤ 1
    have hi := (PiLp.dist_apply_le x.val y.val i).trans_lt (hu _ _ h)
    obtain ⟨k, hk⟩ := grid_coordinate x y i
    rw [Real.dist_eq, hk] at hi ⊢
    have : k < 2 := by exact_mod_cast hi
    exact_mod_cast (show k ≤ 1 by omega)
  · intro h
    apply hl
    have hi := coordinate_dist hp zero_le_one
      (x := x.val) (y := y.val) (fun i =>
        (PiLp.dist_apply_le (changeGrid p ∞ x).val (changeGrid p ∞ y).val i).trans h)
    simpa only [Subtype.dist_eq, Nat.cast_ofNat, mul_one] using hi

private theorem taxicab_range (hp : p ≠ ∞) {K : PreAbstractSimplicialComplex (grid p 2)}
    {edge : grid p 2 → grid p 2 → Prop}
    (hm : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, edge i j)
    (hl : ∀ x y, dist x y ≤ 2 → edge x y)
    (hu : ∀ x y, edge x y → dist x y < 3 / 2 * 2 ^ p.toReal⁻¹) :
    ContractibleSpace (Poly K) := by
  have hq := real_one_le hp
  have hq' := zero_lt_one.trans_le hq
  refine relabel_plane hm ?_ ((grid_one 2 2).2 (by norm_num [cutoff]))
  intro x y
  let a := |x.val 0 - y.val 0|
  let b := |x.val 1 - y.val 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have he : dist (changeGrid p 1 x) (changeGrid p 1 y) = a + b := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    rfl
  constructor
  · intro h
    have h' := (Real.rpow_lt_rpow dist_nonneg (hu _ _ h) hq')
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.rpow_inv_rpow (by norm_num) hq'.ne', Subtype.dist_eq,
      dist_power hp, Fin.sum_univ_two] at h'
    have hj := (convexOn_rpow hq).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hj
    change a ^ p.toReal + b ^ p.toReal < _ at h'
    have hd := (Real.rpow_lt_rpow_iff (by positivity : 0 ≤ (1:ℝ)/2*a + 1/2*b)
      (by norm_num : (0:ℝ) ≤ 3/2) hq').mp (hj.trans_lt (by linarith))
    obtain ⟨k, hk⟩ := grid_dist_int (changeGrid p 1 x) (changeGrid p 1 y)
    have hk' : (k : ℝ) < 3 := by linarith
    have : k < 3 := by exact_mod_cast hk'
    rw [hk]
    exact_mod_cast (show k ≤ 2 by omega)
  · intro h
    rw [he] at h
    apply hl
    rw [← Real.rpow_le_rpow_iff dist_nonneg (by norm_num : (0:ℝ) ≤ 2) hq',
      Subtype.dist_eq, dist_power hp, Fin.sum_univ_two]
    exact (Real.add_rpow_le_rpow_add ha hb hq).trans (Real.rpow_le_rpow (by positivity) h hq'.le)

/-- **Corollary 29 of arXiv:2406.08664**, dimension two, finite exponents. -/
theorem grid_plane (hp : p ≠ ∞) (r : ℝ) :
    (ContractibleSpace (Poly (vietorisRipsLt (grid p 2) r)) ↔ 2 ^ p.toReal⁻¹ < r) ∧
    (ContractibleSpace (Poly (vietorisRipsLe (grid p 2) r)) ↔ 2 ^ p.toReal⁻¹ ≤ r) := by
  constructor
  · constructor
    · intro h
      have hr := open_necessary h
      by_contra! h'
      exact square_retract hp (vietorisRipsLtComplex _ (zero_lt_one.trans hr))
        (fun _ hs he => ⟨hs, fun x hx y hy => (he x hx y hy).trans_lt hr⟩)
        (fun _ hs x hx y hy => (hs.2 x hx y hy).trans_le h') h
    · intro hr
      by_cases h : r ≤ 2
      · exact unit_range hp (edge := fun x y => dist x y < r) (fun _ => Iff.rfl)
          (fun _ _ hd => hd.trans_lt hr) (fun _ _ he => he.trans_le h)
      by_cases h' : r ≤ 3 / 2 * 2 ^ p.toReal⁻¹
      · exact taxicab_range hp (edge := fun x y => dist x y < r) (fun _ => Iff.rfl)
          (fun _ _ hd => hd.trans_lt (not_le.mp h)) (fun _ _ he => he.trans_le h')
      apply open_dimension (covers_grid hp 2)
      rw [rank_space, one_div]
      push_cast
      linarith
  · constructor
    · intro h
      have hr := closed_necessary h
      by_contra! h'
      exact square_retract hp (vietorisRipsLeComplex _ (zero_le_one.trans hr))
        (fun _ hs he => ⟨hs, fun x hx y hy => (he x hx y hy).trans hr⟩)
        (fun _ hs x hx y hy => (hs.2 x hx y hy).trans_lt h') h
    · intro hr
      by_cases h : r < 2
      · exact unit_range hp (edge := fun x y => dist x y ≤ r) (fun _ => Iff.rfl)
          (fun _ _ hd => hd.trans hr) (fun _ _ he => he.trans_lt h)
      by_cases h' : r < 3 / 2 * 2 ^ p.toReal⁻¹
      · exact taxicab_range hp (edge := fun x y => dist x y ≤ r) (fun _ => Iff.rfl)
          (fun _ _ hd => hd.trans (not_lt.mp h)) (fun _ _ he => he.trans_lt h')
      apply closed_dimension (covers_grid hp 2) (grid_locallyFinite p 2)
      rw [rank_space, one_div]
      push_cast
      linarith

end TopComb.DenseRips
