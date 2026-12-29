module

public import TopComb.DenseRips.Gap
import TopComb.HomotopyLemmas.ComparableMaps
import TopComb.Morse.FreePair

/-!
# A square retract of the planar integer lattice

Below the length of the short diagonal, every edge is parallel to a coordinate
axis. The square on four adjacent lattice points is then a retract. It is the
order complex of the four-element pseudocircle.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve TopComb.FiniteSpaces PreAbstractSimplicialComplex
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

omit [Fact (1 ≤ p)] in
theorem grid_coordinate (x y : grid p n) (i : Fin n) :
    ∃ k : ℤ, |x.val i - y.val i| = (k : ℝ) := by
  obtain ⟨u, hu⟩ := x.property i
  obtain ⟨v, hv⟩ := y.property i
  exact ⟨|u - v|, by rw [hu, hv, Int.cast_abs, Int.cast_sub]⟩

omit [Fact (1 ≤ p)] in
theorem coordinate_unit (x y : grid p n) (i : Fin n) (h : x.val i ≠ y.val i) :
    1 ≤ |x.val i - y.val i| := by
  obtain ⟨u, hu⟩ := grid_coordinate x y i
  have hp' : (0 : ℝ) < u := hu ▸ abs_pos.mpr (sub_ne_zero.mpr h)
  have ht : 0 < u := by exact_mod_cast hp'
  rw [hu]
  exact_mod_cast (show 1 ≤ u by omega)

theorem axial (hp : p ≠ ∞) (x y : grid p 2) (h : dist x y < 2 ^ p.toReal⁻¹) :
    x.val 0 = y.val 0 ∨ x.val 1 = y.val 1 := by
  have hq := zero_lt_one.trans_le (real_one_le hp)
  rw [Real.lt_rpow_inv_iff_of_pos dist_nonneg (by norm_num) hq, Subtype.dist_eq,
    dist_power hp, Fin.sum_univ_two] at h
  by_contra! hn
  linarith [Real.one_le_rpow (coordinate_unit x y 0 hn.1) hq.le,
    Real.one_le_rpow (coordinate_unit x y 1 hn.2) hq.le]

private def label (a b : Bool) : PseudoCircle :=
  (if a then (if b then 1 else 3) else if b then 2 else 0 : Fin 4)

private def corner (x : PseudoCircle) : Fin 2 → Bool :=
  ![![false,false], ![true,true], ![false,true], ![true,false]] (x : Fin 4)

private def embed (p : ℝ≥0∞) (x : PseudoCircle) : grid p 2 :=
  ⟨WithLp.toLp p fun i => if corner x i then 1 else 0,
    fun i => ⟨if corner x i then 1 else 0, by simp⟩⟩

private def clamp (x : grid p 2) : PseudoCircle :=
  label (decide (0 < x.val 0)) (decide (0 < x.val 1))

private theorem corner_dist (hp : p ≠ ∞) {x y : PseudoCircle} (h : x ≤ y ∨ y ≤ x) :
    dist (embed p x) (embed p y) ≤ 1 := by
  have hq := zero_lt_one.trans_le (real_one_le hp)
  rw [← Real.rpow_le_rpow_iff dist_nonneg zero_le_one hq, Subtype.dist_eq, dist_power hp,
    Fin.sum_univ_two, Real.one_rpow]
  have hc : ∀ a b : PseudoCircle, (a ≤ b ∨ b ≤ a) →
      corner a 0 = corner b 0 ∨ corner a 1 = corner b 1 := by decide
  have hu (i : Fin 2) :
      |(embed p x).val i - (embed p y).val i| ^ p.toReal ≤ 1 := by
    apply Real.rpow_le_one (abs_nonneg _) _ hq.le
    simp only [embed, PiLp.toLp_apply]
    split_ifs <;> norm_num
  have hz (i : Fin 2) (he : corner x i = corner y i) :
      |(embed p x).val i - (embed p y).val i| ^ p.toReal = 0 := by
    simp [embed, he, Real.zero_rpow hq.ne']
  rcases hc x y h with he | he
  · rw [hz _ he, zero_add]
    exact hu 1
  · rw [hz _ he, add_zero]
    exact hu 0

/-- The unit square is a noncontractible simplicial retract. -/
theorem square_retract (hp : p ≠ ∞) (K : AbstractSimplicialComplex (grid p 2))
    (hi : ∀ s : Finset (grid p 2), s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1) → s ∈ K)
    (hr : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, dist x y < 2 ^ p.toReal⁻¹) :
    ¬ ContractibleSpace (Poly K.toPreAbstractSimplicialComplex) := by
  classical
  intro h
  have := (realizationHomeomorph K).contractibleSpace
  let A := orderComplex PseudoCircle
  have hi' : ∀ ⦃s : Finset PseudoCircle⦄, s ∈ A → s.image (embed p) ∈ K := by
    intro s hs
    obtain ⟨hne, hc⟩ := mem_orderComplex_iff.mp hs
    apply hi _ (hne.image _)
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    by_cases he : a = b
    · simp [he]
    exact corner_dist hp (hc ha hb he)
  have hr' : ∀ ⦃s : Finset (grid p 2)⦄, s ∈ K → s.image clamp ∈ A := by
    intro s hs
    refine mem_orderComplex_iff.mpr ⟨((K.isRelLowerSet_faces hs).1.image _), ?_⟩
    intro x hx y hy _
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hl : ∀ i j k l, (i = k ∨ j = l) →
        label i j ≤ label k l ∨ label k l ≤ label i j := by decide
    apply hl
    rcases axial hp a b (hr s hs a ha b hb) with he | he
    · exact Or.inl (by rw [he])
    · exact Or.inr (by rw [he])
  let i : SimplicialMap A.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨embed p, hi'⟩
  let q : SimplicialMap K.toPreAbstractSimplicialComplex A.toPreAbstractSimplicialComplex :=
    ⟨clamp, hr'⟩
  have hqi : q.comp i = SimplicialMap.id _ := by
    refine DFunLike.ext _ _ fun x => ?_
    rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    change clamp (embed p x) = x
    have he : ∀ x : PseudoCircle, label (corner x 0) (corner x 1) = x := by decide
    have hb (b : Bool) : decide ((0 : ℝ) < if b then 1 else 0) = b := by cases b <;> simp
    exact (congrArg₂ label (hb (corner x 0)) (hb (corner x 1))).trans (he x)
  apply TopComb.HomotopyLemmas.not_contractibleSpace_orderComplex_pseudoCircle
  refine TopComb.contractibleSpace_of_leftInverse i.realizationMap q.realizationMap fun x => ?_
  change (q.realizationMap.comp i.realizationMap) x = _
  rw [← SimplicialMap.realizationMap_comp, hqi, SimplicialMap.realizationMap_id,
    ContinuousMap.id_apply]

end TopComb.DenseRips
