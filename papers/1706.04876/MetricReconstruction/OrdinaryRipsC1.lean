module

public import MetricReconstruction.CrushingExamples
public import MetricReconstruction.OrdinaryRipsMatching
public import Mathlib.Analysis.Real.Cardinality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

public section

/-!
# Ordinary Vietoris–Rips homology in Example C.1

At distance one, the only simplices meeting both segments are the vertical edges.
The induced subcomplex on each segment is a full simplex.
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb TopComb.SetChain
open scoped Classical

namespace MetricReconstruction

section ExampleC1

local instance : LinearOrder ExampleC1 := IsWellOrder.linearOrder WellOrderingRel

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def c1Coord (i : Fin 2) (p : ExampleC1) : ℝ := (p : Plane) i

private def c1Side (p : ExampleC1) : Bool := decide (c1Coord 1 p = 1)

private theorem c1_coord_side_true (p : ExampleC1) : c1Side p = true ↔ c1Coord 1 p = 1 := by
  simp [c1Side]

private theorem c1_coord_side_false (p : ExampleC1) :
    c1Side p = false ↔ c1Coord 1 p = 0 := by
  have h : c1Coord 1 p = 0 ∨ c1Coord 1 p = 1 := p.2.2
  rcases h with h | h <;> simp [c1Side, h]

private def c1Point (t : Set.Icc (0 : ℝ) 1) (v : Bool) : ExampleC1 :=
  ⟨!₂[(t : ℝ), if v then 1 else 0], by
    refine ⟨t.2, ?_⟩
    cases v <;> simp⟩

@[simp] private theorem c1Point_coord_zero (t : Set.Icc (0 : ℝ) 1) (v : Bool) :
    c1Coord 0 (c1Point t v) = t := rfl

@[simp] private theorem c1Point_side (t : Set.Icc (0 : ℝ) 1) (v : Bool) :
    c1Side (c1Point t v) = v := by
  cases v <;> simp [c1Side, c1Coord, c1Point]

private theorem c1_eq_of_coords {p q : ExampleC1} (h₀ : c1Coord 0 p = c1Coord 0 q)
    (h₁ : c1Side p = c1Side q) : p = q := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h₀
  · cases h : c1Side q
    · exact ((c1_coord_side_false p).mp (h₁.trans h)).trans
        ((c1_coord_side_false q).mp h).symm
    · exact ((c1_coord_side_true p).mp (h₁.trans h)).trans
        ((c1_coord_side_true q).mp h).symm

private theorem c1_dist_sq (p q : ExampleC1) :
    dist p q ^ 2 = (c1Coord 0 p - c1Coord 0 q) ^ 2 + (c1Coord 1 p - c1Coord 1 q) ^ 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs, c1Coord]

private theorem c1_dist_le_same (p q : ExampleC1) (h : c1Side p = c1Side q) : dist p q ≤ 1 := by
  have h₁ : c1Coord 1 p = c1Coord 1 q := by
    cases hq : c1Side q
    · rw [(c1_coord_side_false p).mp (h.trans hq), (c1_coord_side_false q).mp hq]
    · rw [(c1_coord_side_true p).mp (h.trans hq), (c1_coord_side_true q).mp hq]
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, c1_dist_sq, h₁, sub_self, zero_pow (by decide),
    add_zero]
  have hp : c1Coord 0 p ∈ Set.Icc (0 : ℝ) 1 := p.2.1
  have hq : c1Coord 0 q ∈ Set.Icc (0 : ℝ) 1 := q.2.1
  rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) zero_le_one, abs_le]
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

private theorem c1_dist_le_mixed (p q : ExampleC1) (hp : c1Side p = false)
    (hq : c1Side q = true) : dist p q ≤ 1 ↔ c1Coord 0 p = c1Coord 0 q := by
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, c1_dist_sq, (c1_coord_side_false p).mp hp,
    (c1_coord_side_true q).mp hq]
  constructor
  · intro h
    nlinarith [sq_nonneg (c1Coord 0 p - c1Coord 0 q)]
  · intro h
    simp [h]

private abbrev c1CriticalComplex :=
  vietorisRipsLeComplex ExampleC1 (r := 1) zero_le_one

private theorem c1_pair_mem [DecidableEq ExampleC1] (p q : ExampleC1) (h : dist p q ≤ 1) :
    ({p, q} : Finset ExampleC1) ∈ c1CriticalComplex := by
  refine ⟨insert_nonempty _ _, ?_⟩
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact h
  · rwa [dist_comm]
  · simp

private theorem c1_mixed_face [DecidableEq ExampleC1] (s : Finset ExampleC1) (hs : s ∈ c1CriticalComplex)
    (hf : ∃ x ∈ s, c1Side x = false) (ht : ∃ x ∈ s, c1Side x = true) :
    ∃ i : Set.Icc (0 : ℝ) 1, s = {c1Point i false, c1Point i true} := by
  obtain ⟨x, hx, hxf⟩ := hf
  obtain ⟨y, hy, hyt⟩ := ht
  have hxy := (c1_dist_le_mixed x y hxf hyt).mp ((mem_vietorisRipsLe.mp hs).2 x hx y hy)
  let t : Set.Icc (0 : ℝ) 1 := ⟨c1Coord 0 x, x.2.1⟩
  have hx' : x = c1Point t false := c1_eq_of_coords (by simp [t]) (by simpa using hxf)
  have hy' : y = c1Point t true := c1_eq_of_coords (by simpa [t] using hxy.symm)
    (by simpa using hyt)
  refine ⟨t, Finset.Subset.antisymm ?_ ?_⟩
  · intro z hz
    rw [mem_insert, mem_singleton]
    cases h : c1Side z
    · exact Or.inl (c1_eq_of_coords
        (by simpa [t] using ((c1_dist_le_mixed z y h hyt).mp
          ((mem_vietorisRipsLe.mp hs).2 z hz y hy)).trans hxy.symm) (by simpa using h))
    · exact Or.inr (c1_eq_of_coords
        (by simpa [t] using ((c1_dist_le_mixed x z hxf h).mp
          ((mem_vietorisRipsLe.mp hs).2 x hx z hz)).symm) (by simpa using h))
  · rw [← hx', ← hy']
    exact insert_subset hx (Finset.singleton_subset_iff.mpr hy)

private def c1zero : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩

private theorem c1_side_contractible (v : Bool) :
    ContractibleSpace (c1CriticalComplex.restrict {x | c1Side x = v}).Realization := by
  let : DecidableEq ExampleC1 := Classical.decEq _
  let x : {x : ExampleC1 // c1Side x = v} := ⟨c1Point c1zero v, by simp⟩
  apply AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := x)
  refine ⟨?_, ?_⟩
  · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact (c1CriticalComplex.restrict {x | c1Side x = v}).singleton_mem x
  · intro s _
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_restrict_iff]
    refine ⟨(Finset.insert_nonempty _ _).image _, ?_⟩
    intro p hp q hq
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq
    exact c1_dist_le_same _ _ (p'.2.trans q'.2.symm)

/-- At scale `1` in Example C.1, ordinary closed Rips homology in degree one is the free
abelian group indexed by `(0, 1]`. -/
def exampleC1OrdinaryRipsFirstHomology :
    ((TauCeti.singularChains ℤ).obj
      (TopCat.of (vietorisRipsLeComplex ExampleC1 (r := 1) zero_le_one).Realization)).homology 1
      ≃ₗ[ℤ] (Set.Ioc (0 : ℝ) 1 →₀ ℤ) := by
  let decEq : DecidableEq ExampleC1 := fun x y => LinearOrder.toDecidableEq x y
  refine (ordinaryRipsMatchingH1 c1CriticalComplex c1Side (fun t => c1Point t false)
    (fun t => c1Point t true) c1zero (by simp) (by simp) ?_ ?_ ?_ ?_ (@c1_mixed_face decEq) ?_).trans
    (Finsupp.domLCongr nonzeroIccEquivIoc)
  · intro t s h
    apply Subtype.ext
    simpa only [c1Point_coord_zero] using congrArg (c1Coord 0) h
  · intro t
    apply @c1_pair_mem decEq (c1Point t false) (c1Point t true)
    exact (c1_dist_le_mixed (c1Point t false) (c1Point t true) (by simp) (by simp)).mpr (by simp)
  · intro t _
    apply @c1_pair_mem decEq (c1Point t false) (c1Point c1zero false)
    exact c1_dist_le_same (c1Point t false) (c1Point c1zero false) (by simp)
  · intro t _
    apply @c1_pair_mem decEq (c1Point t true) (c1Point c1zero true)
    exact c1_dist_le_same (c1Point t true) (c1Point c1zero true) (by simp)
  · intro v
    let : ContractibleSpace (c1CriticalComplex.restrict {x | c1Side x = v}).Realization :=
      c1_side_contractible v
    exact ordinaryRipsSideFaces_hZero_of_contractible c1CriticalComplex c1Side v

/-- The first ordinary Rips homology group in Example C.1 has continuum rank. -/
theorem exampleC1OrdinaryRipsFirstHomology_rank :
    Module.rank ℤ (((TauCeti.singularChains ℤ).obj
      (TopCat.of (vietorisRipsLeComplex ExampleC1 (r := 1) zero_le_one).Realization)).homology 1)
      = Cardinal.continuum := by
  rw [exampleC1OrdinaryRipsFirstHomology.rank_eq, rank_finsupp_self', Cardinal.mk_Ioc_real zero_lt_one]

/-- The ordinary closed Rips complex at scale `1` in Example C.1 has no homology above
degree one. -/
theorem isZero_exampleC1OrdinaryRipsHigherHomology (n : ℕ) :
    Limits.IsZero (((TauCeti.singularChains ℤ).obj
      (TopCat.of (vietorisRipsLeComplex ExampleC1 (r := 1) zero_le_one).Realization)).homology
        (n + 2)) := by
  refine ordinaryRipsMatchingHigherHomology c1CriticalComplex c1Side n ?_ ?_
  · intro s hs hc
    by_cases hf : ∀ x ∈ s, c1Side x = false
    · exact Or.inl hf
    · by_cases ht : ∀ x ∈ s, c1Side x = true
      · exact Or.inr ht
      · push Not at hf ht
        obtain ⟨i, hi⟩ := c1_mixed_face s hs
          (by simpa only [Bool.not_eq_true] using ht)
          (by simpa only [Bool.not_eq_false] using hf)
        have hne : c1Point i false ≠ c1Point i true := by
          intro h
          have he := congrArg c1Side h
          simp at he
        rw [hi, Finset.card_pair hne] at hc
        omega
  · intro v
    let : ContractibleSpace (c1CriticalComplex.restrict {x | c1Side x = v}).Realization :=
      c1_side_contractible v
    exact ordinaryRipsSideFaces_hZero_succ_of_contractible c1CriticalComplex c1Side v (n + 1)

end ExampleC1

end MetricReconstruction
