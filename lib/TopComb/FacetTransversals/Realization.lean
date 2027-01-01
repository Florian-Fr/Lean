module

public import TopComb.FacetTransversals.Lift
public import TopComb.Rigidity.Pseudomanifold

/-!
# Realizing a family of facets and transferring transversal bounds

A small multiple of the next monomial shifts every divided difference of the
relevant order by the same amount. It can remove all zero differences while
keeping the strict signs that expose a specified family of facets.
-/

@[expose] public section

open Finset Filter Topology PreAbstractSimplicialComplex
  TopComb.Polytope TopComb.NearlyNeighborly
open scoped Classical

namespace TopComb.FacetTransversals

/-- A set meeting all faces with `d` vertices. For a pure `(d-1)`-complex,
these are the facets. -/
def Hits {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (T : Finset ι) : Prop :=
  ∀ F ∈ K, #F = d → ∃ i ∈ F, i ∈ T

/-- A simplicial polytope of dimension `d` with `n` vertices and transversal
number at least `r`. Its boundary is a combinatorial sphere. -/
def PolytopeExample (d n r : ℕ) : Prop :=
  ∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
    Module.finrank ℝ (vectorSpan ℝ P) = d ∧
    (boundaryComplex P).IsCombinatorialSphere (d - 1) ∧
    (boundaryComplex P).faceCount 0 = n ∧ ∀ T, Hits (boundaryComplex P) d T → r ≤ #T

/-- Arbitrarily large simplicial `d`-polytopes have ratios arbitrarily close
to `c` from below or higher. This expresses `τᵖ_d ≥ c` of arXiv:2407.19693. -/
def PolytopeRatioAtLeast (d : ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ r : ℕ, PolytopeExample d n r ∧ c - ε ≤ r / (n : ℝ)

/-- The analogous threshold `τˢ_d ≥ c`, here witnessed by PL spheres. -/
def SphereRatioAtLeast (d : ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ K : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin d)),
      K.IsCombinatorialSphere (d - 1) ∧ K.faceCount 0 = n ∧
      ∀ T, Hits K d T → c - ε ≤ #T / (n : ℝ)

theorem PolytopeRatioAtLeast.sphere {d : ℕ} {c : ℝ} (h : PolytopeRatioAtLeast d c) :
    SphereRatioAtLeast d c := by
  intro ε hε N
  obtain ⟨n, hn, hp, r, ⟨P, _, _, _, hs, hc, ht⟩, h⟩ := h ε hε N
  exact ⟨n, hn, hp, _, hs, hc, fun T hT => h.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (ht T hT)) (Nat.cast_nonneg _))⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x z : ι → ℝ} {d r : ℕ}

/-- The signs exposing a set of points of the lift. -/
def ExposedIndices (x z : ι → ℝ) (F : Finset ι) : Prop :=
  ∃ a : ℝ, ∀ i ∉ F, 0 < a * (difference x z (insert i F) * ∏ j ∈ F, (x i - x j))

private theorem perturb (hx : Function.Injective x) (z : ι → ℝ) (d : ℕ) :
    ∃ w : ι → ℝ, (∀ U : Finset ι, #U = d + 2 → difference x w U ≠ 0) ∧
      ∀ F : Finset ι, #F = d + 1 → ExposedIndices x z F → ExposedIndices x w F := by
  let w := fun (ε : ℝ) i => z i - ε * x i ^ (d + 1)
  have hw (ε : ℝ) (U : Finset ι) (hu : #U = d + 2) :
      difference x (w ε) U = difference x z U - ε := by
    rw [show w ε = fun i => z i - ε * x i ^ (d + 1) from rfl,
      difference_sub_mul, difference_monomial hx hu, mul_one]
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ U : Finset ι, #U = d + 2 →
      difference x (w ε) U ≠ 0 := by
    refine eventually_all.2 fun U => ?_
    by_cases hu : #U = d + 2
    · by_cases hz : difference x z U = 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε _
        rw [hw ε U hu, hz]
        exact sub_ne_zero.2 (ne_of_lt hε)
      have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ difference x z U :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm hz))
      filter_upwards [hne] with ε hε _
      exact (hw ε U hu).trans_ne (sub_ne_zero.2 hε.symm)
    exact Eventually.of_forall fun _ h => (hu h).elim
  have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ F : Finset ι, #F = d + 1 →
      ExposedIndices x z F → ExposedIndices x (w ε) F := by
    refine eventually_all.2 fun F => ?_
    by_cases h : #F = d + 1 ∧ ExposedIndices x z F
    · obtain ⟨hF, a, ha⟩ := h
      have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ univ \ F,
          0 < a * ((difference x z (insert i F) - ε) * ∏ j ∈ F, (x i - x j)) := by
        apply eventually_all_finset _ |>.2
        intro i hi
        have hc : Continuous (fun ε : ℝ =>
            a * ((difference x z (insert i F) - ε) * ∏ j ∈ F, (x i - x j))) := by
          fun_prop
        exact hc.continuousWithinAt.eventually (lt_mem_nhds (by
          simpa using ha i (mem_sdiff.1 hi).2))
      filter_upwards [h'] with ε hε _ _
      refine ⟨a, fun i hi => ?_⟩
      rw [hw _ _ (by rw [card_insert_of_notMem hi, hF])]
      exact hε i (mem_sdiff.2 ⟨mem_univ _, hi⟩)
    exact Eventually.of_forall fun _ hc he => (h ⟨hc, he⟩).elim
  obtain ⟨ε, hε⟩ := (h₁.and h₂).exists
  exact ⟨w ε, hε⟩

/-- Any transversal bound for sets of `d+1` indices exposed on a lifted moment
curve holds for a simplicial polytope of dimension `d+1` with the same number
of vertices. -/
theorem polytopeExample_of_lift (hd : 2 ≤ d) (hn : d + 1 < Fintype.card ι)
    (hx : Function.Injective x) (z : ι → ℝ)
    (hb : ∀ T : Finset ι, (∀ F : Finset ι, #F = d + 1 → ExposedIndices x z F →
      ∃ i ∈ F, i ∈ T) → r ≤ #T) : PolytopeExample (d + 1) (Fintype.card ι) r := by
  obtain ⟨w, hg, he⟩ := perturb hx z d
  let p := liftPoint d x w
  let S := (univ : Finset ι)
  have hS : d + 1 < #S := by simpa [S]
  have hv (i) (hi : i ∈ S) : IsExactOn p S {i} := liftPoint_vertex hd hx w hi
  have hinj := injOn_of_forall_isExactOn hv
  obtain ⟨hP, hs, hf⟩ := (liftPoint_generic hx hg S).isSimplicial
    (by rw [finrank_euclideanSpace_fin]; exact hS) hv
  rw [finrank_euclideanSpace_fin] at hf
  refine ⟨_, hP, hs, hf, isCombinatorialSphere_boundaryComplex hP hs (by omega) hf,
    ?_, fun T ht => ?_⟩
  · rw [← faceCount_supportComplex hv, ← Rigidity.ncard_vertices]
    have heq : Rigidity.vertices (supportComplex p S) = (S : Set ι) := by
      ext i
      refine ⟨fun h => (mem_supportComplex.1 h).2.1 (mem_singleton_self _), fun hi => ?_⟩
      apply mem_supportComplex.2
      refine ⟨singleton_nonempty _, (hv i hi).isSupportedOn ?_⟩
      exact not_subset.1 fun h => by have := card_le_card h; simp at this; omega
    rw [heq, Set.ncard_coe_finset, card_univ]
  let T' := S.filter fun i => p i ∈ T
  have hcard : #T' ≤ #T := by
    rw [← card_image_of_injOn (f := p) (s := T')
      (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    exact card_le_card (image_subset_iff.2 fun i hi => (mem_filter.1 hi).2)
  refine le_trans (hb T' (fun F hc hF => ?_)) hcard
  have hFS : F ⊆ S := subset_univ _
  have hs' : IsSupportedOn p S F := by
    obtain ⟨a, ha⟩ := he F hc hF
    exact (exactOn_of_sign hx hc ha).isSupportedOn
      (not_subset.1 fun h => by have := card_le_card h; rw [card_univ] at this; omega)
  have hm := (image_mem_boundaryComplex_iff hFS hv).2 (mem_supportComplex.2
    ⟨card_pos.1 (by omega), hs'⟩)
  obtain ⟨_, hu, hT⟩ := ht _ hm (by rw [card_image_of_injOn (hinj.mono (coe_subset.2 hFS)), hc])
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
  exact ⟨i, hi, mem_filter.2 ⟨hFS hi, hT⟩⟩

/-- An additive error independent of the number of blocks disappears in the
transversal ratio. -/
theorem polytopeRatio_of_blocks {a b : ℕ} (hb : 0 < b) (C N₀ : ℕ)
    (h : ∀ m ≥ N₀, PolytopeExample d (m * b) (m * a - C)) :
    PolytopeRatioAtLeast d (a / (b : ℝ)) := by
  intro ε hε N
  obtain ⟨t, ht⟩ := exists_nat_gt (C / ε)
  let m := N + N₀ + t + 1
  have hm : 0 < m := by omega
  have hmn := Nat.le_mul_of_pos_right m hb
  refine ⟨m * b, by omega, Nat.mul_pos hm hb, _, h m (by omega), ?_⟩
  have he : (C : ℝ) ≤ (m * b : ℕ) * ε := by
    rw [← div_le_iff₀ hε]
    exact ht.le.trans (Nat.cast_le.2 (by omega))
  have hc : (m * a : ℕ) ≤ (↑(m * a - C : ℕ) : ℝ) + C := by
    exact_mod_cast (by omega : m * a ≤ m * a - C + C)
  have hp : (0 : ℝ) < b := by positivity
  have hp' : (0 : ℝ) < (m * b : ℕ) := by positivity
  rw [le_div_iff₀ hp', sub_mul, Nat.cast_mul, div_mul_eq_mul_div, mul_left_comm,
    ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
  push_cast at hc he
  linarith

end TopComb.FacetTransversals
