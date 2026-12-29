module

public import TopComb.KSets.Maxima
public import TopComb.KSets.SensitiveBounds
import Mathlib.Algebra.Order.Chebyshev
import TopComb.KSets.HalvingStars
import TopComb.KSets.TransversalLines

/-!
# The number of halving triangles

Any `n` points in general position in space have at most `60 n ^ (5 / 2)` halving triangles
(M. Sharir, S. Smorodinsky, G. Tardos).

For the proof the halving triangles with the common vertex `o` are considered as cones with the
apex `o`. If two of the cones cross, then the line through the two other vertices of one of the
triangles meets the relative interior of the other triangle. By the Lovász lemma there are at most
`C(n, 2) ^ 2 / 2` such pairs of a line and a triangle, so there are at most `3 C(n, 2) ^ 2 / 2`
crossings, for all points `o` together. On the other hand, let `m` be the number of the halving
triangles with the vertex `o`, and let `r` be the number of those for which `o` is the vertex of
middle height. Then there are at least `r ^ 2 / 16 - 2 n m - 1 / 4` crossings at `o`
(`TopComb.KSets.IsGenericStar.sq_ncard_le`). The sum of the numbers `r` is the number of the halving
triangles, and the bound follows from the inequality of Cauchy and Schwarz.

## Main results

* `TopComb.KSets.sq_ncard_halvingFacets_space_le`: a quadratic inequality for the number of halving
  triangles.
* `TopComb.KSets.ncard_halvingFacets_space_le`, `TopComb.KSets.maxHalvingFacets_three_le`: **at most
  `60 n ^ (5 / 2)` halving triangles**.
* `TopComb.KSets.maxKFacets_three_le`: at most `C n (k + 1) ^ (3 / 2)` `k`-facets.

## References

* M. Sharir, S. Smorodinsky, G. Tardos, *An improved bound for k-sets in three dimensions*, Discrete
  Comput. Geom. 26 (2001), 195–204.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

open Module Finset EuclideanSpace

namespace TopComb.KSets

/-- Space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ³} {f g h : ℝ³ →ₗ[ℝ] ℝ}

/-- The pairs `(d, T)` of a set `d` of two points and a halving triangle `T`, such that the line
through the points of `d` meets the relative interior of `T` and the points of `d` are no vertices
of `T`. -/
private def lineIncidences (p : ι → ℝ³) : Set (Finset ι × Finset ι) :=
  {e | e.2 ∈ halvingFacets p ∧ ∃ u v, e.1 = {u, v} ∧ u ≠ v ∧ u ∉ e.2 ∧ v ∉ e.2 ∧
    ∃ (t : ℝ) (c : ι → ℝ), (∀ i ∈ e.2, 0 < c i) ∧ ∑ i ∈ e.2, c i = 1 ∧
      p u + t • (p v - p u) = ∑ i ∈ e.2, c i • p i}

omit [Fintype ι] [DecidableEq ι] in
/-- A line through two points that meets a triangle is not parallel to it. -/
private theorem notMem_vectorSpan (hp : InGeneralPosition p) {T : Finset ι}
    (hT : T ∈ halvingFacets p) {u : ι} {w : ℝ³} (hu : u ∉ T) {t : ℝ} {c : ι → ℝ}
    (hc : ∑ i ∈ T, c i = 1) (h : p u + t • w = ∑ i ∈ T, c i • p i) :
    w ∉ vectorSpan ℝ (p '' T) := fun hw => by
  obtain ⟨hT, f, hf, hf0, -⟩ := hT
  rw [finrank_euclideanSpace_fin] at hT
  have h1 : f.linear w = 0 := by
    have h2 : vectorSpan ℝ (p '' T) ≤ LinearMap.ker f.linear := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      change f.linear (p i -ᵥ p j) = 0
      rw [AffineMap.linear_apply_vsub, hf0 i hi, hf0 j hj, vsub_self]
    exact h2 hw
  have h2 : f (∑ i ∈ T, c i • p i) = 0 := by
    rw [← affineCombination_eq_linear_combination T p c hc, map_affineCombination T p c hc f,
      affineCombination_eq_linear_combination T _ c hc]
    exact sum_eq_zero fun i hi => by rw [Function.comp_apply, hf0 i hi, smul_zero]
  rw [← h, add_comm, ← vadd_eq_add, f.map_vadd, map_smul, h1, smul_zero, zero_vadd] at h2
  exact hu ((apply_eq_zero_iff hp hT hf hf0).1 h2)

/-- **The upper bound** by the Lovász lemma. -/
private theorem two_mul_ncard_lineIncidences_le (hp : InGeneralPosition p) :
    2 * (lineIncidences p).ncard ≤ (Fintype.card ι).choose 2 ^ 2 := by
  classical
  let L : Finset (Finset ι × Finset ι) := (lineIncidences p).toFinite.toFinset
  have hL : ∀ e, e ∈ L ↔ e ∈ lineIncidences p := fun e => Set.Finite.mem_toFinset _
  have h1 : (lineIncidences p).ncard = #L := Set.ncard_eq_toFinset_card _ _
  have h2 : ∀ e ∈ L, e.1 ∈ powersetCard 2 (univ : Finset ι) := fun e he => by
    obtain ⟨-, u, v, h2, h3, -⟩ := (hL e).1 he
    exact mem_powersetCard.2 ⟨subset_univ _, by rw [h2, card_pair h3]⟩
  rw [h1, card_eq_sum_card_fiberwise h2, mul_sum]
  refine (sum_le_card_nsmul _ _ ((Fintype.card ι).choose 2) fun d hd => ?_).trans ?_
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hd).2
    have h3 := two_mul_ncard_halvingFacets_transversal_line_le (by norm_num) hp (p u) (p v - p u)
    rw [Nat.card_eq_fintype_card] at h3
    refine le_trans (Nat.mul_le_mul_left 2 ?_) h3
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Prod.snd (fun e he => ?_) (fun e he e' he' hee => ?_)
      (Set.toFinite _)
    · obtain ⟨h4, h5⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨hT, u', v', h6, h7, h8, h9, t, c, hc, hc1, ht⟩ := (hL e).1 h4
      have h10 : ({u', v'} : Set ι) = {u, v} := by
        rw [← coe_pair, ← coe_pair, ← h6, h5]
      rcases Set.pair_eq_pair_iff.1 h10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hT, notMem_vectorSpan hp hT h8 hc1 ht, t, c, hc, hc1, ht⟩
      · have h11 : p v' + (1 - t) • (p u' - p v') = ∑ i ∈ e.2, c i • p i := by
          rw [← ht]
          module
        exact ⟨hT, notMem_vectorSpan hp hT h9 hc1 h11, _, c, hc, hc1, h11⟩
    · exact Prod.ext ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm)
        hee
  · rw [card_powersetCard, card_univ, smul_eq_mul, sq]

private theorem injective_four {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

omit [Fintype ι] in
/-- The segment that is farther away from the apex of two crossing cones meets the triangle over the
other segment. -/
private theorem mem_lineIncidences_of_lt {o u v u' v' : ι} {x y x' y' : ℝ} (hu : u ≠ o)
    (hv : v ≠ o) (hu' : u' ≠ o) (hv' : v' ≠ o) (huv : u ≠ v) (huv' : u' ≠ v') (h1 : u ≠ u')
    (h2 : u ≠ v') (h3 : v ≠ u') (h4 : v ≠ v') (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x')
    (hy' : 0 < y') (hT : ({o, u', v'} : Finset ι) ∈ halvingFacets p)
    (key : x • (p u - p o) + y • (p v - p o) = x' • (p u' - p o) + y' • (p v' - p o))
    (hlt : x' + y' < x + y) :
    (({u, v} : Finset ι), ({o, u', v'} : Finset ι)) ∈ lineIncidences p := by
  have hs : 0 < x + y := by positivity
  refine ⟨hT, u, v, rfl, huv, by simp [hu, h1, h2], by simp [hv, h3, h4], y / (x + y),
    fun i => if i = o then 1 - (x' + y') / (x + y) else if i = u' then x' / (x + y) else
      y' / (x + y), fun i hi => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact sub_pos.2 ((div_lt_one hs).2 hlt)
    · positivity
    · positivity
  · rw [sum_insert (by simp [hu'.symm, hv'.symm]), sum_pair huv']
    simp only [ite_true, hu', hv', huv'.symm, ite_false]
    field_simp
    ring
  · rw [sum_insert (by simp [hu'.symm, hv'.symm]), sum_pair huv']
    simp only [ite_true, hu', hv', huv'.symm, ite_false]
    have h5 : (x + y)⁻¹ * (x + y) = 1 := inv_mul_cancel₀ hs.ne'
    simp only [div_eq_mul_inv]
    linear_combination (norm := module) (x + y)⁻¹ • key + (h5) • (p o - p u)

omit [Fintype ι] in
/-- **A crossing gives an incidence.** If the cones over the segments `u v` and `u' v'` with the
apex `o` cross, then the line through one of the segments meets the triangle over the other one. -/
private theorem exists_lineIncidence (hp : InGeneralPosition p)
    (hinj : ∀ z, f z = 0 → g z = 0 → h z = 0 → z = 0) {o u v u' v' : ι}
    (h1 : HalvingPair p o u v) (h2 : HalvingPair p o u' v')
    (hne : ({u, v} : Finset ι) ≠ {u', v'})
    (hc : ConesCross (fun u => f (p u - p o)) (fun u => g (p u - p o)) (fun u => h (p u - p o))
      (u, v) (u', v')) :
    (({u, v} : Finset ι), ({o, u', v'} : Finset ι)) ∈ lineIncidences p ∨
      (({u', v'} : Finset ι), ({o, u, v} : Finset ι)) ∈ lineIncidences p := by
  obtain ⟨hu, hv, huv, hT⟩ := h1
  obtain ⟨hu', hv', huv', hT'⟩ := h2
  obtain ⟨x, hx, y, hy, x', hx', y', hy', hf, hg, hh⟩ := hc
  dsimp only at hf hg hh
  have key : x • (p u - p o) + y • (p v - p o) = x' • (p u' - p o) + y' • (p v' - p o) := by
    refine sub_eq_zero.1 (hinj _ ?_ ?_ ?_) <;>
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at hf hg hh ⊢ <;> linarith
  -- the four points are different
  have hshare : ∀ {a b c : ι} {α β γ : ℝ}, a ≠ o → b ≠ o → c ≠ o → a ≠ b → a ≠ c → b ≠ c →
      0 < γ → α • (p a - p o) + β • (p b - p o) + γ • (p c - p o) = 0 → False :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 =>
      h7.ne' (eq_zero_of_smul_add_smul_add_smul hp h1 h2 h3 h4 h5 h6 h8).2.2
  have huu : u ≠ u' := by
    rintro rfl
    have h3 : v ≠ v' := fun h3 => hne (by rw [h3])
    exact hshare hu hv' hv huv' huv h3.symm hy (α := x - x') (β := -y')
      (by linear_combination (norm := module) key)
  have huv2 : u ≠ v' := by
    rintro rfl
    have h3 : v ≠ u' := fun h3 => hne (by rw [h3, pair_comm])
    exact hshare hu hu' hv huv'.symm huv h3.symm hy (α := x - y') (β := -x')
      (by linear_combination (norm := module) key)
  have hvu : v ≠ u' := by
    rintro rfl
    exact hshare hv hv' hu huv' huv.symm huv2.symm hx (α := y - x') (β := -y')
      (by linear_combination (norm := module) key)
  have hvv : v ≠ v' := by
    rintro rfl
    exact hshare hv hu' hu hvu huv.symm huu.symm hx (α := y - y') (β := -x')
      (by linear_combination (norm := module) key)
  have hsum : x + y ≠ x' + y' := fun hs => by
    have h3 : Function.Injective ![u, v, u', v'] := injective_four huv huu huv2 hvu hvv huv'
    have h4 := (hp.comp_injective h3).affineIndependent_of_card_le (by simp)
    have h5 := affineIndependent_iff.1 h4 univ ![x, y, -x', -y']
      (by simp [Fin.sum_univ_four]; linarith) (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Function.comp_apply]
        have h6 : x = x' + y' - y := by linarith
        rw [h6] at key ⊢
        linear_combination (norm := module) key)
    exact hx.ne' (h5 0 (mem_univ _))
  -- the segment that is farther away
  rcases hsum.lt_or_gt with h3 | h3
  · exact .inr (mem_lineIncidences_of_lt hu' hv' hu hv huv' huv huu.symm hvu.symm huv2.symm
      hvv.symm hx' hy' hx hy hT key.symm h3)
  · exact .inl (mem_lineIncidences_of_lt hu hv hu' hv' huv huv' huu huv2 hvu hvv hx hy
      hx' hy' hT' key h3)

/-! ### The sums over all points -/

section Sums

variable {a b c : ι → ℝ} {o : ι}

omit [Fintype ι] in
private theorem pair_eq_of_insert_eq {o u v u' v' : ι} (hu : u ≠ o) (hv : v ≠ o) (hu' : u' ≠ o)
    (hv' : v' ≠ o) (h : ({o, u, v} : Finset ι) = {o, u', v'}) : ({u, v} : Finset ι) = {u', v'} := by
  have h1 : ∀ {u v}, u ≠ o → v ≠ o → o ∉ ({u, v} : Finset ι) := fun h1 h2 => by
    simp [h1.symm, h2.symm]
  rw [← erase_insert (h1 hu hv), h, erase_insert (h1 hu' hv')]

omit [Fintype ι] in
private theorem eq_of_pair_eq {e e' : ι × ι} (h : 0 < minor b a e.1 e.2)
    (h' : 0 < minor b a e'.1 e'.2) (he : ({e.1, e.2} : Finset ι) = {e'.1, e'.2}) : e = e' := by
  have h1 : ({e.1, e.2} : Set ι) = {e'.1, e'.2} := by
    rw [← coe_pair, ← coe_pair, he]
  rcases Set.pair_eq_pair_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Prod.ext h2 h3
  · rw [h2, h3, minor_swap] at h
    linarith

/-- The number of the triangles in the star of `o`. -/
private theorem ncard_star_le {H : Finset (Finset ι)} (hH : ∀ T, T ∈ H ↔ T ∈ halvingFacets p) :
    {e : ι × ι | HalvingPair p o e.1 e.2 ∧ 0 < minor b a e.1 e.2}.ncard ≤ #{T ∈ H | o ∈ T} := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun e => {o, e.1, e.2}) ?_ ?_ (Set.toFinite _)
  · rintro e ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact mem_coe.2 (mem_filter.2 ⟨(hH _).2 h4, mem_insert_self _ _⟩)
  · rintro e ⟨⟨h1, h2, h3, h4⟩, h5⟩ e' ⟨⟨h1', h2', h3', h4'⟩, h5'⟩ h
    exact eq_of_pair_eq h5 h5' (pair_eq_of_insert_eq h1 h2 h1' h2' h)

/-- The number of the crossings in the star of `o`. -/
private theorem ncard_starCrossings_le (hp : InGeneralPosition p)
    (hinj : ∀ z, f z = 0 → g z = 0 → h z = 0 → z = 0) {L : Finset (Finset ι × Finset ι)}
    (hL : ∀ e, e ∈ L ↔ e ∈ lineIncidences p) :
    (starCrossings (fun u => f (p u - p o)) (fun u => g (p u - p o)) (fun u => h (p u - p o))
      (HalvingPair p o)).ncard ≤ #{e ∈ L | o ∈ e.2} := by
  classical
  set a : ι → ℝ := fun u => f (p u - p o)
  set b : ι → ℝ := fun u => g (p u - p o)
  set c : ι → ℝ := fun u => h (p u - p o)
  have hpair : ∀ {e e' : ι × ι}, ({e.1, e.2} : Finset ι) = {e'.1, e'.2} →
      0 < minor b a e.1 e.2 → 0 < minor b a e'.1 e'.2 → e = e' := fun h1 h2 h3 =>
    eq_of_pair_eq h2 h3 h1
  have hex : ∀ e ∈ starCrossings a b c (HalvingPair p o), ∃ r ∈ L,
      (r.1 = {e.1.1, e.1.2} ∧ r.2 = {o, e.2.1, e.2.2}) ∨
        (r.1 = {e.2.1, e.2.2} ∧ r.2 = {o, e.1.1, e.1.2}) := by
    rintro ⟨e, e'⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    have h7 : ({e.1, e.2} : Finset ι) ≠ {e'.1, e'.2} := fun h7 => by
      have h8 := hpair h7 h2 h4
      dsimp only at h5
      rw [h8] at h5
      exact lt_irrefl _ h5
    rcases exists_lineIncidence hp hinj h1 h3 h7 h6 with h8 | h8
    · exact ⟨_, (hL _).2 h8, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, (hL _).2 h8, .inr ⟨rfl, rfl⟩⟩
  choose! r hrL hr using hex
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn r (fun e he => ?_) (fun e he e' he' hee => ?_)
    (Set.toFinite _)
  · refine mem_coe.2 (mem_filter.2 ⟨hrL e he, ?_⟩)
    rcases hr e he with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact mem_insert_self _ _
  · have h1 := hr e he
    have h2 := hr e' he'
    rw [hee] at h1
    obtain ⟨⟨⟨h3, h4, -⟩, h5⟩, ⟨⟨h6, h7, -⟩, h8⟩, h9, -⟩ := he
    obtain ⟨⟨⟨h3', h4', -⟩, h5'⟩, ⟨⟨h6', h7', -⟩, h8'⟩, h9', -⟩ := he'
    rcases h1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;> rcases h2 with ⟨h12, h13⟩ | ⟨h12, h13⟩
    · exact Prod.ext (hpair (h10.symm.trans h12) h5 h5')
        (hpair (pair_eq_of_insert_eq h6 h7 h6' h7' (h11.symm.trans h13)) h8 h8')
    · have h14 := hpair (h10.symm.trans h12) h5 h8'
      have h15 := hpair (pair_eq_of_insert_eq h6 h7 h3' h4' (h11.symm.trans h13)) h8 h5'
      rw [h14, h15] at h9
      exact absurd h9 h9'.asymm
    · have h14 := hpair (h10.symm.trans h12) h8 h5'
      have h15 := hpair (pair_eq_of_insert_eq h3 h4 h6' h7' (h11.symm.trans h13)) h5 h8'
      rw [h14, h15] at h9
      exact absurd h9 h9'.asymm
    · exact Prod.ext (hpair (pair_eq_of_insert_eq h3 h4 h3' h4' (h11.symm.trans h13)) h5 h5')
        (hpair (h10.symm.trans h12) h8 h8')

/-- Every halving triangle has a vertex of middle height. -/
private theorem card_le_sum_middle {H : Finset (Finset ι)}
    (hH : ∀ T, T ∈ H ↔ T ∈ halvingFacets p) (hf : ∀ u o, u ≠ o → f (p u - p o) ≠ 0) :
    #H ≤ ∑ o, {e : ι × ι | HalvingPair p o e.1 e.2 ∧ f (p e.1 - p o) < 0 ∧
      0 < f (p e.2 - p o)}.ncard := by
  classical
  let Q : ι → Finset (ι × ι) := fun o =>
    {e | HalvingPair p o e.1 e.2 ∧ f (p e.1 - p o) < 0 ∧ 0 < f (p e.2 - p o)}
  have h1 : ∀ o, {e : ι × ι | HalvingPair p o e.1 e.2 ∧ f (p e.1 - p o) < 0 ∧
      0 < f (p e.2 - p o)}.ncard = #(Q o) := fun o => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [Q]
  simp only [h1]
  rw [← card_sigma]
  refine (card_le_card (t := (univ.sigma Q).image fun x => {x.1, x.2.1, x.2.2})
    fun T hT => ?_).trans card_image_le
  have hT' := (hH T).1 hT
  have h2 : #T = 3 := hT'.1.trans finrank_euclideanSpace_fin
  -- the vertices in the order of their heights
  have key : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → T = {v, u, w} → f (p u) < f (p v) →
      f (p v) < f (p w) → T ∈ (univ.sigma Q).image fun x => {x.1, x.2.1, x.2.2} :=
    fun u v w h3 h4 h5 h6 h7 h8 => by
      refine mem_image.2 ⟨⟨v, u, w⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
        ⟨h3, h5.symm, h4, h6 ▸ hT'⟩, ?_, ?_⟩⟩, h6.symm⟩
      · rw [map_sub]
        exact sub_neg.2 h7
      · rw [map_sub]
        exact sub_pos.2 h8
  have hne : ∀ u v, u ≠ v → f (p u) < f (p v) ∨ f (p v) < f (p u) := fun u v huv => by
    have := hf u v huv
    rw [map_sub] at this
    exact (sub_ne_zero.1 this).lt_or_gt
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 h2
  have e1 : ({u, v, w} : Finset ι) = {v, u, w} := by ext; simp; tauto
  have e2 : ({u, v, w} : Finset ι) = {w, u, v} := by ext; simp; tauto
  have e3 : ({u, v, w} : Finset ι) = {w, v, u} := by ext; simp; tauto
  have e4 : ({u, v, w} : Finset ι) = {v, w, u} := by ext; simp; tauto
  have e5 : ({u, v, w} : Finset ι) = {u, w, v} := by ext; simp; tauto
  rcases hne u v huv with h3 | h3 <;> rcases hne v w hvw with h4 | h4
  · exact key u v w huv huw hvw e1 h3 h4
  · rcases hne u w huw with h5 | h5
    · exact key u w v huw huv hvw.symm e2 h5 h4
    · exact key w u v huw.symm hvw.symm huv e5 h5 h3
  · rcases hne u w huw with h5 | h5
    · exact key v u w huv.symm hvw huw rfl h3 h5
    · exact key v w u hvw huv.symm huw.symm e3 h4 h5
  · exact key w v u hvw.symm huw.symm huv.symm e4 h4 h3

end Sums

/-- **The number of halving triangles**, a quadratic inequality. -/
theorem sq_ncard_halvingFacets_space_le (hp : InGeneralPosition p) :
    (halvingFacets p).ncard ^ 2 ≤ 6 * Fintype.card ι ^ 5 +
      96 * Fintype.card ι ^ 2 * (halvingFacets p).ncard + 4 * Fintype.card ι ^ 2 := by
  classical
  set n := Fintype.card ι with hn
  let H : Finset (Finset ι) := (halvingFacets p).toFinite.toFinset
  let L : Finset (Finset ι × Finset ι) := (lineIncidences p).toFinite.toFinset
  have hH : ∀ T, T ∈ H ↔ T ∈ halvingFacets p := fun T => Set.Finite.mem_toFinset _
  have hL : ∀ e, e ∈ L ↔ e ∈ lineIncidences p := fun e => Set.Finite.mem_toFinset _
  have hHc : (halvingFacets p).ncard = #H := Set.ncard_eq_toFinset_card _ _
  have hLc : 2 * #L ≤ n.choose 2 ^ 2 := by
    rw [show #L = (lineIncidences p).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact two_mul_ncard_lineIncidences_le hp
  have hT3 : ∀ T ∈ halvingFacets p, #T = 3 := fun T hT => hT.1.trans finrank_euclideanSpace_fin
  rcases (halvingFacets p).eq_empty_or_nonempty with h0 | ⟨T, hT⟩
  · rw [h0, Set.ncard_empty]
    simp
  have h3 : 3 ≤ n := (hT3 T hT).symm.le.trans (card_le_univ T)
  have heven : Even (n + 3) := by
    obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets hp hT
    rw [Nat.card_eq_fintype_card] at hk
    exact ⟨k + 3, by omega⟩
  obtain ⟨f, g, h, hinj, hstar⟩ := exists_forall_isGenericStar hp h3 heven
  let q : ι → ℕ := fun o => {e : ι × ι | HalvingPair p o e.1 e.2 ∧ f (p e.1 - p o) < 0 ∧
      0 < f (p e.2 - p o)}.ncard
  have h1 : ∀ o, q o ^ 2 ≤ 16 * #{e ∈ L | o ∈ e.2} + 32 * (n * #{T ∈ H | o ∈ T}) + 4 := fun o => by
    refine (hstar o).sq_ncard_le.trans ?_
    rw [← hn]
    have h4 := ncard_starCrossings_le (o := o) hp hinj hL
    have h5 := Nat.mul_le_mul_left n (ncard_star_le (o := o) (a := fun u => f (p u - p o))
      (b := fun u => g (p u - p o)) hH)
    omega
  have h2 : #H ≤ ∑ o, q o := card_le_sum_middle hH fun u o huo => (hstar o).a_ne u huo
  have h4 : ∑ o, #{e ∈ L | o ∈ e.2} = 3 * #L := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl fun e he => hT3 _ ((hL e).1 he).1, sum_const, smul_eq_mul, Nat.mul_comm]
  have h5 : ∑ o, #{T ∈ H | o ∈ T} = 3 * #H := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl fun T hT => hT3 _ ((hH T).1 hT), sum_const, smul_eq_mul, Nat.mul_comm]
  have h6 : ∑ o, q o ^ 2 ≤ 16 * (3 * #L) + 32 * (n * (3 * #H)) + 4 * n := by
    refine (sum_le_sum fun o _ => h1 o).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h4, h5, sum_const,
      card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card ι) 4]
  have h7 : (∑ o, q o) ^ 2 ≤ n * ∑ o, q o ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := q)
    rwa [card_univ] at this
  have h8 : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h9 : 8 * #L ≤ n ^ 4 := by
    have h10 := Nat.pow_le_pow_left h8 2
    calc 8 * #L = 4 * (2 * #L) := by ring
      _ ≤ 4 * n.choose 2 ^ 2 := Nat.mul_le_mul_left 4 hLc
      _ = (2 * n.choose 2) ^ 2 := by ring
      _ ≤ (n ^ 2) ^ 2 := h10
      _ = n ^ 4 := by ring
  rw [hHc]
  calc #H ^ 2 ≤ (∑ o, q o) ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ n * (16 * (3 * #L) + 32 * (n * (3 * #H)) + 4 * n) :=
      h7.trans (Nat.mul_le_mul_left n h6)
    _ = 6 * n * (8 * #L) + 96 * n ^ 2 * #H + 4 * n ^ 2 := by ring
    _ ≤ 6 * n * n ^ 4 + 96 * n ^ 2 * #H + 4 * n ^ 2 := by gcongr
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The number of halving triangles** (M. Sharir, S. Smorodinsky, G. Tardos). Any `n` points in
general position in space have at most `60 n ^ (5 / 2)` halving triangles. -/
theorem ncard_halvingFacets_space_le [Finite ι] (hp : InGeneralPosition p) :
    ((halvingFacets p).ncard : ℝ) ≤ 60 * (Nat.card ι : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  have := Fintype.ofFinite ι
  have h1 := sq_ncard_halvingFacets_space_le hp
  rw [Nat.card_eq_fintype_card]
  rcases (halvingFacets p).eq_empty_or_nonempty with h0 | ⟨T, hT⟩
  · rw [h0, Set.ncard_empty, Nat.cast_zero]
    positivity
  have h3 : 3 ≤ Fintype.card ι :=
    (hT.1.trans finrank_euclideanSpace_fin).symm.le.trans (card_le_univ T)
  generalize (halvingFacets p).ncard = t at *
  generalize Fintype.card ι = n at *
  have h1 : (t : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 5 + 96 * (n : ℝ) ^ 2 * t + 4 * (n : ℝ) ^ 2 := by
    exact_mod_cast h1
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  set y : ℝ := (n : ℝ) ^ (5 / 2 : ℝ)
  have hy : y ^ 2 = (n : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  have hy0 : 0 < y := by positivity
  -- `n ^ 2` is small in comparison to `y`
  have h4 : 17 * (n : ℝ) ^ 2 ≤ 10 * y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hy]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 4]
  have h5 : 4 * (n : ℝ) ^ 2 ≤ y ^ 2 := by
    rw [hy]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 2, pow_le_pow_left₀ (by norm_num) h3 3]
  by_contra! h6
  have ht : (0 : ℝ) < t := lt_trans (by positivity) h6
  have h7 : 96 * (n : ℝ) ^ 2 * t ≤ 57 * y * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    linarith
  nlinarith [mul_pos hy0 ht, mul_lt_mul_of_pos_left h6 ht, mul_lt_mul_of_pos_left h6 hy0]

/-- The largest number of halving triangles of `n` points in space. -/
theorem maxHalvingFacets_three_le (n : ℕ) :
    (maxHalvingFacets 3 n : ℝ) ≤ 60 * (n : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨q, hq, h⟩ := exists_ncard_halvingFacets_eq 3 n
  rw [← h]
  simpa using ncard_halvingFacets_space_le hq

/-- **The number of `k`-facets in space.** Any `n` points in general position in space have at most
`C n (k + 1) ^ (3 / 2)` `k`-facets, with an absolute constant `C`. -/
theorem maxKFacets_three_le (n k : ℕ) : (maxKFacets 3 n k : ℝ) ≤
    60 * sensitiveConstant 3 * n * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  refine (maxKFacets_le_of_forall_maxHalvingFacets_le (d := 3) (e := 5 / 2) (by norm_num)
    maxHalvingFacets_three_le n k).trans (le_of_eq ?_)
  rw [show (3 / 2 : ℕ) = 1 from rfl, pow_one,
    show (5 / 2 - ((1 : ℕ) : ℝ) : ℝ) = 3 / 2 by norm_num]
  ring

end TopComb.KSets
