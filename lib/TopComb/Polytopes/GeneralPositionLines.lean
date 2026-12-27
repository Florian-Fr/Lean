module

public import TopComb.Polytopes.InteriorPoints

/-!
# Lines and linear functionals in general position

A line `{p + t u | t ∈ ℝ}` through an interior point `p` of a polytope is *in general position* if
it is not parallel to the hyperplane of a facet and does not meet the intersection of the
hyperplanes of two different facets. A linear functional is in general position if it is injective
on the vertices. In coordinates, both are obtained from any given direction or functional by adding
the vector `(t, t², …, t^d)` with a small `t > 0`.

* `TopComb.Polytopes.eventually_apply_add_pow_ne`: a nonzero functional `l` satisfies
  `l (u + (t, t², …, t^d)) ≠ c` for all small `t > 0`.
* `TopComb.Polytopes.mem_affineSpan_facet_iff`: the affine hull of a facet is the hyperplane of its
  inequality in the affine hull of `P`.
* `TopComb.Polytopes.IsLineInGeneralPosition`, with the criterion
  `TopComb.Polytopes.isLineInGeneralPosition_iff` in terms of the facet inequalities.
* `TopComb.Polytopes.eventually_isLineInGeneralPosition`: **every direction has small perturbations
  in general position**.
* `TopComb.Polytopes.eventually_injOn_add_pow`: **every linear functional has small perturbations
  that are injective** on a given finite set.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Definition 3.1, Lemmas 3.2 and 3.4.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

/-! ### The perturbation -/

open Polynomial in
/-- A nonzero polynomial does not vanish at small positive numbers. -/
theorem _root_.Polynomial.eventually_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p.eval t ≠ 0 := by
  have hfin : ({t : ℝ | p.IsRoot t} \ {0}).Finite := (Polynomial.finite_setOfPred_isRoot hp).sdiff
  have h : ∀ᶠ t : ℝ in 𝓝 0, t ∉ {t : ℝ | p.IsRoot t} \ {0} :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 h0
  exact ht ⟨h0, (mem_Ioi.1 ht0).ne'⟩

/-- **The perturbation by powers**: a nonzero linear functional takes a given value at
`u + (t, t², …, t^d)` for no small `t > 0`. -/
theorem eventually_apply_add_pow_ne {d : ℕ} {l : (Fin d → ℝ) →ₗ[ℝ] ℝ} (hl : l ≠ 0) (u : Fin d → ℝ)
    (c : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, l (u + fun i => t ^ (i.val + 1)) ≠ c := by
  classical
  let a : Fin d → ℝ := fun i => l (Pi.single i 1)
  have hla : ∀ x, l x = ∑ i, x i * a i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (x i), ← smul_eq_mul (x i) 1, Pi.single_smul', map_smul, smul_eq_mul,
      smul_eq_mul, mul_one]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext fun x => by simp [hla, h])
  let p : Polynomial ℝ := Polynomial.C (l u - c) +
    ∑ i : Fin d, Polynomial.monomial (i.val + 1) (a i)
  have hp : p ≠ 0 := fun h => hj <| by
    have h1 := congrArg (fun q : Polynomial ℝ => q.coeff (j.val + 1)) h
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C,
      Finsupp.single_apply, Fin.val_inj] using h1
  filter_upwards [Polynomial.eventually_eval_ne_zero hp] with t ht h
  refine ht ?_
  have h1 : l (fun i => t ^ (i.val + 1)) = ∑ i : Fin d, a i * t ^ (i.val + 1) := by
    rw [hla]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [map_add, h1] at h
  simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  linarith

/-- **Functionals in general position**: for every row vector `c` and every finite set `S` the
functional with the row vector `c + (t, t², …, t^d)` is injective on `S` for all small `t > 0`. -/
theorem eventually_injOn_add_pow {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Finite) (c : Fin d → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      InjOn (fun x => ∑ i, (c i + t ^ (i.val + 1)) * x i) S := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∑ i, (c i + t ^ (i.val + 1)) * x i ≠ ∑ i, (c i + t ^ (i.val + 1)) * y i := by
    refine (hS.eventually_all).2 fun x _ => (hS.eventually_all).2 fun y _ => ?_
    rcases eq_or_ne x y with rfl | hxy
    · exact Eventually.of_forall fun _ h => absurd rfl h
    let l : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i, (x i - y i) • LinearMap.proj i
    have hl : ∀ z, l z = ∑ i, z i * x i - ∑ i, z i * y i := fun z => by
      rw [← Finset.sum_sub_distrib, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (x i - y i) * z i = _
      ring
    have hl0 : l ≠ 0 := fun h => hxy <| funext fun j => by
      have h1 := hl (x - y)
      rw [h, LinearMap.zero_apply, ← Finset.sum_sub_distrib] at h1
      have h2 : ∑ i, (x i - y i) ^ 2 = 0 := by
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2 j
        (Finset.mem_univ j)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    filter_upwards [eventually_apply_add_pow_ne hl0 c 0] with t ht _ h
    refine ht ?_
    rw [hl]
    exact sub_eq_zero.2 h
  filter_upwards [h] with t ht x hx y hy hxy
  by_contra hne
  exact ht x hx y hy hne hxy

/-! ### Lines in general position -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P H : Set E} {p u : E}

/-- The line through `p` in the direction `u` is **in general position** with respect to `P`: it is
not parallel to the affine hull of a facet, and it does not meet the intersection of the affine
hulls of two different facets. -/
def IsLineInGeneralPosition (P : Set E) (p u : E) : Prop :=
  (∀ H, IsFacet P H → u ∉ (affineSpan ℝ H).direction) ∧
    ∀ H H', IsFacet P H → IsFacet P H' → H ≠ H' → ∀ t : ℝ,
      p + t • u ∈ affineSpan ℝ H → p + t • u ∉ affineSpan ℝ H'

variable [FiniteDimensional ℝ E]

/-- **The affine hull of a facet** is the hyperplane of the facet inequality in the affine hull of
`P`. -/
theorem mem_affineSpan_facet_iff {l : StrongDual ℝ E} {c : ℝ} (hH : IsFacet P {x ∈ P | l x = c})
    {x : E} : x ∈ affineSpan ℝ {x ∈ P | l x = c} ↔ x ∈ affineSpan ℝ P ∧ l x = c := by
  constructor
  · exact fun hx => ⟨affineSpan_mono ℝ (sep_subset P _) hx,
      eq_of_mem_affineSpan (F := {x ∈ P | l x = c}) (l := l.toLinearMap) (fun _ h => h.2) hx⟩
  · rintro ⟨hx, hlx⟩
    obtain ⟨q, hq, hqH⟩ : ∃ q ∈ P, q ∉ {x ∈ P | l x = c} := by
      by_contra! h
      exact hH.2.2.1 (Subset.antisymm (fun _ h => h.1) h)
    obtain ⟨z, hz⟩ := hH.2.1
    have hz' := subset_affineSpan ℝ _ hz
    rw [← affineSpan_insert_facet hH hq hqH, ← affineSpan_insert_affineSpan,
      AffineSubspace.mem_affineSpan_insert_iff hz'] at hx
    obtain ⟨r, y, hy, rfl⟩ := hx
    have hly : l y = c :=
      eq_of_mem_affineSpan (F := {x ∈ P | l x = c}) (l := l.toLinearMap) (fun _ h => h.2) hy
    have hr : r * (l q - c) = 0 := by
      have : l (r • (q - z) + y) = c := hlx
      rw [map_add, map_smul, map_sub, hz.2, hly, smul_eq_mul] at this
      linarith
    rcases mul_eq_zero.1 hr with rfl | h
    · simpa using hy
    · exact absurd ⟨hq, sub_eq_zero.1 h⟩ hqH

/-- **General position in terms of the inequalities**: let `P` have full dimension, let the valid
inequalities `l i x ≤ c i` define pairwise different facets of `P`, and let every facet be one of
them. The line through the point `p` in the direction `u` is in general position if and only if
`l i u ≠ 0` for all `i` and it meets the hyperplanes of two different facets in different points. -/
theorem isLineInGeneralPosition_iff {ι : Type*} {l : ι → StrongDual ℝ E} {c : ι → ℝ}
    (hspan : affineSpan ℝ P = ⊤) (hi : ∀ i, IsFacet P {x ∈ P | l i x = c i})
    (hall : ∀ H, IsFacet P H → ∃ i, H = {x ∈ P | l i x = c i})
    (hinj : ∀ i j, i ≠ j → {x ∈ P | l i x = c i} ≠ {x ∈ P | l j x = c j}) :
    IsLineInGeneralPosition P p u ↔ (∀ i, l i u ≠ 0) ∧
      ∀ i j, i ≠ j → (c j - l j p) * l i u ≠ (c i - l i p) * l j u := by
  have hmem : ∀ i x, x ∈ affineSpan ℝ {x ∈ P | l i x = c i} ↔ l i x = c i := fun i x => by
    rw [mem_affineSpan_facet_iff (hi i), hspan]
    exact and_iff_right (AffineSubspace.mem_top ℝ E x)
  have hdir : ∀ i, u ∈ (affineSpan ℝ {x ∈ P | l i x = c i}).direction ↔ l i u = 0 := fun i => by
    obtain ⟨z, hz⟩ := (hi i).2.1
    rw [← AffineSubspace.vadd_mem_iff_mem_direction u (subset_affineSpan ℝ _ hz), hmem,
      vadd_eq_add, map_add, hz.2, add_eq_right]
  have hpt : ∀ i t, p + t • u ∈ affineSpan ℝ {x ∈ P | l i x = c i} ↔ t * l i u = c i - l i p :=
    fun i t => by
      rw [hmem, map_add, map_smul, smul_eq_mul, eq_sub_iff_add_eq, add_comm]
  constructor
  · refine fun h => ⟨fun i hu => h.1 _ (hi i) ((hdir i).2 hu), fun i j hij heq => ?_⟩
    have hu : l i u ≠ 0 := fun hu => h.1 _ (hi i) ((hdir i).2 hu)
    refine h.2 _ _ (hi i) (hi j) (hinj i j hij) ((c i - l i p) / l i u)
      ((hpt i _).2 (div_mul_cancel₀ _ hu)) ((hpt j _).2 ?_)
    rw [div_mul_eq_mul_div, ← heq, mul_div_cancel_right₀ _ hu]
  · refine fun h => ⟨fun H hH hu => ?_, fun H H' hH hH' hne t ht ht' => ?_⟩
    · obtain ⟨i, rfl⟩ := hall H hH
      exact h.1 i ((hdir i).1 hu)
    · obtain ⟨i, rfl⟩ := hall H hH
      obtain ⟨j, rfl⟩ := hall H' hH'
      refine h.2 i j (fun hij => hne (by rw [hij])) ?_
      rw [← (hpt i t).1 ht, ← (hpt j t).1 ht']
      ring

/-- **Every direction has small perturbations in general position**: for a polytope `P` in `ℝ^d`
with the interior point `p` and every vector `u`, the line through `p` in the direction
`u + (t, t², …, t^d)` is in general position for all small `t > 0`. -/
theorem eventually_isLineInGeneralPosition {d : ℕ} {P : Set (Fin d → ℝ)} (hP : IsPolytope P)
    {p : Fin d → ℝ} (hp : p ∈ interior P) (u : Fin d → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsLineInGeneralPosition P p (u + fun i => t ^ (i.val + 1)) := by
  have hfin : Finite {H // IsFacet P H} := (finite_facets hP).to_subtype
  have hspan : affineSpan ℝ P = ⊤ := affineSpan_eq_top_of_nonempty_interior
    ⟨p, interior_mono (subset_convexHull ℝ P) hp⟩
  choose l c hl hc using fun H : {H // IsFacet P H} => exists_functional_of_isFace H.2.1 H.2.2.1
  have hlt : ∀ H, l H p < c H := fun H => by
    refine (hl H p (interior_subset hp)).lt_of_ne fun h => H.2.2.2.1 ?_
    have hp' : p ∈ intrinsicInterior ℝ P := interior_subset_intrinsicInterior hp
    have key := (tfae_mem_intrinsicInterior hP (interior_subset hp) rfl).out 1 3
    rw [hc H]
    exact Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, key.1 hp' _ _ (hl H) h x hx⟩
  have h0 : ∀ H, (l H).toLinearMap ≠ 0 := fun H h => by
    have h1 : ∀ x, l H x = 0 := fun x => LinearMap.congr_fun h x
    obtain ⟨z, hz⟩ := H.2.2.1
    rw [hc H] at hz
    have := hlt H
    rw [h1, ← hz.2, h1] at this
    exact this.false
  have h2 : ∀ H H', H ≠ H' →
      (c H' - l H' p) • (l H).toLinearMap - (c H - l H p) • (l H').toLinearMap ≠ 0 := by
    intro H H' hne h
    have h1 : ∀ x, (c H' - l H' p) * l H x = (c H - l H p) * l H' x := fun x => by
      have h1 : (c H' - l H' p) * l H x - (c H - l H p) * l H' x = 0 := LinearMap.congr_fun h x
      exact sub_eq_zero.1 h1
    have hs := sub_pos.2 (hlt H)
    have hs' := sub_pos.2 (hlt H')
    have hp1 := h1 p
    refine hne (Subtype.ext ?_)
    rw [hc H, hc H']
    ext x
    refine and_congr_right fun _ => ?_
    have hx1 := h1 x
    constructor <;> intro hx
    · refine mul_left_cancel₀ hs.ne' ?_
      rw [← hx1, hx]
      linear_combination hp1
    · refine mul_left_cancel₀ hs'.ne' ?_
      rw [hx1, hx]
      linear_combination -hp1
  have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ H, l H (u + fun i => t ^ (i.val + 1)) ≠ 0 :=
    eventually_all.2 fun H => eventually_apply_add_pow_ne (h0 H) u 0
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ H H', H ≠ H' →
      (c H' - l H' p) * l H (u + fun i => t ^ (i.val + 1)) ≠
        (c H - l H p) * l H' (u + fun i => t ^ (i.val + 1)) := by
    refine eventually_all.2 fun H => eventually_all.2 fun H' => ?_
    by_cases hne : H = H'
    · exact Eventually.of_forall fun _ h => absurd hne h
    filter_upwards [eventually_apply_add_pow_ne (h2 H H' hne) u 0] with t ht _ h
    exact ht (sub_eq_zero.2 h)
  filter_upwards [e1, e2] with t ht1 ht2
  exact (isLineInGeneralPosition_iff hspan (fun H => hc H ▸ H.2)
    (fun H hH => ⟨⟨H, hH⟩, hc ⟨H, hH⟩⟩)
    (fun H H' hne h => hne (Subtype.ext (by rw [hc H, hc H', h])))).2 ⟨ht1, ht2⟩

end TopComb.Polytopes
