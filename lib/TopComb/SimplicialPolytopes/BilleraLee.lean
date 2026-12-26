module

public import TopComb.GTheorem.BallBoundary
public import TopComb.SimplicialPolytopes.MomentConfiguration

/-!
# The theorem of Billera and Lee

* `TopComb.SimplicialPolytopes.exists_isSimplicial_hNumber_squeezedBall`: **the `h`-numbers of the
  squeezed spheres of compressed order ideals are those of simplicial polytopes**: if `M` is a
  compressed order ideal of monomials of degree at most `k`, then there is a simplicial polytope
  whose boundary complex has the `h`-numbers of the boundary of the squeezed ball of `M`. An
  isomorphism of the two complexes is not stated.
* `TopComb.SimplicialPolytopes.exists_isSimplicial_of_isMSequence`: **the theorem of Billera and
  Lee**: for each M-sequence `g` and each `d ≥ 1` there is a simplicial polytope of dimension `d`
  with the `g`-numbers `g_i`, `i ≤ d / 2`.

The theorem is due to L. J. Billera, C. W. Lee, *A proof of the sufficiency of McMullen's conditions
for f-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A 31 (1981), 237–255. In the
proof used here the polytope of dimension `2 k` is, up to a projective transformation, the convex
hull of a cyclic polytope and one more point, and in dimension `2 k + 1` the additional point is
replaced by two points.
-/

@[expose] public section

open Finset Polynomial PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex
open TopComb.GTheorem TopComb.Polytope

namespace TopComb.SimplicialPolytopes

variable {r k : ℕ} {t : ℕ → ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ} {m : Fin r →₀ ℕ}

/-- If `L` is positive on the polynomial of the facet of `m` and not positive on `g`, then `L`
vanishes on a combination of the two polynomials. -/
theorem exists_combination (ht : StrictMono t) (hm : m.degree ≤ k) {x : ℕ}
    (hx : x ∈ ballFacet k 0 m) (hLm : 0 < L (Lagrange.nodal (ballFacet k 0 m) t)) {g : ℝ[X]}
    (hg : g.natDegree ≤ 2 * k) (hLg : L g ≤ 0) (hg0 : ∀ v < 2 * k + r, 0 ≤ g.eval (t v))
    (hgx : 0 < g.eval (t x)) (hgF : ∀ v ∈ (ballFacet k 0 m).erase x, g.eval (t v) = 0)
    (h : L g < 0 ∨ ∀ v ∈ gapSet k m, 0 < g.eval (t v)) :
    ∃ f : ℝ[X], f.natDegree ≤ 2 * k ∧ L f = 0 ∧ ∀ v < 2 * k + r, 0 ≤ f.eval (t v) ∧
      (f.eval (t v) = 0 ↔ v ∈ (ballFacet k 0 m).erase x) := by
  set p := Lagrange.nodal (ballFacet k 0 m) t with hp
  have heval : ∀ y, (L p • g - L g • p).eval y = L p * g.eval y + -L g * p.eval y := fun y => by
    rw [eval_sub, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨L p • g - L g • p, ?_, ?_, fun v hv => ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hg)
      ((natDegree_smul_le _ _).trans ?_))
    rw [hp, Lagrange.natDegree_nodal, card_ballFacet hm, add_zero]
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · have h1 := mul_nonneg hLm.le (hg0 v hv)
    have h2 := mul_nonneg (neg_nonneg.mpr hLg) (eval_nodal_ballFacet_nonneg ht hm hv)
    rw [heval]
    refine ⟨add_nonneg h1 h2, ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · by_contra h4
      by_cases h5 : v = x
      · subst h5
        have := mul_pos hLm hgx
        linarith
      · have h6 : v ∈ gapSet k m := by
          by_contra h6
          exact h4 (mem_erase.mpr ⟨h5, mem_ballFacet_iff.mpr ⟨hv, h6⟩⟩)
        rcases h with h | h
        · have := mul_pos (neg_pos.mpr h) (eval_nodal_ballFacet_pos ht hm h6)
          linarith
        · have := mul_pos hLm (h v h6)
          linarith
    · rw [hgF v h3, (eval_nodal_eq_zero_iff ht).mpr (mem_erase.mp h3).2, mul_zero, mul_zero,
        add_zero]

section Ridge

variable {M : Set (Fin r →₀ ℕ)} (ht : StrictMono t)
  (hneg : ∀ n ∉ M, n.degree ≤ k → L (Lagrange.nodal (ballFacet k 0 n) t) < 0)
  (hlow : ∀ g : ℝ[X], g.coeff (2 * k) = 0 → (∀ v < 2 * k + r, 0 ≤ g.eval (t v)) → L g ≤ 0)
include ht hneg hlow

/-- **The functional of a boundary ridge.** If the facet of `m ∈ M` is the only facet of the
squeezed ball that contains `F \ {x}`, then there is a polynomial `f` with `L(f) = 0` that is
nonnegative at all `t_v` and vanishes exactly at the `t_v` with `v ∈ F \ {x}`. -/
theorem exists_ridge_polynomial (hM : IsLowerSet M) (hs : IsStronglyStable M)
    (hk : ∀ m ∈ M, m.degree ≤ k) (hmM : m ∈ M)
    (hLm : 0 < L (Lagrange.nodal (ballFacet k 0 m) t)) {x : ℕ} (hx : x ∈ ballFacet k 0 m)
    (huniq : ∀ n ∈ M, (ballFacet k 0 m).erase x ⊆ ballFacet k 0 n → n = m) :
    ∃ f : ℝ[X], f.natDegree ≤ 2 * k ∧ L f = 0 ∧ ∀ v < 2 * k + r, 0 ≤ f.eval (t v) ∧
      (f.eval (t v) = 0 ↔ v ∈ (ballFacet k 0 m).erase x) := by
  have hm := hk m hmM
  have hxN : x < 2 * k + r := (mem_ballFacet_iff.mp hx).1
  have hxg := (mem_ballFacet_iff.mp hx).2
  set ρ := (ballFacet k 0 m).erase x with hρ
  have hρc : ρ.card + 1 = 2 * k := by
    rw [hρ, card_erase_add_one hx, card_ballFacet hm, add_zero]
  have hxρ : x ∉ ρ := notMem_erase x _
  -- the polynomial of the ridge
  set q := Lagrange.nodal ρ t with hq
  have hqdeg : q.natDegree + 1 = 2 * k := by rw [hq, Lagrange.natDegree_nodal, hρc]
  have hqmul : ∀ v, (Lagrange.nodal (ballFacet k 0 m) t).eval (t v) = (t v - t x) * q.eval (t v) :=
    fun v => by
      rw [Lagrange.eval_nodal, Lagrange.eval_nodal, ← mul_prod_erase _ _ hx]
  have hcount := card_filter_ballFacet_add hm hxN
  have hfilter : (ballFacet k 0 m).filter (x < ·) = ρ.filter (x < ·) := by
    rw [hρ, filter_erase, erase_eq_of_notMem fun h => lt_irrefl _ (mem_filter.mp h).2]
  have hsign := neg_one_pow_mul_prod_pos ht hxρ
  rw [← Lagrange.eval_nodal, ← hq, ← hfilter] at hsign
  -- the polynomial `± q` is nonnegative at all vertices
  have hlast : ∀ s : ℝ, 0 < s * q.eval (t x) → (∀ v ∈ gapSet k m, 0 < s * q.eval (t v)) →
      ∃ f : ℝ[X], f.natDegree ≤ 2 * k ∧ L f = 0 ∧ ∀ v < 2 * k + r, 0 ≤ f.eval (t v) ∧
        (f.eval (t v) = 0 ↔ v ∈ ρ) := by
    intro s h1 h2
    have h3 : ∀ v < 2 * k + r, 0 ≤ (s • q).eval (t v) := fun v hv => by
      rw [eval_smul, smul_eq_mul]
      by_cases h4 : v ∈ ρ
      · rw [hq, Lagrange.eval_nodal_at_node h4, mul_zero]
      · by_cases h5 : v = x
        · rw [h5]
          exact h1.le
        · refine (h2 v ?_).le
          by_contra h6
          exact h4 (mem_erase.mpr ⟨h5, mem_ballFacet_iff.mpr ⟨hv, h6⟩⟩)
    refine exists_combination ht hm hx hLm (g := s • q)
      ((natDegree_smul_le _ _).trans (by omega)) (hlow _
        (coeff_eq_zero_of_natDegree_lt ((natDegree_smul_le _ _).trans_lt (by omega))) h3)
      h3 (by rwa [eval_smul, smul_eq_mul]) (fun v hv => ?_)
      (.inr fun v hv => by rw [eval_smul, smul_eq_mul]; exact h2 v hv)
    rw [eval_smul, hq, Lagrange.eval_nodal_at_node hv, smul_zero]
  rcases erase_ballFacet_cases hm hx with h | ⟨n, hn, hxn, hsub⟩ | ⟨h, hpar⟩ | ⟨h, hpar⟩
  · -- the ridge is contained in an earlier facet of the shelling
    obtain ⟨c, hc, -, h1, h2⟩ := exists_erase_subset (e := 0) hM hs hk hmM h
    exact absurd (huniq c hc h2 ▸ hx) h1
  · -- the second facet of the cyclic polytope is not in the ball
    have hnM : n ∉ M := fun h => hxn (huniq n h hsub ▸ hx)
    have hxn' : x ∈ gapSet k n := by
      by_contra h
      exact hxn (mem_ballFacet_iff.mpr ⟨hxN, h⟩)
    have h1 := hneg n hnM hn
    exact exists_combination ht hm hx hLm (g := Lagrange.nodal (ballFacet k 0 n) t)
      (by rw [Lagrange.natDegree_nodal, card_ballFacet hn, add_zero]) h1.le
      (fun v hv => eval_nodal_ballFacet_nonneg ht hn hv) (eval_nodal_ballFacet_pos ht hn hxn')
      (fun v hv => Lagrange.eval_nodal_at_node (hsub hv)) (.inl h1)
  · -- all vertices that are not in the facet are smaller than `x`
    have h1 : (gapSet k m).filter (x < ·) = ∅ :=
      filter_eq_empty_iff.mpr fun y hy => (h y hy).not_gt
    rw [h1, card_empty] at hcount
    have h2 : Odd ((ballFacet k 0 m).filter (x < ·)).card := by
      rw [Nat.odd_iff]
      omega
    rw [h2.neg_one_pow] at hsign
    refine hlast (-1) hsign fun v hv => ?_
    have h3 := eval_nodal_ballFacet_pos ht hm hv
    rw [hqmul] at h3
    have h4 := sub_neg.mpr (ht (h v hv))
    have h5 := neg_of_mul_pos_right h3 h4.le
    linarith
  · -- all vertices that are not in the facet are larger than `x`
    have h1 : (gapSet k m).filter (x < ·) = gapSet k m := filter_true_of_mem h
    rw [h1, card_gapSet hm] at hcount
    have h2 : Even ((ballFacet k 0 m).filter (x < ·)).card := by
      rw [Nat.even_iff]
      omega
    rw [h2.neg_one_pow] at hsign
    refine hlast 1 hsign fun v hv => ?_
    have h3 := eval_nodal_ballFacet_pos ht hm hv
    rw [hqmul] at h3
    rw [one_mul]
    exact (mul_pos_iff_of_pos_left (sub_pos.mpr (ht (h v hv)))).mp h3

end Ridge

/-- **The `h`-numbers of the squeezed spheres of compressed order ideals are those of simplicial
polytopes** (L. J. Billera, C. W. Lee, 1981). Let `M` be a compressed order ideal of monomials of
degree at most `k`, and let `e ≤ 1`, `2 k + e ≥ 1`. There is a simplicial polytope of dimension
`2 k + e` whose boundary complex has the `h`-numbers of the boundary of the squeezed ball of
`M`. -/
theorem exists_isSimplicial_hNumber_squeezedBall {M : Finset (Fin r →₀ ℕ)}
    (hM : IsLowerSet (M : Set (Fin r →₀ ℕ))) (hs : IsCompressed (M : Set (Fin r →₀ ℕ)))
    (hk : ∀ m ∈ M, m.degree ≤ k) (h0 : 0 ∈ M) {e D : ℕ} (he : e ≤ 1) (hD : 2 * k + e = D)
    (hD1 : 1 ≤ D) :
    ∃ P : Set (EuclideanSpace ℝ (Fin (D + 1))), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = D ∧
      ∀ n i, (boundaryComplex P).hNumber n i =
        ((squeezedBall k (e + 1) M).pseudomanifoldBoundary D).hNumber n i := by
  classical
  subst hD
  rw [show 2 * k + e + 1 = 2 * k + 1 + e by omega]
  have hst := hs.isStronglyStable
  obtain ⟨t, L, ht, hpos, hneg, hlow, hne⟩ := exists_thresholdFunctional k hM hs h0
  have hdeg0 : (0 : Fin r →₀ ℕ).degree ≤ k := by rw [map_zero]; exact Nat.zero_le _
  have hdegF : ∀ m : Fin r →₀ ℕ, m.degree ≤ k →
      (Lagrange.nodal (ballFacet k 0 m) t).natDegree ≤ 2 * k := fun m hm => by
    rw [Lagrange.natDegree_nodal, card_ballFacet hm, add_zero]
  obtain ⟨Q, hQ⟩ := exists_pos_momentFunctional (t := t) (r := r) he (hdegF 0 hdeg0)
    (fun v hv => eval_nodal_ballFacet_nonneg ht hdeg0 hv) (hpos 0 h0 hdeg0)
  have hgen := isGenericConfiguration_momentConfiguration ht he hne
  have hspan := span_momentConfiguration ht he hne
  have hball : IsCombinatorialBall (squeezedBall k (e + 1) M) (2 * k + e) :=
    isCombinatorialBall_squeezedBall hM hst hk ⟨0, h0⟩ (Nat.succ_le_succ (Nat.zero_le e)) hD1 rfl
  have hsphere := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hball hD1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k + 1 + e))) = 2 * k + e + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  refine ⟨coneSection Q (momentConfiguration t L k r e) (range (2 * k + r + (e + 1))),
    isPolytope_coneSection, isSimplicial_coneSection hQ hgen,
    finrank_vectorSpan_coneSection hQ hspan hfin,
    hNumber_boundaryComplex_coneSection hQ hgen hspan (by rw [hfin]; omega) hsphere
      fun σ hσ hσc => ?_⟩
  -- a facet `σ` of the boundary is the facet of a monomial `m` without an element `x`
  obtain ⟨-, ρ, hρ, hσρ⟩ := mem_pseudomanifoldBoundary_iff.mp hσ
  obtain ⟨hridge, hone⟩ := isBoundaryRidge_iff.mp hρ
  obtain ⟨hρB, hρc⟩ := isRidge_iff.mp hridge
  obtain rfl : σ = ρ := eq_of_subset_of_card_le hσρ (by omega)
  obtain ⟨-, m, hmM, hσm⟩ := mem_squeezedBall.mp hρB
  have hm := hk m hmM
  obtain ⟨x, hx, -, hins⟩ := gapSet_eq_erase (e := e + 1) (D := 2 * k + e) hk rfl hρc hmM hσm
  have hxσ : x ∉ σ := (mem_sdiff.mp hx).2
  have hxm : x ∈ ballFacet k (e + 1) m := hins ▸ mem_insert_self x σ
  have hσe : σ = (ballFacet k (e + 1) m).erase x := by rw [hins, erase_insert hxσ]
  have huniq : ∀ n ∈ M, σ ⊆ ballFacet k (e + 1) n → n = m := by
    intro n hn hsub
    obtain ⟨τ, hτ⟩ := Set.encard_eq_one.mp hone
    have key : ∀ n ∈ M, σ ⊆ ballFacet k (e + 1) n → ballFacet k (e + 1) n = τ := fun n hn h => by
      have h1 : ballFacet k (e + 1) n ∈
          (squeezedBall k (e + 1) M).incidentFacets (2 * k + e) σ := by
        rw [incidentFacets_def]
        have h2 := card_ballFacet (e := e + 1) (hk n hn)
        exact ⟨mem_squeezedBall.mpr ⟨card_pos.mp (by omega), n, hn, Subset.rfl⟩, h, h2⟩
      rwa [hτ, Set.mem_singleton_iff] at h1
    exact ballFacet_injOn (hk n hn) hm ((key n hn hsub).trans (key m hmM hσm).symm)
  have hmem : ∀ v, v ∈ ballFacet k (e + 1) m ↔ v < 2 * k + r + (e + 1) ∧ v ∉ gapSet k m :=
    fun v => mem_ballFacet_iff
  have hbig : ∀ v, 2 * k + r ≤ v → v ∉ gapSet k m := fun v hv h => by
    have := mem_range.mp (gapSet_subset hm h)
    omega
  have hxS := ((hmem x).mp hxm).1
  have hσS : σ ⊆ range (2 * k + r + (e + 1)) := by
    rw [hσe]
    exact fun v hv => mem_range.mpr ((hmem v).mp (mem_erase.mp hv).2).1
  have hp := hdegF m hm
  have hLp := hpos m hmM hm
  set p := Lagrange.nodal (ballFacet k 0 m) t with hpdef
  have hp0 : ∀ v < 2 * k + r, 0 ≤ p.eval (t v) := fun v hv => eval_nodal_ballFacet_nonneg ht hm hv
  have hpz : ∀ v < 2 * k + r, (p.eval (t v) = 0 ↔ v ∈ ballFacet k (e + 1) m) := fun v hv => by
    rw [hpdef, eval_nodal_eq_zero_iff ht, hmem, mem_ballFacet_iff]
    exact and_congr_left fun _ => ⟨fun _ => by omega, fun _ => hv⟩
  refine ⟨hσS, ?_⟩
  -- it is enough to find a functional with the right zeros
  suffices h : ∃ (f : ℝ[X]) (c : ℝ), f.natDegree ≤ 2 * k ∧
      ∀ v ∈ range (2 * k + r + (e + 1)),
        0 ≤ momentFunctional k e f c (momentConfiguration t L k r e v) ∧
        (momentFunctional k e f c (momentConfiguration t L k r e v) = 0 ↔ v ∈ σ) by
    obtain ⟨f, c, -, hf⟩ := h
    exact ⟨momentFunctional k e f c, fun v hv => (hf v hv).1,
      ⟨x, mem_range.mpr hxS, fun h => hxσ ((hf x (mem_range.mpr hxS)).2.mp h)⟩,
      fun v hv => (hf v hv).2⟩
  rcases mem_range_cases he (mem_range.mpr hxS) with hx1 | rfl | ⟨rfl, rfl⟩
  · -- a ridge of the cyclic polytope with the additional vertices
    have hx0 : x ∈ ballFacet k 0 m :=
      mem_ballFacet_iff.mpr ⟨hx1, ((hmem x).mp hxm).2⟩
    obtain ⟨f, hf, hLf, hfv⟩ := exists_ridge_polynomial ht hneg hlow hM hst hk hmM hLp hx0
      fun n hn hsub => huniq n hn (by
        rw [hσe]
        intro v hv
        obtain ⟨h1, h2⟩ := mem_erase.mp hv
        obtain ⟨h3, h4⟩ := (hmem v).mp h2
        refine mem_ballFacet_iff.mpr ⟨h3, fun h5 => ?_⟩
        have h6 := mem_range.mp (gapSet_subset (hk n hn) h5)
        exact (mem_ballFacet_iff.mp (hsub (mem_erase.mpr ⟨h1, mem_ballFacet_iff.mpr ⟨h6, h4⟩⟩))).2
          h5)
    refine ⟨f, 0, hf, fun v hv => ?_⟩
    rcases mem_range_cases he hv with h | rfl | ⟨rfl, rfl⟩
    · rw [momentFunctional_configuration_of_lt hf 0 h, hσe]
      refine ⟨(hfv v h).1, (hfv v h).2.trans ?_⟩
      rw [mem_erase, mem_erase, hmem, mem_ballFacet_iff]
      exact and_congr_right fun _ => and_congr_left fun _ => ⟨fun _ => by omega, fun _ => h⟩
    · rw [momentFunctional_configuration_left hf, hLf, mul_zero, add_zero]
      refine ⟨le_rfl, iff_of_true rfl ?_⟩
      rw [hσe]
      exact mem_erase.mpr ⟨by omega, (hmem _).mpr ⟨by omega, hbig _ le_rfl⟩⟩
    · rw [momentFunctional_configuration_right hf, hLf, mul_zero, sub_zero]
      refine ⟨le_rfl, iff_of_true rfl ?_⟩
      rw [hσe]
      exact mem_erase.mpr ⟨by omega, (hmem _).mpr ⟨by omega, hbig _ (Nat.le_succ _)⟩⟩
  · -- the facet without the first additional vertex
    refine ⟨p, L p, hp, fun v hv => ?_⟩
    rcases mem_range_cases he hv with h | rfl | ⟨rfl, rfl⟩
    · rw [momentFunctional_configuration_of_lt hp _ h, hpz v h, hσe, mem_erase]
      exact ⟨hp0 v h, ⟨fun h1 => ⟨by omega, h1⟩, fun h1 => h1.2⟩⟩
    · rw [momentFunctional_configuration_left hp]
      have h1 : 0 < L p + e * L p := by positivity
      exact ⟨h1.le, iff_of_false h1.ne' hxσ⟩
    · rw [momentFunctional_configuration_right hp, Nat.cast_one, one_mul, sub_self]
      refine ⟨le_rfl, iff_of_true rfl ?_⟩
      rw [hσe]
      exact mem_erase.mpr ⟨by omega, (hmem _).mpr ⟨by omega, hbig _ (Nat.le_succ _)⟩⟩
  · -- the facet without the second additional vertex
    refine ⟨p, -L p, hp, fun v hv => ?_⟩
    rcases mem_range_cases he hv with h | rfl | ⟨-, rfl⟩
    · rw [momentFunctional_configuration_of_lt hp _ h, hpz v h, hσe, mem_erase]
      exact ⟨hp0 v h, ⟨fun h1 => ⟨by omega, h1⟩, fun h1 => h1.2⟩⟩
    · rw [momentFunctional_configuration_left hp, Nat.cast_one, one_mul, add_neg_cancel]
      refine ⟨le_rfl, iff_of_true rfl ?_⟩
      rw [hσe]
      exact mem_erase.mpr ⟨by omega, (hmem _).mpr ⟨by omega, hbig _ le_rfl⟩⟩
    · rw [momentFunctional_configuration_right hp, Nat.cast_one, one_mul, sub_neg_eq_add]
      have h1 : 0 < L p + L p := by positivity
      exact ⟨h1.le, iff_of_false h1.ne' hxσ⟩

/-- **The theorem of Billera and Lee** (1981). For every M-sequence `g` and every `d ≥ 1` there is a
simplicial polytope of dimension `d` whose boundary complex has `h_0 = 1` and `h_i - h_{i-1} = g_i`
for `1 ≤ i ≤ d / 2`. -/
theorem exists_isSimplicial_of_isMSequence {g : ℕ → ℕ} (hg : IsMSequence g) {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : Set (EuclideanSpace ℝ (Fin (d + 1))), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = d ∧
      ∀ i, 2 * i ≤ d → gNumber (boundaryComplex P) d i = g i := by
  classical
  obtain ⟨M, hM, hs, h0, hcard⟩ := exists_isCompressed hg
  set k := d / 2 with hk
  obtain ⟨e, he⟩ : ∃ e, 2 * k + e = d := ⟨d - 2 * k, by omega⟩
  have hfin : {m ∈ M | m.degree ≤ k}.Finite := (Finsupp.finite_of_degree_le k).subset fun m h => h.2
  set N := hfin.toFinset with hN
  have hmem : ∀ m, m ∈ N ↔ m ∈ M ∧ m.degree ≤ k := fun m => Set.Finite.mem_toFinset _
  have hlow : IsLowerSet (N : Set (Fin (g 1) →₀ ℕ)) := fun m m' hle h => by
    rw [mem_coe, hmem] at h ⊢
    exact ⟨hM hle h.1, (Finsupp.degree_mono hle).trans h.2⟩
  have hcomp : IsCompressed (N : Set (Fin (g 1) →₀ ℕ)) := fun m hm n hn hlt => by
    rw [mem_coe, hmem] at hm ⊢
    exact ⟨hs m hm.1 n hn hlt, hn.trans_le hm.2⟩
  have hcount : ∀ i, (N.filter fun m => m.degree = i).card = if i ≤ k then g i else 0 := by
    intro i
    split_ifs with hi
    · rw [← hcard i, ← Set.ncard_coe_finset]
      congr 1
      ext m
      rw [mem_coe, mem_filter, hmem]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hi⟩, h.2⟩⟩
    · rw [filter_eq_empty_iff.mpr, card_empty]
      exact fun m hm h => hi (h ▸ ((hmem m).mp hm).2)
  have hdeg : ∀ m ∈ N, m.degree ≤ k := fun m hm => ((hmem m).mp hm).2
  have h0N : 0 ∈ N := (hmem 0).mpr ⟨h0, by rw [map_zero]; exact Nat.zero_le _⟩
  obtain ⟨P, hP, hsimp, hdim, hh⟩ :=
    exists_isSimplicial_hNumber_squeezedBall hlow hcomp hdeg h0N (e := e) (by omega) he hd
  refine ⟨P, hP, hsimp, hdim, fun i hi => ?_⟩
  have hball : IsCombinatorialBall (squeezedBall k (e + 1) N) d :=
    isCombinatorialBall_squeezedBall hlow hcomp.isStronglyStable hdeg ⟨0, h0N⟩
      (Nat.succ_le_succ (Nat.zero_le e)) hd (by omega)
  cases i with
  | zero => rw [gNumber, hNumber_zero, hg.zero, Nat.cast_one]
  | succ i =>
    have h1 := hNumber_squeezedBall hlow hcomp.isStronglyStable hdeg ⟨0, h0N⟩ (e := e + 1)
      (by omega)
    rw [show 2 * k + (e + 1) = d + 1 by omega] at h1
    rw [gNumber, hh, hh, hNumber_boundary_sub hball hd (by omega), h1, h1, hcount, hcount,
      ite_eq_left (by omega), ite_eq_right (by omega), Nat.cast_zero, sub_zero]

end TopComb.SimplicialPolytopes
