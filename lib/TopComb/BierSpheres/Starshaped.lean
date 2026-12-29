module

public import TopComb.Simplicial.BierBistellar
public import TopComb.BierSpheres.PolytopalSpheres

/-!
# Starshaped realizations of Bier spheres

A simplicial sphere of dimension `n - 1` is **starshaped** if there are vectors in `ℝ ^ n` for its
vertices such that the cones spanned by the vectors of the faces form a complete simplicial fan:
every nonzero vector is in a unique way a combination with positive coefficients of the vectors of
a face. Then the simplices on these vectors form a sphere that every ray from `0` meets exactly once
(`TopComb.IsStarshaped.existsUnique_smul_mem`).

For the Bier sphere of a complex `K` with ground set `α` one can use the images of the vectors `eᵢ`
and `-eᵢ` in the quotient of `ℝ ^ α` by the constant vectors. For a vector `z` in `ℝ ^ α` there is
exactly one number `t` such that `{i | t < z i}` is a face of `K` and `{i | t ≤ z i}` is not, and
the representation of `z` is given by the positive and negative parts of `z - t`.

## Main results

* `TopComb.IsStarshaped`: the definition.
* `TopComb.Bier.isStarshaped_bierPre`: **Bier spheres are starshaped.**

## References

* F. D. Jevtić, M. Timotijević, R. T. Živaljević, *Polytopal Bier spheres and
  Kantorovich–Rubinstein polytopes of weighted cycles*, arXiv:1812.00397.
* A. Ferents, I. Limonchenko, *An explicit example of a nonpolytopal Bier sphere*,
  arXiv:2612.02875, Theorem 2.3.
-/

@[expose] public section

open Finset Module

namespace TopComb

variable {V : Type*} [Fintype V]

open Classical in
/-- The simplicial complex `K` is **starshaped** in dimension `n` if there are vectors `v i` in
`ℝ ^ n` for its vertices such that every vector `z ≠ 0` has exactly one representation
`z = ∑ c i • v i` with nonnegative coefficients whose support is a face of `K`. -/
def IsStarshaped (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  ∃ v : V → Fin n → ℝ, ∀ z : Fin n → ℝ, z ≠ 0 →
    ∃! c : V → ℝ, (∀ i, 0 ≤ c i) ∧ (univ.filter fun i => c i ≠ 0) ∈ K ∧ ∑ i, c i • v i = z

open Classical in
/-- In a starshaped realization every ray from `0` contains exactly one point of the union of the
simplices on the vectors of the faces, and this point has only one representation. -/
theorem IsStarshaped.existsUnique_smul_mem {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (h : IsStarshaped K n) : ∃ v : V → Fin n → ℝ, ∀ z : Fin n → ℝ, z ≠ 0 →
      ∃! p : ℝ × (V → ℝ), 0 < p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        (univ.filter fun i => p.2 i ≠ 0) ∈ K ∧ ∑ i, p.2 i • v i = p.1 • z := by
  obtain ⟨v, hv⟩ := h
  have hsupp : ∀ {t : ℝ}, t ≠ 0 → ∀ c : V → ℝ,
      (univ.filter fun i => (t • c) i ≠ 0) = univ.filter fun i => c i ≠ 0 := fun ht c =>
    filter_congr fun i _ => by rw [Pi.smul_apply, smul_ne_zero_iff, and_iff_right ht]
  refine ⟨v, fun z hz => ?_⟩
  obtain ⟨c, ⟨h₀, hK, hs⟩, hu⟩ := hv z hz
  have hpos : 0 < ∑ i, c i := by
    obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hK).1
    have hi := (mem_filter.mp hi).2
    exact sum_pos' (fun i _ => h₀ i) ⟨i, mem_univ i, (h₀ i).lt_of_ne' hi⟩
  set s := ∑ i, c i with hsdef
  refine ⟨(s⁻¹, s⁻¹ • c), ⟨inv_pos.mpr hpos, fun i => mul_nonneg (inv_pos.mpr hpos).le (h₀ i), ?_,
    ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  · rwa [hsupp (inv_pos.mpr hpos).ne']
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, hs]
  · rintro ⟨t, d⟩ ⟨ht, hd, hd1, hdK, hds⟩
    have h₁ := hu (t⁻¹ • d) ⟨fun i => mul_nonneg (inv_pos.mpr ht).le (hd i), by
      rwa [hsupp (inv_pos.mpr ht).ne'], by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum]
      rw [hds, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
    have h₂ : s = t⁻¹ := by
      rw [hsdef, ← h₁]
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [hd1, mul_one]
    refine Prod.ext ?_ ?_
    · rw [h₂, inv_inv]
    · rw [h₂, inv_inv, ← h₁, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- The vectors can be given in any space of dimension `n`. -/
theorem IsStarshaped.of_finrank_eq {K : PreAbstractSimplicialComplex V} {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : finrank ℝ E = n) (v : V → E)
    (h : ∀ z : E, z ≠ 0 → ∃! c : V → ℝ, (∀ i, 0 ≤ c i) ∧
      (∃ σ ∈ K, ∀ i, i ∈ σ ↔ c i ≠ 0) ∧ ∑ i, c i • v i = z) : IsStarshaped K n := by
  classical
  let φ : E ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hn])
  refine ⟨φ ∘ v, fun z hz => ?_⟩
  have key : ∀ c : V → ℝ, ((∀ i, 0 ≤ c i) ∧ (univ.filter fun i => c i ≠ 0) ∈ K ∧
      ∑ i, c i • (φ ∘ v) i = z) ↔ (∀ i, 0 ≤ c i) ∧ (∃ σ ∈ K, ∀ i, i ∈ σ ↔ c i ≠ 0) ∧
        ∑ i, c i • v i = φ.symm z := fun c => by
    refine and_congr_right fun _ => and_congr ⟨fun h => ⟨_, h, by simp⟩, ?_⟩ ?_
    · rintro ⟨σ, hσ, h⟩
      convert hσ
      ext i
      simp [h]
    · rw [LinearEquiv.eq_symm_apply, map_sum]
      simp
  obtain ⟨c, hc, hu⟩ := h (φ.symm z) (by simpa using hz)
  exact ⟨c, (key c).mpr hc, fun d hd => hu d ((key d).mp hd)⟩

namespace Bier

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- For every function `z` there is a number `t` such that `{i | t < z i}` is a face of `K` and
`{i | t ≤ z i}` is not. -/
theorem exists_threshold {K : Set (Finset α)} (hemp : ∅ ∈ K) (hu : univ ∉ K) (z : α → ℝ) :
    ∃ t : ℝ, (univ.filter fun i => t < z i) ∈ K ∧ (univ.filter fun i => t ≤ z i) ∉ K := by
  classical
  have hne : (univ : Finset α).Nonempty := nonempty_iff_ne_empty.mpr fun h => hu (h ▸ hemp)
  let A : Finset ℝ := (univ.image z).filter fun s => (univ.filter fun i => s ≤ z i) ∉ K
  have hA : A.Nonempty := by
    obtain ⟨i, -, hi⟩ := exists_min_image univ z hne
    refine ⟨z i, mem_filter.mpr ⟨mem_image_of_mem z (mem_univ i), ?_⟩⟩
    rwa [filter_true_of_mem fun j _ => hi j (mem_univ j)]
  obtain ⟨t, ht, hmax⟩ := exists_max_image A id hA
  refine ⟨t, ?_, (mem_filter.mp ht).2⟩
  rcases (univ.filter fun i => t < z i).eq_empty_or_nonempty with h | h
  · rwa [h]
  · obtain ⟨i, hi, himin⟩ := exists_min_image _ z h
    have hi' := (mem_filter.mp hi).2
    have : (univ.filter fun j => t < z j) = univ.filter fun j => z i ≤ z j := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hj => himin j (mem_filter.mpr ⟨mem_univ j, hj⟩), fun hj => hi'.trans_le hj⟩
    rw [this]
    by_contra hcon
    exact absurd (hmax (z i) (mem_filter.mpr ⟨mem_image_of_mem z (mem_univ i), hcon⟩))
      (not_le.mpr hi')

/-- **Bier spheres are starshaped** (F. D. Jevtić, M. Timotijević and R. T. Živaljević). For a
simplicial complex `K` on the finite set `α` that is not the full simplex, the Bier sphere has a
starshaped realization in dimension `|α| - 1`. -/
theorem isStarshaped_bierPre {K : Set (Finset α)} (hK : IsLowerSet K) (hemp : ∅ ∈ K)
    (hu : univ ∉ K) : IsStarshaped (bierPre K hK) (Fintype.card α - 1) := by
  classical
  have hα : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hu (by rwa [univ_eq_empty])
  let S : Submodule ℝ (α → ℝ) := Submodule.span ℝ {fun _ => 1}
  have hmemS : ∀ x : α → ℝ, x ∈ S ↔ ∃ t : ℝ, ∀ i, x i = t := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, h⟩ => ⟨t, fun i => by simp [← h]⟩,
      fun ⟨t, h⟩ => ⟨t, funext fun i => by simp [h]⟩⟩
  have hS : finrank ℝ S = 1 := finrank_span_singleton fun h => by
    simpa using congrFun h hα.some
  have hq := S.finrank_quotient_add_finrank
  rw [hS, finrank_fintype_fun_eq_card] at hq
  let v : α ⊕ α → (α → ℝ) ⧸ S := fun x =>
    S.mkQ (x.elim (fun i => Pi.single i 1) fun i => -Pi.single i 1)
  have hsum : ∀ c : α ⊕ α → ℝ, ∑ x, c x • v x = S.mkQ fun i => c (.inl i) - c (.inr i) :=
      fun c => by
    simp only [v, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Fintype.sum_sum_type, Pi.single_apply, sub_eq_add_neg]
  refine .of_finrank_eq (by omega) v fun q hq0 => ?_
  obtain ⟨z, rfl⟩ := S.mkQ_surjective q
  obtain ⟨t, ht, ht'⟩ := exists_threshold hemp hu z
  refine ⟨Sum.elim (fun i => max (z i - t) 0) fun i => max (t - z i) 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i) <;> exact le_max_right _ _
  · refine ⟨(univ.filter fun i => t < z i).disjSum (univ.filter fun i => z i < t),
      mem_bierPre.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · by_contra hne
      rw [not_nonempty_iff_eq_empty, disjSum_eq_empty, filter_eq_empty_iff, filter_eq_empty_iff]
        at hne
      refine hq0 ((Submodule.Quotient.mk_eq_zero S).mpr ((hmemS z).mpr ⟨t, fun i => ?_⟩))
      exact le_antisymm (not_lt.mp (hne.1 (mem_univ i))) (not_lt.mp (hne.2 (mem_univ i)))
    · rwa [toLeft_disjSum]
    · rw [toRight_disjSum, compl_filter]
      simpa only [not_lt] using ht'
    · rw [toLeft_disjSum, toRight_disjSum]
      exact disjoint_filter.mpr fun i _ h h' => h.asymm h'
    · rintro (i | i) <;> simp
  · rw [hsum]
    refine (Submodule.Quotient.eq S).mpr ((hmemS _).mpr ⟨-t, fun i => ?_⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
    rcases le_total (z i) t with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  · rintro c ⟨h₀, ⟨σ, hσ, hσc⟩, hc⟩
    obtain ⟨-, hL, hR, hd⟩ := mem_bierPre.mp hσ
    rw [hsum] at hc
    obtain ⟨s, hs⟩ := (hmemS _).mp ((Submodule.Quotient.eq S).mp hc)
    simp only [Pi.sub_apply] at hs
    -- one of the two coefficients is zero
    have hz : ∀ i, c (.inl i) = 0 ∨ c (.inr i) = 0 := fun i => by
      by_contra h
      obtain ⟨h₁, h₂⟩ := not_or.mp h
      exact disjoint_left.mp hd (mem_toLeft.mpr ((hσc _).mpr h₁)) (mem_toRight.mpr ((hσc _).mpr h₂))
    have hl : ∀ i, c (.inl i) = max (z i + s) 0 := fun i => by
      rcases hz i with h | h
      · have := hs i
        rw [h, max_eq_right]
        linarith [h₀ (.inr i)]
      · have := hs i
        rw [max_eq_left] <;> linarith [h₀ (.inl i)]
    have hr : ∀ i, c (.inr i) = max (-(z i + s)) 0 := fun i => by
      rcases hz i with h | h
      · have := hs i
        rw [max_eq_left] <;> linarith [h₀ (.inr i)]
      · have := hs i
        rw [h, max_eq_right]
        linarith [h₀ (.inl i)]
    have hL' : (univ.filter fun i => -s < z i) ∈ K := by
      convert hL
      ext i
      rw [mem_toLeft, hσc, hl]
      simp only [mem_filter, mem_univ, true_and, ne_eq, max_eq_right_iff, not_le]
      constructor <;> intro h <;> linarith
    have hR' : (univ.filter fun i => -s ≤ z i) ∉ K := by
      convert hR
      ext i
      rw [mem_compl, mem_toRight, hσc, hr]
      simp only [mem_filter, mem_univ, true_and, ne_eq, max_eq_right_iff, not_not]
      constructor <;> intro h <;> linarith
    -- the threshold is unique
    have hst : -s = t := by
      rcases lt_trichotomy (-s) t with h | h | h
      · exact (ht' (hK (fun i hi => mem_filter.mpr ⟨mem_univ i,
          h.trans_le (mem_filter.mp hi).2⟩) hL')).elim
      · exact h
      · exact (hR' (hK (fun i hi => mem_filter.mpr ⟨mem_univ i,
          h.trans_le (mem_filter.mp hi).2⟩) ht)).elim
    obtain rfl : s = -t := by linarith
    ext (i | i)
    · rw [hl, Sum.elim_inl, ← sub_eq_add_neg]
    · rw [hr, Sum.elim_inr, neg_add, neg_neg, neg_add_eq_sub]

end Bier

end TopComb
