module

public import ColorfulKomiya.BalancedCoalitions

@[expose] public section

/-!
# Dual coverings of a simplex

Ichiishi, *Alternative version of Shapley's theorem on closed coverings of
a simplex* (1988), p. 760. Complementing coalitions reduces the proof to the
closed KKMS theorem, except when the grand coalition meets the simplex. The bound on the
number of coalitions and the positivity of the weights come from that theorem.
-/

noncomputable section

open Set Finset

namespace ColorfulKomiya

variable {k : ℕ}

/-- On the face indexed by S the covering coalitions contain its complement. -/
def IsDualKKMSCover (A : Finset (Fin (k + 1)) → Set (SE k)) : Prop :=
  ∀ S, S.Nonempty → ∀ x ∈ faceOf S, ∃ T, T.Nonempty ∧ Sᶜ ⊆ T ∧ x ∈ A T

/-- Ichiishi's alternative KKMS theorem with positive weights. -/
theorem dual_closed_kkms_balanced_subfamily (A : Finset (Fin (k + 1)) → Set (SE k))
    (hc : ∀ T, T.Nonempty → IsClosed (A T)) (hcov : IsDualKKMSCover A) :
    ∃ (C : Finset (Finset (Fin (k + 1)))) (w : Finset (Fin (k + 1)) → ℝ) (x : SE k),
      C.Nonempty ∧ C.card ≤ k + 1 ∧ x ∈ simplexP k ∧
      (∀ T ∈ C, T.Nonempty ∧ 0 < w T ∧ x ∈ A T) ∧
      ∀ j : Fin (k + 1), ∑ T ∈ C with j ∈ T, w T = 1 := by
  classical
  by_cases hg : ∃ x ∈ simplexP k, x ∈ A Finset.univ
  · obtain ⟨x, hx, ha⟩ := hg
    refine ⟨{Finset.univ}, fun _ => 1, x, Finset.singleton_nonempty _, by simp, hx, ?_, ?_⟩
    · intro T hT
      obtain rfl := Finset.mem_singleton.mp hT
      exact ⟨Finset.univ_nonempty, one_pos, ha⟩
    · intro j
      rw [sum_filter, sum_singleton, ite_eq_left (Finset.mem_univ _)]
  let B (U : Finset (Fin (k + 1))) := if Uᶜ.Nonempty then A Uᶜ else ∅
  have hB (T : Finset (Fin (k + 1))) (_ : T.Nonempty) : IsClosed (B T) := by
    unfold B
    split_ifs with h
    exacts [hc _ h, isClosed_empty]
  have hb : IsKKMSCover B := by
    intro S hS x hx
    obtain ⟨T, ht, hsub, ha⟩ := hcov S hS x hx
    have hne : Tᶜ.Nonempty := by
      by_contra h
      have he : T = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        by_contra hi
        exact h ⟨i, Finset.mem_compl.mpr hi⟩
      exact hg ⟨x, hx.1, he ▸ ha⟩
    refine ⟨Tᶜ, hne, ?_, by simpa [B, ht] using ha⟩
    intro i hi
    by_contra hn
    exact (Finset.mem_compl.mp hi) (hsub (Finset.mem_compl.mpr hn))
  obtain ⟨C, w, x, hn, hcard, hx, hw, hsum⟩ := closed_kkms_balanced_subfamily B hB hb
  have hproper (U) (hu : U ∈ C) : Uᶜ.Nonempty ∧ x ∈ A Uᶜ := by
    have h := (hw U hu).2.2
    unfold B at h
    split_ifs at h with hne
    · exact ⟨hne, h⟩
    · exact False.elim h
  let b := (∑ U ∈ C, w U) - 1
  have hload (j : Fin (k + 1)) : ∑ U ∈ C with j ∉ U, w U = b := by
    have h := sum_filter_add_sum_filter_not C (fun U => j ∈ U) w
    rw [hsum] at h
    unfold b
    linarith
  have hpos : 0 < b := by
    obtain ⟨U, hu⟩ := hn
    obtain ⟨j, hj⟩ := (hproper U hu).1
    rw [← hload j]
    exact sum_pos (fun T hT => (hw T (mem_filter.mp hT).1).2.1)
      ⟨U, mem_filter.mpr ⟨hu, Finset.mem_compl.mp hj⟩⟩
  refine ⟨C.image compl, fun T => w Tᶜ / b, x, hn.image _, card_image_le.trans hcard, hx, ?_, ?_⟩
  · intro T hT
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨(hproper U hu).1, ?_, (hproper U hu).2⟩
    simp only [compl_compl]
    exact div_pos (hw U hu).2.1 hpos
  · intro j
    rw [sum_filter, sum_image compl_injective.injOn]
    simp only [Finset.mem_compl, compl_compl]
    rw [← sum_filter, ← sum_div, hload, div_self hpos.ne']

/-- Rescale the weights by relative cardinalities to pass to barycenters. -/
theorem bary_mem_convexHull_of_unit_loads (C : Finset (Finset (Fin (k + 1))))
    (w : Finset (Fin (k + 1)) → ℝ) (hw : ∀ T ∈ C, T.Nonempty ∧ 0 < w T)
    (hload : ∀ j : Fin (k + 1), ∑ T ∈ C with j ∈ T, w T = 1) :
    bary Finset.univ ∈ convexHull ℝ (bary '' (C : Set (Finset (Fin (k + 1))))) := by
  let a (T : Finset (Fin (k + 1))) := w T * T.card / (k + 1 : ℝ)
  have ha (T) (hT : T ∈ C) : 0 ≤ a T :=
    div_nonneg (mul_nonneg (hw T hT).2.le (by positivity)) (by positivity)
  have ha1 : ∑ T ∈ C, a T = 1 := by
    unfold a
    rw [← sum_div, div_eq_iff (by positivity)]
    calc
      _ = ∑ T ∈ C, ∑ j : Fin (k + 1), if j ∈ T then w T else 0 := by
        apply sum_congr rfl
        intro T _
        rw [sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter, hload]
        simp
  have he : ∑ T ∈ C, a T • bary T = bary Finset.univ := by
    apply coords_injective
    rw [coords_sum]
    funext j
    simp only [Finset.sum_apply, coords_smul, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ T ∈ C, if j ∈ T then w T / (k + 1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro T hT
        have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr (hw T hT).1
        simp only [coords, bary, WithLp.ofLp_toLp, faceBarycenter, a]
        split_ifs
        · field_simp
        · ring
      _ = _ := by
        rw [← sum_filter, ← sum_div, hload]
        simp [coords, bary, faceBarycenter]
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem ha ha1
    fun T hT => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hT)

/-- Ichiishi's theorem in the barycentric formulation. -/
theorem ichiishi_dual_kkms (A : Finset (Fin (k + 1)) → Set (SE k))
    (hc : ∀ T, T.Nonempty → IsClosed (A T)) (hcov : IsDualKKMSCover A) :
    ∃ (C : Finset (Finset (Fin (k + 1)))) (x : SE k), C.Nonempty ∧ C.card ≤ k + 1 ∧
      x ∈ simplexP k ∧ (∀ T ∈ C, T.Nonempty ∧ x ∈ A T) ∧
      bary Finset.univ ∈ convexHull ℝ (bary '' (C : Set (Finset (Fin (k + 1))))) := by
  obtain ⟨C, w, x, hn, hcard, hx, hw, hload⟩ := dual_closed_kkms_balanced_subfamily A hc hcov
  exact ⟨C, x, hn, hcard, hx, fun T hT => ⟨(hw T hT).1, (hw T hT).2.2⟩,
    bary_mem_convexHull_of_unit_loads C w (fun T hT => ⟨(hw T hT).1, (hw T hT).2.1⟩) hload⟩

end ColorfulKomiya
