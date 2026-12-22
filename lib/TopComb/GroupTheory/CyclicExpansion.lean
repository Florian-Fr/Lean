module

public import TopComb.GroupTheory.AbelianSmith
public import TopComb.GroupTheory.CyclicIndicator

/-!
# Expansion of abelian Borel–Smith functions by cyclic quotients

The coefficient at H counts the dimension contributed by summands with kernel H.
On an abelian p-group the subgroups above H form a chain whenever the quotient
by H is cyclic. In that case the coefficient is just the decrease from H to
its immediate successor, or the value at the whole group if H is the top.
This detects positivity without having to preserve monotonicity at intermediate
steps of the integral expansion.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup TauCeti
open scoped Classical

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The expansion in indicators of the lower sets of subgroups. -/
def expand (w : Subgroup G → ℤ) (K : Subgroup G) : ℤ :=
  ∑ H : Subgroup G, if K ≤ H then w H else 0

theorem expand_add (w v : Subgroup G → ℤ) :
    expand (w + v) = expand w + expand v := by
  funext K
  simp only [expand, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun H _ => by split <;> simp

theorem expand_single (H : Subgroup G) (b : ℤ) (K : Subgroup G) :
    expand (Pi.single H b) K = if K ≤ H then b else 0 := by
  refine (Finset.sum_eq_single H ?_ (by simp)).trans ?_
  · intro L _ hn
    simp [Pi.single_eq_of_ne hn]
  · simp

/-- Integral multiplicities. Only cyclic quotients occur, and a kernel with
quotient of order greater than two contributes an even number of dimensions. -/
theorem exists_expansion (f : Subgroup G → ℤ) (hf : IsBorelSmith f) :
    ∃ w : Subgroup G → ℤ, expand w = f ∧
      (∀ H, w H ≠ 0 → IsCyclic (G ⧸ H)) ∧
      ∀ H, (if H.index ≤ 2 then (1 : ℤ) else 2) ∣ w H := by
  let D (v : Subgroup G → ℤ) : Set (Subgroup G) := {K | ∃ L, v L ≠ 0 ∧ K ≤ L}
  generalize he : (D f).ncard = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hz : f = 0
    · exact ⟨0, by simp [funext_iff, expand, hz], by simp, by simp⟩
    have hs : (Function.support f).Nonempty := by
      obtain ⟨H, hH⟩ := Function.ne_iff.mp hz
      exact ⟨H, hH⟩
    obtain ⟨H, hH, hm⟩ := (Set.toFinite _).exists_maximal hs
    have hmax (K : Subgroup G) (hK : H < K) : f K = 0 :=
      by_contra fun h => hK.not_ge (hm h hK.le)
    obtain ⟨hcyc, hw⟩ := maximal_support hf hH hmax
    let v := expand (Pi.single H (f H))
    have hv : v ∈ functions G := by
      obtain ⟨c, hc⟩ := hw
      obtain ⟨V, hV⟩ := exists_cyclic_indicator H
      have e : v = c • dim ℝ G (SplitK0.of V) := by
        funext K
        simp only [v, expand_single, Pi.smul_apply, hV, smul_eq_mul, hc]
        split <;> simp [mul_comm]
      rw [e]
      exact (functions G).smul_mem c (dim_of_mem V)
    have zero (K : Subgroup G) (hk : ¬ K ≤ H) : (f - v) K = f K := by
      simp [v, expand_single, hk]
    have hsub : D (f - v) ⊆ D f := by
      rintro K ⟨L, hL, hKL⟩
      by_cases h : L ≤ H
      · exact ⟨H, hH, hKL.trans h⟩
      · exact ⟨L, (zero L h) ▸ hL, hKL⟩
    have hlt : D (f - v) ⊂ D f := by
      refine (Set.ssubset_iff_of_subset hsub).mpr ⟨H, ⟨H, hH, le_rfl⟩, ?_⟩
      rintro ⟨K, hk, hK⟩
      rcases hK.eq_or_lt with rfl | hK
      · exact hk (by simp [v, expand_single])
      · exact hk ((zero K hK.not_ge).trans (hmax K hK))
    obtain ⟨w, ew, cw, dw⟩ := ih _ ((Set.ncard_lt_ncard hlt).trans_eq he)
      (f - v) ((functions G).sub_mem hf hv) rfl
    refine ⟨w + Pi.single H (f H), ?_, ?_, ?_⟩
    · rw [expand_add, ew]
      exact sub_add_cancel _ _
    · intro K hk
      by_cases h : K = H
      · subst K
        exact hcyc
      · exact cw K (by simpa [Pi.single_eq_of_ne h] using hk)
    · intro K
      apply dvd_add (dw K)
      by_cases h : K = H
      · subst K
        simpa only [Pi.single_eq_same] using hw
      · simp [Pi.single_eq_of_ne h]

variable {w : Subgroup G → ℤ}

/-- Divisibility of a table is inherited by every coefficient. -/
theorem dvd_coefficients {d : ℤ} (h : ∀ K, d ∣ expand w K) (K : Subgroup G) : d ∣ w K := by
  by_contra hn
  obtain ⟨H, hH, hm⟩ := (Set.toFinite {L | ¬ d ∣ w L}).exists_maximal ⟨K, hn⟩
  have e : expand w H = w H + ∑ L ∈ Finset.univ.erase H, if H ≤ L then w L else 0 := by
    unfold expand
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ H), ite_eq_left le_rfl]
  have he := h H
  rw [e] at he
  have hv : d ∣ ∑ L ∈ Finset.univ.erase H, if H ≤ L then w L else 0 := by
    refine Finset.dvd_sum fun L hL => ?_
    split
    · rename_i hl
      exact by_contra fun hd => (Finset.mem_erase.mp hL).1 (le_antisymm (hm hd hl) hl)
    · exact dvd_zero _
  exact hH ((dvd_add_left hv).mp he)

/-- Uniqueness of the expansion. -/
theorem expand_injective : Function.Injective (expand (G := G)) := by
  intro u v he
  have h : expand (u - v) = 0 := by
    have e := expand_add (u - v) v
    rw [sub_add_cancel, he] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  funext K
  have hz := dvd_coefficients (d := 0) (w := u - v) (by simp [h]) K
  exact sub_eq_zero.mp (zero_dvd_iff.mp hz)

/-- The value at the top is the coefficient at the top. -/
theorem expand_top (w : Subgroup G → ℤ) : expand w ⊤ = w ⊤ := by
  simp [expand]

/-- Read off one coefficient whenever there is a least strict overgroup. -/
theorem expand_sub (w : Subgroup G → ℤ) {H K : Subgroup G} (hlt : H < K)
    (hmin : ∀ L, H < L → K ≤ L) : expand w H - expand w K = w H := by
  unfold expand
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single H]
  · simp [hlt.not_ge]
  · intro L _ hn
    have he : H ≤ L ↔ K ≤ L :=
      ⟨fun h => hmin L (lt_of_le_of_ne h (Ne.symm hn)), hlt.le.trans⟩
    simp [he]
  · simp

variable {p : ℕ} [Fact p.Prime]

/-- Over a cocyclic subgroup in an abelian p-group there is a least strict overgroup. -/
theorem exists_successor (hG : IsPGroup p G) {H : Subgroup G}
    [IsCyclic (G ⧸ H)] (hn : H ≠ ⊤) :
    ∃ K : Subgroup G, H < K ∧ ∀ L, H < L → K ≤ L := by
  obtain ⟨K, hK, hk⟩ := (Set.toFinite (Set.Ioi H)).exists_minimal
    ⟨⊤, lt_top_iff_ne_top.mpr hn⟩
  refine ⟨K, hK, fun L hL => ?_⟩
  let π := QuotientGroup.mk' H
  have hπ : π.ker = H := QuotientGroup.ker_mk' H
  have hQ := hG.to_quotient H
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup (K.map π))
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup (L.map π))
  have ha : (K.map π).comap π = K := comap_map_eq_self (hπ.le.trans (show H < K from hK).le)
  have hb : (L.map π).comap π = L := comap_map_eq_self (hπ.le.trans hL.le)
  rcases le_total i j with h | h
  · have : K.map π ≤ L.map π := IsCyclic.subgroup_le_iff_card_dvd.mpr
      (by rw [hi, hj]; exact Nat.pow_dvd_pow p h)
    exact ha ▸ hb ▸ comap_mono this
  · have : L.map π ≤ K.map π := IsCyclic.subgroup_le_iff_card_dvd.mpr
      (by rw [hi, hj]; exact Nat.pow_dvd_pow p h)
    exact hk hL (ha ▸ hb ▸ comap_mono this)

theorem expansion_nonneg (hG : IsPGroup p G) (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H))
    (hm : IsMonotone (expand w)) (H : Subgroup G) : 0 ≤ w H := by
  by_cases hn : H = ⊤
  · subst H
    rw [← expand_top w]
    exact hm.1 _
  by_cases hz : w H = 0
  · exact hz.ge
  have := hw H hz
  obtain ⟨K, hk, hmin⟩ := exists_successor hG hn
  rw [← expand_sub w hk hmin]
  have h := hm.2 K (H.subgroupOf K) p ((hG.to_subgroup K).to_quotient _)
  rw [map_subgroupOf_eq_of_le hk.le] at h
  exact sub_nonneg.mpr h

end TopComb.BorelSmith
