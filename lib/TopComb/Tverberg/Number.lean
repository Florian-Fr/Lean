module

public import TopComb.Tverberg.NumberBasic
public import TopComb.Tverberg.JoinPower
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Tverberg numbers: upper bounds and growth under joins

The Tverberg number `tverbergNumber r d` is the least dimension `N` for which every
continuous map `Δ_N → ℝ^d` identifies points in `r` pairwise disjoint faces.

The vertex-deletion argument proves the upper bound in Theorem 5.1 of
Blagojević–Frick–Ziegler, arXiv:1510.07984. The join-power construction proves
Lemma 5.2 and the first assertion of Corollary 5.3. All definitions also cover
`r = 0` and `d = 0`; in particular the set defining the infimum is always nonempty.
-/

noncomputable section

open Finset

namespace TopComb

variable {r q d N M k : ℕ}

/-- Deleting at most `q-r` vertices from a simplex with the `q`-fold Tverberg
property leaves the `r`-fold property. Each discarded face uses a distinct deleted vertex. -/
theorem TverbergAt.of_delete_vertices (h : TverbergAt q d M) (hNM : N ≤ M)
    (hcount : M + r ≤ N + q) : TverbergAt r d N := by
  classical
  intro f hf
  have hle : N + 1 ≤ M + 1 := by omega
  let p : (Fin (M + 1) → ℝ) → Fin (N + 1) → ℝ :=
    fun x v => x (Fin.castLE hle v)
  have hp : Continuous p := by fun_prop
  obtain ⟨g, hgc, hgf⟩ := exists_continuous_extension (isClosed_Simplex N) hf
  obtain ⟨σ, _hne, hdisj, y, hy⟩ := h (g ∘ p) (hgc.comp hp).continuousOn
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  let S := lowSet N M
  let good : Finset (Fin q) := univ.filter fun i => σ i ⊆ S
  let bad : Finset (Fin q) := univ.filter fun i => ¬ σ i ⊆ S
  have hbad : #bad ≤ #Sᶜ := by
    calc
      #bad = ∑ _i ∈ bad, 1 := by simp
      _ ≤ ∑ i ∈ bad, #(σ i \ S) := sum_le_sum fun i hi =>
        (sdiff_nonempty.2 (mem_filter.1 hi).2).card_pos
      _ = #(bad.biUnion fun i => σ i \ S) := by
        rw [card_biUnion]
        intro i _ j _ hij
        exact (hdisj i j hij).mono sdiff_subset sdiff_subset
      _ ≤ #Sᶜ := card_le_card fun v hv => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.1 hv
        exact mem_compl.2 (mem_sdiff.1 hi).2
  have hcompl : #Sᶜ = M - N := by
    rw [card_compl, show S = univ.map (Fin.castLEEmb hle) from lowSet_eq_map hle,
      card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hsplit : #good + #bad = q := by
    simpa only [good, bad, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun i => σ i ⊆ S)
  have hgood : r ≤ #good := by omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin r) (by simpa using hgood)
  have heS : ∀ i, σ (e i) ⊆ S := fun i =>
    (mem_filter.1 (he ⟨i, rfl⟩)).2
  have hpS : ∀ i, p (x (e i)) ∈ Simplex N := by
    intro i
    refine ⟨fun v => (hx (e i)).1.1 _, ?_⟩
    change ∑ v : Fin (N + 1), x (e i) (Fin.castLE hle v) = 1
    rw [sum_castLE_eq_sum_lowSet hle]
    have hz : ∑ w ∈ Sᶜ, x (e i) w = 0 := sum_eq_zero fun w hw => by
      by_contra hne
      exact mem_compl.1 hw (heS i ((hx (e i)).2 (mem_supp.2 hne)))
    have hs := sum_add_sum_compl S (x (e i))
    rw [hz, add_zero, (hx (e i)).1.2] at hs
    exact hs
  refine ⟨fun i => supp (p (x (e i))),
    fun i => supp_nonempty_of_mem_Simplex (hpS i), ?_, y, ?_⟩
  · intro i j hij
    refine disjoint_left.2 fun v hvi hvj => disjoint_left.1
      (hdisj (e i) (e j) (fun h => hij (e.injective h)))
        ((hx (e i)).2 (show Fin.castLE hle v ∈ supp (x (e i)) from
          mem_supp.2 (show p (x (e i)) v ≠ 0 from mem_supp.1 hvi)))
        ((hx (e j)).2 (show Fin.castLE hle v ∈ supp (x (e j)) from
          mem_supp.2 (show p (x (e j)) v ≠ 0 from mem_supp.1 hvj)))
  · intro i
    refine ⟨p (x (e i)), mem_face_supp (hpS i), ?_⟩
    rw [← hgf (hpS i)]
    exact hxy (e i)

/-- **Theorem 5.1**: a prime power `q ≥ r` gives the bound
`N_r(d) ≤ (q-1)d + r-1`. The proof also works for `r = 1` and `d = 0`. -/
theorem tverbergAt_of_le_isPrimePow (hr : 1 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q) :
    TverbergAt r d ((q - 1) * d + r - 1) := by
  have hq1 := hq.two_le
  refine (tverbergAt_of_isPrimePow hq (d := d) le_rfl).of_delete_vertices ?_ ?_
  · simp only [Nat.mul_add, Nat.mul_one]
    omega
  · simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- The defining set of Tverberg numbers is nonempty in every dimension. -/
theorem exists_tverbergAt (r d : ℕ) : ∃ N, TverbergAt r d N := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0, tverbergAt_zero d 0⟩
  · obtain ⟨q, hrq, hq⟩ := Nat.exists_infinite_primes r
    exact ⟨(q - 1) * d + r - 1, tverbergAt_of_le_isPrimePow (by omega) hq.isPrimePow hrq⟩

/-- `N_r(d)`, the least simplex dimension with the `r`-fold Tverberg property. -/
def tverbergNumber (r d : ℕ) : ℕ := sInf {N | TverbergAt r d N}

/-- The least dimension really has the Tverberg property. -/
theorem tverbergAt_tverbergNumber (r d : ℕ) : TverbergAt r d (tverbergNumber r d) :=
  Nat.sInf_mem (s := {N | TverbergAt r d N}) (exists_tverbergAt r d)

/-- The Tverberg property holds exactly at and above the Tverberg number. -/
theorem tverbergNumber_le_iff : tverbergNumber r d ≤ N ↔ TverbergAt r d N :=
  ⟨fun h => (tverbergAt_tverbergNumber r d).mono h, fun h => Nat.sInf_le h⟩

/-- The numerical form of Theorem 5.1. -/
theorem tverbergNumber_le_of_le_isPrimePow (hr : 1 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q) :
    tverbergNumber r d ≤ (q - 1) * d + r - 1 :=
  tverbergNumber_le_iff.2 (tverbergAt_of_le_isPrimePow hr hq hrq)

/-- **Lemma 5.2**: Tverberg at the dimensions of a join power implies Tverberg
at the original dimensions. No lower bound on `N` is needed. -/
theorem tverbergAt_of_joinPower (hk : 1 ≤ k)
    (h : TverbergAt r (k * (d + 1) - 1) (k * (N + 1) - 1)) : TverbergAt r d N := by
  rw [tverbergAt_iff_not_exists_isAlmostEmb] at h ⊢
  rintro ⟨f, hf⟩
  exact h (exists_isAlmostEmb_joinPower hf hk)

/-- **Corollary 5.3, first assertion**: Tverberg numbers grow at least
multiplicatively under the join-power change of dimension. -/
theorem mul_tverbergNumber_le (hk : 1 ≤ k) :
    k * tverbergNumber r d ≤ tverbergNumber r (k * (d + 1) - 1) := by
  by_cases hz : tverbergNumber r d = 0
  · simp [hz]
  have hpred : tverbergNumber r d - 1 + 1 = tverbergNumber r d := by omega
  by_contra hlt
  have hle : tverbergNumber r (k * (d + 1) - 1) ≤
      k * (tverbergNumber r d - 1 + 1) - 1 := by
    rw [hpred]
    omega
  have ht := tverbergAt_of_joinPower hk (tverbergNumber_le_iff.1 hle)
  have hmin := tverbergNumber_le_iff.2 ht
  omega

end TopComb
