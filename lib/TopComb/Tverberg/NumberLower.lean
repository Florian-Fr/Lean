module

public import TopComb.Tverberg.Number
public import TopComb.Tverberg.Constraints.ColorMass

@[expose] public section

/-!
# The affine lower bound for the Tverberg number

Place at most `r - 1` domain vertices at each of the `d + 1` vertices of a
target simplex. If `r` pairwise disjoint faces had a common image, one
positive barycentric coordinate of that image would require `r` distinct
vertices in a color class of size at most `r - 1`. This gives the sharp
lower bound without any general-position argument.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

/-- The affine map determined by a coloring is an almost embedding when
every color class has fewer than `r` vertices. One color coordinate is
omitted since the coordinates sum to one. -/
theorem isAlmostEmb_colorMass (hr : 0 < r)
    (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ t, (univ.filter fun v => col v = t).card < r) :
    IsAlmostEmb r (fun x (j : Fin d) => colorMass col x j.succ) := by
  have hcont : Continuous (fun (x : Fin (N + 1) → ℝ) (j : Fin d) =>
      colorMass col x j.succ) :=
    continuous_pi fun j => continuous_colorMass col j.succ
  refine ⟨hcont.continuousOn, ?_⟩
  rintro σ _ hdisj ⟨y, hy⟩
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  have heq : ∀ i j t, colorMass col (x i) t = colorMass col (x j) t := by
    apply equal_colorMass_of_tail col x (fun i => (hx i).1)
    intro i j t
    exact (congrFun (hxy i) t).trans (congrFun (hxy j) t).symm
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (hx i₀).1
  have hvpos : 0 < x i₀ v :=
    lt_of_le_of_ne ((hx i₀).1.1 v) (Ne.symm (mem_supp.mp hv))
  have hpos : 0 < colorMass col (x i₀) (col v) :=
    sum_pos' (fun u _ => (hx i₀).1.1 u)
      ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩, hvpos⟩
  let S : Fin r → Finset (Fin (N + 1)) :=
    fun i => (supp (x i)).filter fun u => col u = col v
  have hSne (i : Fin r) : (S i).Nonempty := by
    have hpi : 0 < colorMass col (x i) (col v) := by rw [heq i i₀]; exact hpos
    obtain ⟨u, hu, hup⟩ := (sum_pos_iff_of_nonneg (fun u _ => (hx i).1.1 u)).mp hpi
    exact ⟨u, mem_filter.mpr
      ⟨mem_supp.mpr (ne_of_gt hup), (mem_filter.mp hu).2⟩⟩
  have hSdisj (i j : Fin r) (hij : i ≠ j) : Disjoint (S i) (S j) :=
    (hdisj i j hij).mono ((filter_subset _ _).trans (hx i).2)
      ((filter_subset _ _).trans (hx j).2)
  have hcards : ∑ i, (S i).card ≤ (univ.filter fun u => col u = col v).card := by
    rw [← card_biUnion (fun i _ j _ hij => hSdisj i j hij)]
    apply card_le_card
    intro u hu
    obtain ⟨i, _, hu⟩ := mem_biUnion.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  have hcount : r ≤ ∑ i, (S i).card := by
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => (hSne i).card_pos)
  exact (hcol (col v)).not_ge (hcount.trans hcards)

/-- A simplex with at most `(r - 1)(d + 1)` vertices admits an almost
`r`-embedding into `ℝ^d`, obtained by repeating the target simplex vertices.
This is an affine map. -/
theorem exists_isAlmostEmb_of_small_simplex (hN : N + 1 ≤ (r - 1) * (d + 1)) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r f := by
  have hr : 0 < r := by
    by_contra hr
    have : r = 0 := by omega
    simp [this] at hN
  let e : Fin (N + 1) ↪ Fin (d + 1) × Fin (r - 1) :=
    (Fin.castLEEmb (by simpa [mul_comm] using hN)).trans finProdFinEquiv.symm.toEmbedding
  let col : Fin (N + 1) → Fin (d + 1) := fun v => (e v).1
  have hcol (t : Fin (d + 1)) : (univ.filter fun v => col v = t).card < r := by
    have hle : (univ.filter fun v => col v = t).card ≤ r - 1 := by
      calc
        _ ≤ (univ : Finset (Fin (r - 1))).card :=
          card_le_card_of_injOn (fun v => (e v).2) (fun _ _ => mem_univ _)
            (fun a ha b hb hab => e.injective
              (Prod.ext (((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm) hab))
        _ = r - 1 := by simp
    omega
  exact ⟨_, isAlmostEmb_colorMass hr col hcol⟩

/-- Topological Tverberg fails below the usual affine threshold. -/
theorem not_tverbergAt_of_lt (hN : N < (r - 1) * (d + 1)) :
    ¬ TverbergAt r d N := by
  intro h
  exact tverbergAt_iff_not_exists_isAlmostEmb.mp h
    (exists_isAlmostEmb_of_small_simplex hN)

/-- The Tverberg number is at least the affine threshold, for all `r,d`. -/
theorem tverbergNumber_ge_affine (r d : ℕ) : (r - 1) * (d + 1) ≤ tverbergNumber r d := by
  by_contra h
  exact not_tverbergAt_of_lt (r := r) (d := d) (N := tverbergNumber r d)
    (by omega) (tverbergAt_tverbergNumber r d)

/-- For prime powers the topological and affine Tverberg numbers coincide. -/
theorem tverbergNumber_eq_of_isPrimePow (hpp : IsPrimePow r) (d : ℕ) :
    tverbergNumber r d = (r - 1) * (d + 1) := by
  apply le_antisymm
  · exact tverbergNumber_le_iff.mpr (tverbergAt_of_isPrimePow hpp le_rfl)
  · exact tverbergNumber_ge_affine r d

end TopComb
