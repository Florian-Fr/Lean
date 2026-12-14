module

public import TopComb.Basic.Rep
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Fixed points of `p`-subgroups of `𝔖_r` on `S(W_r^{⊕D})` (Özaydin, Lemma 2.1)

If `r ≥ 2` is not a prime power, every subgroup `H ≤ 𝔖_r` of prime-power order fixes a point of
the sphere `S(W_r^{⊕D})`, `D ≥ 1` (M. Özaydin, *Equivariant maps for the symmetric group*, 1987,
Lemma 2.1; cited in the proof of Corollary 3 of arXiv:1502.00947).

Proof. The orbits of a `p`-group on `{1, …, r}` have `p`-power sizes, so the orbit `O` of a point is
not all of `{1, …, r}`. The tuple with first coordinate `r − |O|` on `O` and `−|O|` off `O` (other
coordinates `0`) lies in `W_r^{⊕D}`, is nonzero, and is fixed by `H`; normalize it.
-/

noncomputable section

open Finset

namespace TopComb

/-- **Özaydin's Lemma 2.1.** If `r ≥ 2` is not a prime power and `D ≥ 1`, every `p`-subgroup
`H ≤ 𝔖_r` fixes a point of `S(W_r^{⊕D})`. -/
theorem exists_fixed_mem_SW_of_isPGroup {r D p : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) (hD : 1 ≤ D) (H : Subgroup (Equiv.Perm (Fin r)))
    (hH : IsPGroup p H) : ∃ y ∈ SW r D, ∀ π ∈ H, tupAct π y = y := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let O : Finset (Fin r) := univ.filter fun i => i ∈ MulAction.orbit H i₀
  have hmem : ∀ π ∈ H, ∀ i, π.symm i ∈ O ↔ i ∈ O := by
    intro π hπ i
    have h : π.symm i = (⟨π, hπ⟩⁻¹ : H) • i := rfl
    simp only [O, mem_filter, mem_univ, true_and, h]
    refine ⟨fun h' => ?_, fun h' => MulAction.mem_orbit_of_mem_orbit _ h'⟩
    simpa using MulAction.mem_orbit_of_mem_orbit (⟨π, hπ⟩ : H) h'
  -- The orbit of `i₀` has `p`-power size, so it is not everything.
  have hO : #O < r := by
    have hle : #O ≤ r := by simpa using card_le_univ O
    refine lt_of_le_of_ne hle fun heq => hnpp ?_
    obtain ⟨n, hn⟩ := hH.card_orbit i₀
    have hcard : Nat.card (MulAction.orbit H i₀) = #O := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      congr 1
      ext i
      simp [O]
    rw [hcard, heq] at hn
    rcases n with _ | n
    · simp at hn
      omega
    · exact hn ▸ (Fact.out : p.Prime).isPrimePow.pow (by omega)
  have hO0 : 0 < #O := card_pos.2 ⟨i₀, by simp [O, MulAction.mem_orbit_self]⟩
  let c : Fin r → ℝ := fun i => if i ∈ O then (r : ℝ) - #O else -(#O : ℝ)
  let y : Fin r → Fin D → ℝ := fun i j => if (j : ℕ) = 0 then c i else 0
  have hc : ∑ i, c i = 0 := by
    simp only [c, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_not, Finset.card_univ_sdiff, Fintype.card_fin]
    have : (univ.filter fun i => i ∈ O) = O := by ext; simp
    rw [this, Nat.cast_sub hO.le]
    ring
  have hy : y ∈ Wne r D := by
    refine ⟨?_, fun h0 => ?_⟩
    · show ∑ i, y i = 0
      ext j
      simp only [y, Finset.sum_apply, Pi.zero_apply]
      split_ifs
      · exact hc
      · simp
    · have := congrFun (congrFun h0 i₀) ⟨0, hD⟩
      have hi₀ : i₀ ∈ O := by simp [O, MulAction.mem_orbit_self]
      simp only [y, c, ite_true, hi₀, Pi.zero_apply] at this
      have : ((#O : ℕ) : ℝ) < r := by exact_mod_cast hO
      linarith
  refine ⟨normalize y, normalize_mem_SW hy, fun π hπ => ?_⟩
  rw [← normalize_tupAct]
  congr 1
  ext i j
  simp only [tupAct_apply, y, c, hmem π hπ i]

end TopComb
