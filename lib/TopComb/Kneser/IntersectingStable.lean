module

public import TopComb.Kneser.IntersectingPartition
public import TopComb.Kneser.AlmostBounds
public import TopComb.Kneser.StableTwoPowers

/-!
# Intersecting families and stable Kneser hypergraphs

N. Alon, arXiv:2107.12741, §2, deduces the lower bound for partitions into `r`-wise
intersecting families from stable Kneser hypergraphs. Every point is replaced by a block of
`r - 1` points, and a `k`-set by its transversal lifts. By the pigeonhole principle no color
class of lifts contains `r` pairwise disjoint sets. For a prime `r` the bound follows from
the theorem on transversal sets (Theorem 3.10 of arXiv:1710.09434). For a power of two, the
blocks are consecutive on a cycle, so that `r`-stable sets are transversal, and the
chromatic number of the `r`-stable Kneser hypergraph gives the bound.
-/

@[expose] public section

open Finset

namespace TopComb

open TransversalKneser

variable {n k r m : ℕ}

private theorem lifts_colorable (hr : 0 < r) {c : ↥(kSets n k) → Fin m}
    (hc : IsRWiseIntersectingColoring r c) :
    FamilyColorable r m {σ | σ ∈ kSets (∑ _i : Fin n, (r - 1)) k ∧
      IsTransversal (blockOf fun _ : Fin n => r - 1) σ} :=
  familyColorable_of_multiplicity
    ((hypergraphVertexColorable_iff_exists_rWiseIntersecting hr).mpr ⟨c, hc⟩)

private theorem bound_of_chromatic (hr : 2 ≤ r) (hk : 1 ≤ k)
    {F : Set (Finset (Fin (∑ _i : Fin n, (r - 1))))} (hF : FamilyColorable r m F)
    (h : familyChromatic r F = ((∑ _i : Fin n, (r - 1)) - r * (k - 1) + r - 2) / (r - 1)) :
    ⌈(n : ℚ) - r * ((k : ℚ) - 1) / (r - 1)⌉₊ ≤ m := by
  have hle : familyChromatic r F ≤ m := Nat.sInf_le hF
  rw [h, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul] at hle
  have hb : n * (r - 1) ≤ r * (k - 1) + m * (r - 1) := by omega
  have hc := (ceil_kneser_le_iff hr hk).mpr hb
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_div,
    mul_div_cancel_right₀] at hc
  · exact hc
  · exact sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))

/-- The lower bound in Theorem 1.1 of arXiv:2107.12741 for a prime `r`, with the proof of §2:
the lifts to `n` blocks of size `r - 1` color the transversal Kneser hypergraph. -/
theorem le_of_rWiseIntersecting_of_prime (hr : r.Prime) (hk : 1 ≤ k)
    (hn : r * k ≤ n * (r - 1)) {c : ↥(kSets n k) → Fin m}
    (hc : IsRWiseIntersectingColoring r c) :
    ⌈(n : ℚ) - r * ((k : ℚ) - 1) / (r - 1)⌉₊ ≤ m :=
  bound_of_chromatic hr.two_le hk
    (F := {σ | σ ∈ kSets _ k ∧ IsAlmostStable σ ∧
      IsTransversal (blockOf fun _ : Fin n => r - 1) σ})
    ((lifts_colorable hr.pos hc).mono fun _ h => ⟨h.1, h.2.2⟩)
    (familyChromatic_almost_transversal_kSets hr hk (by simpa using hn)
      (blockOf fun _ : Fin n => r - 1) fun i => (card_blockOf _ i).le)

/-- Two points of one block of size `s` have distance less than `s`. -/
private theorem lt_of_block {s : ℕ} {x y : Fin (∑ _i : Fin n, s)}
    (h : blockOf (fun _ : Fin n => s) x = blockOf (fun _ : Fin n => s) y) :
    y.val < x.val + s := by
  have hv (z : Fin (∑ _i : Fin n, s)) :
      ∃ j < s, z.val = (blockOf (fun _ : Fin n => s) z).val * s + j := by
    have he := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm z)
    rw [Equiv.apply_symm_apply] at he
    exact ⟨_, (finSigmaFinEquiv.symm z).2.isLt, by simpa [blockOf] using he⟩
  obtain ⟨a, ha, hx⟩ := hv x
  obtain ⟨b, hb, hy⟩ := hv y
  rw [hx, hy, h]
  omega

/-- On a cycle divided into consecutive blocks of size `r - 1`, an `r`-stable set meets each
block at most once. -/
theorem IsStable.isTransversal_blockOf {σ : Finset (Fin (∑ _i : Fin n, (r - 1)))}
    (hσ : IsStable r σ) : IsTransversal (blockOf fun _ : Fin n => r - 1) σ := by
  have key : ∀ x ∈ σ, ∀ y ∈ σ, x.val < y.val →
      blockOf (fun _ : Fin n => r - 1) x ≠ blockOf (fun _ : Fin n => r - 1) y := by
    intro x hx y hy hlt h
    have hs := hσ x hx y hy (Fin.ne_of_lt hlt)
    have hd := lt_of_block h
    rw [show y.val + (∑ _i : Fin n, (r - 1)) - x.val =
      (y.val - x.val) + ∑ _i : Fin n, (r - 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hs
    omega
  intro x hx y hy h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
  · exact key x hx y hy hlt h
  · exact key y hy x hx hlt h.symm

/-- The lower bound in Theorem 1.1 of arXiv:2107.12741 for a power of two, with the proof
of §2: the lifts color the `r`-stable Kneser hypergraph on a cycle of length `(r - 1) n`. -/
theorem le_of_rWiseIntersecting_of_two_pow {a : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hn : 2 ^ a * k ≤ n * (2 ^ a - 1)) {c : ↥(kSets n k) → Fin m}
    (hc : IsRWiseIntersectingColoring (2 ^ a) c) :
    ⌈(n : ℚ) - (2 ^ a : ℕ) * ((k : ℚ) - 1) / ((2 ^ a : ℕ) - 1)⌉₊ ≤ m :=
  bound_of_chromatic (Nat.one_lt_two_pow (by omega)) hk
    (F := {σ | σ ∈ kSets _ k ∧ IsStable (2 ^ a) σ})
    ((lifts_colorable (Nat.two_pow_pos a) hc).mono fun _ h => ⟨h.1, h.2.isTransversal_blockOf⟩)
    (familyChromatic_stable_two_pow_of_dvd ha Nat.one_le_two_pow dvd_rfl hk
      (by simpa using hn))

end TopComb
