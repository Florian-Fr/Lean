module

public import CoupledEmbeddability.Main
public import TopComb.Embedding.Complexes
public import TopComb.Embedding.ProjectiveComplexes

@[expose] public section

/-!
# Dimension lower bounds for coupled almost-embeddings

The lower bounds of Theorem 1.9 and Corollary 4.9 of arXiv:2107.09816. The projective-plane
cases are stated for the explicit six-vertex and nine-vertex complexes.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled

namespace CoupledEmbeddability

/-- The simplex-skeleton lower bound in Theorem 1.9 of arXiv:2107.09816. -/
theorem theorem_1_9_skeleton_lower {p q : ℕ} (hbits : DisjointBits p q) :
    ¬ CoupledAlmostEmbeddable ((Cx.full (2*p+2)).skel p)
      ((Cx.full (2*q+2)).skel q) (2*p+2*q) :=
  theorem_4_7_coloring _ _ (skeleton_kneser_colorable p) (skeleton_kneser_colorable q)
    (by omega) (by omega) hbits.two_mul

/-- The mixed simplex-skeleton and join lower bound in Theorem 1.9 of arXiv:2107.09816. -/
theorem theorem_1_9_mixed_lower {p q : ℕ} (hbits : DisjointBits p q) :
    ¬ CoupledAlmostEmbeddable ((Cx.full (2*p+2)).skel p) (threeJoin q) (2*p+2*q) :=
  theorem_4_7_coloring _ _ (skeleton_kneser_colorable p) (threeJoin_kneser_colorable q)
    (by omega) (by omega) hbits.two_mul

/-- The join-of-triples lower bound in Theorem 1.9 of arXiv:2107.09816. -/
theorem theorem_1_9_join_lower {p q : ℕ} (hbits : DisjointBits p q) :
    ¬ CoupledAlmostEmbeddable (threeJoin p) (threeJoin q) (2*p+2*q) :=
  theorem_4_7_coloring _ _ (threeJoin_kneser_colorable p) (threeJoin_kneser_colorable q)
    (by omega) (by omega) hbits.two_mul

private theorem bits_one_even (k : ℕ) : DisjointBits 1 (2*k) :=
  disjointBits_of_lt_pow_dvd (k := 1) (by decide) ⟨k, rfl⟩

/-- The obstruction used in Corollary 4.9(3) of arXiv:2107.09816. -/
theorem corollary_4_9_3_lower (k : ℕ) :
    ¬ CoupledAlmostEmbeddableSphere ((Cx.full (2*k+2)).skel k) 1 (2*k+1) := by
  simpa only [Nat.add_comm] using corollary_4_8_coloring
    ((Cx.full (2*k+2)).skel k) (skeleton_kneser_colorable k) (p := 2*k)
    (by omega) (bits_one_even k)

/-- The obstruction used in Corollary 4.9(4) of arXiv:2107.09816. -/
theorem corollary_4_9_4_lower (k : ℕ) :
    ¬ CoupledAlmostEmbeddableSphere (threeJoin k) 1 (2*k+1) := by
  simpa only [Nat.add_comm] using corollary_4_8_coloring
    (threeJoin k) (threeJoin_kneser_colorable k) (p := 2*k)
    (by omega) (bits_one_even k)

private theorem rp2_obstruction (k : ℕ) :
    ¬ CoupledAlmostEmbeddableSphere rp2Six k (4*(k/4)+3) := by
  apply not_coupledAlmostEmbeddableSphere_of_coloring rp2Six rp2Six_nonfaces_colorable_one
    (m := 4*(k/4)) (by omega) (by omega) (by omega)
  have h : DisjointBits 3 (4*(k/4)) :=
    disjointBits_of_lt_pow_dvd (k := 2) (by decide) ⟨k/4, rfl⟩
  simpa only [Nat.add_sub_cancel_left] using h.symm

/-- The lower bound of Corollary 4.9(1) of arXiv:2107.09816, for the explicit
six-vertex projective-plane complex. -/
theorem corollary_4_9_1_lower {k d : ℕ} (h : CoupledAlmostEmbeddableSphere rp2Six k d) :
    4*(k/4)+4 ≤ d := by
  by_contra hd
  exact rp2_obstruction k (h.mono (by omega))

private theorem cp2_multiple_obstruction (q : ℕ) :
    ¬ CoupledAlmostEmbeddableSphere cp2Nine (8*q) (8*q+6) := by
  apply corollary_4_8_coloring cp2Nine cp2Nine_nonfaces_colorable_one (p := 6) (by decide)
  exact (disjointBits_of_lt_pow_dvd (k := 3) (by decide) ⟨q, rfl⟩).symm

/-- The lower bound of Corollary 4.9(2) of arXiv:2107.09816 for sphere dimensions
divisible by eight, on the explicit nine-vertex complex. -/
theorem corollary_4_9_2_lower_multiple {q d : ℕ}
    (h : CoupledAlmostEmbeddableSphere cp2Nine (8*q) d) : 8*q+7 ≤ d := by
  by_contra hd
  exact cp2_multiple_obstruction q (h.mono (by omega))

private theorem cp2_nonmultiple_obstruction (k : ℕ) (hk : k%8 ≠ 0) :
    ¬ CoupledAlmostEmbeddableSphere cp2Nine k (8*(k/8)+7) := by
  apply not_coupledAlmostEmbeddableSphere_of_coloring cp2Nine cp2Nine_nonfaces_colorable_one
    (m := 8*(k/8)+1) (by omega) (by omega) (by omega)
  have h₀ : DisjointBits (8*(k/8)) 6 :=
    (disjointBits_of_lt_pow_dvd (k := 3) (by decide) ⟨k/8, rfl⟩).symm
  have h₁ : DisjointBits 1 6 := disjointBits_of_sum_two_pow_sub_one (k := 3) (by decide)
  have h₂ : DisjointBits (8*(k/8)) 1 :=
    (disjointBits_of_lt_pow_dvd (k := 3) (by decide) ⟨k/8, rfl⟩).symm
  have he : 8*(k/8)+7-(8*(k/8)+1) = 6 := by omega
  rw [he]
  exact h₀.add_left h₁ h₂

/-- The lower bound of Corollary 4.9(2) of arXiv:2107.09816 for the other sphere
dimensions, on the explicit nine-vertex complex. Here `k/8+1 = ⌈k/8⌉`. -/
theorem corollary_4_9_2_lower_nonmultiple {k d : ℕ} (hk : k%8 ≠ 0)
    (h : CoupledAlmostEmbeddableSphere cp2Nine k d) : 8*(k/8+1) ≤ d := by
  by_contra hd
  exact cp2_nonmultiple_obstruction k hk (h.mono (by omega))

private theorem rp2_skeleton_obstruction (q : ℕ) :
    ¬ CoupledAlmostEmbeddable rp2Six ((Cx.full (2*(2*q)+2)).skel (2*q)) (4*q+3) := by
  have hbits : DisjointBits 3 (4*q) :=
    disjointBits_of_lt_pow_dvd (k := 2) (by decide) ⟨q, rfl⟩
  simpa only [Nat.add_comm] using theorem_4_7_coloring rp2Six
    ((Cx.full (2*(2*q)+2)).skel (2*q)) rp2Six_nonfaces_colorable_one
    (skeleton_kneser_colorable (2*q)) (p := 3) (q := 4*q)
    (by decide) (by omega) hbits

/-- The lower bound of Corollary 4.9(5) of arXiv:2107.09816. -/
theorem corollary_4_9_5_lower {q d : ℕ}
    (h : CoupledAlmostEmbeddable rp2Six ((Cx.full (2*(2*q)+2)).skel (2*q)) d) :
    4*q+4 ≤ d := by
  by_contra hd
  exact rp2_skeleton_obstruction q (h.mono (by omega))

end CoupledEmbeddability
