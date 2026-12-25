module

public import TopComb.WreathSquare.ConfigurationSquare

/-!
# The bundle `ξ_{ℝ^d,l}^{⊕(d+1)}` when `d + 1` is a power of two (Section 5.2)

Theorem 5.17 (4) and Theorem 5.18 (4) of arXiv:2004.12350. The results follow from
`w(ξ_{ℝ^d,l})^{2^a} = 1` for `d ≤ 2^a`, which is proved in the library by induction on the number of
points (`TopComb.Configuration.totalSW_configurationBundle_pow`). The bound (76) of the text for the
height of the cohomology algebra of the space of unordered configurations is not used.
-/

public section

noncomputable section

open TopComb TopComb.Height TopComb.Configuration
open TopComb.ProjectionBundle (HasRank)

namespace ConfigurationSpacesModTwo

variable {d l : ℕ}

/-- The powers of the total class of `ξ_{ℝ^d,l}`: if `1 ≤ d ≤ 2^a`, then `w(ξ_{ℝ^d,l})^{2^a} = 1`.
For `d = 2^a` this gives `w(ξ_{ℝ^d,l}^{⊕(d+1)}) = w(ξ_{ℝ^d,l})`, as in Theorem 5.17 (3), and for
`d + 1 = 2^a` it gives Theorem 5.17 (4). -/
theorem totalClass_pow {a : ℕ} (hd : 1 ≤ d) (ha : d ≤ 2 ^ a) (l : ℕ) :
    (hasRank_configurationBundle d l).totalSW ^ 2 ^ a = 1 :=
  totalSW_configurationBundle_pow hd ha l

/-- **Theorem 5.17 (4).** If `d + 1` is a power of two, then `w(ξ_{ℝ^d,l}^{⊕(d+1)}) = 1`, and the
dual class is `1` as well: the classes `w̄_i(ξ_{ℝ^d,l}^{⊕(d+1)})`, `i ≥ 1`, are zero. In the text
`l ≥ 2`; here `l` is arbitrary. -/
theorem theorem_5_17_4 {a : ℕ} (hd : 1 ≤ d) (ha : d + 1 = 2 ^ a) (l : ℕ) :
    ((hasRank_configurationBundle d l).copies (d + 1)).totalSW = 1 ∧
      ((hasRank_configurationBundle d l).copies (d + 1)).dualSW 0 = one _ ∧
      ∀ i, i ≠ 0 → ((hasRank_configurationBundle d l).copies (d + 1)).dualSW i = 0 :=
  ⟨totalSW_copies_configurationBundle_eq_one hd ha l, HasRank.dualSW_zero _,
    fun _ hi ↦ dualSW_copies_configurationBundle_eq_zero hd ha l hi⟩

/-- **Theorem 5.18 (4).** Let `d + 1` be a power of two. The method of Lemma 5.16 excludes `l`-skew
embeddings `ℝ^d → ℝ^N` if the class `w̄_{N-(d+1)l+2}(ξ_{ℝ^d,l}^{⊕(d+1)})` is not zero. This is the
case only for `N ≤ (d + 1) l - 2`, when the class has degree zero. For these `N` there is no
`l`-skew embedding because `l` affinely independent affine subspaces of dimension `d` span a space
of dimension `(d + 1) l - 1`. So the method gives no other result. (The degree is a difference of
natural numbers, which is zero for `N ≤ (d + 1) l - 2`.) -/
theorem theorem_5_18_4 {a : ℕ} (hd : 1 ≤ d) (ha : d + 1 = 2 ^ a) (l N : ℕ) :
    ((hasRank_configurationBundle d l).copies (d + 1)).dualSW (N + 2 - (d + 1) * l) ≠ 0 ↔
      N + 2 ≤ (d + 1) * l :=
  (dualSW_copies_configurationBundle_ne_zero_iff hd ha l _).trans Nat.sub_eq_zero_iff_le

end ConfigurationSpacesModTwo
