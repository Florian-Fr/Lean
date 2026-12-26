module

public import TopComb.KuehnelBounds.LefschetzQuotient
public import TopComb.KuehnelBounds.RationalBetti

/-!
# Kühnel's bounds for the Betti numbers of triangulated manifolds

Let `L` be a closed homology manifold of dimension `d` with `n` vertices over a field of
characteristic two, `D = d + 1`, and let `b_j` be the dimension of its reduced homology in degree
`j`.

* `TopComb.KuehnelBounds.choose_mul_finrank_le`: **Kühnel's bounds**
  `(D+1 choose j) b_{j-1} ≤ binom (n - D + j - 2) j` for `1 ≤ j ≤ D / 2`.
* `TopComb.KuehnelBounds.choose_mul_finrank_le_of_charZero`: the same bounds for the Betti numbers
  over a field of characteristic zero.
* `TopComb.KuehnelBounds.choose_mul_finrank_le_pseudopower`: the bound
  `(D+1 choose j+1) b_j ≤ (h''_j - h''_{j-1})^{<j>}` in terms of the face numbers.
* `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le`,
  `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le_of_charZero`: the bounds for the
  triangulations of closed topological manifolds, with coefficients in a field of characteristic two
  or zero.
* `TopComb.KuehnelBounds.choose_mul_finrank_middle_le_of_charZero`: the bound for the middle degree
  of a manifold of dimension `2 m` over a field of characteristic zero.

The bounds were conjectured by W. Kühnel, *Tight polyhedral submanifolds and tight triangulations*,
Lecture Notes in Math. 1612 (1995). K. Adiprasito proved them in *Combinatorial Lefschetz theorems
beyond positivity*, arXiv:1812.10454, Section 1.6, for the rational Betti numbers of rational
homology manifolds. The proof here uses the socle of I. Novik and E. Swartz, arXiv:0711.0783 and
arXiv:0806.1017, and the Lefschetz property in characteristic two after S. Papadakis and V.
Petrotou, arXiv:2012.09815. It applies to homology manifolds over a field of characteristic two, for
example to all triangulated closed topological manifolds. Rational homology manifolds that are not
homology manifolds over the field with two elements, for example the suspension of the real
projective space of dimension three, are not covered.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceRingLocalCohomology
  TopComb.SimplicialPolytopes TopComb.ManifoldFaceNumbers Module

namespace TopComb.KuehnelBounds

/-! ### Homology manifolds -/

section HomologyManifolds

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The numerical consequences of the Lefschetz property.** Let `L` be a closed homology manifold
of dimension `d ≥ 1` with `n` vertices over a field of characteristic two and `T` a set of degrees.
Then `n ≥ d + 2`, and there is a sequence `g` with `g_0 = 1` that satisfies the inequalities of
Macaulay and `g_i ≤ binom (n - (d + 1) + i - 2) i`, such that for `2 i < d + 1` the number `g_{i+1}`
is `h''_{i+1} - h''_i` if `i + 1 ∈ T`, and
`h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)` if `i + 1 ∉ T`. -/
theorem exists_lefschetz_numbers (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) (hd : d ≠ 0)
    (T : Set ℕ) [DecidablePred (· ∈ T)] : d + 2 ≤ L.faceCount 0 ∧ ∃ g : ℕ → ℕ, g 0 = 1 ∧
      (∀ i, i ≠ 0 → g (i + 1) ≤ pseudopower i (g i)) ∧
      (∀ i, g i ≤ (L.faceCount 0 - (d + 1) + i - 2).choose i) ∧
      ∀ i, 2 * i < d + 1 → (g (i + 1) : ℤ) =
        novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
          if i + 1 ∈ T then 0 else
            (d + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) := by
  have := Fintype.ofFinite ι
  obtain ⟨g, hg, h⟩ := exists_isMSequence_lefschetz hL hne hd T
  obtain ⟨h0, hstep⟩ := isMSequence_iff.mp hg
  have h1 := h 0 (by omega)
  rw [zero_add, novikSwartzNumber_zero hne, novikSwartzNumber, ite_eq_left (by omega),
    schenzelNumber_one hne, hNumber_one (Nat.succ_le_succ (Nat.zero_le d))] at h1
  have h2 : (0 : ℤ) ≤ (d + 1).choose 1 * finrank k (homologyOfCard k (augFaces L) 1) := by
    positivity
  have h3 : (g 1 : ℤ) ≤ L.faceCount 0 - (d + 1 : ℕ) - 1 := by
    rw [h1]
    split_ifs <;> linarith
  have hn : d + 2 ≤ L.faceCount 0 := by omega
  refine ⟨hn, g, h0, hstep, fun i => ?_, h⟩
  refine (le_choose_of_le_pseudopower h0 hstep i).trans ?_
  rcases i with _ | i
  · rw [Nat.choose_zero_right, Nat.choose_zero_right]
  · exact Nat.choose_le_choose _ (by omega)

/-- A closed homology manifold of dimension `d ≥ 1` over a field of characteristic two has at least
`d + 2` vertices. -/
theorem add_two_le_faceCount (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) (hd : d ≠ 0) :
    d + 2 ≤ L.faceCount 0 := by
  classical exact (exists_lefschetz_numbers hL hne hd ∅).1

/-- The Betti number is bounded by the difference of the numbers `h''`:
`(d+2 choose i+1) dim H̃_i(L; k) ≤ h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)` for
`i + 1 ≤ (d + 1) / 2`. -/
theorem choose_mul_finrank_le_sub_add (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) :
    (d + 2).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) ≤
      novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
        (d + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) := by
  have h1 := novikSwartzNumber_add_le_succ hL hne hi
  have h2 : ((d + 2).choose (i + 1) : ℤ) = (d + 1).choose i + (d + 1).choose (i + 1) := by
    exact_mod_cast Nat.choose_succ_succ' (d + 1) i
  rw [h2]
  linarith

/-- **Kühnel's bounds for the Betti numbers in characteristic two.** Let `L` be a closed homology
manifold of dimension `d` with `n` vertices over a field `k` of characteristic two and `D = d + 1`.
Then `(D+1 choose j) dim H̃_{j-1}(L; k) ≤ binom (n - D + j - 2) j` for `1 ≤ j ≤ D / 2`.

The bounds were conjectured by W. Kühnel and proved by K. Adiprasito (arXiv:1812.10454, Section
1.6 (1)) for the rational Betti numbers of rational homology manifolds. -/
theorem choose_mul_finrank_le (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ d + 1) :
    (d + 2).choose j * finrank k (homologyOfCard k (augFaces L) j) ≤
      (L.faceCount 0 - (d + 1) + j - 2).choose j := by
  classical
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  obtain ⟨-, g, -, -, hle, hg⟩ := exists_lefschetz_numbers hL hne (by omega) ∅
  have h1 := hg i (by omega)
  rw [ite_eq_right (Set.notMem_empty _)] at h1
  have h2 := (choose_mul_finrank_le_sub_add hL hne hjd).trans_eq h1.symm
  exact le_trans (by exact_mod_cast h2) (hle (i + 1))

/-- **Kühnel's bounds for the Betti numbers in characteristic zero.** Let `L` be a closed homology
manifold of dimension `d` with `n` vertices over a field `k` of characteristic two, for example over
the field with two elements, and `D = d + 1`. For every field `F` of characteristic zero
`(D+1 choose j) dim H̃_{j-1}(L; F) ≤ binom (n - D + j - 2) j` for `1 ≤ j ≤ D / 2`.

This is the bound of K. Adiprasito (arXiv:1812.10454, Section 1.6 (1)) in the case that the rational
homology manifold is a homology manifold over the field with two elements. -/
theorem choose_mul_finrank_le_of_charZero (F : Type*) [Field F] [CharZero F]
    (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j) (hjd : 2 * j ≤ d + 1) :
    (d + 2).choose j * finrank F (homologyOfCard F (augFaces L) j) ≤
      (L.faceCount 0 - (d + 1) + j - 2).choose j :=
  (Nat.mul_le_mul_left _ (finrank_homologyOfCard_le_of_charZero k F
    (isLowerSet_augFaces L) j)).trans (choose_mul_finrank_le hL hne hj hjd)

/-- **Bounds for the Betti numbers in terms of the face numbers.** Let `L` be a closed homology
manifold of dimension `d` over a field of characteristic two. Then
`(d+2 choose j+1) dim H̃_j(L; k) ≤ (h''_j - h''_{j-1})^{<j>}` for `j ≥ 1` and `j + 1 ≤ (d + 1) / 2`,
where `x^{<j>}` is the bound of Macaulay. -/
theorem choose_mul_finrank_le_pseudopower (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) (hjd : 2 * (j + 1) ≤ d + 1) :
    (d + 2).choose (j + 1) * finrank k (homologyOfCard k (augFaces L) (j + 1)) ≤
      pseudopower j (novikSwartzNumber k L (d + 1) j -
        novikSwartzNumber k L (d + 1) (j - 1)).toNat := by
  classical
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  obtain ⟨-, g, -, hstep, -, hg⟩ := exists_lefschetz_numbers hL hne (by omega) {i + 1}
  have h1 := hg i (by omega)
  have h2 := hg (i + 1) (by omega)
  rw [ite_eq_left (Set.mem_singleton _), add_zero] at h1
  rw [ite_eq_right (by simp)] at h2
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← h1, Int.toNat_natCast]
  have h3 := (choose_mul_finrank_le_sub_add hL hne hjd).trans_eq h2.symm
  exact le_trans (by exact_mod_cast h3) (hstep (i + 1) (Nat.succ_ne_zero i))

/-- **Kühnel's bound for the middle Betti number in characteristic zero.** Let `L` be a closed
homology manifold of dimension `2 m ≥ 2` with `n` vertices over a field `k` of characteristic two.
Then `(2m+1 choose m+1) dim H̃_m(L; F) ≤ binom (n - m - 2) (m + 1)` for every field `F` of
characteristic zero. -/
theorem choose_mul_finrank_middle_le_of_charZero {m : ℕ} (F : Type*) [Field F] [CharZero F]
    (hm : m ≠ 0) (hL : IsHomologyManifold k L (2 * m)) (hne : L ≠ ⊥) :
    (2 * m + 1).choose (m + 1) * finrank F (homologyOfCard F (augFaces L) (m + 1)) ≤
      (L.faceCount 0 - m - 2).choose (m + 1) := by
  have := Fintype.ofFinite ι
  exact (Nat.mul_le_mul_left _ (finrank_homologyOfCard_le_of_charZero k F
    (isLowerSet_augFaces L) _)).trans (hL.choose_mul_middle_le_of_charTwo hm hne)

end HomologyManifolds

/-! ### Closed topological manifolds -/

section Topological

open CategoryTheory AlgebraicTopology

variable {ι : Type} [Finite ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

omit [T2Space M] in
/-- The reduced Betti numbers of a triangulation. -/
private theorem finrank_singularHomology_sub (F : Type) [Field F] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) {j : ℕ} (hj : 1 ≤ j) :
    finrank F (((singularHomologyFunctor (ModuleCat.{0} F) (j - 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) - (if j = 1 then 1 else 0) =
        finrank F (homologyOfCard F (augFaces K) j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, finrank_singularHomology_poly F hne e]
  simp

/-- **Kühnel's bounds for closed manifolds in characteristic two.** Let `K` be a triangulation with
`n` vertices of a closed topological manifold `M` of dimension `d`, let `D = d + 1` and let `F` be a
field of characteristic two. Then `(D+1 choose j) b_{j-1}(M; F) ≤ binom (n - D + j - 2) j` for
`1 ≤ j ≤ D / 2`, where `b_i` is the dimension of the reduced singular homology in degree `i`. For
`j ≥ 2` this is `dim H_{j-1}(M; F)`, and for `j = 1` it is `dim H_0(M; F) - 1`. -/
theorem choose_mul_finrank_singularHomology_le (F : Type) [Field F] [CharP F 2] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) {j : ℕ} (hj : 1 ≤ j) (hjd : 2 * j ≤ d + 1) :
    (d + 2).choose j * (finrank F (((singularHomologyFunctor (ModuleCat.{0} F) (j - 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) - (if j = 1 then 1 else 0)) ≤
        (K.faceCount 0 - (d + 1) + j - 2).choose j := by
  rw [finrank_singularHomology_sub F hne e hj]
  exact choose_mul_finrank_le (isHomologyManifold_of_chartedSpace_ringHom F e) hne hj hjd

/-- **Kühnel's bounds for closed manifolds in characteristic zero.** Let `K` be a triangulation with
`n` vertices of a closed topological manifold `M` of dimension `d`, let `D = d + 1` and let `F` be a
field of characteristic zero, for example `ℚ`. Then
`(D+1 choose j) b_{j-1}(M; F) ≤ binom (n - D + j - 2) j` for `1 ≤ j ≤ D / 2`, where `b_i` is the
dimension of the reduced singular homology in degree `i`. For `j ≥ 2` this is `dim H_{j-1}(M; F)`,
and for `j = 1` it is `dim H_0(M; F) - 1`. The manifold need not be orientable.

This is the statement of K. Adiprasito, arXiv:1812.10454, Section 1.6 (1), for topological
manifolds. There it is stated for rational homology manifolds; those that are not homology manifolds
over the field with two elements are not covered here. The conjecture is due to W. Kühnel. -/
theorem choose_mul_finrank_singularHomology_le_of_charZero (F : Type) [Field F] [CharZero F]
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) {j : ℕ} (hj : 1 ≤ j) (hjd : 2 * j ≤ d + 1) :
    (d + 2).choose j * (finrank F (((singularHomologyFunctor (ModuleCat.{0} F) (j - 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) - (if j = 1 then 1 else 0)) ≤
        (K.faceCount 0 - (d + 1) + j - 2).choose j := by
  rw [finrank_singularHomology_sub F hne e hj]
  exact choose_mul_finrank_le_of_charZero F
    (isHomologyManifold_of_chartedSpace_ringHom (ZMod 2) e) hne hj hjd

end Topological

end TopComb.KuehnelBounds
