module

public import TopComb.GNumbers.LevelAlgebras
public import TopComb.GNumbers.LowerBound

/-!
# The g-numbers of spheres without large missing faces form a level sequence

Let `L` be a homology sphere of dimension `d` over a field of characteristic two, and let `s` be a
number with `2 s ≤ d` such that all missing faces of `L` have dimension at most `d + 1 - s`. Let `A`
be the quotient of the face ring of `L` by `d + 2` generic linear forms.

* `TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle`: the socle of `A` is zero in all
  degrees less than `s`.
* `TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber`: **`(g_0, …, g_s)` is a level
  sequence**.
* `TopComb.GNumbers.IsSphereInClass.gNumber_le_mul`: **`g_i ≤ g_j g_{i+j}`** for `i + j ≤ s`.
* `TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse`: **`(1, g_{s-1}, …, g_1, 1)` is an
  M-sequence**.
* `TopComb.GNumbers.IsSphereInClass.gNumber_symm`: **if `g_s = 1`, then `g_i = g_{s-i}`**.

The level algebra is defined over the field of rational functions in the coefficients of the generic
forms, which has characteristic two.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Section 6.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers.IsSphereInClass

universe u v

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι]
  {L : PreAbstractSimplicialComplex ι} {j d s : ℕ}

/-- Let all missing faces of a homology sphere of dimension `d` have dimension at most `j`. The
socle of the quotient of the face ring by `d + 2` generic linear forms is zero in the degrees less
than `s`, if `j + s ≤ d + 1` and `2 s ≤ d`. -/
theorem mem_stressIdeal_of_isSocle [Fintype ι] (h : IsSphereInClass k j d L) (hjs : j + s ≤ d + 1)
    (hs : 2 * s ≤ d) {i : ℕ} (hi : i < s) {p : MvPolynomial ι (GenericField k ι (d + 1))}
    (hp : IsSocle (stressIdeal k L d) i p) : p ∈ stressIdeal k L d := by
  by_contra h0
  obtain ⟨F, hF, hc⟩ := exists_isMissingFace_of_isSocle h.isGorensteinStar (by omega)
    (fun q hq hlq => mem_paramKernel_of_genericForm_mul_mem h.isGorensteinStar (by omega) hq hlq)
    hp h0
  have := h.card_le_of_isMissingFace F hF
  omega

variable [Finite ι]

/-- **The g-numbers of spheres without large missing faces form a level sequence.** Let all missing
faces of a homology sphere of dimension `d` have dimension at most `j`. If `j + s ≤ d + 1` and
`2 s ≤ d`, then `(g_0, …, g_s)` is a level sequence. Corollary 6.2 of arXiv:2604.16905. -/
theorem isLevelSequence_gNumber (h : IsSphereInClass k j d L) (hjs : j + s ≤ d + 1)
    (hs : 2 * s ≤ d) :
    IsLevelSequence.{max u v, v} s fun i => (gNumber L (d + 1) i).toNat := by
  have := Fintype.ofFinite ι
  have h1 : IsLevelSequence.{max u v, v} s fun i =>
      finrank (GenericField k ι (d + 1)) (quotientPiece (stressIdeal k L d) i) :=
    isLevelSequence_finrank (stressIdeal_ne_top h.isGorensteinStar)
      fun i hi p hp => h.mem_stressIdeal_of_isSocle hjs hs hi hp
  refine h1.congr fun i hi => ?_
  have := finrank_stressPiece h.isGorensteinStar (i := i) (by omega)
  change finrank _ (stressPiece k L d i) = _
  omega

/-- The g-numbers are nonnegative. -/
theorem gNumber_nonneg (h : IsSphereInClass k j d L) {i : ℕ} (hi : 2 * i ≤ d + 1) :
    0 ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  have := finrank_stressPiece h.isGorensteinStar hi
  omega

/-- **Products of g-numbers.** Let all missing faces of a homology sphere of dimension `d` have
dimension at most `j`. If `j + (a + b) ≤ d + 1` and `2 (a + b) ≤ d`, then `g_a ≤ g_b g_{a+b}`.
Corollary 6.5 (1) of arXiv:2604.16905. -/
theorem gNumber_le_mul (h : IsSphereInClass k j d L) {a b : ℕ} (hjs : j + (a + b) ≤ d + 1)
    (hs : 2 * (a + b) ≤ d) :
    gNumber L (d + 1) a ≤ gNumber L (d + 1) b * gNumber L (d + 1) (a + b) := by
  have h1 := (h.isLevelSequence_gNumber hjs hs).le_mul le_rfl
  zify at h1
  rwa [Int.toNat_of_nonneg (h.gNumber_nonneg (by omega)),
    Int.toNat_of_nonneg (h.gNumber_nonneg (by omega)),
    Int.toNat_of_nonneg (h.gNumber_nonneg (by omega))] at h1

/-- **The reversed sequence of g-numbers.** Let all missing faces of a homology sphere of dimension
`d` have dimension at most `j`. If `j + s ≤ d + 1` and `2 s ≤ d`, then
`(1, g_{s-1}, …, g_1, 1)` is an M-sequence. Corollary 6.5 (2) of arXiv:2604.16905. -/
theorem isMSequence_gNumber_reverse (h : IsSphereInClass k j d L) (hjs : j + s ≤ d + 1)
    (hs : 2 * s ≤ d) :
    IsMSequence fun i => if i = 0 then 1 else if i ≤ s then (gNumber L (d + 1) (s - i)).toNat
      else 0 :=
  (h.isLevelSequence_gNumber hjs hs).isMSequence_reverse

/-- **Symmetric g-vectors.** Let all missing faces of a homology sphere of dimension `d` have
dimension at most `j`. If `j + s ≤ d + 1`, `2 s ≤ d` and `g_s = 1`, then `g_i = g_{s-i}` for
`i ≤ s`. -/
theorem gNumber_symm (h : IsSphereInClass k j d L) (hjs : j + s ≤ d + 1) (hs : 2 * s ≤ d)
    (h1 : gNumber L (d + 1) s = 1) {i : ℕ} (hi : i ≤ s) :
    gNumber L (d + 1) i = gNumber L (d + 1) (s - i) := by
  have h2 := (h.isLevelSequence_gNumber hjs hs).symm (by simp [h1]) hi
  have h3 := h.gNumber_nonneg (i := i) (by omega)
  have h4 := h.gNumber_nonneg (i := s - i) (by omega)
  omega

/-- **Spheres of even dimension `2 s` without missing faces of dimension greater than `s + 1`** have
a level sequence as g-vector. Corollary 6.6 of arXiv:2604.16905. -/
theorem isLevelSequence_gNumber_two_mul (h : IsSphereInClass k (s + 1) (2 * s) L) :
    IsLevelSequence.{max u v, v} s fun i => (gNumber L (2 * s + 1) i).toNat :=
  h.isLevelSequence_gNumber (by omega) le_rfl

/-- **The symmetric case.** Let all missing faces of a homology sphere of dimension `2 s` have
dimension at most `s + 1`. If `g_s = 1`, then the g-vector is symmetric. Corollary 6.6 of
arXiv:2604.16905. -/
theorem gNumber_two_mul_symm (h : IsSphereInClass k (s + 1) (2 * s) L)
    (h1 : gNumber L (2 * s + 1) s = 1) {i : ℕ} (hi : i ≤ s) :
    gNumber L (2 * s + 1) i = gNumber L (2 * s + 1) (s - i) :=
  h.gNumber_symm (by omega) le_rfl h1 hi

end TopComb.GNumbers.IsSphereInClass
