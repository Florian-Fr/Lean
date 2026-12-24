module

public import CompactTransformationGroups.ChapterVII.Exercises
public import TopComb.CechBorel.InvolutionSquaresMaps
public import TopComb.CechBorel.StableStems.StemSquares

/-!
# Chapter VII, Section 11: equivariant maps of spheres and stable stems

Bredon, *Introduction to Compact Transformation Groups*, Theorems VII.11.2–VII.11.4 (pp. 427–428)
and Exercise VII.7 (p. 429), with the hypotheses on the class `[φ]` in the stable stem. The
statements in terms of Steenrod squares on the mapping cone of `φ` are `theorem_VII_11_2`,
`theorem_VII_11_3`, `theorem_VII_11_4` and `exercise_VII_7`.

* `UnitSphere N` is the unit sphere `Sᴺ⁻¹` of `ℝᴺ`, `flipSphere u` is the involution
  `T_u = diag(−I_u, I)` on it, and `fixedInclusion h`, `h : u + e = N`, is the inclusion of the
  fixed set `F(T_u, Sᴺ⁻¹) ≈ Sᵉ⁻¹`.
* `TauCeti.stableStem K` is the stable stem `π_Kˢ = lim π_{K+n}(Sⁿ)`, the colimit under the
  suspension homomorphisms, and `stableClass K h φ` is the class `[φ]` of a map
  `φ : Sᴷ⁺ᵐ → Sᵐ`; the proof `h` is the equation between the dimensions. No condition on
  base points is needed, since `Sᵐ` is simply connected for `m ≥ 2`; for `m ≤ 1` and `K ≥ 1` the
  class is `0`, all maps being null-homotopic.
* `stemSquare K _ : π_Kˢ → ℤ₂` is the homomorphism `H_{K+1}` with `H_{K+1}[φ] = 1` if and only if
  `Sq^{K+1}` is nonzero on the mapping cone of `φ`.
* `nuStem ∈ π₃ˢ` and `sigmaStem ∈ π₇ˢ` are the classes `ν` and `σ` of the Hopf constructions
  `(a, b) ↦ (2ab, |b|² - |a|²)` of the quaternions and of the Cayley numbers.

The results:

* `π₁ˢ ≈ ℤ₂`, and `Sq² ≠ 0` on the mapping cone if and only if `[φ] ≠ 0`:
  `firstStableStem`, `sq_two_iff_stableClass_ne_zero`.
* Theorem VII.11.2 with the hypothesis `0 ≠ [φ] ∈ π₁ˢ`: `theorem_VII_11_2_stem`.
* Theorem VII.11.3 for `[φ]` an odd multiple of a generator of `π₃ˢ`, and for `[φ]` an odd multiple
  of `ν`, with the conclusion `0 ≠ [φ^G] ∈ π₁ˢ`: `theorem_VII_11_3_stem`, `theorem_VII_11_3_nu`.
* Theorem VII.11.4 for `[φ]` an odd multiple of a generator of `π₇ˢ`, and for `[φ]` an odd multiple
  of `σ`: `theorem_VII_11_4_stem`, `theorem_VII_11_4_sigma`. The conclusion is that `[φ^G]` is not
  divisible by two in `π₃ˢ` and is an odd multiple of every generator of `π₃ˢ`.
* Exercise VII.7 for `[φ]` an odd multiple of a generator of `π_rˢ`, `r = 1, 3, 7`:
  `exercise_VII_7_stem`.

The computations `π₃ˢ ≈ ℤ₂₄` and `π₇ˢ ≈ ℤ₂₄₀`, which the book quotes, are not used and not proved
here; in particular it is not proved that `π₃ˢ` and `π₇ˢ` have a generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.Cech TopComb.CechBorel TauCeti Module Set

namespace CompactTransformationGroups

/-- **The first stable stem** (used on p. 427): `π₁ˢ ≈ ℤ₂`. -/
theorem firstStableStem : Nonempty (stableStem 1 ≃+ ZMod 2) := ⟨stableStemOneEquiv⟩

variable {m u w : ℕ}

/-- **The condition `0 ≠ [φ] ∈ π₁ˢ` and the mapping cone** (used on p. 427): for `φ : Sᵐ⁺¹ → Sᵐ`,
the square `Sq²` is nonzero on `Ȟᵐ` of the mapping cone of `φ` if and only if `[φ] ≠ 0`. -/
theorem sq_two_iff_stableClass_ne_zero (φ : C(UnitSphere (m + 2), UnitSphere (m + 1))) :
    Cech.sq (∅ : Set (MapCone φ)) 2 m (m + 2) (Nat.add_comm 2 m) ≠ 0 ↔
      stableClass 1 (Nat.add_comm (m + 1) 1) φ ≠ 0 :=
  sq_two_mapCone_ne_zero_iff φ

/-- **Theorem VII.11.2** (p. 427). Let `φ : (Sᵐ⁺¹, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`0 ≠ [φ] ∈ π₁ˢ`. Then either `u - w ≡ 0 (mod 4)` or `u - w = 1`. In the latter case the restriction
`φ^G : Sᵐ⁻ʷ → Sᵐ⁻ʷ` to the fixed point sets has degree congruent to `2` modulo `4`. Moreover, if
`u ≠ w`, then `u ≥ 2`.

Here `d = m - w`, and the degree of `φ^G = ψ` is the integer `D` by which `ψ^*` acts on
`Ȟᵈ(Sᵈ; ℤ)`. -/
theorem theorem_VII_11_2_stem (hu : u ≤ m + 2) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 2), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : stableClass 1 (Nat.add_comm (m + 1) 1) φ ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 4] ∨ u = w + 1 ∧ ∃ (d : ℕ) (hu' : u + (d + 1) = m + 2)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 1), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧ ∃ D : ℤ, D ≡ 2 [ZMOD 4] ∧
        ∀ x : Cech.cohomology PUnit.{1} (UnitSphere (d + 1)) ∅ intCoeff.{0} d,
          (Cech.cohomologyMap .rel intCoeff.{0} d ψ.continuous (punit_equivariant ψ)
            (empty_subset _)).hom x = D • x) ∧ (u ≠ w → 2 ≤ u) :=
  involution_sphereMap_two hu hw φ hφ ((sq_two_mapCone_ne_zero_iff φ).2 h)

/-- Theorem VII.11.3 for a class `[φ]` with `H₄[φ] = 1`. -/
theorem theorem_VII_11_3_of_stemSquare (hu : u ≤ m + 4) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 4), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : stemSquare 3 (by norm_num) (stableClass 3 (Nat.add_comm (m + 1) 3) φ) = 1) :
    ((u : ℤ) ≡ w [ZMOD 8] ∨ u = w + 2 ∧ ∃ (d : ℕ) (hu' : u + (d + 2) = m + 4)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 2), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        stableClass 1 (Nat.add_comm (d + 1) 1) ψ ≠ 0) ∧ (u ≠ w → 4 ≤ u) := by
  obtain ⟨h1, h2⟩ := involution_sphereMap_four hu hw φ hφ ((sq_four_mapCone_ne_zero_iff φ).2 h)
  refine ⟨h1.imp id ?_, h2⟩
  rintro ⟨h3, d, hu', hw', ψ, hψ, hs⟩
  exact ⟨h3, d, hu', hw', ψ, hψ, (sq_two_mapCone_ne_zero_iff ψ).1 hs⟩

/-- **Theorem VII.11.3** (p. 428). Let `φ : (Sᵐ⁺³, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`[φ] ∈ π₃ˢ` is an odd multiple of a generator. Then either `u - w ≡ 0 (mod 8)` or `u - w = 2`. In
the latter case, `0 ≠ [φ^G] ∈ π₁ˢ`. Moreover, if `u ≠ w`, then `u ≥ 4`.

Here `φ^G = ψ : Sᵈ⁺¹ → Sᵈ`, `d = m - w`. A generator is an element `g` of `π₃ˢ` whose multiples are
all of `π₃ˢ`; the isomorphism `π₃ˢ ≈ ℤ₂₄` is not used. -/
theorem theorem_VII_11_3_stem (hu : u ≤ m + 4) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 4), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : ∃ g : stableStem 3, AddSubgroup.zmultiples g = ⊤ ∧ ∃ c : ℤ, Odd c ∧
      stableClass 3 (Nat.add_comm (m + 1) 3) φ = c • g) :
    ((u : ℤ) ≡ w [ZMOD 8] ∨ u = w + 2 ∧ ∃ (d : ℕ) (hu' : u + (d + 2) = m + 4)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 2), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        stableClass 1 (Nat.add_comm (d + 1) 1) ψ ≠ 0) ∧ (u ≠ w → 4 ≤ u) := by
  obtain ⟨g, hg, c, hc, h⟩ := h
  exact theorem_VII_11_3_of_stemSquare hu hw φ hφ
    (h ▸ stemSquare_eq_one_of_odd_generator _ stemSquare_nuStem hg hc)

/-- **Theorem VII.11.3 for the Hopf class `ν`** (p. 428): the statement of `theorem_VII_11_3_stem`
for `[φ]` an odd multiple of the class `ν ∈ π₃ˢ` of the Hopf construction of the quaternions. -/
theorem theorem_VII_11_3_nu (hu : u ≤ m + 4) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 4), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : ∃ c : ℤ, Odd c ∧ stableClass 3 (Nat.add_comm (m + 1) 3) φ = c • nuStem) :
    ((u : ℤ) ≡ w [ZMOD 8] ∨ u = w + 2 ∧ ∃ (d : ℕ) (hu' : u + (d + 2) = m + 4)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 2), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        stableClass 1 (Nat.add_comm (d + 1) 1) ψ ≠ 0) ∧ (u ≠ w → 4 ≤ u) := by
  obtain ⟨c, hc, h⟩ := h
  exact theorem_VII_11_3_of_stemSquare hu hw φ hφ
    (h ▸ stemSquare_odd_zsmul _ stemSquare_nuStem hc)

/-- Theorem VII.11.4 for a class `[φ]` with `H₈[φ] = 1`. -/
theorem theorem_VII_11_4_of_stemSquare (hu : u ≤ m + 8) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 8), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : stemSquare 7 (by norm_num) (stableClass 7 (Nat.add_comm (m + 1) 7) φ) = 1) :
    ((u : ℤ) ≡ w [ZMOD 16] ∨ u = w + 4 ∧ ∃ (d : ℕ) (hu' : u + (d + 4) = m + 8)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 4), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        (¬ ∃ y : stableStem 3, stableClass 3 (Nat.add_comm (d + 1) 3) ψ = 2 • y) ∧
          ∀ g : stableStem 3, AddSubgroup.zmultiples g = ⊤ → ∃ c : ℤ, Odd c ∧
            stableClass 3 (Nat.add_comm (d + 1) 3) ψ = c • g) ∧ (u ≠ w → 8 ≤ u) := by
  obtain ⟨h1, h2⟩ := involution_sphereMap_eight hu hw φ hφ ((sq_eight_mapCone_ne_zero_iff φ).2 h)
  refine ⟨h1.imp id ?_, h2⟩
  rintro ⟨h3, d, hu', hw', ψ, hψ, hs⟩
  have h4 := (sq_four_mapCone_ne_zero_iff ψ).1 hs
  exact ⟨h3, d, hu', hw', ψ, hψ, not_two_nsmul_of_stemSquare _ h4,
    fun _ hg => exists_odd_zsmul_eq _ h4 hg⟩

/-- **Theorem VII.11.4** (p. 428). Let `φ : (Sᵐ⁺⁷, T_u) → (Sᵐ, T_w)` be equivariant and suppose that
`[φ] ∈ π₇ˢ` is an odd multiple of a generator. Then either `u - w ≡ 0 (mod 16)` or `u - w = 4`. In
the latter case `[φ^G] ∈ π₃ˢ` is not divisible by two, and it is an odd multiple of every generator
of `π₃ˢ`. Moreover, if `u ≠ w`, then `u ≥ 8`.

Here `φ^G = ψ : Sᵈ⁺³ → Sᵈ`, `d = m - w`. A generator is an element whose multiples are the whole
group. The conclusion of the book, that `[φ^G]` is an odd multiple of a generator, is this one
together with the existence of a generator of `π₃ˢ ≈ ℤ₂₄`, which is not proved here. -/
theorem theorem_VII_11_4_stem (hu : u ≤ m + 8) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 8), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : ∃ g : stableStem 7, AddSubgroup.zmultiples g = ⊤ ∧ ∃ c : ℤ, Odd c ∧
      stableClass 7 (Nat.add_comm (m + 1) 7) φ = c • g) :
    ((u : ℤ) ≡ w [ZMOD 16] ∨ u = w + 4 ∧ ∃ (d : ℕ) (hu' : u + (d + 4) = m + 8)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 4), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        (¬ ∃ y : stableStem 3, stableClass 3 (Nat.add_comm (d + 1) 3) ψ = 2 • y) ∧
          ∀ g : stableStem 3, AddSubgroup.zmultiples g = ⊤ → ∃ c : ℤ, Odd c ∧
            stableClass 3 (Nat.add_comm (d + 1) 3) ψ = c • g) ∧ (u ≠ w → 8 ≤ u) := by
  obtain ⟨g, hg, c, hc, h⟩ := h
  exact theorem_VII_11_4_of_stemSquare hu hw φ hφ
    (h ▸ stemSquare_eq_one_of_odd_generator _ stemSquare_sigmaStem hg hc)

/-- **Theorem VII.11.4 for the Hopf class `σ`** (p. 428): the statement of `theorem_VII_11_4_stem`
for `[φ]` an odd multiple of the class `σ ∈ π₇ˢ` of the Hopf construction of the Cayley numbers. -/
theorem theorem_VII_11_4_sigma (hu : u ≤ m + 8) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 8), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (h : ∃ c : ℤ, Odd c ∧ stableClass 7 (Nat.add_comm (m + 1) 7) φ = c • sigmaStem) :
    ((u : ℤ) ≡ w [ZMOD 16] ∨ u = w + 4 ∧ ∃ (d : ℕ) (hu' : u + (d + 4) = m + 8)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 4), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        (¬ ∃ y : stableStem 3, stableClass 3 (Nat.add_comm (d + 1) 3) ψ = 2 • y) ∧
          ∀ g : stableStem 3, AddSubgroup.zmultiples g = ⊤ → ∃ c : ℤ, Odd c ∧
            stableClass 3 (Nat.add_comm (d + 1) 3) ψ = c • g) ∧ (u ≠ w → 8 ≤ u) := by
  obtain ⟨c, hc, h⟩ := h
  exact theorem_VII_11_4_of_stemSquare hu hw φ hφ
    (h ▸ stemSquare_odd_zsmul _ stemSquare_sigmaStem hc)

/-- **Exercise VII.7** (p. 429). For `r = 1`, `3` or `7` let `φ : (Sᵐ⁺ʳ, T_u) → (Sᵐ, T_w)` be
equivariant, where `[φ] ∈ π_rˢ` is an odd multiple of a generator `g`, and `u ≤ r`. Then `u = w`,
and `[φ^G] ∈ π_rˢ` is also an odd multiple of `g`. Here `φ^G = ψ : Sᵈ⁺ʳ → Sᵈ`, `d = m - w`. -/
theorem exercise_VII_7_stem {r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 7) (hu : u ≤ r) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + (r + 1)), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x)) {g : stableStem r}
    (hg : AddSubgroup.zmultiples g = ⊤)
    (h : ∃ c : ℤ, Odd c ∧ stableClass r (by omega) φ = c • g) :
    u = w ∧ ∃ (d : ℕ) (hu' : u + (d + (r + 1)) = m + (r + 1)) (hw' : w + (d + 1) = m + 1)
      (ψ : C(UnitSphere (d + (r + 1)), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        ∃ c : ℤ, Odd c ∧ stableClass r (by omega) ψ = c • g := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨y, hy⟩ : ∃ y : stableStem r, stemSquare r hr1 y = 1 := by
    rcases hr with rfl | rfl | rfl
    · exact bijective_stemSquare_one.2 1
    · exact ⟨_, stemSquare_nuStem⟩
    · exact ⟨_, stemSquare_sigmaStem⟩
  obtain ⟨c, hc, h⟩ := h
  have h1 := stemSquare_eq_one_of_odd_generator hr1 hy hg hc
  rw [← h, stemSquare_stableClass_eq_one_iff hr1 _ (Nat.add_comm (r + 1) m)] at h1
  obtain ⟨h2, d, hu', hw', ψ, hψ, hs⟩ := exercise_VII_7 hu hw φ hφ h1
  exact ⟨h2, d, hu', hw', ψ, hψ, exists_odd_zsmul_eq hr1
    ((stemSquare_stableClass_eq_one_iff hr1 _ (Nat.add_comm (r + 1) d) ψ).2 hs) hg⟩

end CompactTransformationGroups
