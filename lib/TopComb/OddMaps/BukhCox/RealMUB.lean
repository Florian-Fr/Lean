module

public import TopComb.OddMaps.BukhCox.CharacterSum
public import TopComb.OddMaps.BukhCox.MUB

/-!
# Real mutually unbiased bases from quadratic functions over `ZMod 2`

The construction of Cameron and Seidel used in Section 3 of Bukh–Cox, arXiv:1803.02949. Let `V`
be a finite `ZMod 2`-vector space with a pairing `⟨a, x⟩` that has no nonzero vector orthogonal
to everything. A function `Q : V → ZMod 2` gives the orthonormal basis of `ℝ^V` of the vectors
`x ↦ (-1)^{Q x + ⟨a, x⟩} / √|V|`, one for each `a ∈ V`. If the polarizations of the functions
`Q` in a family pairwise sum to bilinear forms with trivial radical, then these bases together
with the standard basis are mutually unbiased: the quadratic character sum has absolute value
`√|V|` (`abs_sum_sgn2`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace TopComb.OddMaps.BukhCox

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable (pair : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)

/-- The vector `x ↦ (-1)^{Q x + ⟨a, x⟩} / √|V|` of `ℝ^V`. -/
def charVec (Q : V → ZMod 2) (a : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun x => sgn2 (Q x + pair a x) / Real.sqrt (Fintype.card V)

theorem charVec_apply (Q : V → ZMod 2) (a x : V) :
    charVec pair Q a x = sgn2 (Q x + pair a x) / Real.sqrt (Fintype.card V) := rfl

theorem inner_charVec (Q R : V → ZMod 2) (a b : V) :
    ⟪charVec pair Q a, charVec pair R b⟫_ℝ =
      (∑ x, sgn2 (Q x + R x + pair (a + b) x)) / Fintype.card V := by
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
    Real.mul_self_sqrt hc.le
  simp only [PiLp.inner_apply, charVec_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [div_mul_div_comm, hs, ← sgn2_add]
  congr 2
  simp only [map_add, LinearMap.add_apply]
  ring

variable {pair}

theorem orthonormal_charVec (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0) (Q : V → ZMod 2) :
    Orthonormal ℝ (charVec pair Q) := by
  classical
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_charVec]
  have hQ : ∀ x, Q x + Q x + pair (a + b) x = pair (a + b) x := fun x => by
    rw [ZModModule.add_self, zero_add]
  simp only [hQ]
  split_ifs with hab
  · subst hab
    simp [ZModModule.add_self, sgn2_zero, hc.ne']
  · have hne : a + b ≠ 0 := fun h => hab (by
      rw [← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self]; exact h)
    obtain ⟨x, hx⟩ := hpair _ hne
    have hf : pair (a + b) ≠ 0 := fun h => hx (by rw [h, LinearMap.zero_apply])
    rw [sum_sgn2_linear _ hf, zero_div]

/-- The orthonormal basis of `ℝ^V` attached to a function `Q : V → ZMod 2`. -/
def charBasis (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0) (Q : V → ZMod 2) :
    OrthonormalBasis V ℝ (EuclideanSpace ℝ V) :=
  have : Nonempty V := ⟨0⟩
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_charVec hpair Q)
      (by simp)).toOrthonormalBasis
    (by simpa using orthonormal_charVec hpair Q)

theorem charBasis_apply (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0) (Q : V → ZMod 2) (a : V) :
    charBasis hpair Q a = charVec pair Q a := by
  simp [charBasis]

/-- Two bases from functions whose polarizations sum to a form with trivial radical are
unbiased. -/
theorem abs_inner_charVec {Q R : V → ZMod 2} {β γ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2}
    (hQ : ∀ x z, Q (x + z) = Q x + Q z + β x z) (hR : ∀ x z, R (x + z) = R x + R z + γ x z)
    (hβγ : ∀ z, z ≠ 0 → ∃ x, (β + γ) x z ≠ 0) (a b : V) :
    |⟪charVec pair Q a, charVec pair R b⟫_ℝ| = 1 / Real.sqrt (Fintype.card V) := by
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [inner_charVec, abs_div, abs_sum_sgn2 _ (β + γ) ?_ hβγ, abs_of_pos hc]
  · rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
      Real.mul_self_sqrt hc.le]
  · intro x z
    simp only [hQ, hR, map_add, LinearMap.add_apply]
    ring

variable [DecidableEq V]

/-- The standard basis is unbiased with respect to every basis `charVec pair Q`. -/
theorem abs_inner_single_charVec (Q : V → ZMod 2) (a x : V) :
    |⟪EuclideanSpace.single x (1 : ℝ), charVec pair Q a⟫_ℝ| = 1 / Real.sqrt (Fintype.card V) := by
  rw [EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, charVec_apply]
  rw [abs_div, abs_sgn2, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The standard basis together with the bases `charBasis (Q i)`, indexed by `Option ι`. -/
def mubFamily {ι : Type*} (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0) (Q : ι → V → ZMod 2) :
    Option ι → OrthonormalBasis V ℝ (EuclideanSpace ℝ V)
  | none => EuclideanSpace.basisFun V ℝ
  | some i => charBasis hpair (Q i)

/-- **Cameron–Seidel** (Section 3 / Theorem 21 of arXiv:1803.02949). The standard basis and the
bases of a family of functions whose polarizations pairwise sum to forms with trivial radical are
mutually unbiased. -/
theorem abs_inner_mubFamily {ι : Type*} (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0)
    (Q : ι → V → ZMod 2) (β : ι → V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hQ : ∀ i x z, Q i (x + z) = Q i x + Q i z + β i x z)
    (hβ : ∀ i j, i ≠ j → ∀ z, z ≠ 0 → ∃ x, (β i + β j) x z ≠ 0)
    {o o' : Option ι} (hoo : o ≠ o') (x y : V) :
    |⟪mubFamily hpair Q o x, mubFamily hpair Q o' y⟫_ℝ| = 1 / Real.sqrt (Fintype.card V) := by
  rcases o with _ | i <;> rcases o' with _ | j
  · exact absurd rfl hoo
  · simp only [mubFamily, EuclideanSpace.basisFun_apply, charBasis_apply]
    exact abs_inner_single_charVec (Q j) y x
  · simp only [mubFamily, EuclideanSpace.basisFun_apply, charBasis_apply]
    rw [real_inner_comm]
    exact abs_inner_single_charVec (Q i) x y
  · simp only [mubFamily, charBasis_apply]
    exact abs_inner_charVec (hQ i) (hQ j) (hβ i j fun h => hoo (by rw [h])) x y

/-- The Cameron–Seidel bases as a family of `ℓ` mutually unbiased orthonormal bases of `ℝ^k`
in the indexing of Lemma 20 of arXiv:1803.02949. -/
theorem exists_mutuallyUnbiased_of_quadratic {ι : Type*} [Fintype ι]
    (hpair : ∀ c, c ≠ 0 → ∃ x, pair c x ≠ 0)
    (Q : ι → V → ZMod 2) (β : ι → V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hQ : ∀ i x z, Q i (x + z) = Q i x + Q i z + β i x z)
    (hβ : ∀ i j, i ≠ j → ∀ z, z ≠ 0 → ∃ x, (β i + β j) x z ≠ 0)
    {k ℓ : ℕ} (hk : Fintype.card V = k) (hℓ : Fintype.card ι + 1 = ℓ) :
    ∃ B : Fin ℓ → OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)),
      IsMutuallyUnbiased B := by
  subst hk hℓ
  let eV := Fintype.equivFin V
  let eO : Option ι ≃ Fin (Fintype.card ι + 1) :=
    (Fintype.equivFin (Option ι)).trans (finCongr (Fintype.card_option))
  refine ⟨fun o => ((mubFamily hpair Q (eO.symm o)).reindex eV).map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eV), ?_⟩
  intro a b hab i j
  simp only [OrthonormalBasis.map_apply, OrthonormalBasis.reindex_apply,
    LinearIsometryEquiv.inner_map_map]
  rw [abs_inner_mubFamily hpair Q β hQ hβ (fun h => hab (eO.symm.injective h))]

end TopComb.OddMaps.BukhCox
