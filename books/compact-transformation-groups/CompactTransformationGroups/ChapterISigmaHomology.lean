module

public import TopComb.TransformationGroups.LensSpaceSigma
public import TopComb.TransformationGroups.SigmaHomology.NonOrthogonal
public import TopComb.TransformationGroups.SigmaHomology.Theta
public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskSigma

/-!
# The homology of `Σ_k^{2n-1}` and the nonorthogonal actions: Section I.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section I.7 (pp. 50–55).

Encodings. The spaces and groups are those of
`CompactTransformationGroups/ChapterISigmaSpaces.lean`:
`Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, `S^{n-1} × S^{n-1}` is `TopComb.SigmaTorus n` and `O(n)`
is `Matrix.orthogonalGroup (Fin n) ℝ`. `S^{n-1}` is `TopComb.UnitSph n`. Homology is singular
homology with integral coefficients, `TopComb.IntegralHomology q X`, and `f_*` is
`TopComb.IntegralHomology.push q f`. `O(r)` and `SO(r)` are the subgroups
`TopComb.orthogonalStabilizer n (n - r)` and `TopComb.specialStabilizer n (n - r)` of `O(n)` acting
on the last `r` coordinates.

"Equivalent to an orthogonal action on a sphere" is `TopComb.IsOrthogonalSphere G X`: there are a
finite-dimensional real inner product space `V`, a homomorphism `ρ` of `G` into the linear
isometries of `V` and a homeomorphism `e` of `X` onto the unit sphere of `V` with
`e(g x) = ρ(g) e(x)`. The homomorphism is not required to be continuous and the dimension of `V`
is arbitrary, so that the negative statements are as strong as possible. They hold for all `n` and
`k`, whether or not `Σ_k^{2n-1}` is a sphere.

* The maps `θ : S^{n-1} → O(n)` with `θ_{gx} = g θ_x g⁻¹` (p. 50): `remark_I_7_theta`.
* The matrices of `φ_*` and `φ_*^k` (p. 51): `remark_I_7_phi_homology`,
  `remark_I_7_phi_homology_powers`.
* The homology of `Σ_k^{2n-1}` (p. 52): `remark_I_7_homology_even`, `remark_I_7_homology_odd_even`,
  `remark_I_7_homology_odd_odd`, `remark_I_7_homology_zero`.
* `Σ_k^{2n-1}` is simply connected for `n ≥ 3` (p. 52): `remark_I_7_simplyConnected`.
* The actions that are not orthogonal (pp. 52–54): `remark_I_7_not_orthogonal`,
  `remark_I_7_not_orthogonal_restrict`.
* The `O(3)`-actions on `S⁵` (pp. 53–54): `remark_I_7_five_sphere`.
* `Σ_k^1` (p. 55): `remark_I_7_sigma_one_dim`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TopComb IntegralHomology TauCeti

namespace CompactTransformationGroups

/-- **The equivariant maps `θ : S^{n-1} → O(n)`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 50), `O(n)` acting on itself by conjugation: a map `θ` has
`θ_{gx} = g θ_x g⁻¹` for all `g` and `x` if and only if it is one of the four maps `θ_x = 1`,
`θ_x = -1`, `θ_x =` the reflection through the hyperplane perpendicular to `x`, and `θ_x =` the
reflection through the line `ℝx`, `θ_x(v) = 2(x · v)x - v`. The continuity of `θ` is not needed: the
case is the same for all `x` since `O(n)` is transitive on `S^{n-1}`. The last map is continuous,
and for `n ≥ 2` no two of the four maps agree at any point. -/
theorem remark_I_7_theta {n : ℕ} :
    (∀ θ : UnitSph n → orthogonalGroup (Fin n) ℝ,
      (∀ (g : orthogonalGroup (Fin n) ℝ) (x y : UnitSph n),
          (y : EuclideanSpace ℝ (Fin n)) = g • (x : EuclideanSpace ℝ (Fin n)) →
            θ y = g * θ x * g⁻¹) ↔
        (∀ (x : UnitSph n) (v : EuclideanSpace ℝ (Fin n)), θ x • v = v) ∨
        (∀ (x : UnitSph n) (v : EuclideanSpace ℝ (Fin n)), θ x • v = -v) ∨
        (∀ (x : UnitSph n) (v : EuclideanSpace ℝ (Fin n)), θ x • v = -sigmaTheta x.1 v) ∨
        ∀ (x : UnitSph n) (v : EuclideanSpace ℝ (Fin n)), θ x • v = sigmaTheta x.1 v) ∧
    (∃ θ : UnitSph n → orthogonalGroup (Fin n) ℝ, Continuous θ ∧
      ∀ (x : UnitSph n) (v : EuclideanSpace ℝ (Fin n)), θ x • v = sigmaTheta x.1 v) ∧
    (2 ≤ n → ∀ x : UnitSph n, (∃ v : EuclideanSpace ℝ (Fin n), v ≠ -v) ∧
      (∃ v : EuclideanSpace ℝ (Fin n), v ≠ sigmaTheta x.1 v) ∧
        ∃ v : EuclideanSpace ℝ (Fin n), v ≠ -sigmaTheta x.1 v) :=
  ⟨equivariant_theta_iff, ⟨_, continuous_sigmaThetaOrthogonal, sigmaThetaOrthogonal_smul⟩,
    fun hn x => sigmaTheta_cases_distinct hn x⟩

/-- **The matrix of `φ_*`** (Bredon, *Introduction to Compact Transformation Groups*, Section I.7,
p. 51). Let `n ≥ 2`, `* ∈ S^{n-1}`, and let `α`, `β : H_{n-1}(S^{n-1}) → H_{n-1}(S^{n-1} × S^{n-1})`
be induced by `x ↦ (x, *)` and `y ↦ (*, y)`. Then `(x, y) ↦ α(x) + β(y)` is an isomorphism, and
`φ_* α = (1 + (-1)ⁿ) α + β`, `φ_* β = (-1)^{n-1} α`. -/
theorem remark_I_7_phi_homology {n : ℕ} (hn : 2 ≤ n) (u : UnitSph n) :
    Nonempty (IntegralHomology (n - 1) (UnitSph n) ≃+ ℤ) ∧
    (∃ e : (IntegralHomology (n - 1) (UnitSph n) × IntegralHomology (n - 1) (UnitSph n)) ≃+
        IntegralHomology (n - 1) (SigmaTorus n),
      ∀ p, e p = push (n - 1) (SigmaTorus.inlSphere u) p.1 +
        push (n - 1) (SigmaTorus.inrSphere u) p.2) ∧
    (∀ x, push (n - 1) (sigmaPhiMap n 1) (push (n - 1) (SigmaTorus.inlSphere u) x) =
      (1 + (-1 : ℤ) ^ n) • push (n - 1) (SigmaTorus.inlSphere u) x +
        push (n - 1) (SigmaTorus.inrSphere u) x) ∧
    ∀ y, push (n - 1) (sigmaPhiMap n 1) (push (n - 1) (SigmaTorus.inrSphere u) y) =
      (-1 : ℤ) ^ (n - 1) • push (n - 1) (SigmaTorus.inlSphere u) y :=
  ⟨UnitSph.nonempty_addEquiv_int hn, ⟨SigmaTorus.homologyEquiv hn u, fun _ => rfl⟩,
    push_sigmaPhi_inlSphere hn u, push_sigmaPhi_inrSphere hn u⟩

/-- **The powers of `φ_*`** (Bredon, *Introduction to Compact Transformation Groups*, Section I.7,
p. 51), in the coordinates `p₁_*`, `p₂_*` of `H_{n-1}(S^{n-1} × S^{n-1}) = ℤ²`, `n ≥ 2`, `k ∈ ℤ`.
For even `n` the matrix of `φ_*^k` is `[[1 + k, -k], [k, 1 - k]]`; for odd `n` it is the identity
for even `k` and `[[0, 1], [1, 0]]` for odd `k`. -/
theorem remark_I_7_phi_homology_powers {n : ℕ} (hn : 2 ≤ n) (k : ℤ)
    (z : IntegralHomology (n - 1) (SigmaTorus n)) :
    (Even n →
      push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          (1 + k) • push (n - 1) (SigmaTorus.fstMap n) z -
            k • push (n - 1) (SigmaTorus.sndMap n) z ∧
        push (n - 1) (SigmaTorus.sndMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          k • push (n - 1) (SigmaTorus.fstMap n) z +
            (1 - k) • push (n - 1) (SigmaTorus.sndMap n) z) ∧
    (Odd n → Even k → push (n - 1) (sigmaPhiMap n k) z = z) ∧
    (Odd n → Odd k →
      push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          push (n - 1) (SigmaTorus.sndMap n) z ∧
        push (n - 1) (SigmaTorus.sndMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          push (n - 1) (SigmaTorus.fstMap n) z) :=
  ⟨fun he => push_sigmaPhi_zpow_of_even hn he k z,
    fun ho => (push_sigmaPhi_zpow_of_odd hn ho k z).1,
    fun ho => (push_sigmaPhi_zpow_of_odd hn ho k z).2⟩

/-- **The homology of `Σ_k^{4m-1}`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 52), `m ≥ 1`, `k ≠ 0`: `ℤ` in the degrees `0` and `4m - 1`, `ℤ/k` in the degree
`2m - 1`, and `0` in all other degrees. -/
theorem remark_I_7_homology_even {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : k ≠ 0) :
    Nonempty (IntegralHomology 0 (SigmaSpace (2 * m) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (4 * m - 1) (SigmaSpace (2 * m) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (2 * m - 1) (SigmaSpace (2 * m) k) ≃+ ZMod k.natAbs) ∧
    ∀ p, p ≠ 0 → p ≠ 2 * m - 1 → p ≠ 4 * m - 1 →
      Subsingleton (IntegralHomology p (SigmaSpace (2 * m) k)) := by
  have hn : 2 ≤ 2 * m := by omega
  have h : 2 * (2 * m) - 1 = 4 * m - 1 := by omega
  refine ⟨SigmaSpace.nonempty_addEquiv_int_zero hn k, h ▸ SigmaSpace.nonempty_addEquiv_int_top hn k,
    SigmaSpace.nonempty_addEquiv_zmod hn (even_two_mul m) k, fun p h₀ h₁ h₂ => ?_⟩
  by_cases h₃ : p = 2 * m
  · subst h₃
    exact SigmaSpace.subsingleton_homology_self hn (even_two_mul m) hk
  · exact SigmaSpace.subsingleton_homology hn k h₀ h₁ h₃ (h ▸ h₂)

/-- **The homology of `Σ_{2i}^{4m+1}`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 52), `m ≥ 1`: `ℤ` in the degrees `0`, `2m`, `2m + 1` and `4m + 1`, and `0` in all
other degrees, as for `S^{2m} × S^{2m+1}`. -/
theorem remark_I_7_homology_odd_even {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : Even k) :
    Nonempty (IntegralHomology 0 (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (2 * m) (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (2 * m + 1) (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (4 * m + 1) (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    ∀ p, p ≠ 0 → p ≠ 2 * m → p ≠ 2 * m + 1 → p ≠ 4 * m + 1 →
      Subsingleton (IntegralHomology p (SigmaSpace (2 * m + 1) k)) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have h : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
  obtain ⟨h₁, h₂⟩ := SigmaSpace.nonempty_addEquiv_int hn (.inr ⟨odd_two_mul_add_one m, hk⟩)
  exact ⟨SigmaSpace.nonempty_addEquiv_int_zero hn k, h₁, h₂,
    h ▸ SigmaSpace.nonempty_addEquiv_int_top hn k,
    fun p h₀ h₁ h₂ h₃ => SigmaSpace.subsingleton_homology hn k h₀ h₁ h₂ (h ▸ h₃)⟩

/-- **`Σ_{2i+1}^{4m+1}` is a homology `(4m + 1)`-sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 52), `m ≥ 1`: its homology is `ℤ` in the degrees `0` and
`4m + 1` and `0` in all other degrees. -/
theorem remark_I_7_homology_odd_odd {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : Odd k) :
    Nonempty (IntegralHomology 0 (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (4 * m + 1) (SigmaSpace (2 * m + 1) k) ≃+ ℤ) ∧
    ∀ p, p ≠ 0 → p ≠ 4 * m + 1 → Subsingleton (IntegralHomology p (SigmaSpace (2 * m + 1) k)) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have h : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
  exact ⟨SigmaSpace.nonempty_addEquiv_int_zero hn k,
    h ▸ SigmaSpace.nonempty_addEquiv_int_top hn k,
    fun p h₀ h₁ => SigmaSpace.subsingleton_homology_of_odd hn (odd_two_mul_add_one m) hk h₀
      (h ▸ h₁)⟩

/-- **The homology of `Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ`**, `n ≥ 2`, the case `k = 0` of the table
(Bredon, *Introduction to Compact Transformation Groups*, Section I.7, p. 52): `ℤ` in the degrees
`0`, `n - 1`, `n` and `2n - 1`, and `0` in all other degrees. -/
theorem remark_I_7_homology_zero {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (IntegralHomology 0 (SigmaSpace n 0) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (n - 1) (SigmaSpace n 0) ≃+ ℤ) ∧
    Nonempty (IntegralHomology n (SigmaSpace n 0) ≃+ ℤ) ∧
    Nonempty (IntegralHomology (2 * n - 1) (SigmaSpace n 0) ≃+ ℤ) ∧
    ∀ p, p ≠ 0 → p ≠ n - 1 → p ≠ n → p ≠ 2 * n - 1 →
      Subsingleton (IntegralHomology p (SigmaSpace n 0)) :=
  have h := SigmaSpace.nonempty_addEquiv_int hn (.inl rfl)
  ⟨SigmaSpace.nonempty_addEquiv_int_zero hn 0, h.1, h.2,
    SigmaSpace.nonempty_addEquiv_int_top hn 0, fun _ => SigmaSpace.subsingleton_homology hn 0⟩

/-- **`Σ_k^{2n-1}` is simply connected** for `n ≥ 3` (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 52). -/
theorem remark_I_7_simplyConnected {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    SimplyConnectedSpace (SigmaSpace n k) :=
  SigmaSpace.simplyConnectedSpace hn k

/-- **The `O(n)`-actions on `Σ_k^{2n-1}` are not orthogonal** (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, pp. 52–54). For `n ≥ 2` the `O(n)`-space `Σ_k^{2n-1}` is
equivalent to the unit sphere of an orthogonal representation if and only if `k = ±1`. In
particular the actions on the homology spheres `Σ_{2i+1}^{4m+1}`, `i ≥ 1`, are not orthogonal. -/
theorem remark_I_7_not_orthogonal {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    IsOrthogonalSphere (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ↔ k.natAbs = 1 :=
  isOrthogonalSphere_sigmaSpace_iff hn

/-- **The restrictions to `O(r)` and `SO(r)`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 54). Let `k ≠ ±1`. For `m ≥ 1` and `1 ≤ r ≤ 2m + 1` the restriction of the
action on `Σ_k^{4m+1}` to `O(r)` is not orthogonal, and for `m ≥ 2` and `3 ≤ r ≤ 2m + 1` the
restriction to `SO(r)` is not orthogonal. -/
theorem remark_I_7_not_orthogonal_restrict {m r : ℕ} (hr : r ≤ 2 * m + 1) {k : ℤ}
    (hk : k.natAbs ≠ 1) :
    (1 ≤ m → 1 ≤ r → ¬IsOrthogonalSphere (orthogonalStabilizer (2 * m + 1) (2 * m + 1 - r))
      (SigmaSpace (2 * m + 1) k)) ∧
    (2 ≤ m → 3 ≤ r → ¬IsOrthogonalSphere (specialStabilizer (2 * m + 1) (2 * m + 1 - r))
      (SigmaSpace (2 * m + 1) k)) :=
  ⟨fun hm h₁ => not_isOrthogonalSphere_orthogonalStabilizer (by omega) (odd_two_mul_add_one m) hk
      (by omega),
    fun hm h₃ => not_isOrthogonalSphere_specialStabilizer (by omega) (odd_two_mul_add_one m) hk
      (by omega)⟩

/-- **The `O(3)`-actions on `S⁵`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, pp. 53–54). For odd `k ≥ 1` the space `Σ_k^5` is homeomorphic to `S⁵`, by a
homeomorphism that is equivariant for `SO(3)` and the diagonal action of `SO(3)` on
`S⁵ ⊆ ℝ³ × ℝ³`; `O(3)` and `SO(3)` have the same orbits on it; the fixed point set of `O(1)` is the
lens space `L(k, 1)`; and for `k > 1` the action of `O(3)` is not orthogonal. -/
theorem remark_I_7_five_sphere {k : ℕ} [NeZero k] (hk : Odd k) :
    Nonempty (EquivariantHomeomorph (specialOrthogonalGroup (Fin 3) ℝ) (SigmaSpace 3 k)
      (RoundSphere 3)) ∧
    (∀ z : SigmaSpace 3 k,
      orbit (specialOrthogonalGroup (Fin 3) ℝ) z = orbit (orthogonalGroup (Fin 3) ℝ) z) ∧
    Nonempty (fixedPoints (orthogonalStabilizer 3 2) (SigmaSpace 3 k) ≃ₜ LensSpace k ![1, 1]) ∧
    (1 < k → ¬IsOrthogonalSphere (orthogonalGroup (Fin 3) ℝ) (SigmaSpace 3 k)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigmaSpace_lensSpace k
  refine ⟨nonempty_equivariantHomeomorph_sigmaSpace_roundSphere (by exact_mod_cast hk),
    orbit_specialOrthogonal_sigmaSpace,
    ⟨(SigmaSpace.fixedOrthogonalHomeomorph (by omega) k).symm.trans e⟩, fun h h' => ?_⟩
  have := (isOrthogonalSphere_sigmaSpace_iff (by omega)).1 h'
  rw [Int.natAbs_natCast] at this
  omega

/-- **`Σ_k^1`** (Bredon, *Introduction to Compact Transformation Groups*, Section I.7, p. 55) is a
circle for odd `k` and the union of two disjoint circles for even `k`. -/
theorem remark_I_7_sigma_one_dim (k : ℤ) :
    (Odd k → Nonempty (SigmaSpace 1 k ≃ₜ Circle)) ∧
      (Even k → Nonempty (SigmaSpace 1 k ≃ₜ UnitSph 1 × Circle) ∧ Nat.card (UnitSph 1) = 2) :=
  ⟨SigmaSpace.nonempty_homeomorph_circle, SigmaSpace.nonempty_homeomorph_two_circles⟩

end CompactTransformationGroups
