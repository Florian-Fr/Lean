module

public import TopComb.Index.Products.Basic
public import TopComb.Cohomology.Projective.Detection

@[expose] public section

/-!
# Borsuk–Ulam for `(ℤ/2)^k` acting on products of spheres

Let `(ℤ/2)^k` act on `S^{n₀} × ⋯ × S^{n_{k-1}}`, generator `i` acting antipodally on factor `i`,
and let `ℝ^N`, `N = ∑ nᵢ`, be the sum of the one-dimensional representations given by characters
`χ_j ⊆ {0, …, k-1}`: coordinate `j` changes sign under generator `i` if and only if `i ∈ χ_j`. If
the coefficient of `u₀^{n₀} ⋯ u_{k-1}^{n_{k-1}}` in `∏ⱼ ∑_{i ∈ χ_j} uᵢ` is odd, every continuous
equivariant map `∏ S^{nᵢ} → ℝ^N` has a zero (`Products.exists_zero_sphere`). Zero-dimensional
factors `S⁰` are allowed.

`Products.exists_zero_sphere_le`: the same with fewer coordinates, when some multidegree
`α ≤ n` of total degree `N` has an odd coefficient (by restriction to equatorial subspheres).

The spheres are the instance `hᵢ = nᵢ` of `Products.exists_zero_of_heights`: the antipodal cover
`S^n → ℝP^n` has characteristic class of exact height `n` (`Geometry.antipodal_power_iff`).
-/

noncomputable section

namespace TopComb.Products

open Examples TopComb.Geometry Height

/-- The characteristic class of the antipodal cover `Sⁿ → ℝPⁿ` has nonzero `n`-th power
(including `n = 0`, where the power is the unit class). -/
theorem mono_antipodalClass_ne_zero (n : ℕ) : mono (antipodalClass n) n ≠ 0 := by
  cases n with
  | zero => exact one_ne_zero
  | succ m => exact (antipodal_power_iff (m+1) m).mpr (Nat.lt_succ_self m)

/-- The characteristic class of the antipodal cover `Sⁿ → ℝPⁿ` has vanishing `(n+1)`-st
power. -/
theorem mono_antipodalClass_succ (n : ℕ) : mono (antipodalClass n) (n+1) = 0 := by
  by_contra h
  exact lt_irrefl n ((antipodal_power_iff n n).mp h)

/-- **Borsuk–Ulam for products of spheres with character targets.** Let generator `i` of
`(ℤ/2)^k` act antipodally on the factor `S^{nᵢ}` of `∏ S^{nᵢ}`, let `χ : Fin N → Finset (Fin k)`
with `N = ∑ nᵢ`, and suppose the number of choice functions `choiceCount n χ` (the coefficient
of `u^n` in `∏ⱼ ∑_{i ∈ χ j} uᵢ`, `choiceCount_eq_coeff`) is odd. Then every continuous
`F : ∏ S^{nᵢ} → ℝ^N` whose coordinate `j` changes sign under generator `i` exactly when
`i ∈ χ j` has a zero.

With all characters full this is Proposition 3.2 of arXiv:2010.11996 for spheres; with two
factors and the characters `{0,1}`, `{0}`, `{1}` it is Lemma 3.3 of arXiv:2010.11996 (Lemma 4.2
of arXiv:2107.09816). -/
theorem exists_zero_sphere {k N : ℕ} (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (hN : N = ∑ i, n i) (hodd : Odd (choiceCount n χ))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 := by
  obtain ⟨x, hx⟩ := exists_zero_of_heights (fun i => antipodal_principal (n i)) n
    (fun i => mono_antipodalClass_ne_zero (n i)) (fun i => mono_antipodalClass_succ (n i)) χ hN
    hodd (fun x j => F x j) (by fun_prop)
    (fun x i j => by simpa only [TauCeti.Sphere.neg_one_smul] using heq x i j)
  exact ⟨x, by ext j; exact congrFun hx j⟩

/-- The odd isometric embedding of `Sᵐ` into `Sⁿ` for `m ≤ n`, onto an equatorial subsphere. -/
theorem exists_sphere_embedding {m n : ℕ} (h : m ≤ n) :
    ∃ ι : C(Sphere m, Sphere n), ∀ x, ι (-x) = -ι x := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (m+1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using h)
  have lands (x : Sphere m) : L x ∈ Metric.sphere 0 1 := by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometry.norm_map] using x.property
  exact ⟨⟨fun x => ⟨L x, lands x⟩, (L.continuous.comp continuous_subtype_val).subtype_mk lands⟩,
    fun x => Subtype.ext (L.map_neg x)⟩

/-- **Borsuk–Ulam for products of spheres, fewer coordinates.** As `exists_zero_sphere`, for a
target of dimension `N = ∑ αᵢ` with `α ≤ n`, when the coefficient of `u^α` is odd: restrict to
equatorial subspheres `S^{αᵢ} ⊆ S^{nᵢ}`. -/
theorem exists_zero_sphere_le {k N : ℕ} (n α : Fin k → ℕ) (hα : α ≤ n)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, α i) (hodd : Odd (choiceCount α χ))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 := by
  choose ι hι using fun i => exists_sphere_embedding (hα i)
  let G (y : ∀ i, Sphere (α i)) : EuclideanSpace ℝ (Fin N) := F fun i => ι i (y i)
  have hG : Continuous G :=
    hF.comp (continuous_pi fun i => (ι i).continuous.comp (continuous_apply i))
  obtain ⟨y, hy⟩ := exists_zero_sphere α χ hN hodd G hG fun y i j => by
    have hup : (fun l => ι l (Function.update y i (-y i) l)) =
        Function.update (fun l => ι l (y l)) i (-ι i (y i)) := by
      funext l
      rw [Function.apply_update (fun l => ι l) y i (-y i) l, hι]
    simp only [G, hup]
    exact heq _ i j
  exact ⟨_, hy⟩

end TopComb.Products
