module

public import TopComb.TransformationGroups.BrieskornManifolds.CoordinateCharts
public import TopComb.TransformationGroups.BrieskornManifolds.RotatingPageData
public import TopComb.TransformationGroups.BrieskornPages.BrieskornLinking

/-!
# Page data of Brieskorn manifolds

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (pp. 339–342). Let `W_a` be
the Brieskorn manifold of dimension `2m + 1`, `m ≥ 2`, with the exponents `(3, 5, 2, …, 2)` or
`(3, 2, …, 2)`, let `a_k = 2`, and let `T` be the change of the sign of `z_k`.

* `TopComb.exists_positive_isAdaptedChart`: the positive charts for a function `γ` with `γ T = -γ`
  as adapted charts;
* `TopComb.Brieskorn.isDefiningFunction_coord`: `z_k` defines the fixed set of `T`;
* `TopComb.Brieskorn.exists_isAdaptedChart_coord`: positive charts adapted to `z_k`;
* `TopComb.Brieskorn.pageData_three_five`, `TopComb.Brieskorn.pageData_three`: the phase
  `z_k/|z_k|` has page data with one copy of the rational cohomology of a page, of dimension `8` and
  `2`; the monodromy has order dividing `15` and `3` and no invariant subspaces except `0` and the
  whole space, and the bilinear form is invariant and not zero.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function

open scoped Manifold ContDiff

namespace TopComb

section Charts

variable {k : ℕ}

theorem contDiff_planeRadius (ρ : ℝ) : ContDiff ℝ ∞ (planeRadius (k := k) ρ) := by
  have h : ∀ v : Euc (k + 2), 1 + ‖v‖ ^ 2 ≠ 0 := fun v => by positivity
  have h' : ∀ v : Euc (k + 2), √(1 + ‖v‖ ^ 2) ≠ 0 := fun v => Real.sqrt_ne_zero'.2 (by positivity)
  exact contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt h).inv h')

/-- **Positive adapted charts.** Let `T` be a smooth involution of a `(k + 2)`-manifold `M` with
connected fixed set, `o` and `oF` orientations of `M` and of the `k`-dimensional fixed set, and
`γ : M → ℂ` a smooth function with `γ T = -γ` whose differential is onto at the fixed points. There
is one `s`, the identity or the complex conjugation, such that each neighbourhood of each fixed
point `x` contains the image of a positive invariant chart `φ` with `φ(0) = x` that is adapted to
`γ` and `ℓ(v) = s(v_k + i v_{k+1})`. -/
theorem exists_positive_isAdaptedChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc (k + 2)) M] [IsManifold (𝓡 (k + 2)) ∞ M] {T : M → M} {γ : M → ℂ}
    (hT : Involutive T) (hsm : ContMDiff (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ T)
    (hγ : IsDefiningFunction (n := k + 2) T γ) (hγT : ∀ y, γ (T y) = -γ y)
    (o : FixedOrientation (𝓡 (k + 2)) (id : M → M) (k + 2))
    (oF : FixedOrientation (𝓡 (k + 2)) T k) :
    ∃ s : ℂ ≃ₗᵢ[ℝ] ℂ, (s = LinearIsometryEquiv.refl ℝ ℂ ∨ s = Complex.conjLIE) ∧
      ∀ x, T x = x → ∀ U ∈ 𝓝 x, ∃ φ : Euc (k + 2) → M, IsPositiveInvariantChart o oF φ ∧
        IsAdaptedChart γ ((s.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (lastPlane k)) φ ∧
          φ 0 = x ∧ ∀ v, φ v ∈ U := by
  have hF : IsPreconnected {x | T x = x} := by
    have h := hγ.isConnected.isPreconnected
    rwa [show {x | γ x = 0} = {x | T x = x} from ext hγ.eq_zero_iff] at h
  obtain ⟨s, hs, h⟩ := exists_positive_chart_lastPlane hT hsm hγ.contMDiff hγT
    (fun x hx => hγ.surjective_mfderiv x ((hγ.eq_zero_iff x).2 hx)) hF o oF
  refine ⟨s, hs, fun x hx U hU => ?_⟩
  obtain ⟨φ, h1, h2, h3, ρ, hρ, h4⟩ := h x hx U hU
  exact ⟨φ, h1, ⟨h1.isLocalDiffeomorph, h1.injective, _, contDiff_planeRadius ρ,
    planeRadius_pos hρ, h4⟩, h2, h3⟩

end Charts

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

section Manifold

variable [ha : ∀ i, NeZero (a i)] {n : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- **The coordinate `z_k` defines the fixed set of the change of its sign**, `a_k = 2`, if some
exponent `a_u`, `u ≠ k`, is prime to all exponents `a_j`, `j ≠ u, k`. -/
theorem isDefiningFunction_coord {k u : ι} (hk : a k = 2) (huk : u ≠ k)
    (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j)) (hι : 3 ≤ Fintype.card ι) :
    IsDefiningFunction (n := n) (signChange (a := a) hk) (coord k) where
  contMDiff := contMDiff_coord k
  eq_zero_iff _ := (signChange_eq_iff hk).symm
  surjective_mfderiv _ hx := surjective_mfderiv_coord hk hx
  isConnected := by
    have h := isConnected_fixed (fun i => (ha i).pos) hk huk hu hι
    rwa [show {z : Brieskorn a | signChange hk z = z} = {z | coord k z = 0} from
      ext fun z => signChange_eq_iff hk] at h

end Manifold

/-- **Charts of `W_a` adapted to `z_k`** at the fixed points of the change of its sign. -/
theorem exists_isAdaptedChart_coord [ha : ∀ i, NeZero (a i)] {m : ℕ}
    [hm : Fact (2 * Fintype.card ι = m + 2 + 3)] {k u : ι} (hk : a k = 2) (huk : u ≠ k)
    (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j))
    (o : FixedOrientation (𝓡 (m + 2)) (id : Brieskorn a → Brieskorn a) (m + 2))
    (oF : FixedOrientation (𝓡 (m + 2)) (signChange hk) m) :
    ∃ s : ℂ ≃ₗᵢ[ℝ] ℂ, (s = LinearIsometryEquiv.refl ℝ ℂ ∨ s = Complex.conjLIE) ∧
      ∀ x, signChange hk x = x → ∀ U ∈ 𝓝 x, ∃ φ : Euc (m + 2) → Brieskorn a,
        IsPositiveInvariantChart o oF φ ∧
        IsAdaptedChart (coord k) ((s.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (lastPlane m)) φ ∧
          φ 0 = x ∧ ∀ v, φ v ∈ U := by
  have h := hm.out
  exact exists_positive_isAdaptedChart (signChange_signChange hk) (contMDiff_signChange hk)
    (isDefiningFunction_coord hk huk hu (by omega)) (coord_signChange hk) o oF

/-! ### Page data -/

variable (ha : ∀ i, 0 < a i) {k : ι} {P : PhasedSpace (Brieskorn a)}

/-- **The monodromy of the phase `z_k/|z_k|`** on the cohomology of the page over the angle `α`: the
homomorphism of the rotation by `-2π`, the inverse of that of the rotation by `2π`. -/
def pageMonodromy (hP : P.IsGivenBy (coord k)) (m : ℕ) (α : ℝ) :
    FieldCohomology ℚ m (P.sector {Circle.exp α}) →ₗ[ℚ]
      FieldCohomology ℚ m (P.sector {Circle.exp α}) :=
  RotatingPhase.pageRotation (B := phase a ha k) hP ℚ m RotatingPhase.exp_neg_two_pi _

/-- **Page data of `W_a` for the exponents `(3, 5, 2, …, 2)`**: let `a_u = 3`, `a_v = 5` and
`a_j = 2` for the other of the `m + 2` coordinates, `m ≥ 2`, and let `P` be the phased structure
given by `z_k`, `k ≠ u, v`. Then `V = Ȟᵐ(S_α; ℚ)` has dimension `8`, the monodromy `θ` satisfies
`θ¹⁵ = 1` and has no invariant subspaces except `0` and `V`, and `P` has page data with one copy of
`V`, `θ` and a `θ`-invariant bilinear form `β ≠ 0`. -/
theorem pageData_three_five {u v : ι} (huv : u ≠ v) (hku : u ≠ k) (hkv : v ≠ k) (hu : a u = 3)
    (hv : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {m : ℕ} (hm : 2 ≤ m)
    (hι : Fintype.card ι = m + 2) (hP : P.IsGivenBy (coord k)) (α : ℝ) :
    finrank ℚ (FieldCohomology ℚ m (P.sector {Circle.exp α})) = 8 ∧
      pageMonodromy ha hP m α ^ 15 = 1 ∧
      (∀ L : Submodule ℚ (FieldCohomology ℚ m (P.sector {Circle.exp α})),
        (∀ x ∈ L, pageMonodromy ha hP m α x ∈ L) → L = ⊥ ∨ L = ⊤) ∧
      ∃ β : FieldCohomology ℚ m (P.sector {Circle.exp α}) →ₗ[ℚ]
          FieldCohomology ℚ m (P.sector {Circle.exp α}) →ₗ[ℚ] ℚ,
        (∀ x y, β (pageMonodromy ha hP m α x) (pageMonodromy ha hP m α y) = β x y) ∧ β ≠ 0 ∧
          Nonempty (PageData P m α (pageMonodromy ha hP m α) β Unit) := by
  have hπ := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h₁, h₂, h₃⟩ := page_three_five ha k huv hku hkv hu hv h2 hι α
  obtain ⟨h₄, h₅, h₆⟩ := RotatingPhase.pageRotation_irreducible (B := phase a ha k) hP
    (by norm_num) α h₁ h₂ h₃
  refine ⟨h₄, h₅, h₆, RotatingPhase.exists_pageData (B := phase a ha k) hP α
    (RotatingPhase.exists_pairing_ne_zero (B := phase a ha k) hP α
      (isLinked ha (k := k) (u := u) (fun j => ?_) (h2 k hku.symm hkv.symm) (fun j hj => ?_)
        (by omega) hι (by linarith) (by linarith)))⟩
  · by_cases hj : j = u
    · rw [hj, hu]
      exact hasSignShear_three
    · by_cases hj' : j = v
      · rw [hj', hv]
        exact hasSignShear_five
      · rw [h2 j hj hj']
        exact hasSignShear_two
  · rw [hu]
    by_cases hj' : j = v
    · rw [hj', hv]
      norm_num
    · rw [h2 j hj hj']
      norm_num

/-- **Page data of `W_a` for the exponents `(3, 2, …, 2)`**: let `a_u = 3` and `a_j = 2` for the
other of the `m + 2` coordinates, `m ≥ 2`, and let `P` be the phased structure given by `z_k`,
`k ≠ u`. Then `V = Ȟᵐ(S_α; ℚ)` has dimension `2`, the monodromy `θ` satisfies `θ³ = 1` and has no
invariant subspaces except `0` and `V`, and `P` has page data with one copy of `V`, `θ` and a
`θ`-invariant bilinear form `β ≠ 0`. -/
theorem pageData_three {u : ι} (hku : u ≠ k) (hu : a u = 3) (h2 : ∀ j, j ≠ u → a j = 2) {m : ℕ}
    (hm : 2 ≤ m) (hι : Fintype.card ι = m + 2) (hP : P.IsGivenBy (coord k)) (α : ℝ) :
    finrank ℚ (FieldCohomology ℚ m (P.sector {Circle.exp α})) = 2 ∧
      pageMonodromy ha hP m α ^ 3 = 1 ∧
      (∀ L : Submodule ℚ (FieldCohomology ℚ m (P.sector {Circle.exp α})),
        (∀ x ∈ L, pageMonodromy ha hP m α x ∈ L) → L = ⊥ ∨ L = ⊤) ∧
      ∃ β : FieldCohomology ℚ m (P.sector {Circle.exp α}) →ₗ[ℚ]
          FieldCohomology ℚ m (P.sector {Circle.exp α}) →ₗ[ℚ] ℚ,
        (∀ x y, β (pageMonodromy ha hP m α x) (pageMonodromy ha hP m α y) = β x y) ∧ β ≠ 0 ∧
          Nonempty (PageData P m α (pageMonodromy ha hP m α) β Unit) := by
  have hπ := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h₁, h₂, h₃⟩ := page_three ha k hku hu h2 hι α
  obtain ⟨h₄, h₅, h₆⟩ := RotatingPhase.pageRotation_irreducible (B := phase a ha k) hP
    (by norm_num) α h₁ h₂ h₃
  refine ⟨h₄, h₅, h₆, RotatingPhase.exists_pageData (B := phase a ha k) hP α
    (RotatingPhase.exists_pairing_ne_zero (B := phase a ha k) hP α
      (isLinked ha (k := k) (u := u) (fun j => ?_) (h2 k hku.symm) (fun j hj => ?_)
        (by omega) hι (by linarith) (by linarith)))⟩
  · by_cases hj : j = u
    · rw [hj, hu]
      exact hasSignShear_three
    · rw [h2 j hj]
      exact hasSignShear_two
  · rw [hu, h2 j hj]
    norm_num

end Brieskorn

end TopComb
