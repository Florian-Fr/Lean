module

public import TopComb.MassAssignments.Hyperplanes

/-!
# Equal integrals over orthants for integrable functions

Let `h r`, `r ∈ κ`, be families of functions on a space `Ω` with a finite measure `μ`, parametrized
by the unit vectors of vector bundles `E r` over `X`, such that `h r (-u) = -h r u` and the zero
set of each function `h r u` is a null set. For signs `ε r` the sets
`{x | ∀ r, 0 < ε r * h r (u r) x}` are generalized orthants of `Ω`.

* `TopComb.MassAssignments.continuousAt_signIntegral_of_integrable`: the components of the
  integrals of a fixed `μ`-integrable function over the orthants are continuous in the parameters;
* `TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_integrable`: the theorem on equal
  integrals over orthants for double covers, for `μ`-integrable functions in place of families of
  functions that are continuous almost everywhere;
* `TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_notMem`: the form for `k` vector
  bundles `E 1, …, E k` over a space `X` with the condition that the power `e_k ^ j` is not in the
  ideal of the polynomials `∑_s w_{n_r - s}(E r) x_r ^ s`.

Finitely many finite measures `μ i` without mass on the zero sets are included: take the sum of the
`μ i` for `μ` and the densities of the `μ i`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped BoundedContinuousFunction
open TopComb.Height TopComb.Height.DoubleCover TopComb.ProjectionBundle

namespace TopComb.MassAssignments

section Continuity

variable {κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_prod_sign_mul {h : κ → Ω → ℝ} (hh : ∀ r, AEStronglyMeasurable (h r) μ)
    {Φ : Ω → ℝ} (hΦ : Integrable Φ μ) (S : Finset κ) :
    Integrable (fun x => (∏ r ∈ S, Real.sign (h r x)) * Φ x) μ :=
  hΦ.norm.mono' ((aestronglyMeasurable_prod_sign hh S).mul hΦ.1) (.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_prod_sign_le S _))

/-- The components of the integrals of two functions differ at most by the `L¹`-distance. -/
theorem abs_signIntegral_sub_le {h : κ → Ω → ℝ} (hh : ∀ r, AEStronglyMeasurable (h r) μ)
    {Φ Ψ : Ω → ℝ} (hΦ : Integrable Φ μ) (hΨ : Integrable Ψ μ) (S : Finset κ) :
    |signIntegral μ h Φ S - signIntegral μ h Ψ S| ≤ ∫ x, ‖Φ x - Ψ x‖ ∂μ := by
  rw [signIntegral, signIntegral, ← integral_sub (integrable_prod_sign_mul hh hΦ S)
    (integrable_prod_sign_mul hh hΨ S), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hΦ.sub hΨ).norm (.of_forall fun x => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_prod_sign_le S _)

/-- **Continuity for integrable functions.** Let the functions `h r t` on a space with a finite
measure be continuous at `(t₀, x)`, in both variables, and let `h r t₀ x ≠ 0`, for almost every `x`.
For every integrable function `Φ` the components of its integrals over the orthants of the `h r t`
are continuous at `t₀`. -/
theorem continuousAt_signIntegral_of_integrable {T : Type*} [TopologicalSpace T]
    [TopologicalSpace Ω] [T2Space Ω] [NormalSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] {h : κ → T → Ω → ℝ} {Φ : Ω → ℝ} {t₀ : T}
    (S : Finset κ) (hh : ∀ r t, AEStronglyMeasurable (h r t) μ)
    (h0 : ∀ r, ∀ᵐ x ∂μ, h r t₀ x ≠ 0)
    (hc : ∀ r, ∀ᵐ x ∂μ, ContinuousAt (uncurry (h r)) (t₀, x)) (hΦ : Integrable Φ μ) :
    ContinuousAt (fun t => signIntegral μ (fun r => h r t) Φ S) t₀ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, hg, hgi⟩ := hΦ.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by positivity)
  have h1 := continuousAt_signIntegral (Φ := fun _ : T => (g : Ω → ℝ)) (bound := fun _ => ‖g‖) S hh
    h0 hc (fun _ => hgi.1) (.of_forall fun x => (g.continuous.comp continuous_snd).continuousAt)
    (.of_forall fun _ => .of_forall fun x => g.norm_coe_le_norm x) (integrable_const _)
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity)] with t ht
  rw [Real.dist_eq] at ht ⊢
  have h2 := (abs_signIntegral_sub_le (fun r => hh r t) hΦ hgi S).trans hg
  have h3 := (abs_signIntegral_sub_le (fun r => hh r t₀) hΦ hgi S).trans hg
  rw [abs_lt] at ht ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith [ht.1, ht.2, h2.1, h2.2, h3.1, h3.2]

end Continuity

/-- **Equal integrals over orthants, for integrable functions.** Let `p r : A r → B r` be finitely
many principal double covers and `g r : Y → B r` continuous maps. Let `h r z`, for `z` in the space
of lifts of points of `Y`, be functions on a space `Ω` with a finite measure `μ`, with null zero
sets, such that `h r` changes its sign with the point of `A r` and is continuous at `(z, x)`, in
both variables, for almost every `x`; and let `Φ i`, `i ∈ ι`, be `μ`-integrable functions. If the
power `|ι|` of the product over the nonempty sets `S` of the classes `∑_{r ∈ S} (g r)^* w₁(p r)` is
not zero in `H*(Y; 𝔽₂)`, then there is a point `z` such that, for every `i`, each of the `2 ^ |κ|`
integrals of `Φ i` over the sets `{x | ∀ r, 0 < ε r * h r z x}` is equal to `2 ^ (-|κ|)` times the
integral over `Ω`. -/
theorem exists_setIntegral_orthant_eq_of_integrable {κ Y : Type} [Fintype κ] [DecidableEq κ]
    [TopologicalSpace Y] {A B : κ → Type} [∀ r, TopologicalSpace (A r)]
    [∀ r, TopologicalSpace (B r)] [∀ r, MulAction ℤˣ (A r)] {p : ∀ r, C(A r, B r)}
    {g : ∀ r, C(Y, B r)} (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ) {Ω : Type*} [TopologicalSpace Ω]
    [T2Space Ω] [NormalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    {h : κ → LiftSpace p g → Ω → ℝ} (hh : ∀ r z, AEStronglyMeasurable (h r z) μ)
    (h0 : ∀ r z, ∀ᵐ x ∂μ, h r z x ≠ 0)
    (hc : ∀ r z, ∀ᵐ x ∂μ, ContinuousAt (uncurry (h r)) (z, x))
    (hodd : ∀ r γ z x, h r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * h r z x)
    {ι : Type*} [Fintype ι] {Φ : ι → Ω → ℝ} (hΦ : ∀ i, Integrable (Φ i) μ)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))) ^ Fintype.card ι ≠ 0) :
    ∃ z : LiftSpace p g, ∀ i (ε : κ → ℤˣ),
      ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r z x}, Φ i x ∂μ =
        1 / 2 ^ Fintype.card κ * ∫ x, Φ i x ∂μ := by
  let J := ι × {S // S ∈ (Finset.univ : Finset (Finset κ)).erase ∅}
  let φ (j : J) (z : LiftSpace p g) : ℝ := signIntegral μ (fun r => h r z) (Φ j.1) j.2.1
  have hcont (j : J) : Continuous (φ j) := continuous_iff_continuousAt.2 fun z =>
    continuousAt_signIntegral_of_integrable j.2.1 hh (fun r => h0 r z) (fun r => hc r z) (hΦ j.1)
  have hφodd (j : J) (γ : κ → ℤˣ) (z : LiftSpace p g) :
      φ j (LiftSpace.act hp γ z) = charSign j.2.1 γ * φ j z := by
    refine Eq.trans ?_ (signIntegral_sign_mul _ _ _ γ)
    exact congrArg (fun h' => signIntegral μ h' (Φ j.1) j.2.1)
      (funext fun r => funext fun x => hodd r γ z x)
  have hprod : ∏ j : J, ∑ r ∈ j.2.1, pullRing (g r) (cls 1 (w₁ (hp r))) ≠ 0 := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ]
    rwa [Finset.prod_coe_sort ((Finset.univ : Finset (Finset κ)).erase ∅)
      fun S => ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))]
  obtain ⟨z, hz⟩ := exists_forall_eq_zero (g := g) hp (fun j : J => j.2.1) hcont hφodd hprod
  refine ⟨z, fun i ε => setIntegral_orthant_eq (fun r => hh r z) (fun r => h0 r z) (hΦ i)
    (fun S hS => ?_) ε⟩
  exact hz (i, ⟨S, Finset.mem_erase.2 ⟨hS.ne_empty, Finset.mem_univ _⟩⟩)

/-- **Equal integrals over orthants, for bundles of functions.** Let `E 1, …, E k` be vector bundles
of ranks `n 1, …, n k` over `X` such that the power `e_k ^ j` of the product of the nonzero linear
forms in `x₁, …, x_k` is not in the ideal `(∑_s w_{n_r - s}(E r) x_r ^ s : 1 ≤ r ≤ k)` of
`H*(X; 𝔽₂)[x₁, …, x_k]`. For every unit vector `u` of `E r` let `h r u` be a function on `Ω`,
continuous in `u` and `x`, with `h r (-u) = -h r u`, whose zero set is a null set of the finite
measure `μ`. Then for `j` functions `Φ i` that are integrable with respect to `μ` there are a point
`b ∈ X` and unit vectors `u r ∈ (E r)_b` such that for each `i` the integrals of `Φ i` over the
`2 ^ k` sets `{x | ∀ r, 0 < ε r * h r (u r) x}` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Section 9. -/
theorem exists_setIntegral_orthant_eq_of_notMem {X W : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k j : ℕ}
    {E : Fin k → ProjectionBundle X W} {n : Fin k → ℕ} (hE : ∀ r, (E r).HasRank (n r))
    (hne : eulerForm k (HRing X) ^ j ∉ swIdeal hE) {Ω : Type*} [TopologicalSpace Ω]
    [T2Space Ω] [NormalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    {h : ∀ r, (E r).Sph → Ω → ℝ} (hh : ∀ r, Continuous (uncurry (h r)))
    (hneg : ∀ r u x, h r ((-1 : ℤˣ) • u) x = -h r u x) (h0 : ∀ r u, ∀ᵐ x ∂μ, h r u x ≠ 0)
    {Φ : Fin j → Ω → ℝ} (hΦ : ∀ i, Integrable (Φ i) μ) :
    ∃ b, ∃ u : ∀ r, (E r).Sph, (∀ r, (u r).pt = b) ∧ ∀ i (ε : Fin k → ℤˣ),
      ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r (u r) x}, Φ i x ∂μ =
        1 / 2 ^ k * ∫ x, Φ i x ∂μ := by
  rw [← nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at hne
  have hc (r : Fin k) : Continuous (uncurry fun
      z : LiftSpace (fun r => (E r).line) (FibProj.proj (E := E)) => h r (z.lift r)) :=
    (hh r).comp (Continuous.prodMk ((LiftSpace.lift r).continuous.comp continuous_fst)
      continuous_snd)
  have key := exists_setIntegral_orthant_eq_of_integrable (κ := Fin k)
    (p := fun r => (E r).line) (g := FibProj.proj (E := E)) (fun r => (E r).isCover)
    (h := fun r z => h r (z.lift r))
    (fun r z => ((hh r).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun r z => h0 r _)
    (fun r z => .of_forall fun x => (hc r).continuousAt)
    (fun r γ z x => ?_) hΦ (by rw [Fintype.card_fin]; exact hne)
  · obtain ⟨z, hz⟩ := key
    refine ⟨FibProj.base E z.base, fun r => z.lift r, fun r => ?_, fun i ε => ?_⟩
    · have h1 := congrArg (E r).toBase (LiftSpace.apply_lift r z)
      rwa [ProjectionBundle.toBase_line, FibProj.toBase_proj] at h1
    · simpa only [Fintype.card_fin] using hz i ε
  · rw [LiftSpace.lift_act]
    rcases Int.units_eq_one_or (γ r) with h1 | h1 <;> simp [h1, hneg]

end TopComb.MassAssignments
