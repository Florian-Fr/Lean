module

public import TopComb.MassAssignments.CharacterClasses

/-!
# Equal integrals over orthants from a class in cohomology

Let `p r : A r → B r`, `r ∈ κ`, be finitely many principal double covers and `g r : Y → B r`
continuous maps. Let `h r`, `r ∈ κ`, be families of functions on a space `Ω` with a finite measure,
parametrized by the lifts of the points of `Y` to the covers (`LiftSpace p g`), such that `h r`
changes its sign with the point of `A r`; and let `Φ i`, `i ∈ ι`, be families of functions on `Ω`
parametrized by `Y`. For instance, `Ω` can be a Euclidean space or a sphere, and the points of `A r`
can be the unit normals of hyperplanes, homogeneous polynomials or affine functions of norm one,
considered up to sign in `B r`.

**Theorem** (`TopComb.MassAssignments.exists_setIntegral_orthant_eq`). Let `x r ∈ H¹(Y; 𝔽₂)` be the
pullback of the class of the double cover `p r`, and let `e` be the product of the `2 ^ |κ| - 1`
nonzero linear forms `∑_{r ∈ S} x r`. If `e ^ |ι| ≠ 0`, then for some lift of a point of `Y` and
for every `i ∈ ι` the `2 ^ |κ|` integrals of `Φ i` over the sets `{x | ∀ r, 0 < ε r * h r x}` are
equal.

This is the scheme of P. V. M. Blagojević and M. C. Crabb, *Many partitions of mass assignments*,
Doc. Math. 30 (2025), 41–104, arXiv:2303.01085. In place of Euler classes the proof uses that the
component of the integrals for the character `S` is a function that transforms by this character, so
that `∑_{r ∈ S} x r` vanishes on the open set where the component is not zero. The space `Y` is an
arbitrary topological space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Function
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.MassAssignments

variable {κ Y : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace Y] {A B : κ → Type}
  [∀ r, TopologicalSpace (A r)] [∀ r, TopologicalSpace (B r)] [∀ r, MulAction ℤˣ (A r)]
  {p : ∀ r, C(A r, B r)} {g : ∀ r, C(Y, B r)}

/-- **Equal integrals over orthants.** Let `p r : A r → B r` be finitely many principal double
covers and `g r : Y → B r` continuous maps. Let `h r z`, for `z` in the space of lifts of points of
`Y`, be functions on a space `Ω` with a finite measure, with null zero sets, such that `h r` changes
its sign with the point of `A r`, and let `Φ i y`, `i ∈ ι`, be functions on `Ω` for `y ∈ Y` that are
locally dominated by integrable functions; both families are continuous at `(z, x)`, in both
variables, for almost every `x`. If the power `|ι|` of the product over the nonempty sets `S` of the
classes `∑_{r ∈ S} (g r)^* w₁(p r)` is not zero in `H*(Y; 𝔽₂)`, then there is a point `z` such that,
for every `i`, each of the `2 ^ |κ|` integrals of `Φ i` over the sets `{x | ∀ r, 0 < ε r * h r z x}`
is equal to `2 ^ (-|κ|)` times the integral over `Ω`.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Sections 3 and 9. -/
theorem exists_setIntegral_orthant_eq (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)
    {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {h : κ → LiftSpace p g → Ω → ℝ} (hh : ∀ r z, AEStronglyMeasurable (h r z) μ)
    (h0 : ∀ r z, ∀ᵐ x ∂μ, h r z x ≠ 0)
    (hc : ∀ r z, ∀ᵐ x ∂μ, ContinuousAt (uncurry (h r)) (z, x))
    (hodd : ∀ r γ z x, h r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * h r z x)
    {ι : Type*} [Fintype ι] {Φ : ι → Y → Ω → ℝ}
    (hΦ : ∀ i y, AEStronglyMeasurable (Φ i y) μ)
    (hΦc : ∀ i (z : LiftSpace p g), ∀ᵐ x ∂μ, ContinuousAt (uncurry (Φ i)) (z.base, x))
    (hle : ∀ i y, ∃ bound : Ω → ℝ, Integrable bound μ ∧
      ∀ᶠ y' in 𝓝 y, ∀ᵐ x ∂μ, ‖Φ i y' x‖ ≤ bound x)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))) ^ Fintype.card ι ≠ 0) :
    ∃ z : LiftSpace p g, ∀ i (ε : κ → ℤˣ),
      ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r z x}, Φ i z.base x ∂μ =
        1 / 2 ^ Fintype.card κ * ∫ x, Φ i z.base x ∂μ := by
  let J := ι × {S // S ∈ (Finset.univ : Finset (Finset κ)).erase ∅}
  -- The component of the integrals of `Φ i` for the character `S`.
  let φ (j : J) (z : LiftSpace p g) : ℝ :=
    signIntegral μ (fun r => h r z) (Φ j.1 z.base) j.2.1
  have hcont (j : J) : Continuous (φ j) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨bound, hb, hb'⟩ := hle j.1 z.base
    refine continuousAt_signIntegral (Φ := fun z : LiftSpace p g => Φ j.1 z.base) j.2.1 hh
      (fun r => h0 r z) (fun r => hc r z) (fun z => hΦ j.1 z.base) ?_
      (LiftSpace.base.continuous.continuousAt.eventually hb') hb
    filter_upwards [hΦc j.1 z] with x hx
    exact ContinuousAt.comp (f := fun w : LiftSpace p g × Ω => (w.1.base, w.2)) (x := (z, x)) hx
      ((LiftSpace.base.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hφodd (j : J) (γ : κ → ℤˣ) (z : LiftSpace p g) :
      φ j (LiftSpace.act hp γ z) = charSign j.2.1 γ * φ j z := by
    refine Eq.trans ?_ (signIntegral_sign_mul _ _ _ γ)
    exact congrArg (fun h' => signIntegral μ h' (Φ j.1 z.base) j.2.1)
      (funext fun r => funext fun x => hodd r γ z x)
  have hprod : ∏ j : J, ∑ r ∈ j.2.1, pullRing (g r) (cls 1 (w₁ (hp r))) ≠ 0 := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ]
    rwa [Finset.prod_coe_sort ((Finset.univ : Finset (Finset κ)).erase ∅)
      fun S => ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))]
  obtain ⟨z, hz⟩ := exists_forall_eq_zero (g := g) hp (fun j : J => j.2.1) hcont hφodd hprod
  refine ⟨z, fun i ε => ?_⟩
  obtain ⟨bound, hb, hb'⟩ := hle i z.base
  refine setIntegral_orthant_eq (fun r => hh r z) (fun r => h0 r z)
    (hb.mono' (hΦ i z.base) hb'.self_of_nhds) (fun S hS => ?_) ε
  exact hz (i, ⟨S, Finset.mem_erase.2 ⟨hS.ne_empty, Finset.mem_univ _⟩⟩)

end TopComb.MassAssignments
