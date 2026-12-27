module

public import TopComb.MassAssignments.Integrals
public import TopComb.MassAssignments.Scheme
public import TopComb.StiefelWhitney.FamilyLerayHirsch

/-!
# Equipartitions of functions on a sphere bundle by hyperplanes

Let `F` be a vector bundle over a topological space `X`, given as a continuous family of orthogonal
projections of a Euclidean space, with subbundles `E r`, `r = 1, …, k`. A hyperplane of a fibre
`F_b` with normal in `(E r)_b` is a point of the projective bundle `P(E r)` over `b`.

**Theorem** (`TopComb.MassAssignments.exists_orthantIntegral_eq`). Let `Y` be a space with maps
`f : Y → X` and `g r : Y → P(E r)` over `X`, and let `x r ∈ H¹(Y; 𝔽₂)` be the pullback of the class
of the double cover `S(E r) → P(E r)`. If the `j`-th power of the product of the `2 ^ k - 1` nonzero
linear forms in `x 1, …, x k` is not zero, then for every `j` continuous functions on the sphere
bundle `S(F)` there is a point `y ∈ Y` such that the hyperplanes `g r y` cut the sphere of the fibre
of `F` over `f y` into `2 ^ k` parts on which each of the functions has the same integral.

The same holds for other families of functions in place of the linear functions `⟪z, u⟫` that define
hyperplanes (`TopComb.MassAssignments.exists_regionIntegral_eq`): `E r` is a bundle of functions on
the spheres of `F`, for instance of homogeneous polynomials of a given degree, such that the zero
sets of the functions of norm one are null sets.

For `Y` one can take the fibre product of the projective bundles `P(E r)`, or a subspace of it such
as a flag bundle.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 3.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Equipartitions by the zero sets of functions.** Let `F` be a vector bundle over `X`, let
`E r`, `r ∈ κ`, be finitely many bundles over `X` in Euclidean spaces `W r`, and let `h r w`, for
`w ∈ W r`, be functions on the sphere bundle `S(F)` that depend continuously on `w`, with
`h r (-w) = -h r w`, such that for every unit vector `u` of a fibre of `E r` the zero set of `h r u`
is a null set in the sphere of the fibre of `F` over the same point. Let `φ i`, `i ∈ ι`, be finitely
many continuous functions on `S(F)`, and let `Y` be a space with maps `f : Y → X` and
`g r : Y → P(E r)` over `X`, such that the fibres of `F` over `f y` are not zero.

If the power `|ι|` of `∏_{S ≠ ∅} ∑_{r ∈ S} x r` is not zero in `H*(Y; 𝔽₂)`, where `x r` is the
pullback of the class of `S(E r) → P(E r)`, then there are a point `y ∈ Y` and unit vectors `u r`
that span the lines `g r y` such that for every `i` each of the `2 ^ |κ|` integrals of `φ i` over
the sets of all `z ∈ S(F_{f y})` with `ε r * h r (u r) z > 0` for every `r` is equal to
`2 ^ (-|κ|)` times the integral over the sphere.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Sections 3 and 9. -/
theorem exists_regionIntegral_eq {κ : Type} [Fintype κ] [DecidableEq κ] (F : ProjectionBundle X V)
    {W : κ → Type} [∀ r, NormedAddCommGroup (W r)] [∀ r, InnerProductSpace ℝ (W r)]
    (E : ∀ r, ProjectionBundle X (W r)) (h : ∀ r, W r → F.Sph → ℝ)
    (hh : ∀ r, Continuous (uncurry (h r))) (hneg : ∀ r w z, h r (-w) z = -h r w z)
    (h0 : ∀ r (u : (E r).Sph), ∀ᵐ z ∂(volume : Measure (F.fiber u.pt)).toSphere,
      h r u.vec (fiberPoint F u.pt z) ≠ 0)
    {ι : Type*} [Fintype ι] (φ : ι → C(F.Sph, ℝ)) {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hF : ∀ y, F.fiber (f y) ≠ ⊥)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧
      ∀ i (ε : κ → ℤˣ), regionIntegral (φ i) (f y) (fun r => h r (u r).vec) ε =
        1 / 2 ^ Fintype.card κ * sphereIntegral (φ i) (f y) := by
  let p (r : κ) : C((E r).Sph, (E r).Projective) := (E r).line
  have hp (r : κ) : IsQuotientCoveringMap (p r) ℤˣ := (E r).isCover
  have hpt (z : LiftSpace p g) (r : κ) : (z.lift r).pt = f z.base := by
    rw [← hg r, ← LiftSpace.apply_lift, ← ProjectionBundle.toBase_line]
  have hP (y : Y) : ∀ᵐ x ∂stdGaussian V, F.pr (f y) x ≠ 0 := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hF y)
    exact ae_pr_ne_zero hu hu0
  have hh' (r : κ) (w : W r) : Continuous (h r w) :=
    (hh r).comp (continuous_const.prodMk continuous_id)
  -- The functions on `V` that define the regions.
  let H (r : κ) (z : LiftSpace p g) (x : V) : ℝ := radial (h r (z.lift r).vec) (f z.base) x
  have hodd (r : κ) (γ : κ → ℤˣ) (z : LiftSpace p g) (x : V) :
      H r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * H r z x := by
    by_cases hx : F.pr (f z.base) x = 0
    · simp only [H, LiftSpace.base_act]
      rw [radial, dite_eq_left hx, radial, dite_eq_left hx, mul_zero]
    · simp only [H, LiftSpace.base_act]
      rw [radial_of_ne_zero _ hx, radial_of_ne_zero _ hx, LiftSpace.lift_act,
        ProjectionBundle.Sph.vec_smul]
      rcases Int.units_eq_one_or (γ r) with h1 | h1 <;> simp [h1, Units.smul_def, hneg]
  have hH (r : κ) (z : LiftSpace p g) : ∀ᵐ x ∂stdGaussian V, H r z x ≠ 0 := by
    have h1 := h0 r (z.lift r)
    rw [hpt z r] at h1
    exact ae_radial_ne_zero (hF z.base) (hh' r _) h1
  have hHc (r : κ) (z : LiftSpace p g) : ∀ᵐ x ∂stdGaussian V,
      ContinuousAt (uncurry (H r)) (z, x) := by
    filter_upwards [hP z.base] with x hx
    refine continuousAt_radial_param (T := LiftSpace p g) (f := fun z => f z.base)
      (f.continuous.comp LiftSpace.base.continuous) (Ψ := fun z => h r (z.lift r).vec)
      ((hh r).comp (Continuous.prodMk ?_ continuous_snd)) hx
    exact ProjectionBundle.Sph.continuous_vec.comp
      ((LiftSpace.lift r).continuous.comp continuous_fst)
  have hΦc (i : ι) (z : LiftSpace p g) : ∀ᵐ x ∂stdGaussian V,
      ContinuousAt (uncurry fun y => radial (φ i) (f y)) (z.base, x) := by
    filter_upwards [hP z.base] with x hx
    exact continuousAt_radial_param f.continuous (Ψ := fun _ => φ i)
      ((φ i).continuous.comp continuous_snd) hx
  have hle (i : ι) (y : Y) : ∃ bound : V → ℝ, Integrable bound (stdGaussian V) ∧
      ∀ᶠ y' in 𝓝 y, ∀ᵐ x ∂stdGaussian V, ‖radial (φ i) (f y') x‖ ≤ bound x := by
    obtain ⟨C, hC⟩ := exists_eventually_abs_radial_le (φ i).continuous (f y)
    exact ⟨fun _ => C, integrable_const C,
      (f.continuous.continuousAt.eventually hC).mono fun y' h' => .of_forall h'⟩
  obtain ⟨z, hz⟩ := exists_setIntegral_orthant_eq hp
    (fun r z => (measurable_radial (hh' r _) _).aestronglyMeasurable) hH hHc hodd
    (fun i y => (integrable_radial (φ i).continuous _).1) hΦc hle hne
  refine ⟨z.base, fun r => z.lift r, fun r => LiftSpace.apply_lift r z, fun i ε => ?_⟩
  rw [regionIntegral_eq (φ i).continuous _ (fun r => hh' r _), sphereIntegral_eq (φ i).continuous,
    hz i ε]
  ring

/-- **Equipartitions by hyperplanes with constraints.** Let `F` be a vector bundle over `X` with
subbundles `E 1, …, E k`, let `φ 1, …, φ j` be continuous functions on the sphere bundle `S(F)`, and
let `Y` be a space with maps `f : Y → X` and `g r : Y → P(E r)` over `X`. If the `j`-th power of
`∏_{S ≠ ∅} ∑_{r ∈ S} x r` is not zero in `H*(Y; 𝔽₂)`, where `x r` is the pullback of the class of
`S(E r) → P(E r)`, then there are a point `y ∈ Y` and unit vectors `u r` that span the lines `g r y`
such that for every `i` each of the `2 ^ k` integrals of `φ i` over the parts of the sphere
`S(F_{f y})` cut out by the hyperplanes with the normals `u r` is equal to `2 ^ (-k)` times the
integral over the sphere.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Section 3. -/
theorem exists_orthantIntegral_eq {k : ℕ} (F : ProjectionBundle X V)
    (E : Fin k → ProjectionBundle X V) (hE : ∀ r x, (E r).fiber x ≤ F.fiber x) {j : ℕ}
    (φ : Fin j → C(F.Sph, ℝ)) {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (h : (∏ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ j ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧
      ∀ i (ε : Fin k → ℤˣ), orthantIntegral (φ i) (f y) (fun r => (u r).vec) ε =
        1 / 2 ^ k * sphereIntegral (φ i) (f y) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Without hyperplanes only a point of `Y` is needed.
    have hY : Nonempty Y := by
      by_contra hY
      rw [not_nonempty_iff] at hY
      exact h ((subsingleton_hRing (X := Y)).elim _ _)
    obtain ⟨y⟩ := hY
    refine ⟨y, fun r => r.elim0, fun r => r.elim0, fun i ε => ?_⟩
    simp [orthantIntegral, sphereIntegral]
  -- The fibres of `F` over the points of `f` contain the lines of `E 0`.
  have hF (y : Y) : F.fiber (f y) ≠ ⊥ := by
    obtain ⟨z, hz⟩ := (E ⟨0, hk⟩).line_surjective (g ⟨0, hk⟩ y)
    have h1 : z.pt = f y := by rw [← hg ⟨0, hk⟩, ← hz, ProjectionBundle.toBase_line]
    exact fun h2 => z.vec_ne_zero ((Submodule.mem_bot ℝ).1 (h2 ▸ h1 ▸ hE _ _ z.vec_mem))
  have key := exists_regionIntegral_eq F E (fun _ w z => ⟪z.vec, w⟫)
    (fun r => (ProjectionBundle.Sph.continuous_vec.comp continuous_snd).inner continuous_fst)
    (fun r w z => inner_neg_right _ _) (fun r u => ?_) φ f g hg hF
    (by rw [Fintype.card_fin]; exact h)
  · simp only [Fintype.card_fin] at key
    exact key
  · have h1 : (⟨u.vec, hE r _ u.vec_mem⟩ : F.fiber u.pt) ≠ 0 := fun h' =>
      u.vec_ne_zero (congrArg Subtype.val h')
    rw [ae_iff]
    simp only [not_not]
    exact toSphere_setOf_inner_eq_zero h1

/-- The statement of `exists_orthantIntegral_eq` in the form that the `2 ^ k` integrals are equal to
each other. -/
theorem exists_orthantIntegral_eq_orthantIntegral {k : ℕ} (F : ProjectionBundle X V)
    (E : Fin k → ProjectionBundle X V) (hE : ∀ r x, (E r).fiber x ≤ F.fiber x) {j : ℕ}
    (φ : Fin j → C(F.Sph, ℝ)) {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (h : (∏ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ j ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧
      ∀ i (ε ε' : Fin k → ℤˣ), orthantIntegral (φ i) (f y) (fun r => (u r).vec) ε =
        orthantIntegral (φ i) (f y) (fun r => (u r).vec) ε' := by
  obtain ⟨y, u, hu, hy⟩ := exists_orthantIntegral_eq F E hE φ f g hg h
  exact ⟨y, u, hu, fun i ε ε' => (hy i ε).trans (hy i ε').symm⟩

end TopComb.MassAssignments
