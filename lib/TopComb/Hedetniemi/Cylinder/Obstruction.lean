module

public import TopComb.Hedetniemi.Cylinder.PlaneCylinder

/-!
# Nonexistence of odd maps from the cylinder

An odd map from the double mapping cylinder of a family of planes in `ℝᴶ` over the unit sphere of
`ℝˢ` to the unit sphere of `ℝᴹ` gives an equivariant map from the unit sphere of `ℝ^{J+s}` to the
space of nullhomotopies in sign dimension `M` (`exists_nullFamily_of_map`). It is the composition of
an equivariant map `S(ℝ² × ℝ^{J+s}) → S(ℝ² × ℝᴹ)` that extends the self-map `b` of the circle with
the contractions of the circle `S(ℝ²)` in `S(ℝ² × ℝ^{J+s})` (`nullFamilyOfExtension`).
-/

@[expose] public section

noncomputable section
open Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.NullFamily TopComb.Hedetniemi.PlaneSuspension

namespace TopComb.Hedetniemi

/-- An equivariant map of model spheres that extends the self-map `b` of the circle gives a family
of nullhomotopies of `b`, parametrized by the unit sphere of the sign coordinates. -/
def nullFamilyOfExtension {p : FixedCircle} {b : C(FixedCircle, FixedCircle)} (hb : b p = p)
    {N M : ℕ} (Φ : C(ModelSphere N, ModelSphere M))
    (hΦ : ∀ x, Φ (inclusion x) = inclusion (b x)) :
    C(UnitSphere (Height.W N), NullSpace p b M) :=
  let F : C(UnitSphere (Height.W N) × FixedCircle × I, ModelSphere M) :=
    Φ.comp ⟨fun q => contract p q.2.1 q.1 q.2.2, contract_continuous p⟩
  ⟨fun z => ⟨F.curry z, fun x => (congrArg Φ (contract_zero p x z)).trans (hΦ x),
    fun x => (congrArg Φ (contract_one p x z)).trans ((hΦ p).trans (congrArg inclusion hb)),
    fun t => (congrArg Φ (contract_basepoint p z t)).trans
      ((hΦ p).trans (congrArg inclusion hb))⟩, F.curry.continuous.subtype_mk _⟩

lemma nullFamilyOfExtension_neg {p : FixedCircle} {b : C(FixedCircle, FixedCircle)} (hb : b p = p)
    {N M : ℕ} (Φ : C(ModelSphere N, ModelSphere M))
    (hΦ : ∀ x, Φ (inclusion x) = inclusion (b x)) (hr : ∀ x, Φ (reflect x) = reflect (Φ x))
    (z : UnitSphere (Height.W N)) :
    nullFamilyOfExtension hb Φ hΦ (-z) = Height.flip (nullFamilyOfExtension hb Φ hΦ z) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨x, t⟩
  exact (congrArg Φ (contract_neg p x z t)).trans (hr _)

/-- The first `J` coordinates of a vector of `ℝ^{J+s}`. -/
def firstCoords (J s : ℕ) (y : Height.W (J + s)) : Height.W J :=
  WithLp.toLp 2 fun i => y.ofLp (Fin.castAdd s i)

/-- The last `s` coordinates of a vector of `ℝ^{J+s}`. -/
def lastCoords (J s : ℕ) (y : Height.W (J + s)) : Height.W s :=
  WithLp.toLp 2 fun i => y.ofLp (Fin.natAdd J i)

lemma continuous_firstCoords (J s : ℕ) : Continuous (firstCoords J s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

lemma continuous_lastCoords (J s : ℕ) : Continuous (lastCoords J s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

lemma norm_lastCoords {J s : ℕ} {y : Height.W (J + s)} (h : firstCoords J s y = 0) :
    ‖lastCoords J s y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h0 : ∀ i, y.ofLp (Fin.castAdd s i) = 0 := fun i =>
    congrArg (fun v : Height.W J => v.ofLp i) h
  simp only [h0, lastCoords]
  simp

section Cylinder

variable {J s M k : ℕ} {p : FixedCircle} {b : C(FixedCircle, FixedCircle)}
  {L : PlaneFamily (UnitSphere (Height.W s)) (Height.W J)}
  (g : C(PlaneCylinder L p b k, UnitSphere (Height.W M)))
  (hg : ∀ y, g (involution L p b k y) = -g y)

lemma extension_model_ne_zero (D : JoinHomotopy L b (Height.W M)) (y : ModelSphere (J + s)) :
    D.extension (y.val.1, firstCoords J s y.val.2, lastCoords J s y.val.2) ≠ 0 := by
  refine D.extension_ne_zero _ _ _ fun h1 h2 => ?_
  have hy := mem_sphere_zero_iff_norm.1 y.2
  rw [Prod.norm_def, h1, norm_zero, max_eq_right (norm_nonneg _)] at hy
  rw [norm_lastCoords h2, hy]

/-- The equivariant map of model spheres given by the extension of a homotopy. -/
def modelExtension (D : JoinHomotopy L b (Height.W M)) : C(ModelSphere (J + s), ModelSphere M) :=
  normalizedFamily (fun y : ModelSphere (J + s) =>
      D.extension (y.val.1, firstCoords J s y.val.2, lastCoords J s y.val.2))
    (D.extension.continuous.comp ((continuous_subtype_val.fst).prodMk
      (((continuous_firstCoords J s).comp continuous_subtype_val.snd).prodMk
        ((continuous_lastCoords J s).comp continuous_subtype_val.snd))))
    (extension_model_ne_zero D)

lemma modelExtension_inclusion (D : JoinHomotopy L b (Height.W M)) (x : FixedCircle) :
    modelExtension D (inclusion x) = inclusion (b x) := by
  apply Subtype.ext
  change NormedSpace.normalize (D.extension (x.val, 0, 0)) = ((b x).val, 0)
  rw [D.extension_circle, radialMap_coe, NormedSpace.normalize]
  have h : ‖(((b x).val, 0) : V × Height.W M)‖ = 1 := mem_sphere_zero_iff_norm.1 (inclusion (b x)).2
  rw [h, inv_one, one_smul]

lemma modelExtension_reflect (D : JoinHomotopy L b (Height.W M)) (y : ModelSphere (J + s)) :
    modelExtension D (reflect y) = reflect (modelExtension D y) := by
  apply Subtype.ext
  change NormedSpace.normalize (D.extension (y.val.1, -firstCoords J s y.val.2,
    -lastCoords J s y.val.2)) = ((NormedSpace.normalize (D.extension _)).1,
      -(NormedSpace.normalize (D.extension _)).2)
  rw [D.extension_neg]
  simp only [NormedSpace.normalize, Prod.norm_def, norm_neg, Prod.smul_mk, smul_neg, Prod.smul_fst,
    Prod.smul_snd]

include g hg in
/-- An odd map from the cylinder of a family of planes in `ℝᴶ` over the unit sphere of `ℝˢ` to the
unit sphere of `ℝᴹ` gives an equivariant map from the unit sphere of `ℝ^{J+s}` to the space of
nullhomotopies in sign dimension `M`. -/
theorem exists_nullFamily_of_map (hb : b p = p) :
    ∃ f : C(UnitSphere (Height.W (J + s)), NullSpace p b M), ∀ z, f (-z) = Height.flip (f z) :=
  ⟨nullFamilyOfExtension hb _ (modelExtension_inclusion (joinHomotopyOfMap g hg)),
    nullFamilyOfExtension_neg hb _ _ (modelExtension_reflect _)⟩

end Cylinder

end TopComb.Hedetniemi
