module

public import TopComb.Hedetniemi.KU.DiskHomotopy
public import TopComb.Hedetniemi.Height.Transfer

/-!
# The odd homotopy defined by a family of nullhomotopies

Let `E` be a real normed space with a family of planes, parametrized by a space `Z` with an
involution: linear maps `ι z : ℝ² → E` and `π z : E → ℝ²` with `π z ∘ ι z = id` that change the sign
under the involution of `Z` (`PlaneFamily Z E`). A nullhomotopy `H` of a self-map `b` of the fixed
circle in sign dimension `K` and a point `z` define a homotopy of maps `S(E) → S(E × ℝᴷ)`: the
component of `x` in the plane of `z` is replaced by the radial extension of `H`, and the result is
contracted to `ι z p`. All these homotopies together are the map `nullHomotopy`. It starts with the
join of `b` in the plane of `z` and the identity on the kernel of `π z` (`nullHomotopy_zero`), ends
with a map that does not depend on `x` (`nullHomotopy_one`), and it is odd in `(z, H, x)`
(`nullHomotopy_neg`).

The radial extension of `b` to the plane is `radialMap b`.
-/

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height

namespace TopComb.Hedetniemi.NullFamily

variable {p : FixedCircle} {b : C(FixedCircle, FixedCircle)} {K : ℕ}

section Radial

/-- The radial extension of a self-map of the unit circle to the plane. -/
def radialMap (b : C(FixedCircle, FixedCircle)) : C(Height.V, Height.V) :=
  ⟨fun v => radial (⟨fun q => b q.2, by fun_prop⟩ : C(Unit × UnitSphere Height.V, FixedCircle))
    ((), v), (radial_continuous _).comp (continuous_const.prodMk continuous_id)⟩

theorem norm_radialMap (b : C(FixedCircle, FixedCircle)) (v : Height.V) :
    ‖radialMap b v‖ = ‖v‖ := radial_norm _ _

@[simp] theorem radialMap_zero (b : C(FixedCircle, FixedCircle)) : radialMap b 0 = 0 :=
  norm_eq_zero.mp (by rw [norm_radialMap, norm_zero])

theorem radialMap_of_ne_zero (b : C(FixedCircle, FixedCircle)) {v : Height.V} (hv : v ≠ 0) :
    radialMap b v = ‖v‖ • (b (normalized v hv)).val := dite_eq_right hv

theorem radialMap_coe (b : C(FixedCircle, FixedCircle)) (x : FixedCircle) :
    radialMap b x.val = (b x).val := radial_sphere _ () x

theorem radialMap_smul (b : C(FixedCircle, FixedCircle)) {s : ℝ} (hs : 0 ≤ s) (v : Height.V) :
    radialMap b (s • v) = s • radialMap b v := radial_pos_smul _ () v s hs

/-- The nullhomotopies of `b` as one family of points of the model sphere. -/
def circleFamily (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (K : ℕ) :
    C((NullSpace p b K × I) × UnitSphere Height.V, UnitSphere (Height.V × Height.W K)) :=
  ⟨fun q => q.1.1.val (q.2, q.1.2), continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_snd.prodMk continuous_fst.snd))⟩

/-- The radial extension of a nullhomotopy to a homotopy of maps from the plane to `ℝ² × ℝᴷ`. -/
def radialFamily (H : NullSpace p b K) (t : I) (v : Height.V) : Height.V × Height.W K :=
  radial (circleFamily p b K) ((H, t), v)

theorem continuous_radialFamily : Continuous fun q : (NullSpace p b K × I) × Height.V =>
    radialFamily q.1.1 q.1.2 q.2 :=
  radial_continuous (circleFamily p b K)

theorem norm_radialFamily (H : NullSpace p b K) (t : I) (v : Height.V) :
    ‖radialFamily H t v‖ = ‖v‖ := radial_norm _ _

theorem radialFamily_of_ne_zero (H : NullSpace p b K) (t : I) {v : Height.V} (hv : v ≠ 0) :
    radialFamily H t v = ‖v‖ • (H.val (normalized v hv, t)).val := dite_eq_right hv

@[simp] theorem radialFamily_apply_zero (H : NullSpace p b K) (t : I) : radialFamily H t 0 = 0 :=
  norm_eq_zero.mp (by rw [norm_radialFamily, norm_zero])

theorem radialFamily_flip (H : NullSpace p b K) (t : I) (v : Height.V) :
    radialFamily (Height.flip H) t v = ((radialFamily H t v).1, -(radialFamily H t v).2) := by
  by_cases hv : v = 0
  · subst v
    rw [radialFamily_apply_zero, radialFamily_apply_zero]
    exact Prod.ext rfl neg_zero.symm
  · rw [radialFamily_of_ne_zero _ _ hv, radialFamily_of_ne_zero _ _ hv]
    exact Prod.ext rfl (smul_neg _ _)

theorem radialFamily_zero (H : NullSpace p b K) (v : Height.V) :
    radialFamily H 0 v = (radialMap b v, 0) := by
  by_cases hv : v = 0
  · subst v
    rw [radialFamily_apply_zero, radialMap_zero]
    rfl
  · rw [radialFamily_of_ne_zero _ _ hv, radialMap_of_ne_zero _ hv, H.2.1]
    exact Prod.ext rfl (smul_zero _)

theorem radialFamily_one (H : NullSpace p b K) (v : Height.V) :
    radialFamily H 1 v = (‖v‖ • p.val, 0) := by
  by_cases hv : v = 0
  · subst v
    rw [radialFamily_apply_zero, norm_zero, zero_smul]
    rfl
  · rw [radialFamily_of_ne_zero _ _ hv, H.2.2.1]
    exact Prod.ext rfl (smul_zero _)

end Radial

/-- A continuous family of planes in `E` with projections: linear maps `ι z : ℝ² → E` and
`π z : E → ℝ²` with `π z ∘ ι z = id` that change the sign under the involution of the parameter
space. -/
structure PlaneFamily (Z : Type) [TopologicalSpace Z] [Neg Z] (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The parametrization of the planes. -/
  ι : C(Z, Height.V →L[ℝ] E)
  /-- The projections to the planes. -/
  π : C(Z, E →L[ℝ] Height.V)
  π_ι : ∀ z v, π z (ι z v) = v
  ι_neg : ∀ z, ι (-z) = -ι z
  π_neg : ∀ z, π (-z) = -π z

section Vector
variable {Z : Type} [TopologicalSpace Z] [Neg Z]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : PlaneFamily Z E)

/-- The vector `x` with its component in the plane of `z` replaced by the value of the radially
extended nullhomotopy. -/
def planeHomotopy (z : Z) (H : NullSpace p b K) (t : I) (x : E) : E × Height.W K :=
  (x + L.ι z ((radialFamily H t (L.π z x)).1 - L.π z x), (radialFamily H t (L.π z x)).2)

theorem continuous_planeHomotopy :
    Continuous fun u : (I × Z) × (NullSpace p b K × E) =>
      planeHomotopy L u.1.2 u.2.1 u.1.1 u.2.2 := by
  have hπ : Continuous fun u : (I × Z) × (NullSpace p b K × E) => L.π u.1.2 u.2.2 :=
    (L.π.continuous.comp continuous_fst.snd).clm_apply continuous_snd.snd
  have hp : Continuous fun u : (I × Z) × (NullSpace p b K × E) =>
      radialFamily u.2.1 u.1.1 (L.π u.1.2 u.2.2) :=
    continuous_radialFamily.comp ((continuous_snd.fst.prodMk continuous_fst.fst).prodMk hπ)
  exact (continuous_snd.snd.add ((L.ι.continuous.comp continuous_fst.snd).clm_apply
    (hp.fst.sub hπ))).prodMk hp.snd

theorem planeHomotopy_ne_zero (z : Z) (H : NullSpace p b K) (t : I) {x : E} (hx : x ≠ 0) :
    planeHomotopy L z H t x ≠ 0 := by
  intro h
  have h1 : x + L.ι z ((radialFamily H t (L.π z x)).1 - L.π z x) = 0 := congrArg Prod.fst h
  have h2 : (radialFamily H t (L.π z x)).2 = 0 := congrArg Prod.snd h
  have hc := congrArg (L.π z) h1
  rw [map_add, L.π_ι, map_zero, add_sub_cancel] at hc
  have hN := norm_radialFamily H t (L.π z x)
  rw [show radialFamily H t (L.π z x) = 0 from Prod.ext hc h2, norm_zero] at hN
  rw [hc, norm_eq_zero.mp hN.symm, sub_zero, map_zero, add_zero] at h1
  exact hx h1

theorem planeHomotopy_neg (z : Z) (H : NullSpace p b K) (t : I) (x : E) :
    planeHomotopy L (-z) (Height.flip H) t (-x) = -planeHomotopy L z H t x := by
  have hπ : L.π (-z) (-x) = L.π z x := by simp [L.π_neg]
  simp only [planeHomotopy, hπ, radialFamily_flip, L.ι_neg]
  exact Prod.ext (neg_add _ _).symm rfl

theorem planeHomotopy_zero (z : Z) (H : NullSpace p b K) (x : E) :
    planeHomotopy L z H 0 x = (x + L.ι z (radialMap b (L.π z x) - L.π z x), 0) := by
  simp only [planeHomotopy, radialFamily_zero]

/-- The straight-line contraction to `ι z p`, with values in `E × ℝᴷ`. -/
def planeContraction (p : FixedCircle) (K : ℕ) (z : Z) (t : I) (x : E) : E × Height.W K :=
  ((1 - (t : ℝ)) • (x + L.ι z (‖L.π z x‖ • p.val - L.π z x)) + (t : ℝ) • L.ι z p.val, 0)

theorem continuous_planeContraction :
    Continuous fun u : (I × Z) × E => planeContraction L p K u.1.2 u.1.1 u.2 := by
  have hπ : Continuous fun u : (I × Z) × E => L.π u.1.2 u.2 :=
    (L.π.continuous.comp continuous_fst.snd).clm_apply continuous_snd
  have hι : Continuous fun u : (I × Z) × E => L.ι u.1.2 := L.ι.continuous.comp continuous_fst.snd
  have t : Continuous fun u : (I × Z) × E => (u.1.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst.fst
  exact (((continuous_const.sub t).smul (continuous_snd.add
    (hι.clm_apply ((hπ.norm.smul continuous_const).sub hπ)))).add
      (t.smul (hι.clm_apply continuous_const))).prodMk continuous_const

theorem planeContraction_ne_zero (p : FixedCircle) (K : ℕ) (z : Z) (t : I) {x : E} (hx : x ≠ 0) :
    planeContraction L p K z t x ≠ 0 := by
  intro h
  have h1 : (1 - (t : ℝ)) • (x + L.ι z (‖L.π z x‖ • p.val - L.π z x)) + (t : ℝ) • L.ι z p.val = 0 :=
    congrArg Prod.fst h
  have hc := congrArg (L.π z) h1
  rw [map_add, map_smul, map_smul, map_add, L.π_ι, L.π_ι, map_zero, add_sub_cancel, smul_smul,
    ← add_smul] at hc
  have hp : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere p]; exact one_ne_zero)
  have hr := (smul_eq_zero.mp hc).resolve_right hp
  have hm := mul_nonneg (sub_nonneg.mpr t.2.2) (norm_nonneg (L.π z x))
  have ht0 : (t : ℝ) = 0 := by linarith [t.2.1]
  have ha : L.π z x = 0 := by simpa [ht0] using hr
  exact hx (by simpa [ht0, ha] using h1)

theorem planeContraction_neg (p : FixedCircle) (K : ℕ) (z : Z) (t : I) (x : E) :
    planeContraction L p K (-z) t (-x) = -planeContraction L p K z t x := by
  have hπ : L.π (-z) (-x) = L.π z x := by simp [L.π_neg]
  simp only [planeContraction, hπ, L.ι_neg]
  refine Prod.ext ?_ neg_zero.symm
  simp only [neg_apply, ← neg_add, smul_neg, Prod.fst_neg]

theorem planeHomotopy_one (z : Z) (H : NullSpace p b K) (x : E) :
    planeHomotopy L z H 1 x = planeContraction L p K z 0 x := by
  simp [planeHomotopy, planeContraction, radialFamily_one]

theorem planeContraction_one (z : Z) (x : E) :
    planeContraction L p K z 1 x = (L.ι z p.val, 0) := by
  simp [planeContraction]

omit [NormedSpace ℝ E] in
theorem unitSphere_val_ne_zero (x : UnitSphere E) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; exact one_ne_zero)

/-- The normalization of a continuous family of nonzero vectors. -/
def normalizedFamily {T C : Type} [TopologicalSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : T → C) (hf : Continuous f) (hn : ∀ t, f t ≠ 0) : C(T, UnitSphere C) :=
  ⟨fun t => normalized (f t) (hn t),
    ((hf.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hn t)).smul hf).subtype_mk _⟩

/-- The first half of the homotopy, given by the nullhomotopies. -/
def firstHalf (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (K : ℕ) :
    C(I × (Z × NullSpace p b K × UnitSphere E), UnitSphere (E × Height.W K)) :=
  normalizedFamily (fun q => planeHomotopy L q.2.1 q.2.2.1 q.1 q.2.2.2.val)
    ((continuous_planeHomotopy L).comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
      (continuous_snd.snd.fst.prodMk (continuous_subtype_val.comp continuous_snd.snd.snd))))
    (fun _ => planeHomotopy_ne_zero L _ _ _ (unitSphere_val_ne_zero _))

/-- The second half of the homotopy, the contraction to `ι z p`. -/
def secondHalf (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (K : ℕ) :
    C(I × (Z × NullSpace p b K × UnitSphere E), UnitSphere (E × Height.W K)) :=
  normalizedFamily (fun q => planeContraction L p K q.2.1 q.1 q.2.2.2.val)
    ((continuous_planeContraction L).comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd.snd)))
    (fun _ => planeContraction_ne_zero L _ _ _ _ (unitSphere_val_ne_zero _))

theorem firstHalf_one (q : Z × NullSpace p b K × UnitSphere E) :
    firstHalf L p b K (1, q) = secondHalf L p b K (0, q) := by
  apply Subtype.ext
  change NormedSpace.normalize (planeHomotopy L _ _ 1 _) =
    NormedSpace.normalize (planeContraction L p K _ 0 _)
  rw [planeHomotopy_one]

/-- The odd homotopy defined by the nullhomotopies of `b` in sign dimension `K` and a family of
planes. -/
def nullHomotopy (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (K : ℕ) :
    C(I × (Z × NullSpace p b K × UnitSphere E), UnitSphere (E × Height.W K)) :=
  let F : ContinuousMap.Homotopy ((firstHalf L p b K).comp ⟨fun q => (0, q), by fun_prop⟩)
      ((firstHalf L p b K).comp ⟨fun q => (1, q), by fun_prop⟩) :=
    { toContinuousMap := firstHalf L p b K
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let G : ContinuousMap.Homotopy ((firstHalf L p b K).comp ⟨fun q => (1, q), by fun_prop⟩)
      ((secondHalf L p b K).comp ⟨fun q => (1, q), by fun_prop⟩) :=
    { toContinuousMap := secondHalf L p b K
      map_zero_left := fun q => (firstHalf_one L q).symm
      map_one_left := fun _ => rfl }
  (F.trans G).toContinuousMap

theorem nullHomotopy_apply (t : I) (q : Z × NullSpace p b K × UnitSphere E) :
    nullHomotopy L p b K (t, q) = if h : (t : ℝ) ≤ 1 / 2 then
      firstHalf L p b K (⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩, q)
    else secondHalf L p b K
      (⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩, q) :=
  ContinuousMap.Homotopy.trans_apply _ _ _

/-- The homotopy starts with the normalization of the join of `b` in the plane of `z` and the
identity on the kernel of `π z`. -/
theorem nullHomotopy_zero (z : Z) (H : NullSpace p b K) (x : UnitSphere E) :
    (nullHomotopy L p b K (0, (z, H, x))).val = NormedSpace.normalize
      ((x.val + L.ι z (radialMap b (L.π z x.val) - L.π z x.val), 0) : E × Height.W K) := by
  have h : nullHomotopy L p b K (0, (z, H, x)) = firstHalf L p b K (0, (z, H, x)) :=
    ContinuousMap.Homotopy.map_zero_left _ _
  rw [h, ← planeHomotopy_zero L z H]
  rfl

/-- The homotopy ends with the normalization of `ι z p`. -/
theorem nullHomotopy_one (z : Z) (H : NullSpace p b K) (x : UnitSphere E) :
    (nullHomotopy L p b K (1, (z, H, x))).val =
      NormedSpace.normalize ((L.ι z p.val, 0) : E × Height.W K) := by
  have h : nullHomotopy L p b K (1, (z, H, x)) = secondHalf L p b K (1, (z, H, x)) :=
    ContinuousMap.Homotopy.map_one_left _ _
  rw [h, ← planeContraction_one L z x.val]
  rfl

theorem nullHomotopy_neg (t : I) (z : Z) (H : NullSpace p b K) (x : UnitSphere E) :
    nullHomotopy L p b K (t, (-z, Height.flip H, -x)) = -nullHomotopy L p b K (t, (z, H, x)) := by
  rw [nullHomotopy_apply, nullHomotopy_apply]
  split_ifs
  · apply Subtype.ext
    change NormedSpace.normalize (planeHomotopy L (-z) (Height.flip H) _ (-x.val)) =
      -NormedSpace.normalize (planeHomotopy L z H _ x.val)
    rw [planeHomotopy_neg, NormedSpace.normalize_neg]
  · apply Subtype.ext
    change NormedSpace.normalize (planeContraction L p K (-z) _ (-x.val)) =
      -NormedSpace.normalize (planeContraction L p K z _ x.val)
    rw [planeContraction_neg, NormedSpace.normalize_neg]

end Vector

end TopComb.Hedetniemi.NullFamily
