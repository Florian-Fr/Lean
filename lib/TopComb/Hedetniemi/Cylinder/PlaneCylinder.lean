module

public import TopComb.Hedetniemi.Cylinder.PlaneSuspension
public import TopComb.Hedetniemi.KU.Cylinder

/-!
# The double mapping cylinder of a family of planes

For a family of planes `L` in `E` over the unit sphere `Z` of `U`, a self-map `b` of the circle and
a point `p` of the circle, the attaching maps `Z × S(E) → S(E × ℝᵏ)` are the normalized join of `b`
in the plane of `z` and the identity (`joinMap`), and the map `(z, x) ↦ ι z p` (`pointMap`). Their
double mapping cylinder is `PlaneCylinder L p b k`; it carries the involution `involution` given by
the antipodal maps of all spheres.

An odd map from this cylinder to the unit sphere of `C` gives an odd homotopy in the sense of
`PlaneSuspension.JoinHomotopy` (`joinHomotopyOfMap`).
-/

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.NullFamily TopComb.Hedetniemi.PlaneSuspension

namespace TopComb.Hedetniemi

section Scaled

variable {X C : Type} [TopologicalSpace X] [NormedAddCommGroup C] [NormedSpace ℝ C]

open Classical in
/-- The product of a function `φ` and a map to the unit sphere that is defined where `φ` is not
zero. -/
def scaled (φ : C(X, ℝ)) (F : C({x // φ x ≠ 0}, UnitSphere C)) (x : X) : C :=
  if h : φ x = 0 then 0 else φ x • (F ⟨x, h⟩).val

lemma scaled_of_eq {φ : C(X, ℝ)} (F : C({x // φ x ≠ 0}, UnitSphere C)) {x : X} (h : φ x = 0) :
    scaled φ F x = 0 := dite_eq_left h

lemma scaled_of_ne {φ : C(X, ℝ)} (F : C({x // φ x ≠ 0}, UnitSphere C)) {x : X} (h : φ x ≠ 0) :
    scaled φ F x = φ x • (F ⟨x, h⟩).val := dite_eq_right h

lemma norm_scaled (φ : C(X, ℝ)) (F : C({x // φ x ≠ 0}, UnitSphere C)) (x : X) :
    ‖scaled φ F x‖ = |φ x| := by
  by_cases h : φ x = 0
  · rw [scaled_of_eq F h, norm_zero, h, abs_zero]
  · rw [scaled_of_ne F h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]

lemma scaled_eq_zero {φ : C(X, ℝ)} {F : C({x // φ x ≠ 0}, UnitSphere C)} {x : X}
    (h : scaled φ F x = 0) : φ x = 0 :=
  abs_eq_zero.1 ((norm_scaled φ F x).symm.trans (h ▸ norm_zero))

lemma continuous_scaled (φ : C(X, ℝ)) (F : C({x // φ x ≠ 0}, UnitSphere C)) :
    Continuous (scaled φ F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : φ x = 0
  · rw [ContinuousAt, scaled_of_eq F h, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_scaled]
    have h1 := (φ.continuous.abs).tendsto x
    rwa [h, abs_zero] at h1
  · let S : Set X := {x | φ x ≠ 0}
    have hS : IsOpen S := isOpen_ne_fun φ.continuous continuous_const
    have hc : Continuous fun y : S => scaled φ F y.1 :=
      ((φ.continuous.comp continuous_subtype_val).smul (continuous_subtype_val.comp
        F.continuous)).congr fun y => (scaled_of_ne F y.2).symm
    exact (hS.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨x, h⟩ : S))).1 hc.continuousAt

end Scaled

variable {U E : Type} [NormedAddCommGroup U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : PlaneFamily (UnitSphere U) E) (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (k : ℕ)

omit [NormedSpace ℝ E] in
lemma pair_ne_zero {x : E} (h : x ≠ 0) : ((x, 0) : E × Height.W k) ≠ 0 :=
  fun h0 => h (congrArg Prod.fst h0)

lemma ι_ne_zero (z : UnitSphere U) : L.ι z p.val ≠ 0 := by
  intro h
  have h1 := congrArg (L.π z) h
  rw [L.π_ι, map_zero] at h1
  exact unitSphere_val_ne_zero p h1

/-- The attaching map given by the join of `b` in the plane of `z` and the identity. -/
def joinMap : C(UnitSphere U × UnitSphere E, UnitSphere (E × Height.W k)) :=
  normalizedFamily (fun q => (planeJoin L b q.1 q.2.val, 0))
    (((continuous_planeJoin L b).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const)
    fun q => pair_ne_zero k fun h => unitSphere_val_ne_zero q.2 (planeJoin_eq_zero h)

/-- The attaching map `(z, x) ↦ ι z p`. -/
def pointMap : C(UnitSphere U × UnitSphere E, UnitSphere (E × Height.W k)) :=
  normalizedFamily (fun q => (L.ι q.1 p.val, 0))
    (((L.ι.continuous.comp continuous_fst).clm_apply continuous_const).prodMk continuous_const)
    fun q => pair_ne_zero k (ι_ne_zero L p q.1)

/-- The double mapping cylinder of the two attaching maps `joinMap` and `pointMap`. -/
abbrev PlaneCylinder := Cylinder (joinMap L b k) (pointMap L p k)

/-- The antipodal map of the unit sphere as a continuous map. -/
def negSphere (V : Type) [NormedAddCommGroup V] : C(UnitSphere V, UnitSphere V) :=
  ⟨fun x => -x, continuous_neg⟩

/-- The product of the antipodal maps. -/
def negPair (U E : Type) [NormedAddCommGroup U] [NormedAddCommGroup E] :
    C(UnitSphere U × UnitSphere E, UnitSphere U × UnitSphere E) :=
  (negSphere U).prodMap (negSphere E)

lemma joinMap_neg (d : UnitSphere U × UnitSphere E) :
    joinMap L b k (negPair U E d) = negSphere _ (joinMap L b k d) := by
  apply Subtype.ext
  change NormedSpace.normalize ((planeJoin L b (-d.1) (-d.2.val), 0) : E × Height.W k) =
    -NormedSpace.normalize ((planeJoin L b d.1 d.2.val, 0) : E × Height.W k)
  rw [planeJoin_neg, ← NormedSpace.normalize_neg, Prod.neg_mk, neg_zero]

lemma pointMap_neg (d : UnitSphere U × UnitSphere E) :
    pointMap L p k (negPair U E d) = negSphere _ (pointMap L p k d) := by
  apply Subtype.ext
  change NormedSpace.normalize ((L.ι (-d.1) p.val, 0) : E × Height.W k) =
    -NormedSpace.normalize ((L.ι d.1 p.val, 0) : E × Height.W k)
  rw [L.ι_neg, ← NormedSpace.normalize_neg, Prod.neg_mk, neg_zero, neg_apply]

/-- The involution of the cylinder given by the antipodal maps of all spheres. -/
def involution : C(PlaneCylinder L p b k, PlaneCylinder L p b k) :=
  Cylinder.act _ _ (negSphere _) (negPair U E) (joinMap_neg L b k) (pointMap_neg L p k)

section Extension

variable {L p b k} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  (g : C(PlaneCylinder L p b k, UnitSphere C))

/-- The normalization of a family `v` of vectors on the set where `φ` is not zero, for a function
`φ` that is zero wherever `v` is zero. -/
def normalizedOn {X : Type} [TopologicalSpace X] (φ : C(X, ℝ)) (v : C(X, E))
    (h : ∀ y, v y = 0 → φ y = 0) : C({x // φ x ≠ 0}, UnitSphere E) :=
  normalizedFamily (fun x => v x.1) (v.continuous.comp continuous_subtype_val)
    fun x h0 => x.2 (h _ h0)

/-- The inclusion of `E` in the coordinates of `E × ℝᵏ`. -/
def firstCoordinate (E : Type) [NormedAddCommGroup E] (k : ℕ) : C(E, E × Height.W k) :=
  ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩

/-- The restriction of a map of the cylinder to the sphere of `E`, extended homogeneously. -/
def sphereExtension : C(E, C) :=
  ⟨scaled ⟨norm, continuous_norm⟩ ((g.comp (Cylinder.left _ _)).comp
    (normalizedOn _ (firstCoordinate E k) fun _ h =>
      (congrArg norm (congrArg Prod.fst h)).trans norm_zero)), continuous_scaled _ _⟩

lemma sphereExtension_of_ne {x : E} (h : x ≠ 0) : sphereExtension g x =
    ‖x‖ • (g (Cylinder.left _ _ (normalized (x, 0) (pair_ne_zero k h)))).val :=
  scaled_of_ne _ (norm_ne_zero_iff.2 h)

/-- The length of `f_z x` as a function. -/
def joinNorm (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle)) :
    C(I × UnitSphere U × E, ℝ) :=
  ⟨fun q => ‖planeJoin L b q.2.1 q.2.2‖, ((continuous_planeJoin L b).comp continuous_snd).norm⟩

lemma joinNorm_eq_zero {q : I × UnitSphere U × E} (h : q.2.2 = 0) : joinNorm L b q = 0 := by
  change ‖planeJoin L b q.2.1 q.2.2‖ = 0
  have h0 := planeJoin_smul L b q.2.1 le_rfl (0 : E)
  rw [zero_smul, zero_smul] at h0
  rw [h, h0, norm_zero]

/-- The restriction of a map of the cylinder to the cylinder part, extended to all vectors. -/
def middleExtension : C(I × UnitSphere U × E, C) :=
  ⟨scaled (joinNorm L b) ((g.comp (Cylinder.middle _ _)).comp
    ((ContinuousMap.prodMk ⟨fun q => q.1.2.1, continuous_snd.fst.comp continuous_subtype_val⟩
      (normalizedOn (joinNorm L b) ⟨fun q => q.2.2, continuous_snd.snd⟩
        fun _ h => joinNorm_eq_zero h)).prodMk
          ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩)), continuous_scaled _ _⟩

lemma joinNorm_ne_zero {t : I} {z : UnitSphere U} {x : E} (h : x ≠ 0) :
    joinNorm L b (t, z, x) ≠ 0 :=
  norm_ne_zero_iff.2 fun h0 => h (planeJoin_eq_zero h0)

lemma middleExtension_of_ne {t : I} {z : UnitSphere U} {x : E} (h : x ≠ 0) :
    middleExtension g (t, z, x) = ‖planeJoin L b z x‖ •
      (g (Cylinder.middle _ _ ((z, normalized x h), t))).val :=
  scaled_of_ne _ (joinNorm_ne_zero h)

lemma middleExtension_zero (t : I) (z : UnitSphere U) : middleExtension g (t, z, 0) = 0 :=
  scaled_of_eq _ (joinNorm_eq_zero rfl)

lemma sphereExtension_zero : sphereExtension g 0 = 0 :=
  scaled_of_eq _ (norm_zero (E := E))

lemma normalized_neg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) (h : x ≠ 0) :
    normalized (-x) (neg_ne_zero.2 h) = -normalized x h :=
  Subtype.ext (NormedSpace.normalize_neg x)

lemma joinMap_normalized (z : UnitSphere U) {x : E} (h : x ≠ 0) (h' : planeJoin L b z x ≠ 0) :
    joinMap L b k (z, normalized x h) = normalized (planeJoin L b z x, 0) (pair_ne_zero k h') := by
  apply Subtype.ext
  change NormedSpace.normalize ((planeJoin L b z (‖x‖⁻¹ • x), 0) : E × Height.W k) =
    NormedSpace.normalize _
  have hx : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h)
  have he : ((‖x‖⁻¹ • planeJoin L b z x, 0) : E × Height.W k) =
    ‖x‖⁻¹ • (planeJoin L b z x, 0) := Prod.ext rfl (smul_zero _).symm
  rw [planeJoin_smul L b z hx.le, he, NormedSpace.normalize_smul_of_pos hx]

/-- The odd homotopy given by an odd map of the cylinder to a unit sphere. -/
def joinHomotopyOfMap (hg : ∀ y, g (involution L p b k y) = -g y) : JoinHomotopy L b C where
  β := sphereExtension g
  β_ne x h := norm_eq_zero.1 (scaled_eq_zero h)
  β_neg x := by
    by_cases h : x = 0
    · subst h
      rw [neg_zero, sphereExtension_zero, neg_zero]
    · rw [sphereExtension_of_ne g h, sphereExtension_of_ne g (neg_ne_zero.2 h), norm_neg,
        ← smul_neg]
      have h1 : normalized ((-x, 0) : E × Height.W k) (pair_ne_zero k (neg_ne_zero.2 h)) =
          negSphere _ (normalized (x, 0) (pair_ne_zero k h)) := by
        apply Subtype.ext
        change NormedSpace.normalize _ = -NormedSpace.normalize _
        rw [← NormedSpace.normalize_neg, Prod.neg_mk, neg_zero]
      rw [h1]
      exact congrArg (fun y : UnitSphere C => ‖x‖ • y.val) (hg (Cylinder.left _ _ _))
  G := middleExtension g
  G_ne t z x h := by
    by_contra h0
    exact joinNorm_ne_zero (L := L) (b := b) (t := t) (z := z) h0 (scaled_eq_zero h)
  G_neg t z x := by
    by_cases h : x = 0
    · subst h
      rw [neg_zero, middleExtension_zero, middleExtension_zero, neg_zero]
    · rw [middleExtension_of_ne g h, middleExtension_of_ne g (neg_ne_zero.2 h), planeJoin_neg,
        norm_neg, ← smul_neg, normalized_neg x h]
      exact congrArg (fun y : UnitSphere C => ‖planeJoin L b z x‖ • y.val)
        (hg (Cylinder.middle _ _ ((z, normalized x h), t)))
  G_zero z x := by
    by_cases h : x = 0
    · subst h
      have h0 : planeJoin L b z 0 = 0 := by
        simpa only [zero_smul] using planeJoin_smul L b z le_rfl (0 : E)
      rw [middleExtension_zero, h0, sphereExtension_zero]
    · have h' : planeJoin L b z x ≠ 0 := fun h0 => h (planeJoin_eq_zero h0)
      rw [middleExtension_of_ne g h, sphereExtension_of_ne g h', Cylinder.middle_zero,
        joinMap_normalized z h h']
  α := ⟨fun z => (g (Cylinder.left _ _ (normalized (L.ι z p.val, 0)
      (pair_ne_zero k (ι_ne_zero L p z))))).val,
    continuous_subtype_val.comp (g.continuous.comp ((Cylinder.left _ _).continuous.comp
      (normalizedFamily (fun z => ((L.ι z p.val, 0) : E × Height.W k))
        ((L.ι.continuous.clm_apply continuous_const).prodMk continuous_const)
          fun z => pair_ne_zero k (ι_ne_zero L p z)).continuous))⟩
  α_ne z := unitSphere_val_ne_zero _
  α_neg z := by
    change (g (Cylinder.left _ _ (normalized (L.ι (-z) p.val, 0) _))).val = -(g _).val
    have h1 : normalized ((L.ι (-z) p.val, 0) : E × Height.W k)
        (pair_ne_zero k (ι_ne_zero L p (-z))) =
          negSphere _ (normalized (L.ι z p.val, 0) (pair_ne_zero k (ι_ne_zero L p z))) := by
      apply Subtype.ext
      change NormedSpace.normalize _ = -NormedSpace.normalize _
      rw [← NormedSpace.normalize_neg, Prod.neg_mk, neg_zero, L.ι_neg, neg_apply]
    rw [h1]
    exact congrArg Subtype.val (hg (Cylinder.left _ _ _))
  len z x := ‖planeJoin L b z x‖
  len_nonneg _ _ := norm_nonneg _
  G_one z x := by
    by_cases h : x = 0
    · subst h
      have h0 : planeJoin L b z 0 = 0 := by
        simpa only [zero_smul] using planeJoin_smul L b z le_rfl (0 : E)
      rw [middleExtension_zero, h0, norm_zero, zero_smul]
    · rw [middleExtension_of_ne g h, Cylinder.middle_one]
      rfl

end Extension

end TopComb.Hedetniemi
