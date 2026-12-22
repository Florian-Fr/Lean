module

public import TopComb.Cohomology.Grassmann.Stong

@[expose] public section

/-!
# Powers of the first Stiefel–Whitney class of a real Grassmannian

Stong, *Cup products in Grassmannians* (1982), §1, first Proposition, p. 103.
We write the ambient dimension as the sum of the rank and corank. In the
interior range the height lies between two consecutive integers. The power
between the uniform nonvanishing and vanishing bounds detects the exceptions.

The signed maximal minors identify the orientation class with the pullback
of the antipodal class along the map sending a plane to its determinant line. This
identification is proved here; only the heights are taken from Stong.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti ModTwoAlternant Examples

variable {k : ℕ+} {n s m N : ℕ}

/-- Stong's height formula in rank and corank coordinates, including the
projective cases and full rank. The dyadic interval is open on the left. The dyadic
hypotheses are required in every branch, so the case `k + n = 1` is not covered here; it is
covered by `grassmann_orientation_ht_fullRank` and `grassmann_orientation_last_nonzero_iff`. -/
theorem grassmann_orientation_height_rank_corank
    (hlo : 2 ^ s < k.val + n) (hhi : k.val + n ≤ 2 ^ (s + 1)) :
    grassmannOrientationHeight k (k.val + n) =
      ((if n = 0 then 0 else if min k.val n = 1 then k.val + n - 1
        else interiorHeight (min k.val n) (k.val + n) s : ℕ) : WithBot ℕ∞) := by
  have hk : 0 < k.val := k.property
  split
  next h =>
    subst n
    simpa only [Nat.add_zero, Nat.cast_zero] using grassmann_orientation_ht_fullRank k
  next hn =>
    split
    next h =>
      rw [grassmann_orientation_ht_eq (by omega)]
      simp only [stongHeight, ite_eq_right (show k.val ≠ k.val + n by omega),
        ite_eq_left (show k.val = 1 ∨ k.val + n = k.val + 1 by omega)]
    next h =>
      simpa only [Nat.add_sub_cancel_left] using
        grassmann_orientation_ht_min (k := k) (N := k.val + n)
          (by omega) (by omega) hlo hhi

/-- In the interior range, the ordinary powers that survive are precisely
the powers up to the endpoint in Stong's formula. -/
theorem grassmann_orientation_power_nonzero_in_range
    (hq : 2 ≤ min k.val n) (hlo : 2 ^ s < k.val + n) (hhi : k.val + n ≤ 2 ^ (s + 1)) :
    Height.mono (grassmannOrientationClass k (k.val + n)) m ≠ 0 ↔
      m ≤ interiorHeight (min k.val n) (k.val + n) s := by
  rw [← le_grassmannOrientationHeight_iff (by omega),
    grassmann_orientation_height_rank_corank hlo hhi, ite_eq_right (by omega : n ≠ 0),
    ite_eq_right (by omega : min k.val n ≠ 1)]
  exact_mod_cast Iff.rfl

/-- Uniform bounds from Stong's formula. At rank and corank at least two
the power two below the dyadic endpoint survives, and the endpoint vanishes. -/
theorem grassmann_orientation_dyadic_bounds
    (hq : 2 ≤ min k.val n) (hlo : 2 ^ s < k.val + n) (hhi : k.val + n ≤ 2 ^ (s + 1)) :
    Height.mono (grassmannOrientationClass k (k.val + n)) (2 ^ (s + 1) - 2) ≠ 0 ∧
      Height.mono (grassmannOrientationClass k (k.val + n)) (2 ^ (s + 1)) = 0 := by
  constructor
  · rw [grassmann_orientation_power_nonzero_in_range hq hlo hhi, interiorHeight]
    split <;> omega
  · rw [← not_ne_iff]
    intro h
    rw [grassmann_orientation_power_nonzero_in_range hq hlo hhi, interiorHeight] at h
    split at h <;> omega

/-- The intermediate power vanishes exactly in the rank-two or exceptional
rank-three cases of Stong's formula, allowing orthogonal complements. -/
theorem grassmann_orientation_dyadic_pred_zero_iff
    (hq : 2 ≤ min k.val n) (hlo : 2 ^ s < k.val + n) (hhi : k.val + n ≤ 2 ^ (s + 1)) :
    Height.mono (grassmannOrientationClass k (k.val + n)) (2 ^ (s + 1) - 1) = 0 ↔
      min k.val n = 2 ∨ (min k.val n = 3 ∧ k.val + n = 2 ^ s + 1) := by
  rw [← not_ne_iff, grassmann_orientation_power_nonzero_in_range hq hlo hhi, interiorHeight]
  split <;> omega

/-- The endpoint test for any ambient dimension, including dimension one.
The two displayed powers straddle the first vanishing exponent. -/
theorem grassmann_orientation_last_nonzero_iff (hk : k.val ≤ N) :
    (Height.mono (grassmannOrientationClass k N) m ≠ 0 ∧
      Height.mono (grassmannOrientationClass k N) (m + 1) = 0) ↔
      m = stongHeight k.val N := by
  rw [grassmann_orientation_mono_ne_zero_iff hk, ← not_ne_iff,
    grassmann_orientation_mono_ne_zero_iff hk]
  omega

/-! ## The determinant line -/

/-- Index the maximal minors by the coordinates of the ambient Plücker space. -/
noncomputable def grassmannMinorIndices (hk : k.val ≤ N) :
    Fin (N.choose k.val - 1 + 1) ≃ Set.powersetCard (Fin N) k.val := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin,
    Nat.sub_add_cancel (Nat.choose_pos hk)]

variable {d : ℕ} (e : Fin (d + 1) ≃ Set.powersetCard (Fin N) k.val)

/-- Unit vector in the determinant line, with sign prescribed by the orientation. -/
def grassmannDeterminantUnit : C(finiteOrientedGrassmannian k N, Sphere d) := by
  let u : C(finiteOrientedGrassmannian k N, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => WithLp.toLp 2 (fun i => orientedPlucker k N x (e i)),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (continuous_apply (e i)).comp (orientedPlucker k N).continuous)⟩
  have hn (x) : u x ≠ 0 := by
    intro h
    apply orientedPlucker_ne_zero x
    funext s
    obtain ⟨i, rfl⟩ := e.surjective s
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z i) h
  refine ⟨fun x => ⟨NormedSpace.normalize (u x), ?_⟩, ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using
      NormedSpace.norm_normalize_eq_one_iff.mpr (hn x)
  · exact ((u.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul
      u.continuous).subtype_mk _

/-- Reversing orientation negates the unit determinant vector. -/
theorem grassmannDeterminantUnit_deck (x : finiteOrientedGrassmannian k N) :
    grassmannDeterminantUnit e (VectorBundleOrientationCover.deck x) =
      -grassmannDeterminantUnit e x := by
  apply Subtype.ext
  change NormedSpace.normalize
    (WithLp.toLp 2 (fun i => orientedPlucker k N (VectorBundleOrientationCover.deck x) (e i)) :
      EuclideanSpace ℝ (Fin (d + 1))) = -NormedSpace.normalize
    (WithLp.toLp 2 (fun i => orientedPlucker k N x (e i)) : EuclideanSpace ℝ (Fin (d + 1)))
  rw [orientedPlucker_deck, ← NormedSpace.normalize_neg]
  rfl

/-- The projective point of the signed maximal minors is independent of orientation. -/
theorem grassmannDeterminantUnit_factors :
    Function.FactorsThrough ((projection d).comp (grassmannDeterminantUnit e))
      finiteOrientedGrassmannian.forget := by
  intro x y h
  change x.proj = y.proj at h
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) h with rfl | rfl
  · rfl
  · simp only [ContinuousMap.comp_apply, grassmannDeterminantUnit_deck]
    exact RealProjectiveSpace.mk_neg _ _

local instance : MulAction ℤˣ (finiteOrientedGrassmannian k N) := grassmannOrientationSigns k N

/-- The determinant line of a real plane, in projective coordinates given by
its maximal minors. -/
def grassmannDeterminantLine : C(RGr k N, RP d) :=
  (grassmann_orientation_principal k N).toIsQuotientMap.lift
    ((projection d).comp (grassmannDeterminantUnit e)) (grassmannDeterminantUnit_factors e)

/-- The determinant unit vectors project to the corresponding determinant lines. -/
theorem grassmannDeterminantLine_proj (x : finiteOrientedGrassmannian k N) :
    projection d (grassmannDeterminantUnit e x) = grassmannDeterminantLine e x.proj :=
  (DFunLike.congr_fun ((grassmann_orientation_principal k N).toIsQuotientMap.lift_comp
    ((projection d).comp (grassmannDeterminantUnit e)) (grassmannDeterminantUnit_factors e)) x).symm

/-- Every unit vector of the determinant line specifies a unique orientation. -/
theorem grassmannDeterminantLine_fiber (V : RGr k N) (u : Sphere d)
    (h : projection d u = grassmannDeterminantLine e V) :
    ∃! x : finiteOrientedGrassmannian k N, x.proj = V ∧ grassmannDeterminantUnit e x = u := by
  obtain ⟨x, hx⟩ := (grassmann_orientation_principal k N).surjective V
  change x.proj = V at hx
  rw [← hx, ← grassmannDeterminantLine_proj] at h
  have hex : ∃ y : finiteOrientedGrassmannian k N,
      y.proj = V ∧ grassmannDeterminantUnit e y = u := by
    rcases (RealProjectiveSpace.mk_eq_mk_iff d _ _).mp h with he | he
    · exact ⟨x, hx, he.symm⟩
    · exact ⟨VectorBundleOrientationCover.deck x,
        (VectorBundleOrientationCover.proj_deck x).trans hx,
        (grassmannDeterminantUnit_deck e x).trans he.symm⟩
  obtain ⟨y, hyV, hyu⟩ := hex
  refine ⟨y, ⟨hyV, hyu⟩, ?_⟩
  rintro z ⟨hzV, hzu⟩
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) (hzV.trans hyV.symm) with he | he
  · exact he
  · rw [he, grassmannDeterminantUnit_deck, hyu] at hzu
    exact ((projectiveDoubleCover d).free u hzu).elim

/-- Pulling the antipodal class back along the determinant-line map gives the
first Stiefel–Whitney class of the tautological bundle. -/
theorem grassmannOrientationClass_pull_determinant :
    Postnikov.pull (grassmannDeterminantLine e) Height.R 1 (antipodalClass d) =
      grassmannOrientationClass k N := by
  exact Height.DoubleCover.w₁_natural (grassmann_orientation_principal k N)
    (antipodal_principal d) (grassmannDeterminantUnit e) (grassmannDeterminantLine e)
    (grassmannDeterminantLine_proj e) (fun x => by
      change grassmannDeterminantUnit e (VectorBundleOrientationCover.deck x) = _
      simp [grassmannDeterminantUnit_deck])

end TopComb.Geometry
