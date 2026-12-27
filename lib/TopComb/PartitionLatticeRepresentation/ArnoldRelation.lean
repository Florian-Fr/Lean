module

public import TopComb.ConfigurationCohomology.Decomposition
public import TopComb.PartitionLatticeRepresentation.WordProducts

/-!
# The relations between the classes of pairs of points

Let `V` be a real vector space of dimension `d = e + 2`, let `π` be a partition of a set `ι`, and
let `F_π` be the space of the families in `V` that are injective on the blocks of `π`. For `i`, `j`
in one block let `α i j` be the class of the direction of `x i - x j` in `H^{d-1}(F_π; R)`. For
every commutative ring `R` these classes satisfy

* `α i j * α k l = (-1)^(d-1) • (α k l * α i j)`,
* `α j i = (-1)^d • α i j`,
* `α x a * α x b = α x a * α a b + (-1)^(d-1) • (α x b * α b a)` for distinct `x`, `a`, `b`.

The last relation is due to V. I. Arnold for the plane and to F. R. Cohen in general.

## Main definitions and results

* `configurationSign e`: the sign `(-1)^(e+1)`.
* `isArnoldSystem_pairClass`: the relations.

## Method

The basis of the cohomology for three points shows that `α 0 1 * α 0 2` is a combination
`a (α 0 1 * α 1 2) + b (α 0 2 * α 1 2)`. The coefficients, and the effect of the antipodal map on
the class of the sphere, are determined by the restriction to three maps from `S^{d-1} × S^{d-1}`,
for which two of the points are close to each other.

## References

* V. I. Arnold, *The cohomology ring of the colored braid group*, Mat. Zametki 5 (1969), 227–231.
* F. R. Cohen, *The homology of `C_{n+1}`-spaces, `n ≥ 0`*, in: The Homology of Iterated Loop
  Spaces, Lecture Notes in Math. 533, Springer, 1976, 207–351.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing
  TopComb.ConfigurationCohomology

namespace TopComb.PartitionRep

/-- The sign `(-1)^(e+1) = (-1)^(d-1)` for a real vector space of dimension `d = e + 2`. -/
def configurationSign (e : ℕ) : ℤˣ := (-1) ^ (e + 1)

variable (R : Type) [CommRing R] {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) {X : Type} [TopologicalSpace X]

/-! ### Classes of directions -/

theorem directionClass_mul_comm (f g : C(X, V)) : directionClass R φ f * directionClass R φ g =
    configurationSign e • (directionClass R φ g * directionClass R φ f) := by
  obtain ⟨a, ha⟩ := exists_directionClass_eq R φ f
  obtain ⟨b, hb⟩ := exists_directionClass_eq R φ g
  have h : ((configurationSign e : ℤˣ) : ℤ) = (-1) ^ ((e + 1) * (e + 1)) := by
    rw [configurationSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_mul]
    rcases Nat.even_or_odd (e + 1) with h | h
    · rw [h.neg_one_pow, one_pow]
    · rw [h.neg_one_pow, h.neg_one_pow]
  rw [ha, hb, of_mul_of_comm, Units.smul_def, h]

/-- Two maps without zeros that are homotopic along segments without zeros have the same class. -/
theorem directionClass_eq_of_segment (f g : C(X, V))
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • f x + t • g x ≠ 0) :
    directionClass R φ f = directionClass R φ g := by
  have hf (x : X) : f x ≠ 0 := by simpa using h x 0 le_rfl zero_le_one
  have hg (x : X) : g x ≠ 0 := by simpa using h x 1 zero_le_one le_rfl
  let H : C(unitInterval × X, V) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2, by fun_prop⟩
  have hH (p) : H p ≠ 0 := h p.2 p.1 p.1.2.1 p.1.2.2
  rw [directionClass_eq R φ f hf, directionClass_eq R φ g hg]
  refine congrArg (fun F : _ →ₐ[R] _ => F _) (ringPull_homotopic R ⟨{
    toFun p := direction φ H hH p
    continuous_toFun := (direction φ H hH).continuous
    map_zero_left x := sph_ext ?_
    map_one_left x := sph_ext ?_ }⟩)
  · rw [sphVec_direction, sphVec_direction]
    simp [H]
  · rw [sphVec_direction, sphVec_direction]
    simp [H]

/-- The antipodal map of the sphere. -/
def sphNeg : C(Sph e, Sph e) := direction φ ⟨fun u => -φ (sphVec u), by
  have := continuous_sphVec (e := e)
  fun_prop⟩ fun u => neg_ne_zero.2 ((map_ne_zero_iff _ φ.injective).2 (sphVec_ne_zero u))

theorem sphVec_sphNeg (u : Sph e) : sphVec (sphNeg φ u) = -sphVec u := by
  rw [sphNeg, sphVec_direction]
  simp [norm_sphVec]

/-- The evaluation of a class in `H^{e+1}(S^{e+1}; R)` on the fundamental class. -/
def sphereEval : CohomologyGroup R (TopCat.of (Sph e)) (e + 1) ≃ₗ[R] R :=
  singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) e

theorem sphereEval_sphereGenerator : sphereEval R (sphereGenerator R e) = 1 :=
  (singularCohomologyTopCatSphereEquiv_apply R (ModuleCat.of R R) e _).trans
    (singularKronecker_singularCohomologyTopCatSphereGenerator R e)

theorem exists_smul_sphereClass_eq (x : CohomologyGroup R (TopCat.of (Sph e)) (e + 1)) :
    ∃ c : R, cohomologyOf (e + 1) x = c • sphereClass R e := by
  refine ⟨sphereEval R x, ?_⟩
  rw [sphereClass, ← map_smul]
  refine congrArg _ ((sphereEval R).injective ?_)
  rw [map_smul, sphereEval_sphereGenerator, smul_eq_mul, mul_one]

theorem eq_zero_of_smul_sphereClass_eq_zero {c : R} (h : c • sphereClass R e = 0) : c = 0 := by
  rw [sphereClass, ← map_smul] at h
  have h' := DirectSum.of_injective (β := CohomologyGroup R (TopCat.of (Sph e))) _
    (h.trans (map_zero (cohomologyOf (e + 1))).symm)
  have h₂ := congrArg (sphereEval R) h'
  rwa [map_smul, sphereEval_sphereGenerator, map_zero, smul_eq_mul, mul_one] at h₂

theorem sphereClass_mul_self : sphereClass R e * sphereClass R e = 0 := by
  rw [sphereClass, cohomologyOf_mul rfl]
  exact (congrArg _ (TopCat.singularCup_singularCohomologyTopCatSphereGenerator_self
    (k := R) e)).trans (map_zero _)

/-- The class of the negative of a map is a fixed multiple of the class of the map. -/
theorem exists_directionClass_neg : ∃ c : R, c * c = 1 ∧ ∀ {X : Type} [TopologicalSpace X]
    (f : C(X, V)), directionClass R φ (-f) = c • directionClass R φ f := by
  obtain ⟨c, hc⟩ := exists_smul_sphereClass_eq R
    (degPull R (sphNeg φ) (e + 1) (sphereGenerator R e))
  rw [← ringPull_cohomologyOf, ← sphereClass] at hc
  refine ⟨c, ?_, fun {X} _ f => ?_⟩
  · have h : (sphNeg φ).comp (sphNeg φ) = .id _ := ContinuousMap.ext fun u => sph_ext (by
      rw [ContinuousMap.comp_apply, sphVec_sphNeg, sphVec_sphNeg, neg_neg, ContinuousMap.id_apply])
    have h' := ringPull_comp R (sphNeg φ) (sphNeg φ) (sphereClass R e)
    rw [h, ringPull_id, hc, map_smul, hc, smul_smul] at h'
    have := eq_zero_of_smul_sphereClass_eq_zero (e := e) R (c := c * c - 1) (by
      rw [sub_smul, ← h', one_smul, sub_self])
    exact sub_eq_zero.1 this
  · by_cases hf : ∀ x, f x ≠ 0
    · have hf' : ∀ x, (-f) x ≠ 0 := fun x => neg_ne_zero.2 (hf x)
      rw [directionClass_eq R φ f hf, directionClass_eq R φ (-f) hf', ← map_smul, ← hc,
        ← ringPull_comp]
      congr 2
      refine ContinuousMap.ext fun x => sph_ext ?_
      rw [ContinuousMap.comp_apply, sphVec_sphNeg, sphVec_direction, sphVec_direction]
      simp
    · have hf' : ¬∀ x, (-f) x ≠ 0 := fun h => hf fun x => neg_ne_zero.1 (h x)
      rw [directionClass, directionClass, dite_eq_right hf, dite_eq_right hf', smul_zero]

/-! ### Maps from the product of two spheres -/

section Torus

/-- The map `(u, v) ↦ a u + b v`. -/
def torusMap (a b : ℝ) : C(Sph e × Sph e, V) :=
  ⟨fun p => φ (a • sphVec p.1 + b • sphVec p.2), by
    have := continuous_sphVec (e := e)
    fun_prop⟩

theorem torus_ne_zero {a b : ℝ} (h : |a| ≠ |b|) (p : Sph e × Sph e) :
    a • sphVec p.1 + b • sphVec p.2 ≠ 0 := fun h' => h (by
  have := congrArg norm (eq_neg_of_add_eq_zero_left h')
  simpa [norm_smul, norm_sphVec] using this)

theorem directionClass_torusMap_fst {a b : ℝ} (h : |b| < a) :
    directionClass R φ (torusMap φ a b) = ringPull R ContinuousMap.fst (sphereClass R e) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt h
  have h₀ : ∀ p, torusMap φ a 0 p ≠ 0 := fun p => (map_ne_zero_iff _ φ.injective).2
    (torus_ne_zero (by simpa using ha.ne') p)
  rw [directionClass_eq_of_segment R φ (torusMap φ a b) (torusMap φ a 0) fun p t h₁ h₂ => ?_,
    directionClass_eq R φ _ h₀]
  · congr 2
    refine ContinuousMap.ext fun p => sph_ext ?_
    rw [sphVec_direction]
    simp [torusMap, norm_smul, norm_sphVec, smul_smul, abs_of_pos ha, ha.ne']
  · have : (1 - t) • torusMap φ a b p + t • torusMap φ a 0 p =
        φ (a • sphVec p.1 + ((1 - t) * b) • sphVec p.2) := by
      simp only [torusMap, ContinuousMap.coe_mk, ← map_smul, ← map_add]
      congr 1
      module
    rw [this]
    refine (map_ne_zero_iff _ φ.injective).2 (torus_ne_zero (ne_of_gt ?_) p)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_pos ha]
    nlinarith [abs_nonneg b]

theorem directionClass_torusMap_snd {a b : ℝ} (h : |a| < b) :
    directionClass R φ (torusMap φ a b) = ringPull R ContinuousMap.snd (sphereClass R e) := by
  have hb : 0 < b := (abs_nonneg a).trans_lt h
  have h₀ : ∀ p, torusMap φ 0 b p ≠ 0 := fun p => (map_ne_zero_iff _ φ.injective).2
    (torus_ne_zero (by rw [abs_zero]; exact (abs_pos.2 hb.ne').ne) p)
  rw [directionClass_eq_of_segment R φ (torusMap φ a b) (torusMap φ 0 b) fun p t h₁ h₂ => ?_,
    directionClass_eq R φ _ h₀]
  · congr 2
    refine ContinuousMap.ext fun p => sph_ext ?_
    rw [sphVec_direction]
    simp [torusMap, norm_smul, norm_sphVec, smul_smul, abs_of_pos hb, hb.ne']
  · have : (1 - t) • torusMap φ a b p + t • torusMap φ 0 b p =
        φ (((1 - t) * a) • sphVec p.1 + b • sphVec p.2) := by
      simp only [torusMap, ContinuousMap.coe_mk, ← map_smul, ← map_add]
      congr 1
      module
    rw [this]
    refine (map_ne_zero_iff _ φ.injective).2 (torus_ne_zero (ne_of_lt ?_) p)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_pos hb]
    nlinarith [abs_nonneg a]

/-- Three points `a i u + b i v`. -/
def torusPoints (a b : Fin 3 → ℝ) (h : ∀ i j, i ≠ j → |a i - a j| ≠ |b i - b j|) :
    C(Sph e × Sph e, blockConfiguration V (⊤ : Setoid (Fin 3))) :=
  ⟨fun p => ⟨fun i => torusMap φ (a i) (b i) p, fun i j _ hij => by
    by_contra hne
    refine torus_ne_zero (h i j hne) p (φ.injective ?_)
    rw [map_zero, ← sub_eq_zero.2 hij]
    simp only [torusMap, ContinuousMap.coe_mk, ← map_sub]
    congr 1
    module⟩, by fun_prop⟩

theorem ringPull_torusPoints (a b : Fin 3 → ℝ) (h : ∀ i j, i ≠ j → |a i - a j| ≠ |b i - b j|)
    {i j : Fin 3} (hij : i ≠ j) : ringPull R (torusPoints φ a b h) (pairClass R φ ⊤ i j) =
      directionClass R φ (torusMap φ (a i - a j) (b i - b j)) := by
  rw [pairClass, ringPull_directionClass R φ _ _ (pointDiff_ne_zero trivial hij)]
  congr 1
  refine ContinuousMap.ext fun p => ?_
  change φ _ - φ _ = φ _
  rw [← map_sub]
  congr 1
  module

theorem eq_zero_of_smul_mul_eq_zero {c : R}
    (h : c • (ringPull R (ContinuousMap.fst : C(Sph e × Sph e, Sph e)) (sphereClass R e) *
      ringPull R (ContinuousMap.snd : C(Sph e × Sph e, Sph e)) (sphereClass R e)) = 0) :
    c = 0 := by
  refine eq_zero_of_smul_sphereClass_eq_zero (e := e) R ?_
  refine (eq_zero_of_add_sphereClass_mul_eq_zero (Y := Sph e) (e := e) (a := 0) ?_).2
  rw [map_zero, zero_add, map_smul, mul_smul_comm, h]

end Torus

/-! ### Three points -/

section Three

theorem forest_three {g : Fin 3 → Fin 3} (h : ∀ i, i ≤ g i) (hg : edgeCount g = 2) :
    g 2 = 2 ∧ g 1 = 2 ∧ (g 0 = 1 ∨ g 0 = 2) := by
  have h₂ : g 2 = 2 := le_antisymm (Fin.le_last _) (h 2)
  have h₁ : (Finset.univ.filter fun i => g i ≠ i) ⊆ {0, 1} := fun i hi => by
    fin_cases i
    · simp
    · simp
    · simp [h₂] at hi
  have h₃ := Finset.eq_of_subset_of_card_le h₁ (by
    change _ ≤ edgeCount g
    rw [hg]
    decide)
  have h₄ : g 0 ≠ 0 := by
    have : (0 : Fin 3) ∈ (Finset.univ.filter fun i => g i ≠ i) := by rw [h₃]; decide
    simpa using this
  have h₅ : g 1 ≠ 1 := by
    have : (1 : Fin 3) ∈ (Finset.univ.filter fun i => g i ≠ i) := by rw [h₃]; decide
    simpa using this
  have := h 1
  refine ⟨h₂, ?_, ?_⟩ <;> omega

theorem exists_pairClass_mul_eq : ∃ a b : R,
    a • (pairClass R φ (⊤ : Setoid (Fin 3)) 0 1 * pairClass R φ ⊤ 1 2) +
      b • (pairClass R φ ⊤ 0 2 * pairClass R φ ⊤ 1 2) =
        pairClass R φ ⊤ 0 1 * pairClass R φ ⊤ 0 2 := by
  obtain ⟨x, hx⟩ := exists_directionClass_eq R φ (pointDiff (V := V) (⊤ : Setoid (Fin 3)) 0 1)
  obtain ⟨y, hy⟩ := exists_directionClass_eq R φ (pointDiff (V := V) (⊤ : Setoid (Fin 3)) 0 2)
  obtain ⟨b, hb⟩ := exists_basis_blockConfiguration R φ (Equiv.refl (Fin 3)) ⊤ ((e + 1) * 2)
  have hz : pairClass R φ (⊤ : Setoid (Fin 3)) 0 1 * pairClass R φ ⊤ 0 2 =
      cohomologyOf ((e + 1) * 2) (cohomologyCup (mul_two (e + 1)).symm x y) := by
    rw [pairClass, pairClass, hx, hy, cohomologyOf_mul (mul_two (e + 1)).symm]
  rw [hz, ← Submodule.mem_span_pair]
  have h := Submodule.mem_map_of_mem (f := cohomologyOf (K := R)
    (X := TopCat.of (blockConfiguration V (⊤ : Setoid (Fin 3)))) ((e + 1) * 2))
    (b.mem_span (cohomologyCup (mul_two (e + 1)).symm x y))
  rw [Submodule.map_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [hb]
  have h₁ : blockForestClass R φ (Equiv.refl (Fin 3)) ⊤ g.1.1 =
      forestClass R φ (⊤ : Setoid (Fin 3)) g.1.1 := ringPull_id R _
  obtain ⟨h₂, h₃, h₄⟩ := forest_three g.1.2.1 (Nat.eq_of_mul_eq_mul_left e.succ_pos g.2)
  refine Submodule.subset_span ?_
  rw [h₁, forestClass]
  rcases h₄ with h₄ | h₄
  · left
    simp [List.ofFn_succ, h₂, h₃, h₄]
  · right
    simp [List.ofFn_succ, h₂, h₃, h₄]

/-- The constant of the antipodal map and the relation of Arnold for three points. -/
theorem pairClass_three : (∀ {X : Type} [TopologicalSpace X] (f : C(X, V)),
      directionClass R φ (-f) = -(configurationSign e • directionClass R φ f)) ∧
    pairClass R φ (⊤ : Setoid (Fin 3)) 0 1 * pairClass R φ ⊤ 0 2 =
      pairClass R φ ⊤ 0 1 * pairClass R φ ⊤ 1 2 - pairClass R φ ⊤ 0 2 * pairClass R φ ⊤ 1 2 := by
  obtain ⟨c, hc, hneg⟩ := exists_directionClass_neg R φ
  obtain ⟨a, b, hab⟩ := exists_pairClass_mul_eq R φ
  let U := ringPull R (ContinuousMap.fst : C(Sph e × Sph e, Sph e)) (sphereClass R e)
  let W := ringPull R (ContinuousMap.snd : C(Sph e × Sph e, Sph e)) (sphereClass R e)
  have hWW : W * W = 0 := by rw [← map_mul, sphereClass_mul_self, map_zero]
  have hWU : W * U = configurationSign e • (U * W) := by
    have h₁ : directionClass R φ (torusMap φ (e := e) 0 1) = W :=
      directionClass_torusMap_snd R φ (by simp)
    have h₂ : directionClass R φ (torusMap φ (e := e) 1 0) = U :=
      directionClass_torusMap_fst R φ (by simp)
    rw [← h₁, ← h₂]
    exact directionClass_mul_comm R φ _ _
  have hW' {x y : ℝ} (h : |x| < -y) : directionClass R φ (torusMap φ (e := e) x y) = c • W := by
    have h₁ : torusMap φ (e := e) x y = -torusMap φ (-x) (-y) := ContinuousMap.ext fun p => by
      change φ _ = -φ _
      rw [← map_neg]
      congr 1
      module
    rw [h₁, hneg, directionClass_torusMap_snd R φ (by rwa [abs_neg])]
  let s : R := ((configurationSign e : ℤˣ) : ℤ)
  have hs (z : CohomologyRing R (TopCat.of (Sph e × Sph e))) :
      configurationSign e • z = s • z := by
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]
  have hss : s * s = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have key₁ : a * c = c := by
    let q := torusPoints φ (e := e) ![2, 0, 0] ![0, 0, 3] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    have h₁ : ringPull R q (pairClass R φ ⊤ 0 1) = U :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (directionClass_torusMap_fst R φ (by simp))
    have h₂ : ringPull R q (pairClass R φ ⊤ 0 2) = c • W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (hW' (by norm_num))
    have h₃ : ringPull R q (pairClass R φ ⊤ 1 2) = c • W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (hW' (by norm_num))
    have h := congrArg (ringPull R q) hab
    simp only [map_add, map_smul, map_mul, h₁, h₂, h₃] at h
    rw [smul_mul_smul_comm, hWW, smul_zero, smul_zero, add_zero, mul_smul_comm, smul_smul] at h
    refine sub_eq_zero.1 (eq_zero_of_smul_mul_eq_zero (e := e) R ?_)
    rw [sub_smul]
    exact sub_eq_zero.2 h
  have key₂ : b = c * s := by
    let q := torusPoints φ (e := e) ![2, 0, 0] ![0, 3, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    have h₁ : ringPull R q (pairClass R φ ⊤ 0 1) = c • W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (hW' (by norm_num))
    have h₂ : ringPull R q (pairClass R φ ⊤ 0 2) = U :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (directionClass_torusMap_fst R φ (by simp))
    have h₃ : ringPull R q (pairClass R φ ⊤ 1 2) = W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans
        (directionClass_torusMap_snd R φ (by norm_num))
    have h := congrArg (ringPull R q) hab
    simp only [map_add, map_smul, map_mul, h₁, h₂, h₃] at h
    rw [smul_mul_assoc, hWW, smul_zero, smul_zero, zero_add, smul_mul_assoc, hWU, hs, smul_smul]
      at h
    refine sub_eq_zero.1 (eq_zero_of_smul_mul_eq_zero (e := e) R ?_)
    rw [sub_smul]
    exact sub_eq_zero.2 h
  have key₃ : a + b = 0 := by
    let q := torusPoints φ (e := e) ![0, 2, 0] ![3, 0, 0] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    have h₁ : ringPull R q (pairClass R φ ⊤ 0 1) = W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans
        (directionClass_torusMap_snd R φ (by norm_num))
    have h₂ : ringPull R q (pairClass R φ ⊤ 0 2) = W :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans
        (directionClass_torusMap_snd R φ (by norm_num))
    have h₃ : ringPull R q (pairClass R φ ⊤ 1 2) = U :=
      (ringPull_torusPoints R φ _ _ _ (by decide)).trans (directionClass_torusMap_fst R φ (by simp))
    have h := congrArg (ringPull R q) hab
    simp only [map_add, map_smul, map_mul, h₁, h₂, h₃] at h
    rw [hWW, ← add_smul, hWU, hs, smul_smul] at h
    have := eq_zero_of_smul_mul_eq_zero (e := e) R h
    rw [← mul_one (a + b), ← hss, ← mul_assoc, this, zero_mul]
  have ha : a = 1 := by rw [← mul_one a, ← hc, ← mul_assoc, key₁, hc]
  have hb : b = -1 := by rw [← ha, ← add_eq_zero_iff_eq_neg', key₃]
  have hcs : c = -s := by rw [← mul_one c, ← hss, ← mul_assoc, ← key₂, hb, neg_one_mul]
  refine ⟨fun {X} _ f => ?_, ?_⟩
  · rw [hneg, hcs, neg_smul, Units.smul_def, Int.cast_smul_eq_zsmul]
  · rw [← hab, ha, hb, one_smul, neg_one_smul, sub_eq_add_neg]

end Three

/-! ### The relations -/

/-- **The relations between the classes of pairs** in the cohomology of the space of a partition
`π`, for every commutative ring: the classes `α i j` commute up to the sign `(-1)^(d-1)`, the
exchange of `i` and `j` multiplies `α i j` by `(-1)^d`, and three points in one block satisfy the
relation of V. I. Arnold and F. R. Cohen. -/
theorem isArnoldSystem_pairClass {ι : Type} (π : Setoid ι) :
    IsArnoldSystem (configurationSign e) π (pairClass R φ π) where
  comm i j k l := directionClass_mul_comm R φ _ _
  symm i j := by
    rw [pairClass, pairClass, ← (pairClass_three R φ).1]
    congr 1
    exact ContinuousMap.ext fun x => (neg_sub _ _).symm
  arnold {x a b} hxa hxb h₁ h₂ h₃ := by
    let p : Fin 3 → ι := ![x, a, b]
    have hp : ∀ i j, π (p i) (p j) := by
      have hab := π.trans (π.symm hxa) hxb
      intro i j
      fin_cases i <;> fin_cases j
      exacts [π.refl _, hxa, hxb, π.symm hxa, π.refl _, hab, π.symm hxb, π.symm hab, π.refl _]
    have hinj : Function.Injective p := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by simp [p, *, Ne.symm])
    let q : C(blockConfiguration V π, blockConfiguration V (⊤ : Setoid (Fin 3))) :=
      ⟨fun y => ⟨fun i => y.1 (p i), fun i j _ h => hinj (y.2 _ _ (hp i j) h)⟩,
        (continuous_reindex p).subtype_mk _⟩
    have hq {i j : Fin 3} (hij : i ≠ j) : ringPull R q (pairClass R φ ⊤ i j) =
        pairClass R φ π (p i) (p j) :=
      ringPull_directionClass R φ _ _ (pointDiff_ne_zero trivial hij)
    have h := congrArg (ringPull R q) (pairClass_three R φ).2
    rw [map_sub, map_mul, map_mul, map_mul, hq (by decide), hq (by decide), hq (by decide)] at h
    have hba : pairClass R φ π b a = -(configurationSign e • pairClass R φ π a b) := by
      rw [pairClass, pairClass, ← (pairClass_three R φ).1]
      congr 1
      exact ContinuousMap.ext fun x => (neg_sub _ _).symm
    rw [hba, mul_neg, smul_neg, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul,
      ← sub_eq_add_neg]
    exact h

end TopComb.PartitionRep
