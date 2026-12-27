module

public import TopComb.ConfigurationCohomology.SphereProduct

/-!
# The complement of finitely many disjoint sections

Let `B` be a space, `V` a real vector space of dimension `e + 2`, and `s i : B → V`, `i ∈ T`,
finitely many continuous maps whose values at every point of `B` are pairwise distinct. The space
`E = {(b, v) | v ≠ s i b for all i ∈ T}` is the complement of the graphs. Let `α i ∈ H^{e+1}(E; R)`
be the pullback of the generator of the cohomology of the sphere `S^{e+1}` along the direction of
`v - s i b`. Then every class of `E` can be written in exactly one way as

`pr^* a + ∑ i ∈ T, α i ⌣ pr^* (b i)`

with classes `a` and `b i` of `B`. The coefficient ring `R` is an arbitrary commutative ring, and
there is no assumption on `B`. For configuration spaces this is the additive part of the theorem of
E. Fadell and L. Neuwirth and of F. R. Cohen on the projection that forgets a point.

## Main definitions and results

* `directionClass R φ f`: the class of a nowhere vanishing map `f : X → V`.
* `sectionComplement s T`: the complement of the graphs.
* `exists_eq_add_sum_sectionClass_mul`, `eq_zero_of_add_sum_sectionClass_mul_eq_zero`: the
  decomposition of the cohomology of the complement.

## Method

The proof is an induction on the number of sections. The complement of the first sections is the
union of the complement of all of them and of a tube around the last one. The tube is homotopy
equivalent to `B`, and the intersection of the two sets is homotopy equivalent to `S^{e+1} × B`. The
Mayer–Vietoris sequence splits, because the class of the last section extends to the complement. No
fibre bundle and no spectral sequence is used.

## References

* E. Fadell, L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118.
* F. R. Cohen, *The homology of `C_{n+1}`-spaces, `n ≥ 0`*, in: The Homology of Iterated Loop
  Spaces, Lecture Notes in Math. 533, Springer, 1976, 207–351.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable (R : Type) [CommRing R] {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) {X Y B : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B]

/-! ### The class of a nowhere vanishing map -/

/-- The inclusion of the sphere into the vector space. -/
def sphVec (u : Sph e) : EuclideanSpace ℝ (Fin (e + 1 + 1)) := u.down.1

theorem continuous_sphVec : Continuous (sphVec (e := e)) :=
  continuous_subtype_val.comp continuous_uliftDown

theorem norm_sphVec (u : Sph e) : ‖sphVec u‖ = 1 := mem_sphere_zero_iff_norm.1 u.down.2

theorem sphVec_ne_zero (u : Sph e) : sphVec u ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_sphVec])

/-- The direction of a nowhere vanishing map. -/
def direction (f : C(X, V)) (hf : ∀ x, f x ≠ 0) : C(X, Sph e) where
  toFun x := ⟨⟨‖φ.symm (f x)‖⁻¹ • φ.symm (f x), mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (φ.symm.map_ne_zero_iff.2 (hf x)))⟩⟩
  continuous_toFun := by
    have h : Continuous fun x => φ.symm (f x) := φ.symm.continuous.comp f.continuous
    exact continuous_uliftUp.comp ((h.norm.inv₀ fun x => norm_ne_zero_iff.2
      (φ.symm.map_ne_zero_iff.2 (hf x))).smul h |>.subtype_mk _)

theorem sphVec_direction (f : C(X, V)) (hf : ∀ x, f x ≠ 0) (x : X) :
    sphVec (direction φ f hf x) = ‖φ.symm (f x)‖⁻¹ • φ.symm (f x) := rfl

theorem sph_ext {u v : Sph e} (h : sphVec u = sphVec v) : u = v :=
  ULift.ext (Subtype.ext h)

open Classical in
/-- **The class of a nowhere vanishing map** `f : X → V` in `H^{e+1}(X; R)`: the pullback of the
generator of the cohomology of the sphere along the direction of `f`. The value is `0` if `f` has a
zero. -/
def directionClass (f : C(X, V)) : CohomologyRing R (TopCat.of X) :=
  if hf : ∀ x, f x ≠ 0 then ringPull R (direction φ f hf) (sphereClass R e) else 0

theorem directionClass_eq (f : C(X, V)) (hf : ∀ x, f x ≠ 0) :
    directionClass R φ f = ringPull R (direction φ f hf) (sphereClass R e) := dite_eq_left hf

/-- The class of a nowhere vanishing map is natural. -/
theorem ringPull_directionClass (g : C(Y, X)) (f : C(X, V)) (hf : ∀ x, f x ≠ 0) :
    ringPull R g (directionClass R φ f) = directionClass R φ (f.comp g) := by
  rw [directionClass_eq R φ f hf, directionClass_eq R φ (f.comp g) fun y => hf (g y),
    ← ringPull_comp]
  rfl

/-- The class of a map has the degree `e + 1`. -/
theorem exists_directionClass_eq (f : C(X, V)) :
    ∃ c, directionClass R φ f = cohomologyOf (e + 1) c := by
  by_cases hf : ∀ x, f x ≠ 0
  · exact ⟨_, (directionClass_eq R φ f hf).trans (ringPull_cohomologyOf R _ _ _)⟩
  · exact ⟨0, (dite_eq_right hf).trans (map_zero _).symm⟩

/-! ### Homotopies along segments -/

/-- Two maps into a subset of `B × V` with the same first component are homotopic if the segments
between their values lie in the subset. -/
theorem homotopic_of_segment {A : Set (B × V)} (f g : C(X, A)) (h₁ : ∀ x, (f x).1.1 = (g x).1.1)
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((g x).1.1, (1 - t) • (f x).1.2 + t • (g x).1.2) ∈ A) :
    f.Homotopic g := by
  refine ⟨{ toFun p := ⟨((g p.2).1.1, (1 - (p.1 : ℝ)) • (f p.2).1.2 + (p.1 : ℝ) • (g p.2).1.2),
              h p.2 p.1 p.1.2.1 p.1.2.2⟩
            continuous_toFun := by fun_prop
            map_zero_left x := ?_
            map_one_left x := ?_ }⟩
  · exact Subtype.ext (Prod.ext (h₁ x).symm (by simp))
  · exact Subtype.ext (Prod.ext rfl (by simp))

/-! ### The complement of sections -/

variable {σ : Type*} (s : σ → C(B, V))

/-- The complement of the graphs of the maps `s i`, `i ∈ T`. -/
def sectionComplement (T : Finset σ) : Set (B × V) := {p | ∀ i ∈ T, p.2 ≠ s i p.1}

/-- The difference of the point `v` and the value `s i b`, on a subset of `B × V`. -/
def sectionDiff (A : Set (B × V)) (i : σ) : C(A, V) := ⟨fun p => p.1.2 - s i p.1.1, by fun_prop⟩

/-- The projection of a subset of `B × V` to `B`. -/
def baseProj (A : Set (B × V)) : C(A, B) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The class of the section `s i` on a subset of `B × V`. -/
def sectionClass (A : Set (B × V)) (i : σ) : CohomologyRing R (TopCat.of A) :=
  directionClass R φ (sectionDiff s A i)

variable {s}

omit [NormedSpace ℝ V] in
theorem isOpen_sectionComplement (T : Finset σ) : IsOpen (sectionComplement s T) := by
  have : sectionComplement s T = ⋂ i ∈ T, {p | p.2 ≠ s i p.1} := by
    ext p
    simp [sectionComplement]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_ne_fun continuous_snd (by fun_prop)

omit [NormedSpace ℝ V] in
theorem sectionDiff_ne_zero {A : Set (B × V)} {i : σ} (h : ∀ p ∈ A, p.2 ≠ s i p.1) (p : A) :
    sectionDiff s A i p ≠ 0 := sub_ne_zero.2 (h p.1 p.2)

theorem ringPull_inclusion_sectionClass {A A' : Set (B × V)} (hA : A ⊆ A') {i : σ}
    (h : ∀ p ∈ A', p.2 ≠ s i p.1) :
    ringPull R (ContinuousMap.inclusion hA) (sectionClass R φ s A' i) = sectionClass R φ s A i :=
  ringPull_directionClass R φ _ _ (sectionDiff_ne_zero h)

omit [NormedSpace ℝ V] in
theorem ringPull_inclusion_baseProj {A A' : Set (B × V)} (hA : A ⊆ A')
    (z : CohomologyRing R (TopCat.of B)) :
    ringPull R (ContinuousMap.inclusion hA) (ringPull R (baseProj A') z) =
      ringPull R (baseProj A) z := (ringPull_comp R _ _ z).symm

/-! ### The tube around a section -/

section Tube

variable (s) in
/-- The tube around the section `s m`: the points that are closer to `s m b` than all other `s i b`
are. -/
def sectionTube (T : Finset σ) (m : σ) : Set (B × V) :=
  {p | ∀ i ∈ T, ‖p.2 - s m p.1‖ < ‖s i p.1 - s m p.1‖}

omit [NormedSpace ℝ V] in
theorem isOpen_sectionTube (T : Finset σ) (m : σ) : IsOpen (sectionTube s T m) := by
  have : sectionTube s T m =
      ⋂ i ∈ T, {p : B × V | ‖p.2 - s m p.1‖ < ‖s i p.1 - s m p.1‖} := by
    ext p
    simp [sectionTube]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt (by fun_prop) (by fun_prop)

omit [NormedSpace ℝ V] in
theorem sectionTube_subset (T : Finset σ) (m : σ) :
    sectionTube s T m ⊆ sectionComplement s T := fun p hp i hi h => by
  have := hp i hi
  rw [h] at this
  exact lt_irrefl _ this

variable {T : Finset σ} {m : σ} (hs : ∀ i ∈ T, ∀ b, s i b ≠ s m b)

omit [NormedSpace ℝ V] in
include hs in
theorem sectionComplement_subset_union [DecidableEq σ] :
    sectionComplement s T ⊆ sectionComplement s (insert m T) ∪ sectionTube s T m := fun p hp => by
  by_cases h : p.2 = s m p.1
  · refine Or.inr fun i hi => ?_
    rw [h, sub_self, norm_zero]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hs i hi _))
  · refine Or.inl fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [h, hp i hi]

/-- The section `s m`, as a map to the tube. -/
def tubeSection : C(B, sectionTube s T m) where
  toFun b := ⟨(b, s m b), fun i hi => by
    rw [sub_self, norm_zero]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hs i hi b))⟩
  continuous_toFun := by fun_prop

/-- **The tube around a section is homotopy equivalent to the base**: every class of the tube is
pulled back from the base. -/
theorem ringPull_baseProj_tubeSection (z : CohomologyRing R (TopCat.of (sectionTube s T m))) :
    ringPull R (baseProj _) (ringPull R (tubeSection hs) z) = z := by
  have key : ((tubeSection hs).comp (baseProj (sectionTube s T m))).Homotopic (.id _) := ?_
  · rw [← ringPull_comp, ringPull_homotopic R key, ringPull_id]
  refine homotopic_of_segment _ (.id _) (fun _ => rfl) ?_
  intro p t ht₀ ht₁ i hi
  have h : (1 - t) • s m p.1.1 + t • p.1.2 - s m p.1.1 = t • (p.1.2 - s m p.1.1) := by module
  change ‖(1 - t) • s m p.1.1 + t • p.1.2 - s m p.1.1‖ < _
  rw [h, norm_smul, Real.norm_of_nonneg ht₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans_lt (p.2 i hi)

/-- The radius of a small sphere around the section `s m`. -/
def tubeRadius (s : σ → C(B, V)) (T : Finset σ) (m : σ) (b : B) : ℝ :=
  (‖(φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) →L[ℝ] V)‖ + 1)⁻¹ *
    (1 + ∑ i ∈ T, ‖s i b - s m b‖⁻¹)⁻¹

theorem tubeRadius_pos (b : B) : 0 < tubeRadius φ s T m b := by
  have : 0 ≤ ∑ i ∈ T, ‖s i b - s m b‖⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  unfold tubeRadius
  positivity

include hs in
theorem continuous_tubeRadius : Continuous (tubeRadius φ s T m) := by
  have h (b : B) : 1 + ∑ i ∈ T, ‖s i b - s m b‖⁻¹ ≠ 0 := by
    have : 0 ≤ ∑ i ∈ T, ‖s i b - s m b‖⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  refine continuous_const.mul (Continuous.inv₀ (continuous_const.add
    (continuous_finsetSum _ fun i hi => Continuous.inv₀ (by fun_prop) fun b => ?_)) h)
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hs i hi b))

include hs in
theorem tubeRadius_mul_lt (b : B) (u : Sph e) {i : σ} (hi : i ∈ T) :
    ‖tubeRadius φ s T m b • φ (sphVec u)‖ < ‖s i b - s m b‖ := by
  set C := ‖(φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) →L[ℝ] V)‖
  have hC : 0 ≤ C := norm_nonneg _
  have h₁ : ‖φ (sphVec u)‖ < C + 1 := by
    have := (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) →L[ℝ] V).le_opNorm (sphVec u)
    rw [norm_sphVec, mul_one] at this
    exact this.trans_lt (lt_add_one _)
  have hpos : 0 < ‖s i b - s m b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs i hi b))
  have h₂ : (1 + ∑ i ∈ T, ‖s i b - s m b‖⁻¹)⁻¹ ≤ ‖s i b - s m b‖ := by
    refine inv_le_of_inv_le₀ hpos ?_
    have := Finset.single_le_sum (f := fun i => ‖s i b - s m b‖⁻¹) (fun _ _ => by positivity) hi
    exact this.trans (le_add_of_nonneg_left zero_le_one)
  have hr := tubeRadius_pos φ (s := s) (T := T) (m := m) b
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  calc _ < tubeRadius φ s T m b * (C + 1) := (mul_lt_mul_iff_right₀ hr).2 h₁
    _ = (1 + ∑ i ∈ T, ‖s i b - s m b‖⁻¹)⁻¹ := by
      unfold tubeRadius
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ _ := h₂

/-- The tube without the section. -/
abbrev puncturedTube (s : σ → C(B, V)) (T : Finset σ) (m : σ) : Set (B × V) :=
  {p | p.2 ≠ s m p.1} ∩ sectionTube s T m

omit [NormedSpace ℝ V] in
theorem puncturedTube_ne : ∀ p ∈ puncturedTube s T m, p.2 ≠ s m p.1 := fun _ hp => hp.1

/-- The inclusion of the sphere bundle `S^{e+1} × B` into the punctured tube. -/
def tubeSphere : C(Sph e × B, puncturedTube s T m) where
  toFun p := ⟨(p.2, s m p.2 + tubeRadius φ s T m p.2 • φ (sphVec p.1)), by
      change s m p.2 + _ ≠ s m p.2
      rw [Ne, add_eq_left, smul_eq_zero, not_or]
      exact ⟨(tubeRadius_pos φ _).ne', φ.map_ne_zero_iff.2 (sphVec_ne_zero _)⟩, fun i hi => by
      change ‖s m p.2 + _ - s m p.2‖ < _
      rw [add_sub_cancel_left]
      exact tubeRadius_mul_lt φ hs p.2 p.1 hi⟩
  continuous_toFun := by
    have h₁ := (continuous_tubeRadius φ hs).comp (continuous_snd (X := Sph e) (Y := B))
    have h₂ : Continuous fun p : Sph e × B => φ (sphVec p.1) :=
      φ.continuous.comp (continuous_sphVec.comp continuous_fst)
    exact (continuous_snd.prodMk (((s m).continuous.comp continuous_snd).add
      (h₁.smul h₂))).subtype_mk _

variable (s T m) in
/-- The direction and the base point of a point of the punctured tube. -/
def tubePolar : C(puncturedTube s T m, Sph e × B) :=
  (direction φ (sectionDiff s (puncturedTube s T m) m)
    (sectionDiff_ne_zero fun _ hp => hp.1)).prodMk (baseProj _)

theorem tubePolar_comp_tubeSphere : (tubePolar φ s T m).comp (tubeSphere φ hs) = .id _ := by
  refine ContinuousMap.ext fun p => Prod.ext (sph_ext ?_) rfl
  have h : sectionDiff s (puncturedTube s T m) m (tubeSphere φ hs p) =
      tubeRadius φ s T m p.2 • φ (sphVec p.1) := add_sub_cancel_left _ _
  change sphVec (direction φ _ _ (tubeSphere φ hs p)) = _
  rw [sphVec_direction, h, map_smul, φ.symm_apply_apply, norm_smul, norm_sphVec, mul_one,
    Real.norm_of_nonneg (tubeRadius_pos φ _).le, inv_smul_smul₀ (tubeRadius_pos φ _).ne']
  rfl

theorem tubeSphere_comp_tubePolar :
    ((tubeSphere φ hs).comp (tubePolar φ s T m)).Homotopic (.id _) := by
  refine homotopic_of_segment _ _ (fun _ => rfl) fun p t ht₀ ht₁ => ?_
  obtain ⟨⟨b, v⟩, hp, hv⟩ := p
  have hp : v ≠ s m b := hp
  have hw : v - s m b ≠ 0 := sub_ne_zero.2 hp
  set c := tubeRadius φ s T m b * ‖φ.symm (v - s m b)‖⁻¹ with hc
  have hc₀ : 0 < c := mul_pos (tubeRadius_pos φ _)
    (inv_pos.2 (norm_pos_iff.2 (φ.symm.map_ne_zero_iff.2 hw)))
  have h₁ : tubeRadius φ s T m b • φ (‖φ.symm (v - s m b)‖⁻¹ • φ.symm (v - s m b)) =
      c • (v - s m b) := by
    rw [map_smul, φ.apply_symm_apply, smul_smul]
  have h₂ : (1 - t) • (s m b + tubeRadius φ s T m b •
      φ (‖φ.symm (v - s m b)‖⁻¹ • φ.symm (v - s m b))) + t • v - s m b =
      ((1 - t) * c + t) • (v - s m b) := by
    rw [h₁]
    module
  have h₃ : 0 < (1 - t) * c + t := by
    rcases ht₁.lt_or_eq with h | rfl
    · have := mul_pos (sub_pos.2 h) hc₀
      linarith
    · norm_num
  refine ⟨sub_ne_zero.1 ?_, fun i hi => ?_⟩
  · refine (h₂ ▸ smul_ne_zero h₃.ne' hw : (1 - t) • (s m b + tubeRadius φ s T m b •
      φ (‖φ.symm (v - s m b)‖⁻¹ • φ.symm (v - s m b))) + t • v - s m b ≠ 0)
  · change ‖(1 - t) • (s m b + tubeRadius φ s T m b •
      φ (‖φ.symm (v - s m b)‖⁻¹ • φ.symm (v - s m b))) + t • v - s m b‖ < ‖s i b - s m b‖
    rw [h₂, norm_smul, Real.norm_of_nonneg h₃.le, add_mul, mul_assoc]
    have h₄ : c * ‖v - s m b‖ < ‖s i b - s m b‖ := by
      have := tubeRadius_mul_lt φ hs b (direction φ (sectionDiff s (puncturedTube s T m) m)
        (sectionDiff_ne_zero fun _ hp => hp.1) ⟨(b, v), hp, hv⟩) hi
      rw [sphVec_direction] at this
      change ‖tubeRadius φ s T m b • φ (‖φ.symm (v - s m b)‖⁻¹ • φ.symm (v - s m b))‖ < _ at this
      rwa [h₁, norm_smul, Real.norm_of_nonneg hc₀.le] at this
    have h₅ : ‖v - s m b‖ < ‖s i b - s m b‖ := hv i hi
    rcases ht₁.lt_or_eq with h | rfl
    · nlinarith [mul_lt_mul_of_pos_left h₄ (sub_pos.2 h),
        mul_le_mul_of_nonneg_left h₅.le ht₀]
    · simpa using h₅

include hs in
/-- Every class of the punctured tube is a sum `pr^* a + α m ⌣ pr^* b`. -/
theorem exists_eq_puncturedTube (x : CohomologyRing R (TopCat.of (puncturedTube s T m))) :
    ∃ a b, x = ringPull R (baseProj _) a +
      sectionClass R φ s (puncturedTube s T m) m * ringPull R (baseProj _) b := by
  obtain ⟨a, b, h⟩ := exists_eq_add_sphereClass_mul (ringPull R (tubeSphere φ hs) x)
  refine ⟨a, b, ?_⟩
  have h' := congrArg (ringPull R (tubePolar φ s T m)) h
  rw [← ringPull_comp, ringPull_homotopic R (tubeSphere_comp_tubePolar φ hs), ringPull_id, map_add,
    map_mul, ← ringPull_comp, ← ringPull_comp, ← ringPull_comp] at h'
  rw [h', sectionClass, directionClass_eq R φ _ (sectionDiff_ne_zero puncturedTube_ne)]
  rfl

include hs in
/-- The classes `a` and `b` are determined by the class `pr^* a + α m ⌣ pr^* b` of the punctured
tube. -/
theorem eq_zero_of_puncturedTube {a b : CohomologyRing R (TopCat.of B)}
    (h : ringPull R (baseProj (puncturedTube s T m)) a +
      sectionClass R φ s (puncturedTube s T m) m * ringPull R (baseProj _) b = 0) :
    a = 0 ∧ b = 0 := by
  refine eq_zero_of_add_sphereClass_mul_eq_zero (e := e) ?_
  have h' := congrArg (ringPull R (tubeSphere φ hs)) h
  rw [sectionClass, directionClass_eq R φ _ (sectionDiff_ne_zero puncturedTube_ne), map_add,
    map_mul, ← ringPull_comp, ← ringPull_comp, ← ringPull_comp, map_zero] at h'
  have h₁ := tubePolar_comp_tubeSphere φ hs
  have h₂ : (direction φ (sectionDiff s (puncturedTube s T m) m)
      (sectionDiff_ne_zero fun _ hp => hp.1)).comp (tubeSphere φ hs) = ContinuousMap.fst :=
    ContinuousMap.ext fun p => congrArg Prod.fst (ContinuousMap.congr_fun h₁ p)
  rwa [h₂] at h'

end Tube

/-! ### The cohomology of the complement -/

variable [DecidableEq σ]

/-- Every class of the complement of the sections `s i`, `i ∈ T`, is a sum
`pr^* a + ∑ i ∈ T, α i ⌣ pr^* (b i)`. -/
theorem exists_eq_add_sum_sectionClass_mul (T : Finset σ)
    (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ b, s i b ≠ s j b)
    (x : CohomologyRing R (TopCat.of (sectionComplement s T))) :
    ∃ (a : CohomologyRing R (TopCat.of B)) (b : σ → CohomologyRing R (TopCat.of B)),
      x = ringPull R (baseProj _) a +
        ∑ i ∈ T, sectionClass R φ s (sectionComplement s T) i * ringPull R (baseProj _) (b i) := by
  induction T using Finset.induction_on with
  | empty =>
    let j : C(B, sectionComplement s ∅) := ⟨fun b => ⟨(b, 0), by simp [sectionComplement]⟩,
      by fun_prop⟩
    refine ⟨ringPull R j x, 0, ?_⟩
    have key : (j.comp (baseProj (sectionComplement s ∅))).Homotopic (.id _) :=
      homotopic_of_segment _ (.id _) (fun _ => rfl) fun _ _ _ _ => by simp [sectionComplement]
    rw [← ringPull_comp, ringPull_homotopic R key, ringPull_id, Finset.sum_empty, add_zero]
  | insert m T hm ih =>
    have hs' : ∀ i ∈ T, ∀ b, s i b ≠ s m b := fun i hi b =>
      hs i (Finset.mem_insert_of_mem hi) m (Finset.mem_insert_self _ _) (fun h => hm (h ▸ hi)) b
    have hm' : ∀ p ∈ sectionComplement s (insert m T), p.2 ≠ s m p.1 :=
      fun p hp => hp m (Finset.mem_insert_self _ _)
    have hT (T' : Finset σ) (i : σ) (hi : i ∈ T') : ∀ p ∈ sectionComplement s T', p.2 ≠ s i p.1 :=
      fun p hp => hp i hi
    have hU : sectionComplement s (insert m T) ⊆ sectionComplement s T :=
      fun p hp i hi => hp i (Finset.mem_insert_of_mem hi)
    have hIU : puncturedTube s T m ⊆ sectionComplement s (insert m T) := fun p hp i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hp.1, sectionTube_subset T m hp.2 i hi]
    have hIV : puncturedTube s T m ⊆ sectionTube s T m := inter_subset_right
    have hI : sectionComplement s (insert m T) ∩ sectionTube s T m ⊆ puncturedTube s T m :=
      fun p hp => ⟨hp.1 m (Finset.mem_insert_self _ _), hp.2⟩
    obtain ⟨a, b, h⟩ := exists_eq_puncturedTube R φ hs'
      (ringPull R (ContinuousMap.inclusion hIU) x)
    obtain ⟨z, hz, -⟩ := exists_ringPull_eq (isOpen_sectionComplement (insert m T))
      (isOpen_sectionTube T m) hU (sectionTube_subset T m) (sectionComplement_subset_union hs')
      hIU hIV hI (x - sectionClass R φ s _ m * ringPull R (baseProj _) b)
      (ringPull R (baseProj _) a) (by
        rw [map_sub, h, map_mul, ringPull_inclusion_baseProj, ringPull_inclusion_baseProj,
          ringPull_inclusion_sectionClass R φ _ hm',
          add_sub_cancel_right])
    obtain ⟨a', b', rfl⟩ := ih (fun i hi j hj => hs i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj)) z
    refine ⟨a', Function.update b' m b, ?_⟩
    rw [Finset.sum_insert hm, Function.update_self]
    have hsum : ∑ i ∈ T, sectionClass R φ s (sectionComplement s (insert m T)) i *
        ringPull R (baseProj _) (Function.update b' m b i) = ringPull R (ContinuousMap.inclusion hU)
          (∑ i ∈ T, sectionClass R φ s (sectionComplement s T) i *
            ringPull R (baseProj _) (b' i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hm), map_mul, ringPull_inclusion_baseProj,
        ringPull_inclusion_sectionClass R φ _ (hT T i hi)]
    rw [map_add, ringPull_inclusion_baseProj, ← hsum] at hz
    rw [add_left_comm, hz]
    abel

/-- The classes `a` and `b i`, `i ∈ T`, are determined by the class
`pr^* a + ∑ i ∈ T, α i ⌣ pr^* (b i)` of the complement of the sections. -/
theorem eq_zero_of_add_sum_sectionClass_mul_eq_zero (T : Finset σ)
    (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ b, s i b ≠ s j b)
    {a : CohomologyRing R (TopCat.of B)} {b : σ → CohomologyRing R (TopCat.of B)}
    (h : ringPull R (baseProj _) a +
      ∑ i ∈ T, sectionClass R φ s (sectionComplement s T) i * ringPull R (baseProj _) (b i) = 0) :
    a = 0 ∧ ∀ i ∈ T, b i = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    let j : C(B, sectionComplement s ∅) := ⟨fun b => ⟨(b, 0), by simp [sectionComplement]⟩,
      by fun_prop⟩
    refine ⟨?_, by simp⟩
    rw [Finset.sum_empty, add_zero] at h
    have h' := congrArg (ringPull R j) h
    rw [← ringPull_comp, map_zero] at h'
    exact (ringPull_id R a).symm.trans h'
  | insert m T hm ih =>
    have hs' : ∀ i ∈ T, ∀ b, s i b ≠ s m b := fun i hi b =>
      hs i (Finset.mem_insert_of_mem hi) m (Finset.mem_insert_self _ _) (fun h => hm (h ▸ hi)) b
    have hm' : ∀ p ∈ sectionComplement s (insert m T), p.2 ≠ s m p.1 :=
      fun p hp => hp m (Finset.mem_insert_self _ _)
    have hT (T' : Finset σ) (i : σ) (hi : i ∈ T') : ∀ p ∈ sectionComplement s T', p.2 ≠ s i p.1 :=
      fun p hp => hp i hi
    have hU : sectionComplement s (insert m T) ⊆ sectionComplement s T :=
      fun p hp i hi => hp i (Finset.mem_insert_of_mem hi)
    have hIU : puncturedTube s T m ⊆ sectionComplement s (insert m T) := fun p hp i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hp.1, sectionTube_subset T m hp.2 i hi]
    have hIV : puncturedTube s T m ⊆ sectionTube s T m := inter_subset_right
    set z := ringPull R (baseProj _) a +
      ∑ i ∈ T, sectionClass R φ s (sectionComplement s T) i * ringPull R (baseProj _) (b i) with hz
    have h₁ : ringPull R (ContinuousMap.inclusion hU) z +
        sectionClass R φ s (sectionComplement s (insert m T)) m * ringPull R (baseProj _) (b m) =
          0 := by
      rw [← h, Finset.sum_insert hm, hz, map_add, map_sum, ringPull_inclusion_baseProj]
      have : ∀ i ∈ T, ringPull R (ContinuousMap.inclusion hU)
          (sectionClass R φ s (sectionComplement s T) i * ringPull R (baseProj _) (b i)) =
          sectionClass R φ s (sectionComplement s (insert m T)) i *
            ringPull R (baseProj _) (b i) := fun i hi => by
        rw [map_mul, ringPull_inclusion_baseProj,
          ringPull_inclusion_sectionClass R φ _ (hT T i hi)]
      rw [Finset.sum_congr rfl this]
      abel
    obtain ⟨c, hc⟩ : ∃ c, ringPull R (ContinuousMap.inclusion (sectionTube_subset T m)) z =
        ringPull R (baseProj _) c := ⟨_, (ringPull_baseProj_tubeSection R hs' _).symm⟩
    have h₂ := congrArg (ringPull R (ContinuousMap.inclusion hIU)) h₁
    rw [map_add, map_mul, map_zero, ringPull_inclusion_baseProj,
      ringPull_inclusion_sectionClass R φ _ hm'] at h₂
    have h₃ : ringPull R (ContinuousMap.inclusion hIU) (ringPull R (ContinuousMap.inclusion hU) z) =
        ringPull R (baseProj _) c := by
      rw [← ringPull_inclusion_baseProj R hIV, ← hc, ← ringPull_comp, ← ringPull_comp]
      rfl
    rw [h₃] at h₂
    obtain ⟨rfl, hb⟩ := eq_zero_of_puncturedTube R φ hs' h₂
    have hz₀ : z = 0 := by
      refine eq_zero_of_ringPull_inclusion_eq_zero (I := puncturedTube s T m)
        (isOpen_sectionTube T m) (isOpen_sectionComplement (insert m T)) (sectionTube_subset T m)
        hU ((sectionComplement_subset_union hs').trans (union_comm _ _).subset) hIU
        (fun p => ⟨fun hp => ⟨hp.2, hIU hp⟩, fun hp => ⟨hp.2 m (Finset.mem_insert_self _ _), hp.1⟩⟩)
        (fun x => ?_) (hc.trans (map_zero _)) ?_
      · obtain ⟨a', b', rfl⟩ := exists_eq_puncturedTube R φ hs' x
        refine ⟨ringPull R (baseProj _) a' + sectionClass R φ s _ m * ringPull R (baseProj _) b',
          ?_⟩
        rw [map_add, map_mul, ringPull_inclusion_baseProj, ringPull_inclusion_baseProj,
          ringPull_inclusion_sectionClass R φ _ hm']
      · rwa [hb, map_zero, mul_zero, add_zero] at h₁
    obtain ⟨ha, hb'⟩ := ih (fun i hi j hj => hs i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj)) hz₀
    refine ⟨ha, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hb, hb' i hi]

end TopComb.ConfigurationCohomology
