module

public import TopComb.Homotopy.Sphere
public import TopComb.LensSpace.PowerMap
public import TauCeti.Topology.Homotopy.Extension.Ball

@[expose] public section

/-!
# Equivariant maps from a suspension which join two fixed points

Let `S(n)` be the unit sphere and `D(n)` the closed unit ball of `ℂⁿ`, with the action of the circle
group by scalar multiplication. Let `u : G → S¹` and `a : G → M → M` be given; in the applications
`u` is a character of a group `G` and `a` an action of `G` on `M`. For two points `x`, `y` of `M` we
consider the statements

* `TopComb.JoinedOverSphere u a n x y`: there is a map `F : S(n) × I → M` with
  `F(u(g) v, t) = a(g) F(v, t)`, `F(v, 0) = x` and `F(v, 1) = y`, that is, an equivariant map of the
  unreduced suspension of `S(n)` to `M` which sends the vertices to `x` and `y`;
* `TopComb.JoinedOverDisk u a n x y`: there is a map `D(n) × I → M`, `x` and `y` at the ends, whose
  restriction to `S(n) × I` is equivariant.

The main results of this file are

* `TopComb.JoinedOverSphere.joinedOverDisk`: a map `F` as above extends to `D(n) × I` if the map
  `TopComb.boundaryMap` of the boundary of `D(n) × [-1, 1]` given by `F` is null-homotopic;
* `TopComb.exists_descend_diskJoin`: maps on `S(n + 1) × I` from maps on `D(n) × P × I`, where
  `P → S¹` is a quotient map, by the identification of `S(n + 1)` with the join of `S(n)` and `S¹`.

These are the elementary parts of the obstruction theory in Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.10.2 (p. 355) and p. 364.
-/

noncomputable section

open Metric Set Topology unitInterval WithLp

namespace TopComb

/-- The unit sphere `S(n)` of `ℂⁿ`. -/
abbrev CSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℂ (Fin n)) 1

/-- The closed unit ball `D(n)` of `ℂⁿ`. -/
abbrev CDisk (n : ℕ) : Type := closedBall (0 : EuclideanSpace ℂ (Fin n)) 1

/-- The group of complex numbers of absolute value one, which acts on `S(n)` and `D(n)`. -/
abbrev UnitC : Type := sphere (0 : ℂ) 1

/-- The inclusion `S(n) → D(n)`. -/
def sphereToDisk (n : ℕ) : C(CSphere n, CDisk n) :=
  ⟨fun v => ⟨v, sphere_subset_closedBall v.2⟩, by fun_prop⟩

@[simp]
theorem coe_sphereToDisk {n : ℕ} (v : CSphere n) :
    (sphereToDisk n v : EuclideanSpace ℂ (Fin n)) = v := rfl

theorem sphereToDisk_smul {n : ℕ} (c : UnitC) (v : CSphere n) :
    sphereToDisk n (c • v) = c • sphereToDisk n v := rfl

theorem exists_sphereToDisk {n : ℕ} {v : CDisk n} (hv : ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1) :
    ∃ w, sphereToDisk n w = v := ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩

theorem norm_smul_disk {n : ℕ} (c : UnitC) (v : CDisk n) :
    ‖((c • v : CDisk n) : EuclideanSpace ℂ (Fin n))‖ = ‖(v : EuclideanSpace ℂ (Fin n))‖ := by
  change ‖(c : ℂ) • (v : EuclideanSpace ℂ (Fin n))‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 c.2, one_mul]

theorem smul_smul_disk {n : ℕ} (c d : UnitC) (v : CDisk n) : c • d • v = (c * d) • v :=
  (mul_smul c d v).symm

theorem smul_smul_sphere {n : ℕ} (c d : UnitC) (v : CSphere n) : c • d • v = (c * d) • v :=
  (mul_smul c d v).symm

variable {G M : Type*} [TopologicalSpace M]

/-- **Points joined over the sphere `S(n)`**: there is a map `F : S(n) × I → M` with
`F(u(g) v, t) = a(g) F(v, t)`, `F(v, 0) = x` and `F(v, 1) = y`. -/
def JoinedOverSphere (u : G → UnitC) (a : G → M → M) (n : ℕ) (x y : M) : Prop :=
  ∃ F : C(CSphere n × I, M), (∀ g v t, F (u g • v, t) = a g (F (v, t))) ∧
    (∀ v, F (v, 0) = x) ∧ ∀ v, F (v, 1) = y

/-- **Points joined over the disk `D(n)`**: there is a map `Φ : D(n) × I → M` with `Φ(v, 0) = x` and
`Φ(v, 1) = y`, and with `Φ(u(g) v, t) = a(g) Φ(v, t)` for `v` in the unit sphere. -/
def JoinedOverDisk (u : G → UnitC) (a : G → M → M) (n : ℕ) (x y : M) : Prop :=
  ∃ Φ : C(CDisk n × I, M), (∀ g v t, Φ (sphereToDisk n (u g • v), t) =
    a g (Φ (sphereToDisk n v, t))) ∧ (∀ v, Φ (v, 0) = x) ∧ ∀ v, Φ (v, 1) = y

theorem isEmpty_cSphere_zero : IsEmpty (CSphere 0) := ⟨fun v => by
  have h := mem_sphere_zero_iff_norm.1 v.2
  rw [Subsingleton.elim (v : EuclideanSpace ℂ (Fin 0)) 0, norm_zero] at h
  exact zero_ne_one h⟩

/-- Two points which are joined by a path are joined over `D(0)`, which is a point. -/
theorem JoinedOverDisk.of_path (u : G → UnitC) (a : G → M → M) {x y : M} (γ : Path x y) :
    JoinedOverDisk u a 0 x y :=
  ⟨⟨fun p => γ p.2, by fun_prop⟩, fun _ v => (isEmpty_cSphere_zero.false v).elim,
    fun _ => γ.source, fun _ => γ.target⟩

/-! ### The boundary of the cylinder -/

section Boundary

variable {n : ℕ} {x y : M} (F : C(CSphere n × I, M)) (h0 : ∀ v, F (v, 0) = x)
  (h1 : ∀ v, F (v, 1) = y)

/-- The boundary of the cylinder `D(n) × [-1, 1]`: the unit sphere of `ℂⁿ × ℝ` for the maximum
norm. -/
abbrev CylinderBoundary (n : ℕ) : Type := sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1

/-- The coordinate `s ↦ (s + 1) / 2`. -/
def cylinderTime (s : ℝ) : I := projIcc 0 1 zero_le_one ((s + 1) / 2)

theorem continuous_cylinderTime : Continuous cylinderTime :=
  continuous_projIcc.comp (by fun_prop)

theorem cylinderTime_neg_one : cylinderTime (-1) = 0 :=
  Subtype.ext (by simp [cylinderTime])

theorem cylinderTime_one : cylinderTime 1 = 1 :=
  Subtype.ext (by simp [cylinderTime])

theorem cylinderTime_two_mul_sub_one (t : I) : cylinderTime (2 * (t : ℝ) - 1) = t := by
  have h : (2 * (t : ℝ) - 1 + 1) / 2 = t := by ring
  rw [cylinderTime, h]
  exact projIcc_val _ _

open scoped Classical in
/-- The function on the boundary of `D(n) × [-1, 1]` which is `F` on `S(n) × [-1, 1]` and is
constant on the bottom and on the top. -/
def cylinderBoundaryFun (F : C(CSphere n × I, M)) (x y : M) (p : CylinderBoundary n) : M :=
  if h : ‖p.1.1‖ = 1 then F (⟨p.1.1, mem_sphere_zero_iff_norm.2 h⟩, cylinderTime p.1.2)
  else if p.1.2 = 1 then y else x

theorem cylinderBoundaryFun_of_norm {p : CylinderBoundary n} (h : ‖p.1.1‖ = 1) :
    cylinderBoundaryFun F x y p =
      F (⟨p.1.1, mem_sphere_zero_iff_norm.2 h⟩, cylinderTime p.1.2) := dite_eq_left h

include h1 in
theorem cylinderBoundaryFun_top {p : CylinderBoundary n} (h : p.1.2 = 1) :
    cylinderBoundaryFun F x y p = y := by
  by_cases hp : ‖p.1.1‖ = 1
  · rw [cylinderBoundaryFun_of_norm F hp, h, cylinderTime_one, h1]
  · rw [cylinderBoundaryFun, dite_eq_right hp, ite_eq_left h]

include h0 in
theorem cylinderBoundaryFun_bottom {p : CylinderBoundary n} (h : p.1.2 = -1) :
    cylinderBoundaryFun F x y p = x := by
  by_cases hp : ‖p.1.1‖ = 1
  · rw [cylinderBoundaryFun_of_norm F hp, h, cylinderTime_neg_one, h0]
  · rw [cylinderBoundaryFun, dite_eq_right hp, ite_eq_right (by rw [h]; norm_num)]

/-- The boundary of the cylinder consists of the lateral surface, the bottom and the top. -/
theorem cylinderBoundary_cases (p : CylinderBoundary n) :
    ‖p.1.1‖ = 1 ∨ p.1.2 = 1 ∨ p.1.2 = -1 := by
  have h : max ‖p.1.1‖ |p.1.2| = 1 := mem_sphere_zero_iff_norm.1 p.2
  rcases max_choice ‖p.1.1‖ |p.1.2| with h2 | h2
  · exact .inl (h2.symm.trans h)
  · exact .inr ((abs_eq zero_le_one).1 (h2.symm.trans h))

/-- The map on the boundary of `D(n) × [-1, 1]` which is given by `F` on `S(n) × [-1, 1]` and is
constant on the bottom and on the top. -/
def boundaryMap : C(CylinderBoundary n, M) where
  toFun := cylinderBoundaryFun F x y
  continuous_toFun := by
    let A : Set (CylinderBoundary n) := {p | ‖p.1.1‖ = 1}
    let B : Set (CylinderBoundary n) := {p | p.1.2 = 1}
    let C : Set (CylinderBoundary n) := {p | p.1.2 = -1}
    have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
    have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
    have hC : IsClosed C := isClosed_eq (by fun_prop) continuous_const
    have h : A ∪ (B ∪ C) = univ := eq_univ_of_forall cylinderBoundary_cases
    rw [← continuousOn_univ, ← h]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA
      (hB.union hC)
    · rw [continuousOn_iff_continuous_domRestrict]
      have h2 : A.domRestrict (cylinderBoundaryFun F x y) = fun p : A =>
          F (⟨p.1.1.1, mem_sphere_zero_iff_norm.2 p.2⟩, cylinderTime p.1.1.2) :=
        funext fun p => cylinderBoundaryFun_of_norm F p.2
      rw [h2]
      exact F.continuous.comp (.prodMk (.subtype_mk (by fun_prop) _)
        (continuous_cylinderTime.comp (by fun_prop)))
    · exact continuousOn_const.congr fun p hp => cylinderBoundaryFun_top F h1 hp
    · exact continuousOn_const.congr fun p hp => cylinderBoundaryFun_bottom F h0 hp

theorem boundaryMap_apply (p : CylinderBoundary n) :
    boundaryMap F h0 h1 p = cylinderBoundaryFun F x y p := rfl

/-- **Extension over the disk**: if the map of the boundary of `D(n) × [-1, 1]` given by `F` is
null-homotopic, then `F` extends to a map on `D(n) × I` which is constant at the ends. -/
theorem exists_extension_of_nullhomotopic (h : (boundaryMap F h0 h1).Nullhomotopic) :
    ∃ Φ : C(CDisk n × I, M), (∀ v t, Φ (sphereToDisk n v, t) = F (v, t)) ∧
      (∀ v, Φ (v, 0) = x) ∧ ∀ v, Φ (v, 1) = y := by
  obtain ⟨H, hH⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 h
  have hm : ∀ p : CDisk n × I, ((p.1.1, 2 * (p.2 : ℝ) - 1) : EuclideanSpace ℂ (Fin n) × ℝ) ∈
      closedBall (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 := fun p => by
    refine mem_closedBall_zero_iff.2 (max_le (mem_closedBall_zero_iff.1 p.1.2) (abs_le.2 ?_))
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  have hs : ∀ p : CDisk n × I, ∀ h : ((p.1.1, 2 * (p.2 : ℝ) - 1) : EuclideanSpace ℂ (Fin n) × ℝ) ∈
      sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1, H ⟨_, hm p⟩ = cylinderBoundaryFun F x y ⟨_, h⟩ :=
    fun p h => hH ⟨_, h⟩
  have he : ∀ v : CDisk n, ∀ t : I, |2 * (t : ℝ) - 1| = 1 →
      ((v.1, 2 * (t : ℝ) - 1) : EuclideanSpace ℂ (Fin n) × ℝ) ∈
        sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 := fun v t ht =>
    mem_sphere_zero_iff_norm.2
      ((congrArg (max ‖v.1‖) ht).trans (max_eq_right (mem_closedBall_zero_iff.1 v.2)))
  refine ⟨⟨fun p => H ⟨_, hm p⟩, H.continuous.comp (.subtype_mk (by fun_prop) _)⟩,
    fun v t => ?_, fun v => ?_, fun v => ?_⟩
  · have hv : ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have h2 : ((v.1, 2 * (t : ℝ) - 1) : EuclideanSpace ℂ (Fin n) × ℝ) ∈
        sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 := by
      refine mem_sphere_zero_iff_norm.2 ((congrArg (max · |2 * (t : ℝ) - 1|) hv).trans
        (max_eq_left (abs_le.2 ?_)))
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    refine (hs (sphereToDisk n v, t) h2).trans ?_
    refine (cylinderBoundaryFun_of_norm F (p := ⟨_, h2⟩) hv).trans ?_
    change F (v, cylinderTime (2 * (t : ℝ) - 1)) = _
    rw [cylinderTime_two_mul_sub_one]
  · have h2 := he v 0 (by simp)
    exact (hs (v, 0) h2).trans (cylinderBoundaryFun_bottom F h0 (p := ⟨_, h2⟩) (by simp))
  · have h2 := he v 1 (by norm_num)
    exact (hs (v, 1) h2).trans (cylinderBoundaryFun_top F h1 (p := ⟨_, h2⟩) (by norm_num))

theorem finrank_cylinder (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n) × ℝ) = 2 * n + 1 := by
  rw [Module.finrank_prod, finrank_real_euclideanSpace_complex, Module.finrank_self]

/-- Every map on the boundary of `D(n) × [-1, 1]`, `n ≥ 1`, is null-homotopic if `π_{2n}(M)` is
trivial. -/
theorem nullhomotopic_boundaryMap (hn : n ≠ 0)
    (h : ∀ z : M, Subsingleton (HomotopyGroup (Fin (2 * n)) M z)) :
    (boundaryMap F h0 h1).Nullhomotopic :=
  have : NeZero (2 * n) := ⟨by omega⟩
  nullhomotopic_of_subsingleton_homotopyGroup (finrank_cylinder n) _ h

end Boundary

/-- Points which are joined over `S(n)` are joined over `D(n)`, `n ≥ 1`, if `π_{2n}(M)` is
trivial. -/
theorem JoinedOverSphere.joinedOverDisk {u : G → UnitC} {a : G → M → M} {n : ℕ} {x y : M}
    (h : JoinedOverSphere u a n x y) (hn : n ≠ 0)
    (hM : ∀ z : M, Subsingleton (HomotopyGroup (Fin (2 * n)) M z)) :
    JoinedOverDisk u a n x y := by
  obtain ⟨F, hF, h0, h1⟩ := h
  obtain ⟨Φ, hΦ, h2, h3⟩ := exists_extension_of_nullhomotopic F h0 h1
    (nullhomotopic_boundaryMap F h0 h1 hn hM)
  exact ⟨Φ, fun g v t => by rw [hΦ, hΦ, hF], h2, h3⟩

/-! ### The sphere `S(n + 1)` as a join -/

section Join

variable {n : ℕ}

theorem norm_toLp_cons (z : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖(toLp 2 (Fin.cons z v : Fin (n + 1) → ℂ) : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 =
      ‖z‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  rfl

theorem continuous_toLp_cons {Z : Type*} [TopologicalSpace Z] {f : Z → ℂ}
    {h : Z → EuclideanSpace ℂ (Fin n)} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun z => (toLp 2 (Fin.cons (f z) (h z) : Fin (n + 1) → ℂ) :
      EuclideanSpace ℂ (Fin (n + 1))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hf
  · exact (PiLp.continuous_apply 2 _ j).comp hh

/-- The number `√(1 - |v|²)`. -/
def coheight (v : CDisk n) : ℝ := √(1 - ‖(v : EuclideanSpace ℂ (Fin n))‖ ^ 2)

theorem coheight_sq (v : CDisk n) :
    coheight v ^ 2 = 1 - ‖(v : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
  have h : ‖(v : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (v : EuclideanSpace ℂ (Fin n))])

theorem coheight_nonneg (v : CDisk n) : 0 ≤ coheight v := Real.sqrt_nonneg _

theorem coheight_eq_zero_iff (v : CDisk n) :
    coheight v = 0 ↔ ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 := by
  rw [← sq_eq_zero_iff, coheight_sq, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero]

theorem coheight_smul (c : UnitC) (v : CDisk n) : coheight (c • v) = coheight v := by
  rw [coheight, norm_smul_disk, coheight]

theorem continuous_coheight : Continuous (coheight (n := n)) := by
  unfold coheight
  fun_prop

/-- **The sphere `S(n + 1)` as a join**: the map `D(n) × S¹ → S(n + 1)`,
`(v, c) ↦ (√(1 - |v|²) c, v)`. -/
def diskJoinMap (n : ℕ) : C(CDisk n × UnitC, CSphere (n + 1)) where
  toFun p := ⟨toLp 2 (Fin.cons (coheight p.1 * (p.2 : ℂ)) (p.1 : EuclideanSpace ℂ (Fin n))), by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_toLp_cons, norm_mul,
      mem_sphere_zero_iff_norm.1 p.2.2, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      coheight_sq, sub_add_cancel]⟩
  continuous_toFun := .subtype_mk (continuous_toLp_cons
    ((Complex.continuous_ofReal.comp (continuous_coheight.comp continuous_fst)).mul
      (by fun_prop)) (by fun_prop)) _

theorem diskJoinMap_zero (v : CDisk n) (c : UnitC) :
    (diskJoinMap n (v, c) : EuclideanSpace ℂ (Fin (n + 1))) 0 = coheight v * (c : ℂ) := rfl

theorem diskJoinMap_succ (v : CDisk n) (c : UnitC) (i : Fin n) :
    (diskJoinMap n (v, c) : EuclideanSpace ℂ (Fin (n + 1))) i.succ =
      (v : EuclideanSpace ℂ (Fin n)) i := rfl

theorem diskJoinMap_ext {z w : CSphere (n + 1)} (h0 : z.1 0 = w.1 0)
    (h : ∀ i : Fin n, z.1 i.succ = w.1 i.succ) : z = w :=
  Subtype.ext (PiLp.ext fun i => Fin.cases h0 h i)

theorem diskJoinMap_smul (c d : UnitC) (v : CDisk n) :
    diskJoinMap n (c • v, c * d) = c • diskJoinMap n (v, d) := by
  refine diskJoinMap_ext ?_ fun i => rfl
  change (coheight (c • v) : ℂ) * ((c : ℂ) * d) = (c : ℂ) * (coheight v * (d : ℂ))
  rw [coheight_smul, mul_left_comm]

theorem diskJoinMap_eq_iff {v w : CDisk n} {c d : UnitC} :
    diskJoinMap n (v, c) = diskJoinMap n (w, d) ↔
    v = w ∧ (‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 ∨ c = d) := by
  constructor
  · intro h
    have h1 : v = w := Subtype.ext (PiLp.ext fun i =>
      congrArg (fun z : CSphere (n + 1) => z.1 i.succ) h)
    refine ⟨h1, ?_⟩
    have h2 : (coheight v : ℂ) * c = coheight w * d :=
      congrArg (fun z : CSphere (n + 1) => z.1 0) h
    rw [← h1] at h2
    by_cases h3 : coheight v = 0
    · exact .inl ((coheight_eq_zero_iff v).1 h3)
    · exact .inr (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h3) h2))
  · rintro ⟨rfl, h | rfl⟩
    · refine diskJoinMap_ext ?_ fun i => rfl
      rw [diskJoinMap_zero, diskJoinMap_zero, (coheight_eq_zero_iff v).2 h,
        Complex.ofReal_zero, zero_mul, zero_mul]
    · rfl

theorem diskJoinMap_surjective : Function.Surjective (diskJoinMap n) := by
  intro z
  let w : EuclideanSpace ℂ (Fin n) := toLp 2 fun i => z.1 i.succ
  have hz : ‖z.1 0‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h := norm_toLp_cons (z.1 0) w
    have h2 : (toLp 2 (Fin.cons (z.1 0) w : Fin (n + 1) → ℂ) : EuclideanSpace ℂ (Fin (n + 1))) =
        z.1 := PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [h2, mem_sphere_zero_iff_norm.1 z.2, one_pow] at h
    exact h.symm
  have hw : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, sq_nonneg ‖z.1 0‖]
  let v : CDisk n := ⟨w, mem_closedBall_zero_iff.2 hw⟩
  have hv : coheight v = ‖z.1 0‖ := by
    change √(1 - ‖w‖ ^ 2) = _
    rw [← eq_sub_of_add_eq hz, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : z.1 0 = 0
  · refine ⟨(v, 1), diskJoinMap_ext ?_ fun i => rfl⟩
    rw [diskJoinMap_zero, hv, h0, norm_zero, Complex.ofReal_zero, zero_mul]
  · have hn : (‖z.1 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    refine ⟨(v, ⟨z.1 0 / ‖z.1 0‖, mem_sphere_zero_iff_norm.2 ?_⟩), diskJoinMap_ext ?_ fun i => rfl⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    · rw [diskJoinMap_zero, hv]
      exact mul_div_cancel₀ _ hn

/-- **Maps on `S(n + 1) × I` from maps on `D(n) × P × I`**, for a compact space `P` with a
surjective map `e` to the circle: `S(n + 1)` is the join of `S(n)` and the circle. -/
theorem exists_descend_diskJoin {P : Type*} [TopologicalSpace P] [CompactSpace P] (e : C(P, UnitC))
    (he : Function.Surjective e) (f : C(CDisk n × P × I, M))
    (hS : ∀ (v : CDisk n) p p' t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 → f (v, p, t) = f (v, p', t))
    (hP : ∀ v p p' t, e p = e p' → f (v, p, t) = f (v, p', t)) :
    ∃ F : C(CSphere (n + 1) × I, M), ∀ v p t, F (diskJoinMap n (v, e p), t) = f (v, p, t) := by
  let q : C(CDisk n × P × I, CSphere (n + 1) × I) :=
    ⟨fun a => (diskJoinMap n (a.1, e a.2.1), a.2.2), by fun_prop⟩
  have hq : Function.Surjective q := by
    rintro ⟨z, t⟩
    obtain ⟨⟨v, c⟩, rfl⟩ := diskJoinMap_surjective z
    obtain ⟨p, rfl⟩ := he c
    exact ⟨(v, p, t), rfl⟩
  have hf : ∀ a b, q a = q b → f a = f b := by
    rintro ⟨v, p, t⟩ ⟨w, p', t'⟩ h
    obtain rfl : t = t' := congrArg Prod.snd h
    obtain ⟨rfl, h2⟩ := diskJoinMap_eq_iff.1 (congrArg Prod.fst h)
    exact h2.elim (hS _ _ _ _) (hP _ _ _ _)
  have hQ := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  refine ⟨hQ.lift f hf, fun v p t => ?_⟩
  exact congrArg (fun k : C(CDisk n × P × I, M) => k (v, p, t)) (hQ.lift_comp f hf)

end Join

end TopComb
