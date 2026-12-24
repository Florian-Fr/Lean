module

public import TopComb.GCW.FreeExtension
public import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Spaces in which the maps of spheres are null-homotopic

`TopComb.SpheresNull Y k` says that every map of the boundary of the `k`-dimensional cube to `Y` is
null-homotopic. For `k = 0` the boundary is empty and the condition says that `Y` is not empty.

* `SpheresNull.of_subsingleton_homotopyGroup`: this holds for `k ≤ m` if `Y` is not empty and
  `π_i(Y) = 0` for `i < m`.
* `SpheresNull.nullhomotopic_euclidean`: the same for the round spheres.
* `SpheresNull.of_isNConnectedPair`: let `(X, A)` be `m`-connected, let the maps of the boundaries
  of cubes of dimension at most `m` to `A` be null-homotopic in `A`, and those of dimension `m + 1`
  in `X`. Then the maps of the boundaries of cubes of dimension at most `m + 1` to `X` are
  null-homotopic. This is the step of the construction in which cells are attached to a space in
  order to make homotopy groups zero.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

/-- Every map of the boundary of the `k`-dimensional cube to `Y` is null-homotopic. For `k = 0` this
says that `Y` is not empty. -/
def SpheresNull (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Prop :=
  ∀ a : C(sphere (0 : Fin k → ℝ) 1, Y), a.Nullhomotopic

/-- The sphere of dimension `-1` is empty. -/
theorem isEmpty_sphere_zero : IsEmpty (sphere (0 : Fin 0 → ℝ) 1) := ⟨fun y ↦ by
  have h := mem_sphere_zero_iff_norm.1 y.2
  rw [Subsingleton.elim (y : Fin 0 → ℝ) 0, norm_zero] at h
  exact zero_ne_one h⟩

section Euclidean

/-- A homeomorphism of `ℝᵏ` that takes the unit cube to the round unit ball and the boundary of the
cube to the round unit sphere. -/
theorem exists_homeomorph_cube_ball (k : ℕ) :
    ∃ H : (Fin k → ℝ) ≃ₜ EuclideanSpace ℝ (Fin k),
      H '' closedBall 0 1 = closedBall 0 1 ∧ H '' sphere 0 1 = sphere 0 1 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨e.toHomeomorph, ?_, ?_⟩
    · ext x
      rw [Subsingleton.elim x 0]
      exact iff_of_true ⟨0, by simp, Subsingleton.elim _ _⟩ (by simp)
    · ext x
      rw [Subsingleton.elim x 0]
      refine iff_of_false ?_ (by simp)
      rintro ⟨y, hy, -⟩
      exact isEmpty_sphere_zero.false ⟨y, hy⟩
  have : NeZero k := ⟨hk.ne'⟩
  let s := e '' closedBall (0 : Fin k → ℝ) 1
  have hc : Convex ℝ s := (convex_closedBall (0 : Fin k → ℝ) 1).linear_image e.toLinearMap
  have hi : interior s = e '' ball (0 : Fin k → ℝ) 1 := by
    rw [← interior_closedBall (0 : Fin k → ℝ) one_ne_zero]
    exact (e.toHomeomorph.image_interior _).symm
  have hn : (interior s).Nonempty := by
    rw [hi]
    exact (nonempty_ball.2 one_pos).image _
  have hs : IsCompact s := (isCompact_closedBall _ _).image e.continuous
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hs.isBounded
  have hcoe : (e.toHomeomorph.trans h : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) = h ∘ e := rfl
  refine ⟨e.toHomeomorph.trans h, ?_, ?_⟩
  · rw [hcoe, image_comp]
    rwa [hs.isClosed.closure_eq] at hcl
  · rw [hcoe, image_comp, ← frontier_closedBall (0 : Fin k → ℝ) one_ne_zero]
    rw [← hfr]
    exact congrArg (h '' ·) (e.toHomeomorph.image_frontier _)

/-- The boundary of the cube is homeomorphic to the round sphere. -/
def cubeSphereHomeomorph (k : ℕ) :
    sphere (0 : Fin k → ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  ((exists_homeomorph_cube_ball k).choose.image _).trans
    (Homeomorph.setCongr (exists_homeomorph_cube_ball k).choose_spec.2)

end Euclidean

namespace SpheresNull

variable {Y : Type*} [TopologicalSpace Y] {k : ℕ}

/-- The condition for `k = 0`. -/
theorem zero_iff : SpheresNull Y 0 ↔ Nonempty Y := by
  have := isEmpty_sphere_zero
  refine ⟨fun h ↦ ?_, fun ⟨y⟩ a ↦ ⟨y, ?_⟩⟩
  · obtain ⟨y, -⟩ := h ⟨fun x ↦ (this.false x).elim,
      continuous_of_const fun x ↦ (this.false x).elim⟩
    exact ⟨y⟩
  · rw [show a = .const _ y from ContinuousMap.ext fun x ↦ (this.false x).elim]

/-- Maps of spaces homeomorphic to the boundary of the cube are null-homotopic. -/
theorem nullhomotopic_of_homeomorph (h : SpheresNull Y k) {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ sphere (0 : Fin k → ℝ) 1) (f : C(S, Y)) : f.Nullhomotopic := by
  have := (h (f.comp (e.symm : C(_, S)))).comp_left (e : C(S, _))
  convert this using 1
  ext x
  exact congrArg f (e.symm_apply_apply x).symm

/-- Maps of the round spheres are null-homotopic. -/
theorem nullhomotopic_euclidean (h : SpheresNull Y k)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin k)) 1, Y)) : f.Nullhomotopic :=
  h.nullhomotopic_of_homeomorph (cubeSphereHomeomorph k).symm f

/-- Maps of the boundary of the cube extend over the cube. -/
theorem exists_extension (h : SpheresNull Y k) (a : C(sphere (0 : Fin k → ℝ) 1, Y)) :
    ∃ a' : C(CubeDisk k, Y), ∀ y : sphere (0 : Fin k → ℝ) 1,
      a' ⟨y, sphere_subset_closedBall y.2⟩ = a y :=
  (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall a).1 (h a)

/-- The constant map has the disk lifting property. -/
theorem hasDiskLifting (h : SpheresNull Y k) : HasDiskLifting (ContinuousMap.const Y ()) k := by
  intro a b _
  obtain ⟨a', ha'⟩ := h.exists_extension (a.comp ⟨fun y ↦ ⟨⟨y, sphere_subset_closedBall y.2⟩,
    mem_sphere_zero_iff_norm.1 y.2⟩, by fun_prop⟩)
  exact ⟨a', fun x ↦ ha' ⟨x, mem_sphere_zero_iff_norm.2 x.2⟩, .const _ (), fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- If maps of the boundary of the cube extend over the cube, they are null-homotopic. -/
theorem of_hasDiskLifting (h : HasDiskLifting (ContinuousMap.const Y ()) k) :
    SpheresNull Y k := fun a ↦ by
  obtain ⟨a', ha', -⟩ := h (a.comp ⟨fun y ↦ ⟨y, mem_sphere_zero_iff_norm.2 y.2⟩, by fun_prop⟩)
    (.const _ ()) fun _ ↦ rfl
  exact (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall a).2
    ⟨a', fun y ↦ ha' ⟨⟨y, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩⟩

/-- If `Y` is not empty and `π_i(Y) = 0` for `i < m`, the maps of the boundaries of the cubes of
dimension at most `m` are null-homotopic. -/
theorem of_subsingleton_homotopyGroup [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) (hk : k ≤ m) :
    SpheresNull Y k :=
  of_hasDiskLifting (hasDiskLifting_const_unit hY hk)

end SpheresNull

/-! ### Attaching cells -/

section Pair

variable {X : Type*} [TopologicalSpace X] {q : ℕ}

/-- The part `1 × D^q ∪ I × S^{q-1}` of the boundary of the cube `I × D^q`. -/
def cubeSuccBox (q : ℕ) : Set (I × CubeDisk q) := {p | p.1 = 1 ∨ p.2 ∈ CubeDisk.boundary q}

/-- `1 × D^q ∪ I × S^{q-1}` is closed in the cube. -/
theorem isClosed_cubeSuccBox (q : ℕ) : IsClosed (cubeSuccBox q) :=
  (isClosed_singleton.preimage continuous_fst).union
    ((CubeDisk.isClosed_boundary q).preimage continuous_snd)

/-- `1 × D^q ∪ I × S^{q-1}` is contained in the boundary of the cube. -/
theorem cubeSuccBox_subset (q : ℕ) : cubeSuccBox q ⊆ cubeSuccBoundary q := fun _ h ↦ .inr h

/-- A family of maps on the bottom `0 × D^q` and a family on the rest of the boundary of the cube
`I × D^q` which agree on `0 × S^{q-1}` give a family of maps on the boundary. -/
theorem exists_glue_cubeSuccBoundary {W : Type*} [TopologicalSpace W] (E : C(W × CubeDisk q, X))
    (K : C(W × cubeSuccBox q, X))
    (h : ∀ w x (hx : x ∈ CubeDisk.boundary q), E (w, x) = K (w, ⟨(0, x), .inr hx⟩)) :
    ∃ F : C(W × cubeSuccBoundary q, X), (∀ w x, F (w, ⟨(0, x), .inl rfl⟩) = E (w, x)) ∧
      ∀ w (p : cubeSuccBox q), F (w, ⟨p, cubeSuccBox_subset q p.2⟩) = K (w, p) := by
  classical
  let f : W × cubeSuccBoundary q → X := fun z ↦
    if hz : (z.2 : I × CubeDisk q) ∈ cubeSuccBox q then K (z.1, ⟨z.2, hz⟩) else E (z.1, z.2.1.2)
  have h1 : ∀ z (hz : (z.2 : I × CubeDisk q) ∈ cubeSuccBox q), f z = K (z.1, ⟨z.2, hz⟩) :=
    fun z hz ↦ dite_eq_left hz
  have h0 : ∀ z : W × cubeSuccBoundary q, z.2.1.1 = 0 → f z = E (z.1, z.2.1.2) := by
    rintro ⟨w, ⟨t, x⟩, hz⟩ ht
    obtain rfl : t = 0 := ht
    by_cases hx : ((0, x) : I × CubeDisk q) ∈ cubeSuccBox q
    · rw [h1 _ hx]
      exact (h w x (hx.resolve_left zero_ne_one)).symm
    · exact dite_eq_right hx
  have hf : Continuous f := by
    have hu : ({z | z.2.1.1 = 0} ∪ {z | (z.2 : I × CubeDisk q) ∈ cubeSuccBox q} :
        Set (W × cubeSuccBoundary q)) = univ := eq_univ_of_forall fun z ↦ z.2.2
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_cubeSuccBox q).preimage (by fun_prop))
    · exact (E.continuous.comp (by fun_prop : Continuous fun z : W × cubeSuccBoundary q ↦
        (z.1, z.2.1.2))).continuousOn.congr h0
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun z : {z : W × cubeSuccBoundary q |
          (z.2 : I × CubeDisk q) ∈ cubeSuccBox q} ↦ K (z.1.1, ⟨z.1.2, z.2⟩) := by fun_prop
      exact this.congr fun z ↦ (h1 z.1 z.2).symm
  exact ⟨⟨f, hf⟩, fun w x ↦ h0 _ rfl, fun w p ↦ h1 _ p.2⟩

/-- A homotopy on `1 × D^q ∪ I × S^{q-1}` extends to the boundary of the cube `I × D^q`. -/
theorem exists_homotopic_cubeSuccBoundary (a : C(cubeSuccBoundary q, X))
    (K : C(I × cubeSuccBox q, X)) (hK : ∀ p, K (0, p) = a ⟨p, cubeSuccBox_subset q p.2⟩) :
    ∃ a' : C(cubeSuccBoundary q, X), a.Homotopic a' ∧
      ∀ p : cubeSuccBox q, a' ⟨p, cubeSuccBox_subset q p.2⟩ = K (1, p) := by
  obtain ⟨E, hE0, hE⟩ := (hasHomotopyExtensionProperty_cubeDisk_boundary q
    ).exists_extension_of_isClosed (CubeDisk.isClosed_boundary q)
    (a.comp ⟨fun x ↦ ⟨(0, x), .inl rfl⟩, by fun_prop⟩)
    (K.comp ⟨fun p ↦ (p.1, ⟨(0, p.2), .inr p.2.2⟩), by fun_prop⟩) fun x ↦ hK _
  obtain ⟨F, hF0, hF⟩ := exists_glue_cubeSuccBoundary E K fun w x hx ↦ hE w ⟨x, hx⟩
  refine ⟨F.comp ⟨fun p ↦ (1, p), by fun_prop⟩, ⟨⟨F, fun p ↦ ?_, fun p ↦ rfl⟩⟩, fun p ↦ hF 1 p⟩
  obtain ⟨⟨t, x⟩, hp⟩ := p
  rcases hp with hp | hp
  · obtain rfl : t = 0 := hp
    exact (hF0 0 x).trans (hE0 x)
  · exact (hF 0 ⟨(t, x), hp⟩).trans (hK _)

/-- The contraction of `1 × D^q ∪ I × S^{q-1}` in itself to the point `(1, 0)`. -/
def cubeSuccBoxContraction (q : ℕ) : C(I × cubeSuccBox q, cubeSuccBox q) where
  toFun z := ⟨(⟨min 1 ((z.2.1.1 : ℝ) + 2 * z.1), le_min zero_le_one
      (add_nonneg z.2.1.1.2.1 (mul_nonneg zero_le_two z.1.2.1)), min_le_left _ _⟩,
    ⟨min 1 (2 - 2 * (z.1 : ℝ)) • (z.2.1.2 : Fin q → ℝ), mem_closedBall_zero_iff.2 (by
      have h0 : 0 ≤ min 1 (2 - 2 * (z.1 : ℝ)) := le_min zero_le_one (by linarith [z.1.2.2])
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
        (CubeDisk.norm_le_one _))⟩), by
    rcases z.2.2 with h | h
    · refine .inl (Subtype.ext (min_eq_left ?_))
      have h' : (z.2.1.1 : ℝ) = 1 := congrArg Subtype.val h
      linarith [z.1.2.1]
    · rcases le_total (z.1 : ℝ) (1 / 2) with hz | hz
      · refine .inr ?_
        change ‖min 1 (2 - 2 * (z.1 : ℝ)) • (z.2.1.2 : Fin q → ℝ)‖ = 1
        rw [min_eq_left (by linarith), one_smul]
        exact h
      · exact .inl (Subtype.ext (min_eq_left (by linarith [z.2.1.1.2.1])))⟩
  continuous_toFun := by fun_prop

/-- The contraction starts with the identity. -/
theorem cubeSuccBoxContraction_zero (p : cubeSuccBox q) :
    cubeSuccBoxContraction q (0, p) = p := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change min 1 ((p.1.1 : ℝ) + 2 * ((0 : I) : ℝ)) = p.1.1
    rw [Icc.coe_zero, mul_zero, add_zero]
    exact min_eq_right p.1.1.2.2
  · change min 1 (2 - 2 * ((0 : I) : ℝ)) • (p.1.2 : Fin q → ℝ) = p.1.2
    rw [Icc.coe_zero, mul_zero, sub_zero, min_eq_left one_le_two, one_smul]

/-- The contraction ends with the constant map to `(1, 0)`. -/
theorem cubeSuccBoxContraction_one (p : cubeSuccBox q) :
    cubeSuccBoxContraction q (1, p) = ⟨(1, CubeDisk.center q), .inl rfl⟩ := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change min 1 ((p.1.1 : ℝ) + 2 * ((1 : I) : ℝ)) = 1
    rw [Icc.coe_one]
    exact min_eq_left (by linarith [p.1.1.2.1])
  · change min 1 (2 - 2 * ((1 : I) : ℝ)) • (p.1.2 : Fin q → ℝ) = 0
    rw [Icc.coe_one, mul_one, sub_self, min_eq_right zero_le_one, zero_smul]

/-- If `(X, A)` is `m`-connected and `A` is not empty, every map of the boundary of a cube of
dimension at most `m + 1` to `X` is homotopic to a map into `A`. -/
theorem IsNConnectedPair.exists_homotopic_mem {A : Set X} {m : ℕ}
    (h : IsNConnectedPair univ A m) (hq : q ≤ m) (a : C(cubeSuccBoundary q, X)) :
    ∃ a' : C(cubeSuccBoundary q, X), a.Homotopic a' ∧ ∀ p, a' p ∈ A := by
  have h00 : ∀ x : CubeDisk 0, x ∉ CubeDisk.boundary 0 := fun x hx ↦ by
    have : ‖(x : Fin 0 → ℝ)‖ = 1 := hx
    rw [CubeDisk.norm_eq_zero] at this
    exact zero_ne_one this
  -- the map is constant on the box
  obtain ⟨a₁, ha₁, hb₁⟩ := exists_homotopic_cubeSuccBoundary a
    (a.comp ⟨fun z ↦ ⟨cubeSuccBoxContraction q z, cubeSuccBox_subset q (Subtype.prop _)⟩,
      by fun_prop⟩) fun p ↦ by
        have := congrArg Subtype.val (cubeSuccBoxContraction_zero p)
        exact congrArg a (Subtype.ext this)
  let x₀ : X := a ⟨(1, CubeDisk.center q), .inr (.inl rfl)⟩
  have hb₁' : ∀ p : cubeSuccBox q, a₁ ⟨p, cubeSuccBox_subset q p.2⟩ = x₀ := fun p ↦ by
    have := congrArg Subtype.val (cubeSuccBoxContraction_one p)
    exact (hb₁ p).trans (congrArg a (Subtype.ext this))
  -- the constant lies in `A`
  obtain ⟨f', γ, -, -, hf'⟩ := h 0 (Nat.zero_le m) (.const _ x₀) (fun _ ↦ trivial)
    fun x hx ↦ (h00 x hx).elim
  obtain ⟨a₂, ha₂, hb₂⟩ := exists_homotopic_cubeSuccBoundary a₁
    (⟨fun z ↦ γ (z.1, CubeDisk.center 0), by fun_prop⟩ : C(I × cubeSuccBox q, X)) fun p ↦
      (γ.apply_zero _).trans (hb₁' p).symm
  let a₀ : X := f' (CubeDisk.center 0)
  have hb₂' : ∀ p : cubeSuccBox q, a₂ ⟨p, cubeSuccBox_subset q p.2⟩ = a₀ := fun p ↦
    (hb₂ p).trans (γ.apply_one _)
  -- compression of the bottom
  obtain ⟨g, G, -, hG, hg⟩ := h q hq (a₂.comp ⟨fun x ↦ ⟨(0, x), .inl rfl⟩, by fun_prop⟩)
    (fun _ ↦ trivial) fun x hx ↦ by
      have : a₂ ⟨(0, x), .inl rfl⟩ = a₀ := hb₂' ⟨(0, x), .inr hx⟩
      exact (congrArg (· ∈ A) this).mpr (hf' _)
  obtain ⟨F, hF0, hF⟩ := exists_glue_cubeSuccBoundary G.toContinuousMap
    (.const (I × cubeSuccBox q) a₀) fun w x hx ↦ (hG w x hx).trans (hb₂' ⟨(0, x), .inr hx⟩)
  refine ⟨F.comp ⟨fun p ↦ (1, p), by fun_prop⟩, (ha₁.trans ha₂).trans
    ⟨⟨F, fun p ↦ ?_, fun p ↦ rfl⟩⟩, fun p ↦ ?_⟩
  · obtain ⟨⟨t, x⟩, hp⟩ := p
    rcases hp with hp | hp
    · obtain rfl : t = 0 := hp
      exact (hF0 0 x).trans (G.apply_zero x)
    · exact (hF 0 ⟨(t, x), hp⟩).trans (hb₂' ⟨(t, x), hp⟩).symm
  · obtain ⟨⟨t, x⟩, hp⟩ := p
    change F (1, _) ∈ A
    rcases hp with hp | hp
    · obtain rfl : t = 0 := hp
      rw [hF0 1 x]
      exact (G.apply_one x).symm ▸ hg x
    · rw [hF 1 ⟨(t, x), hp⟩]
      exact hf' _

/-- The boundary of the cube `D^{q+1}` is the boundary of `I × D^q`. -/
def cubeSuccBoundaryHomeomorph (q : ℕ) :
    cubeSuccBoundary q ≃ₜ sphere (0 : Fin (q + 1) → ℝ) 1 where
  toFun p := ⟨(cubeSuccHomeomorph q).symm p, mem_sphere_zero_iff_norm.2
    ((cubeSuccHomeomorph_mem_iff _).1 (by rw [Homeomorph.apply_symm_apply]; exact p.2))⟩
  invFun y := ⟨cubeSuccHomeomorph q ⟨y, sphere_subset_closedBall y.2⟩,
    (cubeSuccHomeomorph_mem_iff _).2 (mem_sphere_zero_iff_norm.1 y.2)⟩
  left_inv p := Subtype.ext ((cubeSuccHomeomorph q).apply_symm_apply _)
  right_inv y := by
    have := congrArg Subtype.val
      ((cubeSuccHomeomorph q).symm_apply_apply ⟨y, sphere_subset_closedBall y.2⟩)
    exact Subtype.ext this
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Killing homotopy groups.** Let the pair `(X, A)` be `m`-connected. If the maps of the
boundaries of the cubes of dimension at most `m` to `A` are null-homotopic, and the maps of the
boundary of the cube of dimension `m + 1` into `A` are null-homotopic in `X`, then the maps of the
boundaries of the cubes of dimension at most `m + 1` to `X` are null-homotopic. -/
theorem SpheresNull.of_isNConnectedPair {A : Set X} {m : ℕ} (hA : ∀ k ≤ m, SpheresNull A k)
    (h : IsNConnectedPair univ A m)
    (hnew : ∀ a : C(sphere (0 : Fin (m + 1) → ℝ) 1, A),
      ((ContinuousMap.subtypeVal A).comp a).Nullhomotopic) {k : ℕ} (hk : k ≤ m + 1) :
    SpheresNull X k := by
  rcases k with _ | q
  · obtain ⟨x⟩ := zero_iff.1 (hA 0 (Nat.zero_le m))
    exact zero_iff.2 ⟨x⟩
  intro f
  obtain ⟨a', ha', hmem⟩ := h.exists_homotopic_mem (Nat.le_of_succ_le_succ hk)
    (f.comp (cubeSuccBoundaryHomeomorph q : C(_, _)))
  let b : C(sphere (0 : Fin (q + 1) → ℝ) 1, A) :=
    ⟨fun y ↦ ⟨a' ((cubeSuccBoundaryHomeomorph q).symm y), hmem _⟩, by fun_prop⟩
  have hfb : f.Homotopic ((ContinuousMap.subtypeVal A).comp b) := by
    have := ha'.comp (.refl ((cubeSuccBoundaryHomeomorph q).symm :
      C(sphere (0 : Fin (q + 1) → ℝ) 1, cubeSuccBoundary q)))
    convert this using 1
    · ext y
      exact congrArg f ((cubeSuccBoundaryHomeomorph q).apply_symm_apply y).symm
    · rfl
  obtain ⟨x, hx⟩ : ((ContinuousMap.subtypeVal A).comp b).Nullhomotopic := by
    rcases hk.lt_or_eq with hk | hk
    · exact (hA _ (Nat.lt_succ_iff.1 hk) b).comp_right _
    · obtain rfl : q = m := Nat.succ_injective hk
      exact hnew b
  exact ⟨x, hfb.trans hx⟩

end Pair

end TopComb
