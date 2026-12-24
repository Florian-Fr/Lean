module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Radial extension of maps of spheres and joins with an open set

Let `S(V)` be the unit sphere of a normed space `V`.

* `TopComb.sphereCone`: the norm-preserving extension `v ↦ ‖v‖ h(v/‖v‖)` of a map `h : S(V) → S(V)`
  to `V`, for families of maps.
* `TopComb.joinOpen V O = {(v, z) ∈ V × F | v ≠ 0 or z ∈ O}` for an open subset `O` of a normed
  space `F`. This is an open subset of `V × F` of the homotopy type of the join `S(V) * O`.
* `TopComb.joinOpenMap h`: the map `(v, z) ↦ (‖v‖ h(v/‖v‖), z)` of this set in itself. If `h` is
  homotopic to a constant, then so is `joinOpenMap h` (`TopComb.nullhomotopic_joinOpenMap`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Filter

namespace TopComb

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point `v/‖v‖` of the unit sphere, for `v ≠ 0`. -/
def unitDirection (v : V) (hv : v ≠ 0) : sphere (0 : V) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

variable {T : Type*} [TopologicalSpace T]

open Classical in
/-- The norm-preserving extension `(t, v) ↦ ‖v‖ h(t, v/‖v‖)` of a family of maps of the unit
sphere. -/
def sphereConeFun (h : T × sphere (0 : V) 1 → sphere (0 : V) 1) (p : T × V) : V :=
  if hv : p.2 = 0 then 0 else ‖p.2‖ • (h (p.1, unitDirection p.2 hv) : V)

omit [TopologicalSpace T] in
theorem sphereConeFun_zero (h : T × sphere (0 : V) 1 → sphere (0 : V) 1) (t : T) :
    sphereConeFun h (t, 0) = 0 := dite_eq_left rfl

omit [TopologicalSpace T] in
theorem sphereConeFun_of_ne (h : T × sphere (0 : V) 1 → sphere (0 : V) 1) (t : T) {v : V}
    (hv : v ≠ 0) : sphereConeFun h (t, v) = ‖v‖ • (h (t, unitDirection v hv) : V) :=
  dite_eq_right hv

omit [TopologicalSpace T] in
theorem norm_sphereConeFun (h : T × sphere (0 : V) 1 → sphere (0 : V) 1) (p : T × V) :
    ‖sphereConeFun h p‖ = ‖p.2‖ := by
  obtain ⟨t, v⟩ := p
  by_cases hv : v = 0
  · rw [hv, sphereConeFun_zero]
  · rw [sphereConeFun_of_ne h t hv, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

omit [TopologicalSpace T] in
theorem sphereConeFun_ne_zero (h : T × sphere (0 : V) 1 → sphere (0 : V) 1) (t : T) {v : V}
    (hv : v ≠ 0) : sphereConeFun h (t, v) ≠ 0 := by
  rwa [← norm_ne_zero_iff, norm_sphereConeFun, norm_ne_zero_iff]

theorem continuous_sphereConeFun (h : C(T × sphere (0 : V) 1, sphere (0 : V) 1)) :
    Continuous (sphereConeFun h) := by
  refine continuous_iff_continuousAt.2 fun ⟨t, v⟩ => ?_
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, sphereConeFun_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_sphereConeFun]
    have : Continuous fun p : T × V => ‖p.2‖ := by fun_prop
    exact (this.tendsto (t, 0)).trans_eq (by simp)
  · have ho : IsOpen {p : T × V | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(t, v), hv⟩)).1 ?_
    have h1 : sphereConeFun h ∘ Subtype.val = fun p : {p : T × V | p.2 ≠ 0} =>
        ‖p.1.2‖ • (h (p.1.1, unitDirection p.1.2 p.2) : V) :=
      funext fun p => sphereConeFun_of_ne h p.1.1 p.2
    rw [h1]
    have h2 : Continuous fun p : {p : T × V | p.2 ≠ 0} => unitDirection p.1.2 p.2 := by
      refine Continuous.subtype_mk (.smul (.inv₀ (by fun_prop) fun p => ?_) (by fun_prop)) _
      exact norm_ne_zero_iff.2 p.2
    exact Continuous.continuousAt (by fun_prop)

/-- The norm-preserving extension `v ↦ ‖v‖ h(v/‖v‖)` of a map of the unit sphere. -/
def sphereCone (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) : C(V, V) where
  toFun v := sphereConeFun (fun p : Unit × sphere (0 : V) 1 => h p.2) ((), v)
  continuous_toFun := (continuous_sphereConeFun (h.comp ⟨Prod.snd, continuous_snd⟩)).comp
    (by fun_prop : Continuous fun v : V => ((), v))

theorem norm_sphereCone (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) (v : V) :
    ‖sphereCone h v‖ = ‖v‖ :=
  norm_sphereConeFun (fun p : Unit × sphere (0 : V) 1 => h p.2) ((), v)

theorem sphereCone_zero (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) : sphereCone h 0 = 0 :=
  sphereConeFun_zero (fun p : Unit × sphere (0 : V) 1 => h p.2) ()

theorem sphereCone_ne_zero (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) {v : V} (hv : v ≠ 0) :
    sphereCone h v ≠ 0 := by
  rwa [← norm_ne_zero_iff, norm_sphereCone, norm_ne_zero_iff]

theorem sphereCone_of_ne (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) {v : V} (hv : v ≠ 0) :
    sphereCone h v = ‖v‖ • (h (unitDirection v hv) : V) :=
  sphereConeFun_of_ne (fun p : Unit × sphere (0 : V) 1 => h p.2) () hv

/-- The extension of an equivariant map is equivariant. -/
theorem sphereCone_equivariant {h : C(sphere (0 : V) 1, sphere (0 : V) 1)} {g : V ≃ₗᵢ[ℝ] V}
    (hg : ∀ x y : sphere (0 : V) 1, (y : V) = g x → (h y : V) = g (h x)) (v : V) :
    sphereCone h (g v) = g (sphereCone h v) := by
  by_cases hv : v = 0
  · rw [hv, map_zero, sphereCone_zero, map_zero]
  · have hgv : g v ≠ 0 := (map_ne_zero_iff g g.injective).2 hv
    rw [sphereCone_of_ne h hv, sphereCone_of_ne h hgv, map_smul, g.norm_map]
    congr 1
    refine hg _ _ ?_
    simp only [unitDirection, g.norm_map, map_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (V) in
/-- **The open set `{(v, z) ∈ V × F | v ≠ 0 or z ∈ O}`** of the homotopy type of the join of the
unit sphere of `V` with the open subset `O` of `F`. -/
def joinOpen (O : Set F) : Set (V × F) := {p | p.1 ≠ 0 ∨ p.2 ∈ O}

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
theorem isOpen_joinOpen {O : Set F} (hO : IsOpen O) : IsOpen (joinOpen V O) :=
  (isOpen_ne_fun continuous_fst continuous_const).union (hO.preimage continuous_snd)

omit [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem zero_mem_joinOpen {O : Set F} {z : F} : ((0 : V), z) ∈ joinOpen V O ↔ z ∈ O := by
  simp [joinOpen]

/-- The map `(v, z) ↦ (‖v‖ h(v/‖v‖), z)` of the set `joinOpen V O` in itself. -/
def joinOpenMap (h : C(sphere (0 : V) 1, sphere (0 : V) 1)) (O : Set F) :
    C(joinOpen V O, joinOpen V O) where
  toFun p := ⟨(sphereCone h p.1.1, p.1.2), p.2.imp (sphereCone_ne_zero h) id⟩
  continuous_toFun := by fun_prop

/-- **The map of the join is null-homotopic**: if `h : S(V) → S(V)` is homotopic to a constant, then
so is the map `(v, z) ↦ (‖v‖ h(v/‖v‖), z)` of `{(v, z) | v ≠ 0 or z ∈ O}` in itself. -/
theorem nullhomotopic_joinOpenMap {h : C(sphere (0 : V) 1, sphere (0 : V) 1)}
    (hh : h.Nullhomotopic) (O : Set F) : (joinOpenMap h O).Nullhomotopic := by
  obtain ⟨c, ⟨H⟩⟩ := hh
  have hc : (c : V) ≠ 0 := ne_zero_of_mem_unit_sphere c
  have hpos (r : ℝ) (hr : 0 < r) (z : F) : (r • (c : V), z) ∈ joinOpen V O :=
    .inl (smul_ne_zero hr.ne' hc)
  -- first the homotopy from `h` to the constant map
  let H₁ : C(joinOpen V O, joinOpen V O) :=
    ⟨fun p => ⟨(sphereConeFun H.toContinuousMap (1, p.1.1), p.1.2), p.2.imp
      (sphereConeFun_ne_zero _ _) id⟩, by
      have := continuous_sphereConeFun H.toContinuousMap
      fun_prop⟩
  have hH₁ (p : joinOpen V O) : (H₁ p : V × F) = (‖p.1.1‖ • (c : V), p.1.2) := by
    refine Prod.ext ?_ rfl
    change sphereConeFun H.toContinuousMap (1, p.1.1) = _
    by_cases hv : p.1.1 = 0
    · rw [hv, sphereConeFun_zero, norm_zero, zero_smul]
    · rw [sphereConeFun_of_ne _ _ hv]
      congr 2
      exact H.apply_one _
  have e₁ : (joinOpenMap h O).Homotopic H₁ := by
    refine ⟨⟨⟨fun q => ⟨(sphereConeFun H.toContinuousMap (q.1, q.2.1.1), q.2.1.2),
      q.2.2.imp (sphereConeFun_ne_zero _ _) id⟩, ?_⟩, fun p => ?_, fun p => rfl⟩⟩
    · have := continuous_sphereConeFun H.toContinuousMap
      fun_prop
    · refine Subtype.ext (Prod.ext ?_ rfl)
      change sphereConeFun H.toContinuousMap (0, p.1.1) = sphereCone h p.1.1
      by_cases hv : p.1.1 = 0
      · rw [hv, sphereConeFun_zero, sphereCone_zero]
      · rw [sphereConeFun_of_ne _ _ hv, sphereCone_of_ne _ hv]
        congr 2
        exact H.apply_zero _
  -- then `(‖v‖ c, z)` to `((‖v‖ + 1) c, z)`
  let H₂ : C(joinOpen V O, joinOpen V O) :=
    ⟨fun p => ⟨((‖p.1.1‖ + 1) • (c : V), p.1.2), hpos _ (by positivity) _⟩, by fun_prop⟩
  have e₂ : H₁.Homotopic H₂ := by
    have hm (q : unitInterval × joinOpen V O) :
        ((‖q.2.1.1‖ + (q.1 : ℝ)) • (c : V), q.2.1.2) ∈ joinOpen V O := by
      have hq := q.1.2.1
      refine q.2.2.imp (fun hv => smul_ne_zero ?_ hc) id
      have := norm_pos_iff.2 hv
      positivity
    refine ⟨⟨⟨fun q => ⟨_, hm q⟩, by fun_prop⟩, fun p => Subtype.ext ?_,
      fun p => Subtype.ext ?_⟩⟩
    · rw [hH₁]
      simp
    · simp [H₂]
  -- then to the constant `(c, 0)`
  let q₀ : joinOpen V O := ⟨((c : V), 0), .inl hc⟩
  have e₃ : H₂.Homotopic (.const _ q₀) := by
    have hm (q : unitInterval × joinOpen V O) :
        (((1 - (q.1 : ℝ)) * ‖q.2.1.1‖ + 1) • (c : V), (1 - (q.1 : ℝ)) • q.2.1.2) ∈
          joinOpen V O := by
      have hq := sub_nonneg.2 q.1.2.2
      exact hpos _ (by positivity) _
    refine ⟨⟨⟨fun q => ⟨_, hm q⟩, by fun_prop⟩, fun p => Subtype.ext ?_,
      fun p => Subtype.ext ?_⟩⟩
    · simp [H₂]
    · simp [q₀]
  exact ⟨q₀, (e₁.trans e₂).trans e₃⟩

end TopComb
