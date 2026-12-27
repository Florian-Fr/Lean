module

public import TopComb.Arrangement.FaceCounts.DeletionRestriction
public import TopComb.Arrangement.Salvetti.Sphere

/-!
# Affine arrangements and central arrangements

An arrangement of affine hyperplanes in `V` is the part at height one of an arrangement of linear
hyperplanes in `V × K`: the affine form `f i` becomes the linear form
`(v, s) ↦ (f i).linear v + s * f i 0`, and the height `(v, s) ↦ s` is added as a further form.
Conversely the hyperplane `φ = 1` cuts an affine arrangement out of an arrangement of linear
hyperplanes, for every linear form `φ ≠ 0`. The two constructions are inverse to each other.

## Main definitions

* `AffineArrangement.homogenization f`: the linear forms on `V × K`, with the height at `none`.
* `AffineArrangement.withHeight σ ε`: the sign vector `σ` with the sign `ε` of the height.

## Main results

* `AffineArrangement.mem_faces_iff_homogenization`: **the faces of an affine arrangement are the
  faces of the central arrangement with positive height**; the dimension is one less
  (`AffineArrangement.faceDim_homogenization`).
* `AffineArrangement.faces_restrict_eq_of_linear`: the hyperplane `φ = 1` meets exactly the faces of
  a central arrangement that contain points with `φ > 0`.
* `AffineArrangement.existsUnique_linear_comp_eq`: every affine arrangement in the hyperplane
  `φ = 1` comes from exactly one central arrangement.
* `AffineArrangement.exists_linearEquiv_homogenization`: up to a linear isomorphism every central
  arrangement is the homogenization of its part in the hyperplane `φ = 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.1, remarks.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

section Field

variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **The central arrangement of an affine arrangement**: the linear forms
`(v, s) ↦ (f i).linear v + s * f i 0` on `V × K` and the height `(v, s) ↦ s`. -/
def homogenization (f : ι → V →ᵃ[K] K) : Option ι → (V × K) →ₗ[K] K
  | some i => (f i).linear.coprod (LinearMap.toSpanSingleton K K (f i 0))
  | none => LinearMap.snd K V K

@[simp] theorem homogenization_none (f : ι → V →ᵃ[K] K) (p : V × K) :
    homogenization f none p = p.2 := rfl

theorem homogenization_some (f : ι → V →ᵃ[K] K) (i : ι) (p : V × K) :
    homogenization f (some i) p = (f i).linear p.1 + p.2 * f i 0 := by
  simp [homogenization]

theorem homogenization_some_smul (f : ι → V →ᵃ[K] K) (i : ι) (x : V) (s : K) :
    homogenization f (some i) (s • x, s) = s * f i x := by
  have h := linear_sub (f i) x 0
  rw [sub_zero] at h
  rw [homogenization_some, map_smul, smul_eq_mul, h]
  ring

/-- Let the injective affine map `ψ : W → V` identify `W` with the hyperplane `φ = 1`. Then
`(w, s) ↦ ψ.linear w + s • ψ 0` is a linear isomorphism `W × K ≃ V` that takes `(w, 1)` to `ψ w`. -/
theorem exists_linearEquiv_prod {φ : V →ₗ[K] K} {ψ : W →ᵃ[K] V} (hψ : Function.Injective ψ)
    (hr : Set.range ψ = {x | φ x = 1}) : ∃ e : (W × K) ≃ₗ[K] V,
      (∀ p, e p = ψ.linear p.1 + p.2 • ψ 0) ∧ (∀ w, e (w, 1) = ψ w) ∧ ∀ p, φ (e p) = p.2 := by
  have h0 : ∀ w, φ (ψ w) = 1 := fun w => by
    have h1 : ψ w ∈ Set.range ψ := ⟨w, rfl⟩
    rwa [hr] at h1
  have hlin : ∀ w, ψ.linear w = ψ w - ψ 0 := fun w => by
    have := ψ.linear_apply_vsub w 0
    simpa using this
  have hφlin : ∀ w, φ (ψ.linear w) = 0 := fun w => by rw [hlin, map_sub, h0, h0, sub_self]
  let e : (W × K) →ₗ[K] V := ψ.linear.coprod (LinearMap.toSpanSingleton K V (ψ 0))
  have he : ∀ p, e p = ψ.linear p.1 + p.2 • ψ 0 := fun p => by simp [e]
  have hφe : ∀ p, φ (e p) = p.2 := fun p => by
    rw [he, map_add, hφlin, map_smul, h0, smul_eq_mul, mul_one, zero_add]
  have hbij : Function.Bijective e := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h2 : p.2 = 0 := by rw [← hφe, hp, map_zero]
      rw [he, h2, zero_smul, add_zero] at hp
      refine Prod.ext ((ψ.linear_injective_iff.2 hψ) ?_) h2
      rw [hp, Prod.fst_zero, map_zero]
    · intro x
      have h1 : x - φ x • ψ 0 + ψ 0 ∈ Set.range ψ := by
        rw [hr, Set.mem_ofPred_eq, map_add, map_sub, map_smul, h0]
        simp
      obtain ⟨w, hw⟩ := h1
      refine ⟨(w, φ x), ?_⟩
      rw [he, hlin, hw]
      simp
  refine ⟨LinearEquiv.ofBijective e hbij, he, fun w => ?_, hφe⟩
  rw [LinearEquiv.ofBijective_apply, he, hlin, one_smul, sub_add_cancel]

/-- **Every central arrangement is the homogenization of an affine one.** Let `ψ : W → V` be an
injective affine map onto the hyperplane `φ = 1`. The linear isomorphism `W × K ≃ V`,
`(w, s) ↦ ψ.linear w + s • ψ 0`, takes the central arrangement of the restriction to `φ = 1` to the
given central arrangement, and the height to `φ`. -/
theorem exists_linearEquiv_homogenization (l : ι → V →ₗ[K] K) {φ : V →ₗ[K] K} {ψ : W →ᵃ[K] V}
    (hψ : Function.Injective ψ) (hr : Set.range ψ = {x | φ x = 1}) :
    ∃ e : (W × K) ≃ₗ[K] V, (∀ i p, l i (e p) =
      homogenization (restrict (fun i => (l i).toAffineMap) ψ) (some i) p) ∧
      ∀ p, φ (e p) = p.2 := by
  obtain ⟨e, he, -, h1⟩ := exists_linearEquiv_prod hψ hr
  refine ⟨e, fun i p => ?_, h1⟩
  rw [homogenization_some, he, map_add, map_smul, smul_eq_mul]
  rfl

/-- **Every affine arrangement is a section of exactly one central arrangement**: affine forms on
the hyperplane `φ = 1` extend uniquely to linear forms. -/
theorem existsUnique_linear_comp_eq {φ : V →ₗ[K] K} {ψ : W →ᵃ[K] V} (hψ : Function.Injective ψ)
    (hr : Set.range ψ = {x | φ x = 1}) (f : ι → W →ᵃ[K] K) :
    ∃! l : ι → V →ₗ[K] K, restrict (fun i => (l i).toAffineMap) ψ = f := by
  obtain ⟨e, he, h1, -⟩ := exists_linearEquiv_prod hψ hr
  refine ⟨fun i => homogenization f (some i) ∘ₗ e.symm.toLinearMap, ?_, fun l hl => ?_⟩
  · funext i
    ext w
    change homogenization f (some i) (e.symm (ψ w)) = f i w
    have h2 := homogenization_some_smul f i w 1
    rw [one_smul, one_mul] at h2
    rw [← h1, e.symm_apply_apply, h2]
  · funext i
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := e.surjective x
    change l i (e p) = homogenization f (some i) (e.symm (e p))
    rw [e.symm_apply_apply, homogenization_some, he, map_add, map_smul, smul_eq_mul, ← hl]
    rfl

/-- **The dimension of a face and its section**: if a face of a central arrangement meets the
hyperplane `φ = 1`, then its section has one dimension less. -/
theorem faceDim_restrict_add_one [LinearOrder K] [Fintype ι] [FiniteDimensional K V]
    (l : ι → V →ₗ[K] K) {φ : V →ₗ[K] K} {ψ : W →ᵃ[K] V} (hψ : Function.Injective ψ)
    (hr : Set.range ψ = {x | φ x = 1}) {σ : ι → SignType}
    (hσ : σ ∈ faces (restrict (centralForms l) ψ)) :
    faceDim (restrict (centralForms l) ψ) σ + 1 = faceDim (centralForms l) σ := by
  obtain ⟨w, hw⟩ := hσ
  have h0 : ∀ i, σ i = 0 → l i (ψ w) = 0 := fun i hi => by
    rw [← hw] at hi
    exact signVector_eq_zero_iff.1 hi
  have h1 : ∀ v, v ∈ (faceSpan (centralForms l) σ).direction ↔ ∀ i, σ i = 0 → l i v = 0 :=
    fun v => by
      rw [faceSpan, mem_direction_flat (x := ψ w) (mem_faceSpan.2 h0)]
      simp
  have h2 : ∀ v, v ∈ (faceSpan (restrict (centralForms l) ψ) σ).direction ↔
      ∀ i, σ i = 0 → l i (ψ.linear v) = 0 := fun v => by
    rw [faceSpan, mem_direction_flat (x := w) (mem_faceSpan.2 h0)]
    simp [restrict]
  obtain ⟨e, he, h3, h4⟩ := exists_linearEquiv_prod hψ hr
  have h5 : ∀ v, φ (ψ.linear v) = 0 := fun v => by
    have := h4 (v, 0)
    rwa [he, zero_smul, add_zero] at this
  rw [faceDim, faceDim]
  have h6 := finrank_add_one_of_linear (W := (faceSpan (centralForms l) σ).direction)
    (W' := (faceSpan (restrict (centralForms l) ψ) σ).direction.map ψ.linear) φ (fun p => by
      rw [Submodule.mem_map, h1]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(h2 v).1 hv, h5 v⟩
      · rintro ⟨h, hp⟩
        obtain ⟨q, rfl⟩ := e.surjective p
        have h7 : e q = ψ.linear q.1 := by rw [he, ← h4, hp, zero_smul, add_zero]
        rw [h7] at h ⊢
        exact ⟨q.1, (h2 _).2 h, rfl⟩)
    ⟨ψ w, (h1 _).2 h0, by rw [← h3, h4]; exact one_ne_zero⟩
  rw [← h6, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (ψ.linear_injective_iff.2 hψ) _)]

end Field

variable {ι K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] {f : ι → V →ᵃ[K] K} {σ : ι → SignType}

/-- The sign vector `σ` with the additional sign `ε` for the height. -/
def withHeight (σ : ι → SignType) (ε : SignType) : Option ι → SignType
  | some i => σ i
  | none => ε

/-- **The faces of an affine arrangement are the faces of positive height** of its central
arrangement. -/
theorem mem_faces_iff_homogenization :
    σ ∈ faces f ↔ withHeight σ 1 ∈ faces (centralForms (homogenization f)) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(x, 1), funext fun i => ?_⟩
    cases i with
    | none => exact sign_eq_one_iff.2 one_pos
    | some i =>
      have h := homogenization_some_smul f i x 1
      rw [one_smul, one_mul] at h
      exact congrArg SignType.sign h
  · rintro ⟨⟨v, s⟩, h⟩
    have hs : 0 < s := sign_eq_one_iff.1 (congrFun h none)
    refine ⟨s⁻¹ • v, funext fun i => ?_⟩
    have h1 := homogenization_some_smul f i (s⁻¹ • v) s
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h1
    have h2 : SignType.sign (homogenization f (some i) (v, s)) = σ i := congrFun h (some i)
    rwa [h1, sign_mul, sign_pos hs, one_mul] at h2

/-- The face of the central arrangement has one dimension more than the affine face. -/
theorem faceDim_homogenization [Fintype ι] [FiniteDimensional K V] (hσ : σ ∈ faces f) :
    faceDim (centralForms (homogenization f)) (withHeight σ 1) = faceDim f σ + 1 := by
  obtain ⟨x, rfl⟩ := hσ
  have hx : x ∈ faceSpan f (signVector f x) := faceSet_subset_faceSpan rfl
  have key : ∀ p : V × K, p ∈ faceSpan (centralForms (homogenization f))
      (withHeight (signVector f x) 1) ↔ ∀ i, f i x = 0 → (f i).linear p.1 + p.2 * f i 0 = 0 := by
    intro p
    rw [mem_faceSpan]
    constructor
    · intro h i hi
      rw [← homogenization_some]
      exact h (some i) (signVector_eq_zero_iff.2 hi)
    · rintro h (_ | i) hi
      · exact absurd hi one_ne_zero
      · exact (homogenization_some f i p).trans (h i (signVector_eq_zero_iff.1 hi))
  have h0 : (0 : V × K) ∈ faceSpan (centralForms (homogenization f))
      (withHeight (signVector f x) 1) := (key 0).2 (by simp)
  have hdir : ∀ p : V × K, p ∈ (faceSpan (centralForms (homogenization f))
      (withHeight (signVector f x) 1)).direction ↔
        ∀ i, f i x = 0 → (f i).linear p.1 + p.2 * f i 0 = 0 := fun p => by
    rw [← key, ← AffineSubspace.vadd_mem_iff_mem_direction p h0, vadd_eq_add, add_zero]
  have hdir' : ∀ v, v ∈ (faceSpan f (signVector f x)).direction ↔
      ∀ i, f i x = 0 → (f i).linear v = 0 := fun v => by
    rw [faceSpan, mem_direction_flat hx]
    simp [signVector_eq_zero_iff]
  rw [faceDim, faceDim]
  -- the directions of height zero are the directions of the affine face
  have h1 := finrank_add_one_of_linear
    (W := (faceSpan (centralForms (homogenization f)) (withHeight (signVector f x) 1)).direction)
    (W' := ((faceSpan f (signVector f x)).direction).map (LinearMap.inl K V K))
    (LinearMap.snd K V K) (fun p => by
      rw [Submodule.mem_map, hdir]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hdir'] at hv
        exact ⟨fun i hi => by simp [hv i hi], rfl⟩
      · rintro ⟨h, h2⟩
        have h2 : p.2 = 0 := h2
        refine ⟨p.1, (hdir' _).2 fun i hi => ?_, Prod.ext rfl h2.symm⟩
        have := h i hi
        rwa [h2, zero_mul, add_zero] at this)
    ⟨(x, 1), (hdir _).2 fun i hi => by
      have := linear_sub (f i) x 0
      rw [sub_zero, hi] at this
      change (f i).linear x + 1 * f i 0 = 0
      rw [this]
      ring, one_ne_zero⟩
  rw [← h1, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ LinearMap.inl_injective _)]

/-- **Cutting a central arrangement** with the hyperplane `φ = 1`, given as the image of an affine
map `ψ`: the faces of the affine arrangement are the faces of the central arrangement that contain
points with `φ > 0`. -/
theorem faces_restrict_eq_of_linear (l : ι → V →ₗ[K] K) {φ : V →ₗ[K] K} {ψ : W →ᵃ[K] V}
    (hr : Set.range ψ = {x | φ x = 1}) : faces (restrict (centralForms l) ψ) =
      {σ | ∃ x ∈ faceSet (centralForms l) σ, 0 < φ x} := by
  ext σ
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ψ w ∈ Set.range ψ := ⟨w, rfl⟩
    rw [hr] at h1
    exact ⟨ψ w, rfl, by rw [h1]; exact one_pos⟩
  · rintro ⟨x, rfl, hx⟩
    have h1 : (φ x)⁻¹ • x ∈ Set.range ψ := by
      rw [hr, Set.mem_ofPred_eq, map_smul, smul_eq_mul, inv_mul_cancel₀ hx.ne']
    obtain ⟨w, hw⟩ := h1
    refine ⟨w, funext fun i => ?_⟩
    have h2 : l i (ψ w) = (φ x)⁻¹ * l i x := by rw [hw, map_smul, smul_eq_mul]
    change SignType.sign (l i (ψ w)) = SignType.sign (l i x)
    rw [h2, sign_mul, sign_pos (inv_pos.2 hx), one_mul]

end TopComb.AffineArrangement
