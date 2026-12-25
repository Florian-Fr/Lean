module

public import TopComb.CircleSigns.FramingMoves
public import TauCeti.LinearAlgebra.Complex.Orientation

@[expose] public section

/-!
# Orientations of the part for the eigenvalue `-1`

Let the circle act smoothly on a manifold `M` and let `w` be an element of the circle. At a fixed
point `x` of `w` the differential of `w` is an automorphism of `T_x M`. We consider its eigenspace
for the eigenvalue `-1`.

* `TopComb.CircleSigns.IsMinusFrame`: isomorphisms of `ℂ^k` with this eigenspace;
* `MinusOrientation`: orientations of the eigenspaces at the points of a set `N` of fixed points,
  which are constant along paths of frames over `N`;
* `minusIncl`: the inclusion of the coordinates of `ℂ^q` with the eigenvalue `-1`;
* `det_pos_of_frame_paths`: two paths of frames over the same path define the same orientation at
  the end if they do so at the beginning.
-/

noncomputable section

open Module Set unitInterval Bundle
namespace TopComb.CircleSigns

section Coordinates

variable {q k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : Fin q → ℂ}

/-- The inclusion of the coordinates `j` of `ℂ^q × F` with `ω_j = -1`, in the order given by `τ`. -/
def minusIncl (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : Fin k ≃ {j // ω j = -1}) :
    (Fin k → ℂ) →L[ℝ] (Fin q → ℂ) × F :=
  open Classical in
  (ContinuousLinearMap.pi fun j ↦ if h : ω j = -1 then .proj (τ.symm ⟨j, h⟩) else 0).prod 0

/-- The projection to the coordinates `j` of `ℂ^q × F` with `ω_j = -1`. -/
def minusProj (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : Fin k ≃ {j // ω j = -1}) :
    ((Fin q → ℂ) × F) →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ .proj (τ i : Fin q) ∘L .fst ℝ _ F

omit [FiniteDimensional ℝ F] in
theorem minusProj_minusIncl (τ : Fin k ≃ {j // ω j = -1}) (z : Fin k → ℂ) :
    minusProj F τ (minusIncl F τ z) = z := by
  funext i
  change (if h : ω (τ i) = -1 then (.proj (τ.symm ⟨τ i, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0) z = z i
  rw [dite_eq_left (τ i).2]
  simp

omit [FiniteDimensional ℝ F] in
theorem minusIncl_minusProj (h1 : ∀ j, ‖ω j‖ = 1) (τ : Fin k ≃ {j // ω j = -1})
    (v : (Fin q → ℂ) × F) : minusIncl F τ (minusProj F τ v) = minusPart ω v := by
  classical
  refine Prod.ext (funext fun j ↦ ?_) (zero_smul ℝ v.2).symm
  change (if h : ω j = -1 then (.proj (τ.symm ⟨j, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0)
    (minusProj F τ v) = ((if (ω j).re = -1 then 1 else 0 : ℝ) : ℂ) * v.1 j
  by_cases h : ω j = -1
  · rw [dite_eq_left h, h]
    change v.1 (τ (τ.symm ⟨j, h⟩) : Fin q) = _
    simp
  · have h2 : (ω j).re ≠ -1 := fun h2 ↦ h (by
      have h3 := Complex.sq_norm (ω j)
      rw [h1, Complex.normSq_apply, h2] at h3
      exact Complex.ext h2 (by simp; nlinarith))
    rw [dite_eq_right h, ite_eq_right h2]
    simp

omit [FiniteDimensional ℝ F] in
theorem diagMap_eq_neg_iff (h1 : ∀ j, ‖ω j‖ = 1) (τ : Fin k ≃ {j // ω j = -1})
    (v : (Fin q → ℂ) × F) : diagMap ω 1 v = -v ↔ v ∈ range (minusIncl F τ) := by
  classical
  constructor
  · intro h
    refine ⟨minusProj F τ v, ?_⟩
    rw [minusIncl_minusProj h1]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · have h2 : ω j * v.1 j = -v.1 j := congrFun (congrArg Prod.fst h) j
      change ((if (ω j).re = -1 then 1 else 0 : ℝ) : ℂ) * v.1 j = v.1 j
      by_cases h3 : v.1 j = 0
      · rw [h3, mul_zero]
      · have h4 : ω j = -1 := mul_right_cancel₀ h3 (by rw [h2, neg_one_mul])
        simp [h4]
    · have h2 : (1 : ℝ) • v.2 = -v.2 := congrArg Prod.snd h
      rw [one_smul] at h2
      have : HasUniqueDiv F := .of_isTorsionFree ℝ F
      rw [self_eq_neg.1 h2]
      exact zero_smul ℝ _
  · rintro ⟨z, rfl⟩
    refine Prod.ext (funext fun j ↦ ?_) (by simp [minusIncl])
    change ω j * (if h : ω j = -1 then (.proj (τ.symm ⟨j, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0) z =
      -(if h : ω j = -1 then (.proj (τ.symm ⟨j, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0) z
    by_cases h : ω j = -1
    · simp [h]
    · rw [dite_eq_right h]
      simp

/-- An operator that commutes with the rotation induces an operator of the coordinates with the
eigenvalue `-1`, whose determinant is the determinant on the eigenspace. -/
theorem exists_minus_block (h1 : ∀ j, ‖ω j‖ = 1) (τ : Fin k ≃ {j // ω j = -1})
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hK : Commute K (diagMap ω 1)) :
    ∃ T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ), (∀ z, K (minusIncl F τ z) = minusIncl F τ (T z)) ∧
      LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) =
        LinearMap.det (blockMap K (minusPart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
  let β := minusIncl F τ
  let P := minusProj F τ
  refine ⟨P ∘L K ∘L β, fun z ↦ ?_, ?_⟩
  · have h2 : diagMap ω 1 (K (β z)) = -K (β z) := by
      have h3 := congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] _ ↦ T (β z)) hK
      change K (diagMap ω 1 (β z)) = diagMap ω 1 (K (β z)) at h3
      rw [← h3, (diagMap_eq_neg_iff h1 τ (β z)).2 ⟨z, rfl⟩, map_neg]
    obtain ⟨y, hy⟩ := (diagMap_eq_neg_iff h1 τ _).1 h2
    change K (β z) = β (P (K (β z)))
    rw [← hy]
    exact congrArg β (minusProj_minusIncl τ y).symm
  · have h2 := LinearMap.det_one_add_comp_comm ((K - 1) ∘L β).toLinearMap P.toLinearMap
    refine Eq.trans ?_ (h2.symm.trans ?_) <;> congr 1
    · refine LinearMap.ext fun z ↦ ?_
      change P (K (β z)) = z + P (K (β z) - β z)
      rw [map_sub, show P (β z) = z from minusProj_minusIncl τ z, add_sub_cancel]
    · refine LinearMap.ext fun v ↦ ?_
      change v + (K (β (P v)) - β (P v)) = K (minusPart ω v) + (v - minusPart ω v)
      rw [show β (P v) = minusPart ω v from minusIncl_minusProj h1 τ v]
      abel

omit [FiniteDimensional ℝ F] in
/-- A different order of the coordinates with the eigenvalue `-1` gives the same orientation. -/
theorem exists_minusIncl_eq (τ τ' : Fin k ≃ {j // ω j = -1}) :
    ∃ T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ), 0 < LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] _) ∧
      ∀ z, minusIncl F τ' z = minusIncl F τ (T z) := by
  let e : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (τ.trans τ'.symm)
  refine ⟨((e : (Fin k → ℂ) →ₗ[ℂ] _).restrictScalars ℝ).toContinuousLinearMap, ?_, fun z ↦ ?_⟩
  · change 0 < LinearMap.det ((e : (Fin k → ℂ) →ₗ[ℂ] _).restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars_eq_normSq]
    exact Complex.normSq_pos.2 (LinearEquiv.isUnit_det' e).ne_zero
  · refine Prod.ext (funext fun j ↦ ?_) rfl
    change (if h : ω j = -1 then (.proj (τ'.symm ⟨j, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0) z =
      (if h : ω j = -1 then (.proj (τ.symm ⟨j, h⟩) : (Fin k → ℂ) →L[ℝ] ℂ) else 0) (e z)
    by_cases h : ω j = -1
    · simp [h, e, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    · rw [dite_eq_right h, dite_eq_right h]
      rfl

end Coordinates

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction Circle M] {k : ℕ}

/-- **Frames of the part for the eigenvalue `-1`**: injective real linear maps `ℂ^k → T_x M` onto
the eigenspace of the differential of `w` at its fixed point `x`. -/
structure IsMinusFrame (w : Circle) (x : M) (b : (Fin k → ℂ) →L[ℝ] E) : Prop where
  injective : Function.Injective b
  mem_range_iff : ∀ v, v ∈ range b ↔ dAct J w x v = -v

/-- **Orientations of the part for the eigenvalue `-1`** over a set `N` of fixed points of `w`: at
every point one of the two classes of frames, which is constant along the continuous paths of
frames over `N`. -/
structure MinusOrientation [IsManifold J ∞ M] (w : Circle) (N : Set M) (k : ℕ) where
  /-- The positively oriented frames. -/
  pos : M → ((Fin k → ℂ) →L[ℝ] E) → Prop
  pos_comp_iff : ∀ x ∈ N, ∀ b, IsMinusFrame J w x b → ∀ T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ),
    LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) ≠ 0 →
      (pos x (b ∘L T) ↔ (pos x b ↔ 0 < LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ))))
  pos_path : ∀ (γ : I → M) (b : I → (Fin k → ℂ) →L[ℝ] E), Continuous γ → (∀ s, γ s ∈ N) →
    (∀ v, Continuous fun s ↦ tangentAt J (γ s) (b s v)) → (∀ s, IsMinusFrame J w (γ s) (b s)) →
      (pos (γ 0) (b 0) ↔ pos (γ 1) (b 1))

variable {J}

/-- Two frames at a point differ by an automorphism of `ℂ^k`. -/
theorem IsMinusFrame.exists_comp_eq {w : Circle} {x : M} {b b' : (Fin k → ℂ) →L[ℝ] E}
    (h : IsMinusFrame J w x b) (h' : IsMinusFrame J w x b') :
    ∃ T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ), b' = b ∘L T ∧
      LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) ≠ 0 := by
  have h1 (z) : b' z ∈ LinearMap.range (b : (Fin k → ℂ) →ₗ[ℝ] E) :=
    (h.mem_range_iff _).2 ((h'.mem_range_iff _).1 ⟨z, rfl⟩)
  let e := LinearEquiv.ofInjective (b : (Fin k → ℂ) →ₗ[ℝ] E) h.injective
  let T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := e.symm ∘ₗ (b' : (Fin k → ℂ) →ₗ[ℝ] E).codRestrict _ h1
  have h2 (z) : b (T z) = b' z := congrArg Subtype.val (e.apply_symm_apply ⟨b' z, h1 z⟩)
  refine ⟨T.toContinuousLinearMap, ContinuousLinearMap.ext fun z ↦ (h2 z).symm, ?_⟩
  have h3 : Function.Injective T := fun y z hyz ↦ h'.injective (by rw [← h2, ← h2, hyz])
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo T h3)).ne_zero

theorem IsMinusFrame.comp {w : Circle} {x : M} {b : (Fin k → ℂ) →L[ℝ] E}
    (h : IsMinusFrame J w x b) {T : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)}
    (hT : LinearMap.det (T : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) ≠ 0) :
    IsMinusFrame J w x (b ∘L T) := by
  have h1 : Function.Bijective T := (LinearMap.equivOfDetNeZero _ hT).bijective
  exact ⟨h.injective.comp h1.1, fun v ↦ by
    rw [← h.mem_range_iff, ContinuousLinearMap.coe_comp, h1.2.range_comp]⟩

/-- A transport which commutes with `w` carries frames into frames. -/
theorem IsMinusFrame.transport {w : Circle} {y : M} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {a : E' →L[ℝ] E'} {β : (Fin k → ℂ) →L[ℝ] E'} (hβ : Function.Injective β)
    (hβa : ∀ v, a v = -v ↔ v ∈ range β) {h : E' →L[ℝ] E} (hh : Function.Bijective h)
    (hw : ∀ v, dAct J w y (h v) = h (a v)) : IsMinusFrame J w y (h ∘L β) := by
  refine ⟨hh.1.comp hβ, fun v ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hh.2 v
  rw [hw, ← map_neg, hh.1.eq_iff, hβa, ContinuousLinearMap.coe_comp, range_comp,
    hh.1.mem_set_image]

/-- **Paths of frames.** Two paths of frames over the same path define the same orientation at the
end if they do so at the beginning. -/
theorem det_pos_of_frame_paths [IsManifold J ∞ M] {A : Set M} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (θ : TangentFraming J A V W) {w : Circle} {γ : I → M}
    (hγA : ∀ s, γ s ∈ A) {b b' : I → (Fin k → ℂ) →L[ℝ] E}
    (hb : ∀ v, Continuous fun s ↦ tangentAt J (γ s) (b s v))
    (hb' : ∀ v, Continuous fun s ↦ tangentAt J (γ s) (b' s v))
    (hf : ∀ s, IsMinusFrame J w (γ s) (b s)) (hf' : ∀ s, IsMinusFrame J w (γ s) (b' s))
    {T₀ T₁ : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (h0 : b' 0 = b 0 ∘L T₀) (h1 : b' 1 = b 1 ∘L T₁)
    (hd : 0 < LinearMap.det (T₀ : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ))) :
    0 < LinearMap.det (T₁ : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) := by
  choose T hT hTd using fun s ↦ (hf s).exists_comp_eq (hf' s)
  have hinj (s) {T T' : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (h : b s ∘L T = b s ∘L T') : T = T' :=
    ContinuousLinearMap.ext fun z ↦ (hf s).injective
      (congrArg (fun S : (Fin k → ℂ) →L[ℝ] E ↦ S z) h)
  -- the frames in the trivialization
  let D : (I → (Fin k → ℂ) →L[ℝ] E) → I → (Fin k → ℂ) →L[ℝ] W := fun b s ↦
    (θ.toEquiv (γ s) : E × V →L[ℝ] W) ∘L .inl ℝ E V ∘L b s
  have hD {b : I → (Fin k → ℂ) →L[ℝ] E}
      (hb : ∀ v, Continuous fun s ↦ tangentAt J (γ s) (b s v)) : Continuous (D b) :=
    continuous_clm_apply.2 fun v ↦ θ.continuousOn.comp_continuous
      ((hb v).prodMk (continuous_const (y := (0 : V)))) hγA
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    have h2 : Function.Injective (D b s₀) := (θ.toEquiv (γ s₀)).injective.comp
      (fun x y h ↦ (hf s₀).injective (congrArg Prod.fst h))
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
      (D b s₀ : (Fin k → ℂ) →ₗ[ℝ] W) (LinearMap.ker_eq_bot.2 h2)
    let P' : W →L[ℝ] (Fin k → ℂ) := P.toContinuousLinearMap
    have h3 : P' ∘L D b s₀ = 1 := ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun hP z
    have h4 : Continuous fun s ↦ P' ∘L D b s := continuous_const.clm_comp (hD hb)
    have h5 : ContinuousAt (fun s ↦ Ring.inverse (P' ∘L D b s) * (P' ∘L D b' s)) s₀ := by
      refine ContinuousAt.mul ?_ (continuous_const.clm_comp (hD hb')).continuousAt
      refine ContinuousAt.comp (g := Ring.inverse) (f := fun s ↦ P' ∘L D b s) ?_ h4.continuousAt
      rw [h3]
      exact NormedRing.inverse_continuousAt 1
    refine h5.congr ?_
    have h6 : ∀ᶠ s in nhds s₀, IsUnit (P' ∘L D b s) :=
      h4.continuousAt (Units.isOpen.mem_nhds (by rw [h3]; exact isUnit_one))
    filter_upwards [h6] with s hs
    have h7 : D b' s = D b s ∘L T s := by simp only [D, hT s]; rfl
    rw [h7]
    exact Ring.inverse_mul_cancel_left (P' ∘L D b s) (T s) hs
  have hdc : Continuous fun s ↦ LinearMap.det (T s : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ)) :=
    ContinuousLinearMap.continuous_det.comp hTc
  rw [hinj 0 (h0.symm.trans (hT 0))] at hd
  rw [hinj 1 (h1.symm.trans (hT 1))]
  by_contra h2
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨1, not_lt.1 h2⟩ ⟨0, hd.le⟩
  exact hTd s hs

end TopComb.CircleSigns
