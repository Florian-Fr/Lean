module

public import TopComb.TransformationGroups.OverHigherDisksGram
public import TopComb.TransformationGroups.OverHigherDisksSpheres

/-!
# The `O(N)`-space over `D^{k+1}` of a map `S^k → S^m`

For a map `φ : S^k → S^m` with `m + 1 ≤ N` let `v_φ(tb) = t φ(b)`, `b ∈ S^k`, `0 ≤ t ≤ 1`, be the
cone of `φ` (`TopComb.sphereConeMap φ`). The `O(N)`-space `X_φ = X(v_φ)` over `D^{k+1}`

  `X_φ = {(x, M) : x ∈ D^{k+1}, Mᵀ M = 1 - v_φ(x) v_φ(x)ᵀ}`

has orbit type `O(N)/O(N - m)` over `S^k` and `O(N)/O(N - m - 1)` over the interior
(`TopComb.coneSpaceOver`). For `m = 2`, `N = n + 1` these are the spaces of Exercise V.8 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 295.

* `TopComb.coneSpaceOver_equivalent_of_homotopic`: homotopic maps give equivalent spaces.
* `TopComb.coneSpaceOver_equivalent_antipodalMap`: `X_{-φ}` is equivalent to `X_φ`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology Filter

namespace TopComb

variable {k m : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-! ### Cones of maps of spheres -/

section Cone

variable {T : Type*} [TopologicalSpace T]

/-- The point `x/|x|` of `S^k`. -/
def sphereDirection (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : x ≠ 0) : 𝕊 k :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

theorem sphereDirection_smul (b : 𝕊 k) {r : ℝ} (hr : 0 < r) (h : r • b.1 ≠ 0) :
    sphereDirection (r • b.1) h = b := by
  apply Subtype.ext
  change ‖r • b.1‖⁻¹ • r • b.1 = b.1
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem sphereDirection_of_norm_eq_one {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ≠ 0)
    (h : ‖x‖ = 1) : sphereDirection x hx = ⟨x, mem_sphere_zero_iff_norm.2 h⟩ := by
  apply Subtype.ext
  change ‖x‖⁻¹ • x = x
  rw [h, inv_one, one_smul]

/-- The cone `(t, sb) ↦ s H(t, b)` of a family `H` of maps `S^k → S^m`. -/
def coneFun (H : C(T × (𝕊 k), 𝕊 m)) (p : T × (𝔻 k)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  open Classical in
  if h : p.2.1 = 0 then 0 else ‖p.2.1‖ • (H (p.1, sphereDirection p.2.1 h)).1

theorem coneFun_of_eq_zero (H : C(T × (𝕊 k), 𝕊 m)) {p : T × (𝔻 k)} (h : p.2.1 = 0) :
    coneFun H p = 0 := by
  unfold coneFun
  split_ifs
  rfl

theorem coneFun_of_ne_zero (H : C(T × (𝕊 k), 𝕊 m)) {p : T × (𝔻 k)} (h : p.2.1 ≠ 0) :
    coneFun H p = ‖p.2.1‖ • (H (p.1, sphereDirection p.2.1 h)).1 := by
  unfold coneFun
  split_ifs with h'
  · exact absurd h' h
  · rfl

theorem norm_coneFun (H : C(T × (𝕊 k), 𝕊 m)) (p : T × (𝔻 k)) : ‖coneFun H p‖ = ‖p.2.1‖ := by
  by_cases h : p.2.1 = 0
  · rw [coneFun_of_eq_zero H h, h, norm_zero, norm_zero]
  · rw [coneFun_of_ne_zero H h, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

theorem continuous_coneFun (H : C(T × (𝕊 k), 𝕊 m)) : Continuous (coneFun H) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hn : Continuous fun p : T × (𝔻 k) => ‖p.2.1‖ := by fun_prop
  by_cases h : p.2.1 = 0
  · rw [ContinuousAt, coneFun_of_eq_zero H h, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneFun]
    have := hn.tendsto p
    rwa [h, norm_zero] at this
  · have ho : IsOpen {p : T × (𝔻 k) | p.2.1 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    refine ContinuousOn.continuousAt (s := {p | p.2.1 ≠ 0}) ?_ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous fun p : {p : T × (𝔻 k) | p.2.1 ≠ 0} => p.1.2.1 := by fun_prop
    have hd : Continuous fun p : {p : T × (𝔻 k) | p.2.1 ≠ 0} =>
        sphereDirection p.1.2.1 p.2 :=
      ((hx.norm.inv₀ fun p => norm_ne_zero_iff.2 p.2).smul hx).subtype_mk _
    have : Continuous fun p : {p : T × (𝔻 k) | p.2.1 ≠ 0} =>
        ‖p.1.2.1‖ • (H (p.1.1, sphereDirection p.1.2.1 p.2)).1 :=
      hx.norm.smul
        (continuous_subtype_val.comp (H.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk hd)))
    exact this.congr fun p => (coneFun_of_ne_zero H p.2).symm

/-- **The cone `v_φ : D^{k+1} → ℝ^{m+1}`**, `v_φ(tb) = t φ(b)`, of `φ : S^k → S^m`. -/
def sphereConeMap (φ : C(𝕊 k, 𝕊 m)) : C(𝔻 k, EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨fun x => coneFun (T := Unit) (φ.comp ⟨Prod.snd, continuous_snd⟩) ((), x),
    (continuous_coneFun _).comp (continuous_const.prodMk continuous_id)⟩

theorem norm_sphereConeMap (φ : C(𝕊 k, 𝕊 m)) (x : 𝔻 k) : ‖sphereConeMap φ x‖ = ‖x.1‖ :=
  norm_coneFun _ _

theorem norm_sphereConeMap_le (φ : C(𝕊 k, 𝕊 m)) (x : 𝔻 k) : ‖sphereConeMap φ x‖ ≤ 1 :=
  (norm_sphereConeMap φ x).trans_le (mem_closedBall_zero_iff.1 x.2)

theorem sphereConeMap_of_eq_zero (φ : C(𝕊 k, 𝕊 m)) {x : 𝔻 k} (h : x.1 = 0) :
    sphereConeMap φ x = 0 :=
  coneFun_of_eq_zero _ h

theorem sphereConeMap_of_ne_zero (φ : C(𝕊 k, 𝕊 m)) {x : 𝔻 k} (h : x.1 ≠ 0) :
    sphereConeMap φ x = ‖x.1‖ • (φ (sphereDirection x.1 h)).1 :=
  coneFun_of_ne_zero _ h

/-- The point `tb` of `D^{k+1}`, `b ∈ S^k`, `t ∈ [0, 1]`. -/
def polar (t : I) (b : 𝕊 k) : 𝔻 k :=
  ⟨(t : ℝ) • b.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg t.2.1]
    exact t.2.2⟩

theorem coe_polar (t : I) (b : 𝕊 k) : (polar t b).1 = (t : ℝ) • b.1 :=
  rfl

theorem norm_polar (t : I) (b : 𝕊 k) : ‖(polar t b).1‖ = t := by
  rw [coe_polar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg t.2.1]

theorem continuous_polar : Continuous fun p : I × (𝕊 k) => polar p.1 p.2 :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem sphereConeMap_polar (φ : C(𝕊 k, 𝕊 m)) (t : I) (b : 𝕊 k) :
    sphereConeMap φ (polar t b) = (t : ℝ) • (φ b).1 := by
  rcases t.2.1.eq_or_lt with h | h
  · rw [sphereConeMap_of_eq_zero, ← h, zero_smul]
    rw [coe_polar, ← h, zero_smul]
  · have h0 : (polar t b).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_polar]
      exact h.ne'
    rw [sphereConeMap_of_ne_zero φ h0, norm_polar]
    congr 2
    exact congrArg φ (sphereDirection_smul b h h0)

theorem sphereConeMap_of_norm_eq_one (φ : C(𝕊 k, 𝕊 m)) {x : 𝔻 k} (h : ‖x.1‖ = 1) :
    sphereConeMap φ x = (φ ⟨x.1, mem_sphere_zero_iff_norm.2 h⟩).1 := by
  have h0 : x.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  rw [sphereConeMap_of_ne_zero φ h0, sphereDirection_of_norm_eq_one h0 h]
  exact (congrArg (· • _) h).trans (one_smul _ _)

theorem sphereConeMap_antipodalMap (φ : C(𝕊 k, 𝕊 m)) (x : 𝔻 k) :
    sphereConeMap (antipodalMap φ) x = -sphereConeMap φ x := by
  by_cases h : x.1 = 0
  · rw [sphereConeMap_of_eq_zero _ h, sphereConeMap_of_eq_zero _ h, neg_zero]
  · rw [sphereConeMap_of_ne_zero _ h, sphereConeMap_of_ne_zero _ h, ← smul_neg]
    rfl

end Cone

/-! ### The spaces `X_φ` -/

section Space

variable {N : ℕ}

variable (k m N) in
/-- **The orbit structure of `D^{k+1}`** with orbit type `O(N)/O(N - m)` on `S^k` and
`O(N)/O(N - m - 1)` in the interior. -/
def diskStructure (x : 𝔻 k) : OrbitType (orthogonalGroup (Fin N) ℝ) :=
  open Classical in
  if ‖x.1‖ = 1 then OrbitType.mk (orthogonalStabilizer N m)
  else OrbitType.mk (orthogonalStabilizer N (m + 1))

theorem diskStructure_of_norm_eq {x : 𝔻 k} (h : ‖x.1‖ = 1) :
    diskStructure k m N x = OrbitType.mk (orthogonalStabilizer N m) :=
  ite_eq_left h

theorem diskStructure_of_norm_ne {x : 𝔻 k} (h : ‖x.1‖ ≠ 1) :
    diskStructure k m N x = OrbitType.mk (orthogonalStabilizer N (m + 1)) :=
  ite_eq_right h

/-- **The `O(N)`-space `X_φ` over `D^{k+1}`** of a map `φ : S^k → S^m`. -/
def coneSpaceOver (hN : m + 1 ≤ N) (φ : C(𝕊 k, 𝕊 m)) :
    SpaceOver (diskStructure k m N) (DefectSpace N (sphereConeMap φ)) :=
  defectSpaceOver hN (sphereConeMap φ) (norm_sphereConeMap_le φ)
    (fun x h => diskStructure_of_norm_eq ((norm_sphereConeMap φ x).symm.trans h))
    fun x h => diskStructure_of_norm_ne ((norm_sphereConeMap φ x).symm.trans_lt h).ne

theorem coneSpaceOver_proj (hN : m + 1 ≤ N) (φ : C(𝕊 k, 𝕊 m))
    (p : DefectSpace N (sphereConeMap φ)) : (coneSpaceOver hN φ).proj p = p.base :=
  rfl

/-- **Homotopic maps `φ₀ ≃ φ₁ : S^k → S^m` give equivalent `O(N)`-spaces** `X_{φ₀} ≅ X_{φ₁}` over
`D^{k+1}`. -/
theorem coneSpaceOver_equivalent_of_homotopic (hN : m + 1 ≤ N) {φ₀ φ₁ : C(𝕊 k, 𝕊 m)}
    (h : φ₀.Homotopic φ₁) : (coneSpaceOver hN φ₀).Equivalent (coneSpaceOver hN φ₁) := by
  obtain ⟨H⟩ := h
  let V : C((𝔻 k) × I, EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun p => coneFun H.toContinuousMap (p.2, p.1), (continuous_coneFun _).comp continuous_swap⟩
  have hV : ∀ t (φ : C(𝕊 k, 𝕊 m)), (∀ b, H (t, b) = φ b) → ∀ x, V (x, t) = sphereConeMap φ x :=
    fun t φ ht x => by
      change coneFun H.toContinuousMap (t, x) = sphereConeMap φ x
      by_cases h : x.1 = 0
      · rw [coneFun_of_eq_zero _ h, sphereConeMap_of_eq_zero _ h]
      · rw [coneFun_of_ne_zero _ h, sphereConeMap_of_ne_zero _ h, ← ht]
        rfl
  exact defectSpace_equivalent_of_homotopy HereditarilyParacompact.of_metrizableSpace hN V
    (hV 0 φ₀ H.apply_zero) (hV 1 φ₁ H.apply_one)
    (fun x t => (norm_coneFun _ _).trans (norm_sphereConeMap φ₀ x).symm) _ _
    (coneSpaceOver_proj hN φ₀) (coneSpaceOver_proj hN φ₁) (norm_sphereConeMap_le φ₀)

/-- **`X_{-φ}` is equivalent to `X_φ`**: `v vᵀ = (-v)(-v)ᵀ`. -/
theorem coneSpaceOver_equivalent_antipodalMap (hN : m + 1 ≤ N) (φ : C(𝕊 k, 𝕊 m)) :
    (coneSpaceOver hN (antipodalMap φ)).Equivalent (coneSpaceOver hN φ) := by
  have h : ∀ p : DefectSpace N (sphereConeMap (antipodalMap φ)),
      p.matᵀ * p.mat = 1 - outer (sphereConeMap φ p.base) := fun p => by
    rw [p.transpose_mat_mul, sphereConeMap_antipodalMap, outer_neg]
  exact SpaceOver.equivalent_of_map _ _ ⟨⟨fun p => DefectSpace.mk p.base p.mat (h p),
    DefectSpace.continuous_mk DefectSpace.continuous_base DefectSpace.continuous_mat h⟩,
    fun g p => rfl⟩ fun p => rfl

end Space

end TopComb
