module

public import TopComb.TransformationGroups.MappingCylinderDisk
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.SmoothTubes.Rescaling

/-!
# Conjugations on spheres and disks

Let the subgroup `K` of `G` act linearly and isometrically on the normed space `V`, transitively on
the unit sphere, and let `H ⊆ K` be the isotropy group of the unit vector `v`. An element
`s ∈ N(H) ∩ N(K)` gives the map `k v ↦ s⁻¹ k s v` of the sphere `K v ≅ K/H`. This file extends it to
`V` by `t k v ↦ t s⁻¹ k s v`, `t ≥ 0`, and shows that the extension is the identity on the line
`ℝ v` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Chapter VI, Exercise 15, p. 368).

* `conjElement s k`: the element `s⁻¹ k s` of `K`;
* `sphereConj s`: the map of `V`;
* `sphereConj_smul_smul`: its value `t s⁻¹ k s v` at `t k v`, also for negative `t`;
* `sphereConj_eq_linearIsometry`: if `sphereConj s` is differentiable at the origin, it is a linear
  isometry.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology

namespace TopComb

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- **Conjugation by an element of `N(H) ∩ N(K)`**: the element `s⁻¹ k s` of `K`. -/
def conjElement (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))
    (k : K) : K :=
  ⟨(s : G)⁻¹ * k * s, by
    have h := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ (Subgroup.mem_inf.1 s.2).2)
      (k : G)).1 k.2
    rwa [inv_inv] at h⟩

variable (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))

@[simp]
theorem coe_conjElement (k : K) : (conjElement s k : G) = (s : G)⁻¹ * k * s := rfl

theorem conjElement_mul (k k' : K) :
    conjElement s (k * k') = conjElement s k * conjElement s k' :=
  Subtype.ext (by simp [mul_assoc])

theorem conjElement_one : conjElement s (1 : K) = 1 := Subtype.ext (by simp)

/-- `s⁻¹ k s` lies in `H` exactly when `k` does. -/
theorem conjElement_mem_iff (k : K) : (conjElement s k : G) ∈ H ↔ (k : G) ∈ H := by
  have h := Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ (Subgroup.mem_inf.1 s.2).1) (k : G)
  rw [inv_inv] at h
  exact h.symm

/-- `g k s = (g s)(s⁻¹ k s)`. -/
theorem mul_conjElement (g : G) (k : K) : g * k * s = g * s * (conjElement s k : G) := by
  simp [mul_assoc]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction K V] {v : V}

open Classical in
/-- **The conjugation on `V`** (Bredon, *Introduction to Compact Transformation Groups*, Chapter VI,
Exercise 15, p. 368): the map `t k v ↦ t s⁻¹ k s v`, `t ≥ 0`, for a unit vector `v` with isotropy
group `H` in `K`. -/
def sphereConj (v : V) (w : V) : V :=
  if h : ∃ k : K, ‖w‖ • k • v = w then ‖w‖ • conjElement s h.choose • v else 0

section Transitive

variable (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v = u)

include htrans in
/-- Every vector is `t k v` with `t ≥ 0` and `k ∈ K`. -/
theorem exists_eq_smul_smul (w : V) : ∃ k : K, ‖w‖ • k • v = w := by
  by_cases h0 : w = 0
  · exact ⟨1, by rw [h0, norm_zero, zero_smul]⟩
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    obtain ⟨k, hk⟩ := htrans (‖w‖⁻¹ • w) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    exact ⟨k, by rw [hk, smul_inv_smul₀ hn]⟩

end Transitive

variable (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) (hv : ‖v‖ = 1)
  (hH : ∀ k : K, k • v = v ↔ (k : G) ∈ H)

include hnorm hv hH in
/-- The value of the conjugation at `t k v`, `t ≥ 0`. -/
theorem sphereConj_of_nonneg {t : ℝ} (ht : 0 ≤ t) (k : K) :
    sphereConj s v (t • k • v) = t • conjElement s k • v := by
  have hn : ‖t • k • v‖ = t := by rw [norm_smul, hnorm, hv, mul_one, Real.norm_of_nonneg ht]
  have h : ∃ k' : K, ‖t • k • v‖ • k' • v = t • k • v := ⟨k, by rw [hn]⟩
  have h1 : sphereConj s v (t • k • v) = ‖t • k • v‖ • conjElement s h.choose • v :=
    dite_eq_left h
  have h2 := h.choose_spec
  rw [h1]
  generalize h.choose = k' at h2 ⊢
  rw [hn] at h2 ⊢
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_smul]
  have h3 : k' • v = k • v := smul_right_injective V ht.ne' h2
  have h4 : (k⁻¹ * k') • v = v := by rw [mul_smul, h3, inv_smul_smul]
  have h5 : conjElement s (k⁻¹ * k') • v = v := (hH _).2 ((conjElement_mem_iff s _).2 ((hH _).1 h4))
  have h6 : k' = k * (k⁻¹ * k') := by rw [mul_inv_cancel_left]
  rw [h6, conjElement_mul, mul_smul, h5]

variable (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v = u)

include hnorm hv hH htrans in
/-- The conjugation preserves the norm. -/
theorem norm_sphereConj (w : V) : ‖sphereConj s v w‖ = ‖w‖ := by
  obtain ⟨k, hk⟩ := exists_eq_smul_smul htrans w
  have h := sphereConj_of_nonneg s hnorm hv hH (norm_nonneg w) k
  rw [hk] at h
  rw [h, norm_smul, hnorm, hv, mul_one, norm_norm]

variable [SMulCommClass K ℝ V]

include hnorm hv hH htrans in
/-- The conjugation carries the action of `k` to the action of `s⁻¹ k s`. -/
theorem sphereConj_smul (k : K) (w : V) :
    sphereConj s v (k • w) = conjElement s k • sphereConj s v w := by
  obtain ⟨k', hk'⟩ := exists_eq_smul_smul htrans w
  have h1 : k • w = ‖w‖ • (k * k') • v := by rw [mul_smul, ← smul_comm k ‖w‖, hk']
  have h2 := sphereConj_of_nonneg s hnorm hv hH (norm_nonneg w) k'
  rw [hk'] at h2
  rw [h1, sphereConj_of_nonneg s hnorm hv hH (norm_nonneg w), h2, conjElement_mul, mul_smul,
    smul_comm (conjElement s k) ‖w‖]

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hHK : H ≤ K) (hHc : IsClosed (H : Set G))

include hv hH htrans hHK hHc in
/-- If `k v = -v`, then `s⁻¹ k s v = -v`. Otherwise the vector `v + s⁻¹ k s v ≠ 0` is fixed by `H`
and by `s⁻¹ k s`; its isotropy group in `K` is conjugate to `H` and contains `H`, so it is `H`, and
`k` lies in `H`. -/
theorem conjElement_smul_eq_neg {k : K} (hk : k • v = -v) : conjElement s k • v = -v := by
  set k' := conjElement s k with hk'
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have h1 (h : K) (hh : (h : G) ∈ H) : ((k⁻¹ * h * k : K) : G) ∈ H := by
    rw [← hH, mul_smul, hk, smul_neg, mul_smul, (hH h).2 hh, ← smul_neg, ← hk, inv_smul_smul]
  -- `H` fixes `k' v`.
  have h2 (h : K) (hh : (h : G) ∈ H) : h • k' • v = k' • v := by
    have h3 : (conjElement s (k⁻¹ * conjElement s⁻¹ h * k) : G) ∈ H :=
      (conjElement_mem_iff s _).2 (h1 _ ((conjElement_mem_iff s⁻¹ h).2 hh))
    have h4 : h * k' = k' * conjElement s (k⁻¹ * conjElement s⁻¹ h * k) :=
      Subtype.ext (by simp [hk', mul_assoc])
    rw [← mul_smul, h4, mul_smul, (hH _).2 h3]
  have h5 : k' • k' • v = v := by
    rw [← mul_smul, hk', ← conjElement_mul]
    refine (hH _).2 ((conjElement_mem_iff s _).2 ((hH _).1 ?_))
    rw [mul_smul, hk, smul_neg, hk, neg_neg]
  by_contra hne
  have hu : v + k' • v ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_right h)
  obtain ⟨m, hm⟩ := exists_eq_smul_smul htrans (v + k' • v)
  have h6 (h : K) (hh : h • (v + k' • v) = v + k' • v) : ((m⁻¹ * h * m : K) : G) ∈ H := by
    rw [← hm, smul_comm h] at hh
    have h7 := smul_right_injective V (norm_ne_zero_iff.2 hu) hh
    rw [← hH, mul_smul, mul_smul, h7, inv_smul_smul]
  have h8 : ((m⁻¹ : K) : G) ∈ Subgroup.normalizer (H : Set G) := by
    refine (mem_normalizer_iff_forall_conj_mem hHc).2 fun h hh ↦ ?_
    have hhK : h ∈ K := hHK hh
    have := h6 ⟨h, hhK⟩ (by rw [smul_add, (hH ⟨h, hhK⟩).2 hh, h2 ⟨h, hhK⟩ hh])
    simpa using this
  have h9 : (k' : G) ∈ H := by
    refine (Subgroup.mem_normalizer_iff.1 h8 _).2 ?_
    simpa using h6 k' (by rw [smul_add, h5, add_comm])
  have h10 : k • v = v := (hH k).2 ((conjElement_mem_iff s k).1 h9)
  rw [hk] at h10
  have h11 : (2 : ℝ) • v = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, h10]
  exact hv0 ((smul_eq_zero.1 h11).resolve_left two_ne_zero)

include hnorm hv hH htrans hHK hHc in
/-- **The conjugation at `t k v` for every number `t`.** In particular it is the identity on the
line `ℝ v`. -/
theorem sphereConj_smul_smul (t : ℝ) (k : K) :
    sphereConj s v (t • k • v) = t • conjElement s k • v := by
  rcases le_total 0 t with ht | ht
  · exact sphereConj_of_nonneg s hnorm hv hH ht k
  · obtain ⟨a, ha⟩ := htrans (-v) (by rw [norm_neg, hv])
    have h1 : t • k • v = (-t) • (k * a) • v := by
      rw [mul_smul, ha, smul_neg, smul_neg, neg_smul, neg_neg]
    rw [h1, sphereConj_of_nonneg s hnorm hv hH (neg_nonneg.2 ht), conjElement_mul, mul_smul,
      conjElement_smul_eq_neg s hv hH htrans hHK hHc ha, smul_neg, smul_neg, neg_smul, neg_neg]

include hnorm hv hH htrans hHK hHc in
/-- The conjugation is homogeneous. -/
theorem sphereConj_homogeneous (c : ℝ) (w : V) :
    sphereConj s v (c • w) = c • sphereConj s v w := by
  obtain ⟨k, hk⟩ := exists_eq_smul_smul htrans w
  rw [← hk, smul_smul, sphereConj_smul_smul s hnorm hv hH htrans hHK hHc,
    sphereConj_smul_smul s hnorm hv hH htrans hHK hHc, smul_smul]

include hnorm hv hH htrans hHK hHc in
/-- If the conjugation is differentiable at the origin, it is a linear isometry. -/
theorem sphereConj_eq_linearIsometry (hd : DifferentiableAt ℝ (sphereConj s v) 0) :
    ∃ T : V →ₗᵢ[ℝ] V, ∀ w, sphereConj s v w = T w := by
  have h := hd.eq_fderiv_of_homogeneous (sphereConj_homogeneous s hnorm hv hH htrans hHK hHc)
  refine ⟨⟨(fderiv ℝ (sphereConj s v) 0 : V →ₗ[ℝ] V), fun w ↦ ?_⟩, h⟩
  exact (congrArg norm (h w)).symm.trans (norm_sphereConj s hnorm hv hH htrans w)

end Compact

end TopComb
