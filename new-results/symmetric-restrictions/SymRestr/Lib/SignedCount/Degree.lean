module

public import SymRestr.Lib.SignedCount.Normalize
public import PaperLib.Analysis.BrouwerDegree.Basic

/-!
# The signed number of zero orbits as a Brouwer degree

Let `F` be an equivariant map on the product `S` of the unit spheres of `(ℂⁿ)ᴶ`, differentiable at
the points of `S`, and let `ν` be the normalization `SymRestr.normalize`. For `a ∈ (ℂⁿ)ᴶ` let
`G(z) = (F (ν z), (⟨a_j, z_j⟩ - 1)_j)` on the set where no `z_j` vanishes. If `⟨a_j, z_j⟩ ≠ 0` for
all zeros `z ∈ S` of `F` and all `j`, then the zeros of `G` correspond to the torus orbits of zeros
of `F`.

* `SymRestr.exists_isZeroTransversal`: if all zeros are nondegenerate, there are finitely many
  orbits of zeros;
* `SymRestr.brouwerDegree_augmented`: the Brouwer degree of `G` is the sum of the signs of the zero
  orbits;
* `SymRestr.brouwerDegree_augmented_eq_of_homotopy`: homotopy invariance.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set TauCeti
open scoped InnerProductSpace

namespace SymRestr

variable {J ι : Type*} {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- The map `z ↦ (F (z / |z|), (⟨a_j, z_j⟩ - 1)_j)`. -/
def augmented (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ) (a : J → EuclideanSpace ℂ (Fin n))
    (z : J → EuclideanSpace ℂ (Fin n)) : (ι → ℂ) × (J → ℂ) :=
  (F (normalize z), fun j ↦ ⟪a j, z j⟫_ℂ - 1)

theorem augmented_eq_zero_iff {F : (J → 𝔼 n) → ι → ℂ} {a z : J → 𝔼 n} :
    augmented F a z = 0 ↔ F (normalize z) = 0 ∧ ∀ j, ⟪a j, z j⟫_ℂ = 1 := by
  rw [augmented, Prod.mk_eq_zero, funext_iff (g := (0 : J → ℂ))]
  simp only [Pi.zero_apply, sub_eq_zero]

/-- The set of all `z ∈ (ℂⁿ)ᴶ` with `r < |z_j| < R` for all `j`. -/
def shell (J : Type*) (n : ℕ) (r R : ℝ) : Set (J → EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ j, r < ‖z j‖ ∧ ‖z j‖ < R}

theorem eq_norm_smul_normalize {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) :
    z = (fun j ↦ (‖z j‖ : ℂ)) • normalize z := funext fun j ↦ by
  rw [Pi.smul_apply', normalize, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (hz j)), Complex.ofReal_one, one_smul]

theorem smul_mem_unitSpheres (t : J → Circle) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) :
    t • z ∈ unitSpheres J n := fun j ↦ by
  rw [Pi.smul_apply', Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, hz j]

theorem continuous_inner_apply (a : J → 𝔼 n) (j : J) :
    Continuous fun y : J → 𝔼 n ↦ ⟪a j, y j⟫_ℂ :=
  (innerSL ℂ (a j)).continuous.comp (continuous_apply j)

theorem continuous_norm_apply (j : J) : Continuous fun y : J → 𝔼 n ↦ ‖y j‖ :=
  continuous_norm.comp (continuous_apply j)

theorem isCompact_unitSpheres : IsCompact (unitSpheres J n) := by
  have h : unitSpheres J n = Set.univ.pi fun _ ↦ Metric.sphere (0 : 𝔼 n) 1 := by
    ext z; simp [unitSpheres, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere _ _

theorem IsTorusEquivariant.smul_eq_zero [Fintype J] {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ}
    (hF : IsTorusEquivariant w F) (t : J → Circle) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n)
    (h0 : F z = 0) : F (t • z) = 0 :=
  funext fun l ↦ by rw [hF t z hz l, h0]; exact mul_zero _

theorem isCompact_zeros {F : (J → 𝔼 n) → ι → ℂ} (hF : ContinuousOn F (unitSpheres J n)) :
    IsCompact {z | z ∈ unitSpheres J n ∧ F z = 0} :=
  isCompact_unitSpheres.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed isCompact_unitSpheres.isClosed isClosed_singleton)
      fun _ h ↦ h.1

variable [Fintype J]

theorem isOpen_shell (r R : ℝ) : IsOpen (shell J n r R) := by
  have h : shell J n r R = ⋂ j, {z | r < ‖z j‖ ∧ ‖z j‖ < R} := by ext z; simp [shell]
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦ (isOpen_lt continuous_const (continuous_norm_apply j)).inter
    (isOpen_lt (continuous_norm_apply j) continuous_const)

omit [Fintype J] in
theorem closure_shell_subset (r R : ℝ) :
    closure (shell J n r R) ⊆ {z | ∀ j, r ≤ ‖z j‖ ∧ ‖z j‖ ≤ R} := by
  refine closure_minimal (fun z hz j ↦ ⟨(hz j).1.le, (hz j).2.le⟩) ?_
  have h : {z : J → 𝔼 n | ∀ j, r ≤ ‖z j‖ ∧ ‖z j‖ ≤ R} = ⋂ j, {z | r ≤ ‖z j‖ ∧ ‖z j‖ ≤ R} := by
    ext z; simp
  rw [h]
  exact isClosed_iInter fun j ↦ (isClosed_le continuous_const (continuous_norm_apply j)).inter
    (isClosed_le (continuous_norm_apply j) continuous_const)

theorem isBounded_shell (r R : ℝ) : Bornology.IsBounded (shell J n r R) := by
  refine (Metric.isBounded_closedBall (x := (0 : J → 𝔼 n)) (r := max R 0)).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  exact fun j ↦ (hz j).2.le.trans (le_max_left _ _)

omit [Fintype J] in
theorem ne_zero_of_mem_closure_shell {r R : ℝ} (hr : 0 < r) {z : J → 𝔼 n}
    (hz : z ∈ closure (shell J n r R)) (j : J) : z j ≠ 0 :=
  norm_pos_iff.1 (hr.trans_le (closure_shell_subset r R hz j).1)

variable [Fintype ι] {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ}

theorem hasFDerivAt_augmented {a z : J → 𝔼 n} {A : (J → 𝔼 n) →L[ℝ] (ι → ℂ)}
    (hA : HasFDerivAt (F ∘ normalize) A z) :
    HasFDerivAt (augmented F a) (LinearMap.toContinuousLinearMap
      (A.toLinearMap.prod ((radialMap a).restrictScalars ℝ))) z :=
  HasFDerivAt.prodMk hA ((((radialMap a).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt
    (x := z)).sub_const _)

/-- A zero is isolated modulo the torus. -/
theorem eventually_exists_smul_eq (hdim : finrank ℂ (J → 𝔼 n) = finrank ℂ ((ι → ℂ) × (J → ℂ)))
    (hF : IsTorusEquivariant w F) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n)
    (hd : DifferentiableAt ℝ F z) (h0 : IsNondegenerateZero F z) :
    ∀ᶠ y in 𝓝 z, y ∈ unitSpheres J n → F y = 0 → ∃ t : J → Circle, t • z = y := by
  have hz1 (j : J) : ⟪z j, z j⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hz j]
  obtain ⟨A, hA, hs⟩ := exists_hasFDerivAt_normalize hF hz h0.1 hd (c := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (a := z) fun j ↦ by rw [hz1]; exact one_ne_zero
  have h1 : (fun _ : J ↦ (1 : ℂ)) • z = z := funext fun j ↦ one_smul ℂ _
  rw [h1] at hA
  have hB := (orientSign_ne_zero_iff hdim).1 (hs.trans_ne ((orientSign_ne_zero_iff hdim).2 h0.2))
  let B : (J → 𝔼 n) ≃L[ℝ] (ι → ℂ) × (J → ℂ) :=
    (LinearEquiv.ofBijective _ hB).toContinuousLinearEquiv
  have h2 := (hasFDerivAt_augmented (a := z) hA).eventually_ne (c := 0) ⟨_, B.antilipschitzWith⟩
  rw [eventually_nhdsWithin_iff] at h2
  -- the point of the complex orbit of `y` with `⟨z_j, y_j⟩ = 1`
  let ρ : (J → 𝔼 n) → J → 𝔼 n := fun y ↦ (fun j ↦ (⟪z j, y j⟫_ℂ)⁻¹) • y
  have hρz : ρ z = z := funext fun j ↦ by
    change (⟪z j, z j⟫_ℂ)⁻¹ • z j = z j
    rw [hz1, inv_one, one_smul]
  have hin (j : J) : ContinuousAt (fun y : J → 𝔼 n ↦ ⟪z j, y j⟫_ℂ) z :=
    (continuous_inner_apply z j).continuousAt
  have hρ : ContinuousAt ρ z := continuousAt_pi.2 fun j ↦
    ((hin j).inv₀ (by rw [hz1]; exact one_ne_zero)).smul (continuous_apply j).continuousAt
  have h3 : ∀ᶠ y : J → 𝔼 n in 𝓝 z, ∀ j, ⟪z j, y j⟫_ℂ ≠ 0 := eventually_all.2 fun j ↦
    (hin j).eventually_ne (by rw [hz1]; exact one_ne_zero)
  have h2' : ∀ᶠ y in 𝓝 (ρ z), y ∈ ({z}ᶜ : Set (J → 𝔼 n)) → augmented F z y ≠ 0 := by
    rw [hρz]; exact h2
  filter_upwards [hρ.eventually h2', h3] with y hy hy0 hyS hFy
  have hc (j : J) : (⟪z j, y j⟫_ℂ)⁻¹ ≠ 0 := inv_ne_zero (hy0 j)
  have h4 : ρ y = z := by
    by_contra h
    refine hy h (augmented_eq_zero_iff.2 ⟨?_, fun j ↦ ?_⟩)
    · exact (hF.normalize_smul_eq_zero hc (ne_zero_of_mem_unitSpheres hyS)).2
        (by rwa [normalize_eq_self hyS])
    · change ⟪z j, (⟪z j, y j⟫_ℂ)⁻¹ • y j⟫_ℂ = 1
      rw [inner_smul_right, inv_mul_cancel₀ (hy0 j)]
  have h5 := normalize_smul hc y
  rw [show (fun j ↦ (⟪z j, y j⟫_ℂ)⁻¹) • y = z from h4, normalize_eq_self hz,
    normalize_eq_self hyS] at h5
  have h6 (s : J → Circle) (x : J → 𝔼 n) (hs : x = s • y) : s⁻¹ • x = y := by
    rw [hs, inv_smul_smul]
  exact ⟨_, h6 _ z h5⟩

omit [Fintype J] [Fintype ι] in
theorem continuousOn_unitSpheres (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z) :
    ContinuousOn F (unitSpheres J n) :=
  fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt

/-- **Finitely many zero orbits.** If all zeros of `F` in the product of the unit spheres are
nondegenerate, there is a finite set with exactly one point of every torus orbit of zeros. -/
theorem exists_isZeroTransversal (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1)) (hF : IsTorusEquivariant w F)
    (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0 : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z) :
    ∃ R, IsZeroTransversal F R := by
  classical
  let Z := {z | z ∈ unitSpheres J n ∧ F z = 0}
  obtain ⟨T, hT⟩ := (isCompact_zeros (continuousOn_unitSpheres hd)).elim_nhds_subcover'
    (U := fun z _ ↦ {y | y ∈ unitSpheres J n → F y = 0 → ∃ t : J → Circle, t • z = y})
    fun z hz ↦ eventually_exists_smul_eq (finrank_source hn hcard) hF hz.1 (hd z hz.1)
      (h0 z hz.1 hz.2)
  -- choose a point in every orbit
  let S := MulAction.orbitRel (J → Circle) (J → 𝔼 n)
  let σ : (J → 𝔼 n) → J → 𝔼 n := fun z ↦ (Quotient.mk S z).out
  have hσ (z : J → 𝔼 n) : ∃ t : J → Circle, t • z = σ z :=
    Quotient.exact (s := S) (Quotient.out_eq (Quotient.mk S z))
  have hσt (t : J → Circle) (z : J → 𝔼 n) : σ (t • z) = σ z :=
    congrArg Quotient.out (Quotient.sound (s := S) ⟨t, rfl⟩)
  refine ⟨T.image fun z ↦ σ z.1, ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz hz0 ↦ ?_,
    fun z hz t htz ↦ ?_⟩⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t, ht⟩ := hσ y.1
    exact ht ▸ smul_mem_unitSpheres t y.2.1
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t, ht⟩ := hσ y.1
    exact ht ▸ hF.smul_eq_zero t y.2.1 y.2.2
  · have h1 := @hT z ⟨hz, hz0⟩
    simp only [mem_iUnion] at h1
    obtain ⟨y, hy, hzy⟩ := h1
    obtain ⟨t, rfl⟩ := hzy hz hz0
    obtain ⟨u, hu⟩ := hσ (t • y.1)
    exact ⟨u, Finset.mem_image.2 ⟨y, hy, by rw [hu, hσt]⟩⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y', -, hy'⟩ := Finset.mem_image.1 htz
    obtain ⟨u, hu⟩ := hσ y.1
    obtain ⟨u', hu'⟩ := hσ y'.1
    have h1 : σ (σ y) = σ y := by
      rw [← hu, hσt, hu]
    have h2 : σ (σ y') = σ y' := by
      rw [← hu', hσt, hu']
    have h3 : σ y' = t • σ y := hy'
    change t • σ y = σ y
    rw [← h3, ← h2, h3, hσt, h1]

/-! ### The degree -/

omit [Fintype J] [Fintype ι] in
/-- The zeros of the augmented map are the points `z_j / ⟨a_j, z_j⟩` for the zeros `z` of `F` in a
transversal. -/
theorem exists_eq_smul_of_augmented {R : Finset (J → 𝔼 n)} (hR : IsZeroTransversal F R)
    {a x : J → 𝔼 n} (hx : ∀ j, x j ≠ 0) (h : augmented F a x = 0) :
    ∃ z ∈ R, (∀ j, ⟪a j, z j⟫_ℂ ≠ 0) ∧ (fun j ↦ (⟪a j, z j⟫_ℂ)⁻¹) • z = x := by
  obtain ⟨h1, h2⟩ := augmented_eq_zero_iff.1 h
  obtain ⟨t, ht⟩ := hR.exists_smul_mem _ (normalize_mem hx) h1
  have h3 (j : J) : ⟪a j, (t • normalize x) j⟫_ℂ = t j * ((‖x j‖⁻¹ : ℝ) : ℂ) := by
    rw [Pi.smul_apply', Circle.smul_def, normalize, inner_smul_right, inner_smul_right, h2, mul_one]
  have h4 (j : J) : (t j : ℂ) * ((‖x j‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _)
      (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hx j))))
  refine ⟨_, ht, fun j ↦ (h3 j).trans_ne (h4 j), funext fun j ↦ ?_⟩
  change (⟪a j, (t • normalize x) j⟫_ℂ)⁻¹ • (t j : ℂ) • ((‖x j‖⁻¹ : ℝ) : ℂ) • x j = x j
  rw [h3, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (h4 j), one_smul]

/-- The Brouwer degree of the augmented map is the sum of the signs of the zero orbits. Here `Λ` is
any complex linear isomorphism `ℂ^ι × ℂᴶ → (ℂⁿ)ᴶ`. -/
theorem brouwerDegree_augmented (Λ : ((ι → ℂ) × (J → ℂ)) ≃ₗ[ℂ] (J → 𝔼 n))
    (hF : IsTorusEquivariant w F)
    (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0 : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z)
    {R : Finset (J → 𝔼 n)} (hR : IsZeroTransversal F R) {a : J → 𝔼 n}
    (ha : ∀ z ∈ unitSpheres J n, F z = 0 → ∀ j, ⟪a j, z j⟫_ℂ ≠ 0) {r r' : ℝ} (hr : 0 < r)
    (hz : ∀ x : J → 𝔼 n, (∀ j, x j ≠ 0) → augmented F a x = 0 → x ∈ shell J n r r') :
    brouwerDegree (Λ ∘ augmented F a) (shell J n r r') 0 = ∑ z ∈ R, zeroSign F z := by
  classical
  have hdim := Λ.finrank_eq.symm
  let Λ' : ((ι → ℂ) × (J → ℂ)) →L[ℝ] (J → 𝔼 n) :=
    ((Λ : _ →ₗ[ℂ] _).restrictScalars ℝ).toContinuousLinearMap
  have hΛ0 (y) : Λ y = 0 ↔ y = 0 := Λ.map_eq_zero_iff
  let c : (J → 𝔼 n) → J → ℂ := fun z j ↦ (⟪a j, z j⟫_ℂ)⁻¹
  have hc {z : J → 𝔼 n} (hz : z ∈ R) (j : J) : c z j ≠ 0 :=
    inv_ne_zero (ha z (hR.mem_unitSpheres z hz) (hR.apply_eq_zero z hz) j)
  have hcz {z : J → 𝔼 n} (hz : z ∈ R) (j : J) : (c z • z) j ≠ 0 :=
    smul_ne_zero (hc hz j) (ne_zero_of_mem_unitSpheres (hR.mem_unitSpheres z hz) j)
  have hzero {z : J → 𝔼 n} (hz : z ∈ R) : augmented F a (c z • z) = 0 := by
    have hzS := hR.mem_unitSpheres z hz
    refine augmented_eq_zero_iff.2 ⟨?_, fun j ↦ ?_⟩
    · refine (hF.normalize_smul_eq_zero (hc hz) (ne_zero_of_mem_unitSpheres hzS)).2 ?_
      rw [normalize_eq_self hzS]
      exact hR.apply_eq_zero z hz
    · rw [Pi.smul_apply', inner_smul_right]
      exact inv_mul_cancel₀ (ha z hzS (hR.apply_eq_zero z hz) j)
  have hder {z : J → 𝔼 n} (hz : z ∈ R) : ∃ B : (J → 𝔼 n) →L[ℝ] (J → 𝔼 n),
      HasFDerivAt (Λ ∘ augmented F a) B (c z • z) ∧ (SignType.sign B.det : ℤ) = zeroSign F z := by
    have hzS := hR.mem_unitSpheres z hz
    have hz0 := hR.apply_eq_zero z hz
    obtain ⟨A, hA, hs⟩ := exists_hasFDerivAt_normalize hF hzS hz0 (hd z hzS) (hc hz)
      (ha z hzS hz0)
    refine ⟨_, Λ'.hasFDerivAt.comp _ (hasFDerivAt_augmented (a := a) hA), ?_⟩
    rw [← hs, orientSign_eq Λ]
    rfl
  let f' : (J → 𝔼 n) → (J → 𝔼 n) →L[ℝ] (J → 𝔼 n) := fderiv ℝ (Λ ∘ augmented F a)
  have hf' {z : J → 𝔼 n} (hz : z ∈ R) : HasFDerivAt (Λ ∘ augmented F a) (f' (c z • z)) (c z • z) ∧
      (SignType.sign (f' (c z • z)).det : ℤ) = zeroSign F z := by
    obtain ⟨B, hB, hs⟩ := hder hz
    have h : f' (c z • z) = B := hB.fderiv
    rw [h]
    exact ⟨hB, hs⟩
  have hcont : ContinuousOn (Λ ∘ augmented F a) (closure (shell J n r r')) := by
    refine Λ'.continuous.comp_continuousOn fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    have hx0 := ne_zero_of_mem_closure_shell hr hx
    refine ContinuousAt.prodMk ?_ (continuous_pi fun j ↦
      (continuous_inner_apply a j).sub continuous_const).continuousAt
    exact (hd _ (normalize_mem hx0)).continuousAt.comp (differentiableAt_normalize hx0).continuousAt
  have hfr : (0 : J → 𝔼 n) ∉ (Λ ∘ augmented F a) '' frontier (shell J n r r') := by
    rintro ⟨x, hx, h⟩
    rw [(isOpen_shell r r').frontier_eq] at hx
    exact hx.2 (hz x (ne_zero_of_mem_closure_shell hr hx.1) ((hΛ0 _).1 h))
  have hx {x : J → 𝔼 n} (hx : x ∈ shell J n r r') (h : (Λ ∘ augmented F a) x = 0) :
      ∃ z ∈ R, c z • z = x := by
    obtain ⟨z, h1, -, h2⟩ := exists_eq_smul_of_augmented hR
      (ne_zero_of_mem_closure_shell hr (subset_closure hx)) ((hΛ0 _).1 h)
    exact ⟨z, h1, h2⟩
  rw [brouwerDegree_eq_sum_sign_det (f' := f') (isOpen_shell r r') (isBounded_shell r r') hcont hfr
    (fun x hxs h ↦ ?_) fun x hxs h ↦ ?_]
  · refine (Finset.sum_nbij (fun z ↦ c z • z) (fun z hzR ↦ ?_) (fun z hzR z' hzR' h ↦ ?_)
      (fun x hxs ↦ ?_) fun z hzR ↦ (hf' hzR).2.symm).symm
    · rw [Finite.mem_toFinset]
      exact ⟨hz _ (hcz hzR) (hzero hzR), (hΛ0 _).2 (hzero hzR)⟩
    · have h1 := congrArg normalize (show c z • z = c z' • z' from h)
      rw [normalize_smul (hc hzR), normalize_smul (hc hzR'),
        normalize_eq_self (hR.mem_unitSpheres z hzR),
        normalize_eq_self (hR.mem_unitSpheres z' hzR')] at h1
      have h2 : ((fun j ↦ phase (c z' j) (hc hzR' j))⁻¹ * fun j ↦ phase (c z j) (hc hzR j)) • z =
          z' := by
        rw [mul_smul, h1, inv_smul_smul]
      rw [← h2]
      exact (hR.smul_eq_self z hzR _ (h2.symm ▸ hzR')).symm
    · rw [Finset.mem_coe, Finite.mem_toFinset] at hxs
      exact hx hxs.1 hxs.2
  · obtain ⟨z, hzR, rfl⟩ := hx hxs h
    exact (hf' hzR).1
  · obtain ⟨z, hzR, rfl⟩ := hx hxs h
    intro h1
    have h2 := (hf' hzR).2
    rw [h1, sign_zero] at h2
    exact (orientSign_ne_zero_iff hdim).2
      (h0 z (hR.mem_unitSpheres z hzR) (hR.apply_eq_zero z hzR)).2 h2.symm

/-- **Homotopy invariance.** Let `F_t`, `t ∈ [0, 1]`, be a continuous family of maps on the product
`S` of the unit spheres, equivariant at every time, and let `a ∈ (ℂⁿ)ᴶ` be such that
`⟨a_j, z_j⟩ ≠ 0` for all zeros `z ∈ S` of all `F_t` and all `j`. Then there is a set `r < |z_j| < R`
that contains the zeros of the augmented maps for all `t`, and their degrees on this set for
`t = 0` and `t = 1` agree. -/
theorem brouwerDegree_augmented_eq_of_homotopy (Λ : ((ι → ℂ) × (J → ℂ)) ≃ₗ[ℂ] (J → 𝔼 n))
    {H : ℝ → (J → 𝔼 n) → ι → ℂ}
    (hH : ContinuousOn (fun p : ℝ × (J → 𝔼 n) ↦ H p.1 p.2) (Icc 0 1 ×ˢ unitSpheres J n))
    {a : J → 𝔼 n}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSpheres J n, H t z = 0 → ∀ j, ⟪a j, z j⟫_ℂ ≠ 0) :
    ∃ r r' : ℝ, 0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : J → 𝔼 n, (∀ j, x j ≠ 0) → augmented (H t) a x = 0 →
        x ∈ shell J n r r') ∧
      brouwerDegree (Λ ∘ augmented (H 0) a) (shell J n r r') 0 =
        brouwerDegree (Λ ∘ augmented (H 1) a) (shell J n r r') 0 := by
  -- the compact set of all zeros, on which `⟨a_j, z_j⟩` is bounded below
  let C := (Icc (0 : ℝ) 1 ×ˢ unitSpheres J n) ∩ (fun p : ℝ × (J → 𝔼 n) ↦ H p.1 p.2) ⁻¹' {0}
  have hCc : IsCompact C := (isCompact_Icc.prod isCompact_unitSpheres).of_isClosed_subset
    (hH.preimage_isClosed_of_isClosed (isClosed_Icc.prod isCompact_unitSpheres.isClosed)
      isClosed_singleton) inter_subset_left
  have hbound (j : J) : ∃ δ > 0, ∀ p ∈ C, δ ≤ ‖⟪a j, p.2 j⟫_ℂ‖ := by
    rcases C.eq_empty_or_nonempty with hC | hC
    · exact ⟨1, one_pos, by simp [hC]⟩
    · obtain ⟨p, hp, h⟩ := hCc.exists_isMinOn hC
        (f := fun p : ℝ × (J → 𝔼 n) ↦ ‖⟪a j, p.2 j⟫_ℂ‖)
        ((continuous_inner_apply a j).comp continuous_snd).norm.continuousOn
      exact ⟨_, norm_pos_iff.2 (ha p.1 hp.1.1 p.2 hp.1.2 hp.2 j), fun q hq ↦ h hq⟩
  choose δ hδ hδC using hbound
  let M := 1 + ∑ j, ‖a j‖
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have haM (j : J) : ‖a j‖ < M := by
    have := Finset.single_le_sum (f := fun j ↦ ‖a j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    simp only [M]
    linarith
  let r' := 1 + ∑ j, (δ j)⁻¹
  have hr' (j : J) : (δ j)⁻¹ < r' := by
    have := Finset.single_le_sum (f := fun j ↦ (δ j)⁻¹) (fun j _ ↦ (inv_pos.2 (hδ j)).le)
      (Finset.mem_univ j)
    simp only [r']
    linarith
  have hshell : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : J → 𝔼 n, (∀ j, x j ≠ 0) → augmented (H t) a x = 0 →
      x ∈ shell J n M⁻¹ r' := by
    intro t ht x hx h j
    obtain ⟨h1, h2⟩ := augmented_eq_zero_iff.1 h
    have hxj := norm_pos_iff.2 (hx j)
    have h3 : ‖⟪a j, normalize x j⟫_ℂ‖ = ‖x j‖⁻¹ := by
      rw [normalize, inner_smul_right, h2, mul_one, Complex.norm_real, norm_inv, norm_norm]
    have h4 : δ j ≤ ‖x j‖⁻¹ := h3 ▸ hδC j (t, normalize x) ⟨⟨ht, normalize_mem hx⟩, h1⟩
    have h5 : ‖x j‖⁻¹ ≤ ‖a j‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (a j) (normalize x j)
      rwa [h3, normalize_mem hx j, mul_one] at this
    refine ⟨inv_lt_of_inv_lt₀ hxj (h5.trans_lt (haM j)), lt_of_le_of_lt ?_ (hr' j)⟩
    exact (le_inv_comm₀ (hδ j) hxj).1 h4
  refine ⟨M⁻¹, r', inv_pos.2 hM, hshell, ?_⟩
  refine brouwerDegree_eq_of_homotopyOn
    (H := fun p : ℝ × (J → 𝔼 n) ↦ Λ (augmented (H p.1) a p.2)) (isOpen_shell _ _)
    (isBounded_shell _ _) ?_ fun t ht x hx h ↦ ?_
  · have hΛ : Continuous Λ :=
      (Λ : ((ι → ℂ) × (J → ℂ)) →ₗ[ℂ] (J → 𝔼 n)).continuous_of_finiteDimensional
    refine hΛ.comp_continuousOn (ContinuousOn.prodMk ?_ ((continuous_pi fun j ↦
      (continuous_inner_apply a j).sub continuous_const).comp continuous_snd).continuousOn)
    refine hH.comp (f := fun p : ℝ × (J → 𝔼 n) ↦ (p.1, normalize p.2)) ?_ fun p hp ↦
      ⟨hp.1, normalize_mem (ne_zero_of_mem_closure_shell (inv_pos.2 hM) hp.2)⟩
    refine continuousOn_fst.prodMk fun p hp ↦ ContinuousAt.continuousWithinAt ?_
    exact (differentiableAt_normalize
      (ne_zero_of_mem_closure_shell (inv_pos.2 hM) hp.2)).continuousAt.comp continuousAt_snd
  · rw [(isOpen_shell _ _).frontier_eq] at hx
    exact hx.2 (hshell t ht x (ne_zero_of_mem_closure_shell (inv_pos.2 hM) hx.1)
      (Λ.map_eq_zero_iff.1 h))

end SymRestr
