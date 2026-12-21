module

public import TopComb.HW.FKTSliceWeber

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 3 in the link sphere, Weber's `C₃` (W4)

Weber's Lemma 3 ([We67, §6]): a subpolyhedron `Y` of dimension `y` of a ball lies in a collapsible
subpolyhedron of dimension `≤ y + 1`. In (iv) of the proof of Lemma 5 it is applied in the link
sphere `S^{m-r-1}` of `∂N`, and (vi) asks for general position there. In `HW/FKTW12.lean` the link
sphere is `Φ.link δ`, which `Φ.ω` identifies with the boundary of the cube of radius `δ`
(`TubeFrame.bijOn_link`). Here the cone from a generic apex is projected radially onto the cube
sphere; the radial projection is projective on the cones over the facets, and its vertex
interpolation (`exists_pwProj_interp`) is an injective PL map with the same images.

* `IsCompactPolyhedron.inter_isConvexPolyhedron`: a compact polyhedron cut by a convex polyhedron.
* `cubeRad`, `cubeRad_eq_projMap`, `exists_pl_cubeRad`: the radial projection onto the cube
  sphere `sphere c R` (sup norm) and its PL interpolation.
* `exists_trace_cubeSphere`: **Lemma 3 in the cube sphere**, with general position: a compact
  polyhedron `Y ⊆ sphere c R` of dimension `≤ k` (`2k + 3 ≤ M`) lies in a collapsible compact
  polyhedron `C ⊆ sphere c R` of dimension `≤ k + 1` meeting given sets `Zⱼ` of dimension
  `≤ mⱼ` (`k + mⱼ + 3 ≤ M`) only in `Y`.
* `TubeFrame.sec`: the affine section of `Φ.ω` on the plane `{μ = 1/#ι}` of the link.
* `TubeFrame.exists_trace_link`: Weber's `C₃` with (vi): the same in `Φ.link δ`.
-/

noncomputable section

open Set Finset Module Metric

namespace TopComb.HW

/-- A compact polyhedron cut by a convex polyhedron is a compact polyhedron. -/
theorem _root_.TopComb.IsCompactPolyhedron.inter_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W P : Set E}
    (hW : IsCompactPolyhedron W)
    (hP : TauCeti.IsConvexPolyhedron P) : IsCompactPolyhedron (W ∩ P) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hW
  refine isCompactPolyhedron_iff_cells.2 ⟨(· ∩ P) '' S, hSf.image _, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨(hS C hC).1.inter hP, (hS C hC).2.inter_right hP.isClosed⟩
  · ext x
    simp only [mem_inter_iff, mem_sUnion, mem_image]
    constructor
    · rintro ⟨⟨C, hC, hx⟩, hxP⟩
      exact ⟨_, ⟨C, hC, rfl⟩, hx, hxP⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, hx, hxP⟩
      exact ⟨⟨C, hC, hx⟩, hxP⟩

/-- A point `c + α (y - c) + β (y' - c)` lies in every affine subspace containing `c, y, y'`. -/
theorem mem_of_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : AffineSubspace ℝ E} {c y y' : E} (hc : c ∈ A) (hy : y ∈ A) (hy' : y' ∈ A) (α β : ℝ) :
    c + (α • (y - c) + β • (y' - c)) ∈ A := by
  have h1 : y - c ∈ A.direction := by
    rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hy hc
  have h2 : y' - c ∈ A.direction := by
    rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hy' hc
  have h3 : α • (y - c) + β • (y' - c) ∈ A.direction :=
    A.direction.add_mem (A.direction.smul_mem α h1) (A.direction.smul_mem β h2)
  have := AffineSubspace.vadd_mem_of_mem_direction h3 hc
  rwa [vadd_eq_add, add_comm] at this

/-! ### The radial projection onto the cube sphere -/

section CubeRad

variable {M : ℕ}

/-- The sign `±1` of a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The radial projection from `c` onto the cube sphere `sphere c R` (sup norm). -/
def cubeRad (c : Fin M → ℝ) (R : ℝ) (x : Fin M → ℝ) : Fin M → ℝ :=
  c + (R / ‖x - c‖) • (x - c)

/-- The cone from `c` over the facet `{sgn b (x i - c i) = ‖x - c‖}`. -/
def cubeSector (c : Fin M → ℝ) (i : Fin M) (b : Bool) : Set (Fin M → ℝ) :=
  {x | ∀ j, |x j - c j| ≤ sgn b * (x i - c i)}

/-- The affine functional `x ↦ sgn b (x i - c i) / R`. -/
def sectorEll (c : Fin M → ℝ) (R : ℝ) (i : Fin M) (b : Bool) : (Fin M → ℝ) →ᵃ[ℝ] ℝ :=
  (sgn b / R) • ((LinearMap.proj i : (Fin M → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
    AffineMap.const ℝ (Fin M → ℝ) (c i))

theorem sectorEll_apply (c : Fin M → ℝ) (R : ℝ) (i : Fin M) (b : Bool) (x : Fin M → ℝ) :
    sectorEll c R i b x = sgn b / R * (x i - c i) := by
  simp [sectorEll]

/-- The numerator `x ↦ ℓ x • c + (x - c)` of the radial projection on a sector. -/
def sectorNum (c : Fin M → ℝ) (R : ℝ) (i : Fin M) (b : Bool) :
    (Fin M → ℝ) →ᵃ[ℝ] (Fin M → ℝ) :=
  (AffineMap.lineMap (0 : Fin M → ℝ) c).comp (sectorEll c R i b) +
    (AffineMap.id ℝ (Fin M → ℝ) - AffineMap.const ℝ (Fin M → ℝ) c)

theorem sectorNum_apply (c : Fin M → ℝ) (R : ℝ) (i : Fin M) (b : Bool) (x : Fin M → ℝ) :
    sectorNum c R i b x = sectorEll c R i b x • c + (x - c) := by
  simp [sectorNum, AffineMap.lineMap_apply_module]

theorem norm_eq_of_mem_cubeSector {c x : Fin M → ℝ} {i : Fin M} {b : Bool}
    (hx : x ∈ cubeSector c i b) : ‖x - c‖ = sgn b * (x i - c i) := by
  have hi := hx i
  have hle : sgn b * (x i - c i) ≤ |x i - c i| := by
    calc sgn b * (x i - c i) ≤ |sgn b * (x i - c i)| := le_abs_self _
      _ = |x i - c i| := by rw [abs_mul, abs_sgn, one_mul]
  have heq : |x i - c i| = sgn b * (x i - c i) := le_antisymm hi hle
  have h0 : 0 ≤ sgn b * (x i - c i) := heq ▸ abs_nonneg _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h0).2 fun j => ?_) ?_
  · rw [Pi.sub_apply, Real.norm_eq_abs]; exact hx j
  · rw [← heq]
    have := norm_le_pi_norm (x - c) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this

theorem exists_mem_cubeSector (hM : 0 < M) (c x : Fin M → ℝ) :
    ∃ i b, x ∈ cubeSector c i b := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j - c j|)
    Finset.univ_nonempty
  refine ⟨i, decide (0 ≤ x i - c i), fun j => ?_⟩
  have h := hi j (Finset.mem_univ j)
  by_cases h0 : 0 ≤ x i - c i
  · simp only [h0, decide_true, sgn, ite_true, one_mul]
    rwa [abs_of_nonneg h0] at h
  · simp only [h0, decide_false, sgn, Bool.false_eq_true, ite_false, neg_one_mul]
    rwa [abs_of_neg (not_le.1 h0)] at h

theorem isConvexPolyhedron_cubeSector (c : Fin M → ℝ) (i : Fin M) (b : Bool) :
    TauCeti.IsConvexPolyhedron (cubeSector c i b) := by
  let g : Fin M × Bool → (Fin M → ℝ) →ᴬ[ℝ] ℝ := fun p =>
    let A : (Fin M → ℝ) →ᵃ[ℝ] ℝ := sgn p.2 • ((LinearMap.proj p.1 : (Fin M → ℝ) →ₗ[ℝ] ℝ).toAffineMap
      - AffineMap.const ℝ (Fin M → ℝ) (c p.1)) - sgn b • ((LinearMap.proj i :
        (Fin M → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ (Fin M → ℝ) (c i))
    ⟨A, A.continuous_of_finiteDimensional⟩
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [cubeSector, mem_ofPred_eq, Prod.forall]
  refine forall_congr' fun j => ?_
  have hg : ∀ e : Bool, g (j, e) x = sgn e * (x j - c j) - sgn b * (x i - c i) := fun e => by
    simp [g]
  simp only [hg]
  constructor
  · intro h e
    have : sgn e * (x j - c j) ≤ |x j - c j| := by
      calc sgn e * (x j - c j) ≤ |sgn e * (x j - c j)| := le_abs_self _
        _ = |x j - c j| := by rw [abs_mul, abs_sgn, one_mul]
    linarith
  · intro h
    have h1 := h true
    have h2 := h false
    simp only [show sgn true = 1 by simp [sgn], show sgn false = -1 by simp [sgn], one_mul,
      neg_one_mul] at h1 h2
    rw [abs_le]
    constructor <;> linarith

variable {c : Fin M → ℝ} {R : ℝ}

theorem cubeRad_eq_projMap (hR : 0 < R) {x : Fin M → ℝ} {i : Fin M} {b : Bool}
    (hx : x ∈ cubeSector c i b) (hxc : x ≠ c) :
    0 < sectorEll c R i b x ∧
      cubeRad c R x = projMap (sectorNum c R i b) (sectorEll c R i b) x := by
  have hn := norm_eq_of_mem_cubeSector hx
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  have hell : sectorEll c R i b x = ‖x - c‖ / R := by
    rw [sectorEll_apply, hn]; ring
  have hellpos : 0 < sectorEll c R i b x := by rw [hell]; positivity
  refine ⟨hellpos, ?_⟩
  rw [projMap, sectorNum_apply, smul_add, smul_smul, inv_mul_cancel₀ hellpos.ne', one_smul,
    cubeRad, hell, inv_div]

theorem norm_cubeRad (hR : 0 < R) {x : Fin M → ℝ} (hxc : x ≠ c) : ‖cubeRad c R x - c‖ = R := by
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  rw [cubeRad, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hpos),
    div_mul_cancel₀ _ hpos.ne']

theorem cubeRad_of_mem_sphere (hR : 0 < R) {x : Fin M → ℝ} (hx : x ∈ sphere c R) :
    cubeRad c R x = x := by
  rw [mem_sphere_iff_norm] at hx
  rw [cubeRad, hx, div_self hR.ne', one_smul, add_sub_cancel]

/-- The point `x` lies on the ray from `c` through its radial projection. -/
theorem eq_of_cubeRad (hR : 0 < R) {x : Fin M → ℝ} (hxc : x ≠ c) :
    x = c + (‖x - c‖ / R) • (cubeRad c R x - c) := by
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  rw [cubeRad, add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm R, div_self
    (mul_ne_zero hpos.ne' hR.ne'), one_smul, add_sub_cancel]

/-- **The PL radial projection.** For a compact polyhedron `W` not containing `c` on which the
radial projection is injective, an injective PL map on `W` with the same images of `W` and of
finitely many subpolyhedra. -/
theorem exists_pl_cubeRad (hR : 0 < R) (hM : 0 < M) {W : Set (Fin M → ℝ)}
    (hW : IsCompactPolyhedron W) (hcW : c ∉ W) (hinj : InjOn (cubeRad c R) W) {ι : Type*}
    [Finite ι] {Y : ι → Set (Fin M → ℝ)} (hY : ∀ i, IsCompactPolyhedron (Y i))
    (hYW : ∀ i, Y i ⊆ W) :
    ∃ κ : (Fin M → ℝ) → Fin M → ℝ, TauCeti.IsPiecewiseAffineOn κ W ∧ InjOn κ W ∧
      κ '' W = cubeRad c R '' W ∧ ∀ i, κ '' Y i = cubeRad c R '' Y i := by
  have hne : ∀ x ∈ W, x ≠ c := fun x hx h => hcW (h ▸ hx)
  exact exists_pwProj_interp hW (J := Fin M × Bool)
    (P := fun p => W ∩ cubeSector c p.1 p.2)
    (fun p => hW.inter_isConvexPolyhedron (isConvexPolyhedron_cubeSector c p.1 p.2))
    (fun p => inter_subset_left)
    (fun x hx => by
      obtain ⟨i, b, h⟩ := exists_mem_cubeSector hM c x
      exact mem_iUnion.2 ⟨(i, b), hx, h⟩)
    (fun p => sectorNum c R p.1 p.2) (fun p => sectorEll c R p.1 p.2)
    (fun p x hx => (cubeRad_eq_projMap hR hx.2 (hne x hx.1)).1)
    (fun p x hx => (cubeRad_eq_projMap hR hx.2 (hne x hx.1)).2) hinj hY hYW

end CubeRad

/-! ### Lemma 3 in the cube sphere -/

section Lemma3

variable {M : ℕ} {c : Fin M → ℝ} {R : ℝ}

/-- A cone point on the ray from `c` through another cone point is that point, unless the apex
lies in the plane spanned by `c` and the two base points. -/
theorem ray_eq_of_coneSet (hR : 0 < R) {a y y' : Fin M → ℝ} (hy : ‖y - c‖ = R)
    (hy' : ‖y' - c‖ = R) {s s' t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t)
    (heq : s' • y' + (1 - s') • a - c = t • (s • y + (1 - s) • a - c)) :
    t = 1 ∨ ∃ α β : ℝ, a = c + (α • (y - c) + β • (y' - c)) := by
  by_cases ht1 : t = 1
  · exact .inl ht1
  right
  set κ := 1 - s' - t * (1 - s) with hκ
  have hlin : κ • (a - c) = (t * s) • (y - c) - s' • (y' - c) := by
    have : s' • (y' - c) + (1 - s') • (a - c) = t • (s • (y - c) + (1 - s) • (a - c)) := by
      rw [← sub_eq_zero] at heq ⊢
      rw [← heq]; module
    rw [hκ]
    linear_combination (norm := module) this
  by_cases hκ0 : κ = 0
  · exfalso
    rw [hκ0, zero_smul, eq_comm, sub_eq_zero] at hlin
    have hn := congrArg norm hlin
    rw [norm_smul, norm_smul, hy, hy', Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.le hs.1), abs_of_nonneg hs'.1] at hn
    have hts : t * s = s' := mul_right_cancel₀ hR.ne' hn
    apply ht1
    have : κ = 1 - t := by rw [hκ, ← hts]; ring
    linarith [this ▸ hκ0]
  · refine ⟨t * s / κ, -(s' / κ), ?_⟩
    have : a - c = (t * s / κ) • (y - c) + -(s' / κ) • (y' - c) := by
      apply smul_right_injective _ hκ0
      simp only
      rw [hlin, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hκ0,
        show κ * -(s' / κ) = -s' by field_simp, neg_smul, sub_eq_add_neg]
    rw [← this]; abel

/-- **Weber's Lemma 3 in the cube sphere, with general position.** A nonempty compact polyhedron
`Y ⊆ sphere c R` (sup norm) of dimension `≤ k`, `2k + 3 ≤ M`, lies in a collapsible compact
polyhedron `C ⊆ sphere c R` of dimension `≤ k + 1` with `C ∩ Zⱼ ⊆ Y` for finitely many sets `Zⱼ`
of dimension `≤ mⱼ`, `k + mⱼ + 3 ≤ M` (that is, `(k + 1) + mⱼ < dim (sphere c R)`). -/
theorem exists_trace_cubeSphere (hR : 0 < R) {k : ℤ} {Y : Set (Fin M → ℝ)}
    (hYp : IsCompactPolyhedron Y) (hYne : Y.Nonempty) (hYk : DimLE Y k) (hk : 2 * k + 3 ≤ M)
    (hYS : Y ⊆ sphere c R) {r : ℕ} (Z : Fin r → Set (Fin M → ℝ)) (m : Fin r → ℤ)
    (hZ : ∀ j, DimLE (Z j) (m j)) (hZk : ∀ j, k + m j + 3 ≤ M) :
    ∃ C : Set (Fin M → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ Y ⊆ C ∧ C ⊆ sphere c R ∧ ∀ j, C ∩ Z j ⊆ Y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hYne
  have hM : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    have := hYS hy₀
    rw [mem_sphere_iff_norm, Subsingleton.elim (y₀ - c) 0, norm_zero] at this
    exact hR.ne this
  obtain ⟨n, P, hYP, hP⟩ := hYk
  choose nZ Q hZQ hQ using hZ
  have hfin : finrank ℝ (Fin M → ℝ) = M := Module.finrank_fin_fun ℝ
  -- the cones from `c` over the planes
  let Pc : Fin n → AffineSubspace ℝ (Fin M → ℝ) := fun i => affineSpan ℝ (insert c (P i : Set _))
  let Qc : ∀ l, Fin (nZ l) → AffineSubspace ℝ (Fin M → ℝ) :=
    fun l j => affineSpan ℝ (insert c (Q l j : Set _))
  have hPc : ∀ i, (finrank ℝ (Pc i).direction : ℤ) ≤ k + 1 := fun i => by
    have h1 : (finrank ℝ (Pc i).direction : ℤ) ≤ finrank ℝ (P i).direction + 1 := by
      exact_mod_cast finrank_direction_affineSpan_insert_le c (P i)
    have := hP i
    omega
  have hQc : ∀ l j, (finrank ℝ (Qc l j).direction : ℤ) ≤ m l + 1 := fun l j => by
    have h1 : (finrank ℝ (Qc l j).direction : ℤ) ≤ finrank ℝ (Q l j).direction + 1 := by
      exact_mod_cast finrank_direction_affineSpan_insert_le c (Q l j)
    have := hQ l j
    omega
  have hcPc : ∀ i, c ∈ Pc i := fun i => subset_affineSpan ℝ _ (mem_insert _ _)
  have hPPc : ∀ i, P i ≤ Pc i := fun i => by
    intro x hx; exact subset_affineSpan ℝ _ (mem_insert_of_mem _ hx)
  -- the generic apex
  have h1 : ∀ᶠ a in genericFilter (Fin M → ℝ), ∀ i j, a ∉ P i ⊔ Pc j := by
    refine eventually_forall_not_mem_sup P Pc fun i j => ?_
    have := hP i; have := hPc j
    rw [hfin]; omega
  have h2 : ∀ᶠ a in genericFilter (Fin M → ℝ), ∀ l, ∀ i j, a ∉ P i ⊔ Qc l j := by
    simp only [Filter.eventually_all]
    intro l
    have h := eventually_forall_not_mem_sup P (Qc l) fun i j => by
      have := hP i; have := hQc l j; have := hZk l
      rw [hfin]; omega
    simpa only [Filter.eventually_all] using h
  obtain ⟨a, -, ha1, ha2⟩ := genericFilter.exists_mem isOpen_univ univ_nonempty (h1.and h2)
  have hinjc : IsConeInjective a Y := isConeInjective_of_not_mem_sup hYP fun i j h =>
    ha1 i j ((sup_le_sup_left (hPPc j) _) h)
  have hcol : Collapses (coneSet a Y) {a} := collapses_coneSet hYp ⟨y₀, hy₀⟩ hinjc
  have hWp : IsCompactPolyhedron (coneSet a Y) := isCompactPolyhedron_of_collapses_point hcol
  have hYW : Y ⊆ coneSet a Y := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hnormY : ∀ y ∈ Y, ‖y - c‖ = R := fun y hy => mem_sphere_iff_norm.1 (hYS hy)
  -- the apex is not in a plane through `c` and two base points
  have hgen : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ α β : ℝ, a ≠ c + (α • (y - c) + β • (y' - c)) := by
    intro y hy y' hy' α β h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hYP hy)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hYP hy')
    apply ha1 i j
    rw [h]
    exact mem_of_combo ((le_sup_right : Pc j ≤ _) (hcPc j)) ((le_sup_left : P i ≤ _) hi)
      ((le_sup_right : Pc j ≤ _) (hPPc j hj)) α β
  -- `c` is not on the cone
  have hcW : c ∉ coneSet a Y := by
    rintro ⟨y, hy, s, hs, hc⟩
    by_cases hs1 : s = 1
    · subst hs1
      have := hnormY y hy
      rw [one_smul, sub_self, zero_smul, add_zero] at hc
      rw [← hc, sub_self, norm_zero] at this
      exact hR.ne this
    · have hne : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
      apply hgen y hy y hy (-(s / (1 - s))) 0
      apply smul_right_injective _ hne
      simp only
      have : (1 - s) • (a - c) = -(s • (y - c)) := by
        rw [← sub_eq_zero]
        calc (1 - s) • (a - c) - -(s • (y - c)) = s • y + (1 - s) • a - c := by module
          _ = 0 := by rw [← hc, sub_self]
      rw [zero_smul, add_zero, smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hne, neg_smul,
        ← this]
      module
  have hneW : ∀ x ∈ coneSet a Y, x ≠ c := fun x hx h => hcW (h ▸ hx)
  -- the radial projection is injective on the cone
  have hinjR : InjOn (cubeRad c R) (coneSet a Y) := by
    rintro x ⟨y, hy, s, hs, rfl⟩ x' ⟨y', hy', s', hs', rfl⟩ hxx
    set x := s • y + (1 - s) • a
    set x' := s' • y' + (1 - s') • a
    have hx0 := hneW x ⟨y, hy, s, hs, rfl⟩
    have hx0' := hneW x' ⟨y', hy', s', hs', rfl⟩
    have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx0)
    have hpos' : 0 < ‖x' - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx0')
    have hray : x' - c = (‖x' - c‖ / ‖x - c‖) • (x - c) := by
      have h0 : (R / ‖x - c‖) • (x - c) = (R / ‖x' - c‖) • (x' - c) := by
        have := hxx; simp only [cubeRad] at this; exact add_left_cancel this
      calc x' - c = (‖x' - c‖ / R) • ((R / ‖x' - c‖) • (x' - c)) := by
            rw [smul_smul, show ‖x' - c‖ / R * (R / ‖x' - c‖) = 1 by field_simp, one_smul]
        _ = (‖x' - c‖ / ‖x - c‖) • (x - c) := by
            rw [← h0, smul_smul]; congr 1; field_simp
    rcases ray_eq_of_coneSet hR (hnormY y hy) (hnormY y' hy') hs hs' (div_pos hpos' hpos) hray
      with h | ⟨α, β, h⟩
    · rw [h, one_smul, sub_left_inj] at hray
      exact hray.symm
    · exact absurd h (hgen y hy y' hy' α β)
  obtain ⟨κ, hκpl, hκinj, hκW, hκY⟩ := exists_pl_cubeRad hR hM hWp hcW hinjR (ι := Unit)
    (fun _ => hYp) (fun _ => hYW)
  have hκY' : κ '' Y = Y := by
    rw [hκY (), Set.image_congr fun y hy => cubeRad_of_mem_sphere hR (hYS hy), Set.image_id']
  refine ⟨κ '' coneSet a Y, ⟨κ a, ?_⟩, hWp.image hκpl.isPLOn,
    DimLE.image_of_isPiecewiseAffineOn hκpl (DimLE.coneSet ⟨n, P, hYP, hP⟩ a) subset_rfl,
    fun y hy => by rw [← hκY'] at hy; exact Set.image_mono hYW hy, ?_, fun j => ?_⟩
  · have := hcol.image isCompact_singleton hκpl hκinj
    rwa [Set.image_singleton] at this
  · rw [hκW]
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_iff_norm]
    exact norm_cubeRad hR (hneW x hx)
  · rintro z ⟨hzC, hzZ⟩
    rw [hκW] at hzC
    obtain ⟨x, hx, rfl⟩ := hzC
    -- `x` lies on the ray from `c` through a point of `Z j`
    have hxray : x ∈ ⋃ l, (Qc j l : Set (Fin M → ℝ)) := by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hZQ j hzZ)
      refine mem_iUnion.2 ⟨l, ?_⟩
      have hx' := eq_of_cubeRad hR (hneW x hx)
      have hmem := mem_of_combo (A := Qc j l) (subset_affineSpan ℝ _ (mem_insert _ _))
        (subset_affineSpan ℝ _ (mem_insert_of_mem _ hl)) (subset_affineSpan ℝ _
          (mem_insert _ _)) (‖x - c‖ / R) 0
      rw [sub_self, smul_zero, add_zero, ← hx'] at hmem
      exact hmem
    have hxY := coneSet_inter_subset hYP (fun _ h => h) (ha2 j) ⟨hx, hxray⟩
    rw [cubeRad_of_mem_sphere hR (hYS hxY)]
    exact hxY

end Lemma3

/-! ### Weber's `C₃` in the link sphere -/

section Link

variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ι → Fin d → ℝ} {m : ℕ}

namespace TubeFrame

variable (Φ : TubeFrame a m)

/-- A point of the plane `{μ = 1/#ι}` with transversal coordinates `w`. -/
def secFun (w : Fin m → ℝ) : Fin d → ℝ := Classical.choose (Φ.exists_of w)

theorem μ_secFun (w : Fin m → ℝ) (i : ι) : Φ.μ i (Φ.secFun w) = (Fintype.card ι : ℝ)⁻¹ :=
  (Classical.choose_spec (Φ.exists_of w)).1 i

theorem ω_secFun (w : Fin m → ℝ) : Φ.ω (Φ.secFun w) = w :=
  (Classical.choose_spec (Φ.exists_of w)).2

theorem secFun_add_sub (v w : Fin m → ℝ) :
    Φ.secFun (v + w) = Φ.secFun v + (Φ.secFun w - Φ.secFun 0) := by
  refine Φ.eq_of_coords _ _ (fun i => ?_) ?_
  · rw [affineMap_add_sub, Φ.μ_secFun, Φ.μ_secFun, Φ.μ_secFun, Φ.μ_secFun]; ring
  · rw [affineMap_add_sub, Φ.ω_secFun, Φ.ω_secFun, Φ.ω_secFun, Φ.ω_secFun]; abel

theorem secFun_smul (t : ℝ) (w : Fin m → ℝ) :
    Φ.secFun (t • w) = Φ.secFun 0 + t • (Φ.secFun w - Φ.secFun 0) := by
  have hL : Φ.secFun 0 + t • (Φ.secFun w - Φ.secFun 0) =
      AffineMap.lineMap (Φ.secFun 0) (Φ.secFun w) t := by
    rw [AffineMap.lineMap_apply_module']; abel
  rw [hL]
  refine Φ.eq_of_coords _ _ (fun i => ?_) ?_
  · rw [Φ.μ_secFun, AffineMap.apply_lineMap, Φ.μ_secFun, Φ.μ_secFun,
      AffineMap.lineMap_same_apply]
  · rw [Φ.ω_secFun, AffineMap.apply_lineMap, Φ.ω_secFun, Φ.ω_secFun,
      AffineMap.lineMap_apply_module', sub_zero, add_zero]

/-- The affine section of `Φ.ω` on the plane `{μ = 1/#ι}`. -/
def sec : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun := Φ.secFun
  linear :=
    { toFun := fun v => Φ.secFun v - Φ.secFun 0
      map_add' := fun v w => by rw [Φ.secFun_add_sub]; abel
      map_smul' := fun t v => by rw [Φ.secFun_smul, RingHom.id_apply]; abel }
  map_vadd' := fun p v => by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_comm v p, Φ.secFun_add_sub]; abel

theorem sec_apply (w : Fin m → ℝ) : Φ.sec w = Φ.secFun w := rfl

theorem ω_sec (w : Fin m → ℝ) : Φ.ω (Φ.sec w) = w := Φ.ω_secFun w

theorem μ_sec (w : Fin m → ℝ) (i : ι) : Φ.μ i (Φ.sec w) = (Fintype.card ι : ℝ)⁻¹ :=
  Φ.μ_secFun w i

theorem sec_injective : Function.Injective Φ.sec := fun v w h => by
  rw [← Φ.ω_sec v, ← Φ.ω_sec w, h]

theorem sec_ω_of_mem_link {δ : ℝ} {y : Fin d → ℝ} (hy : y ∈ Φ.link δ) : Φ.sec (Φ.ω y) = y :=
  Φ.eq_of_coords _ _ (fun i => by rw [Φ.μ_sec, hy.1 i]) (Φ.ω_sec _)

theorem sec_mem_link {δ : ℝ} {w : Fin m → ℝ} (hw : w ∈ sphere (0 : Fin m → ℝ) δ) :
    Φ.sec w ∈ Φ.link δ :=
  ⟨Φ.μ_sec w, by rw [Φ.ω_sec]; exact mem_sphere_zero_iff_norm.1 hw⟩

/-- **Weber's `C₃` with (vi)** ([We67, §6], (iv) and (vi) of the proof of Lemma 5). In the link
sphere `S = Φ.link δ` of Weber's neighbourhood (an `(m-1)`-sphere), a nonempty compact
polyhedron `Y ⊆ S` of dimension `≤ k`, `2k + 3 ≤ m`, lies in a collapsible compact polyhedron
`C ⊆ S` of dimension `≤ k + 1` that meets given sets `Zⱼ` of dimension `≤ mⱼ`,
`k + mⱼ + 3 ≤ m`, only in `Y`. -/
theorem exists_trace_link {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {Y : Set (Fin d → ℝ)}
    (hYp : IsCompactPolyhedron Y) (hYne : Y.Nonempty) (hYk : DimLE Y k) (hk : 2 * k + 3 ≤ m)
    (hYS : Y ⊆ Φ.link δ) {r : ℕ} (Z : Fin r → Set (Fin d → ℝ)) (mZ : Fin r → ℤ)
    (hZ : ∀ j, DimLE (Z j) (mZ j)) (hZk : ∀ j, k + mZ j + 3 ≤ m) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ Y ⊆ C ∧ C ⊆ Φ.link δ ∧ ∀ j, C ∩ Z j ⊆ Y := by
  have hωS : Φ.ω '' Y ⊆ sphere 0 δ := by
    rintro _ ⟨y, hy, rfl⟩; exact mem_sphere_zero_iff_norm.2 (hYS hy).2
  obtain ⟨C', ⟨z, hcol⟩, hCp, hCk, hYC, hCS, hCZ⟩ := exists_trace_cubeSphere hδ
    (hYp.image (isPiecewiseAffineOn_affineMap Φ.ω _).isPLOn) (hYne.image _) (hYk.image Φ.ω) hk
    hωS (fun j => Φ.ω '' (Z j ∩ Φ.link δ)) mZ
    (fun j => ((hZ j).mono inter_subset_left le_rfl).image Φ.ω) hZk
  have hsecC : Φ.sec '' C' ⊆ Φ.link δ := by
    rintro _ ⟨w, hw, rfl⟩; exact Φ.sec_mem_link (hCS hw)
  refine ⟨Φ.sec '' C', ⟨Φ.sec z, ?_⟩, hCp.image (isPiecewiseAffineOn_affineMap Φ.sec _).isPLOn,
    hCk.image Φ.sec, fun y hy => ⟨Φ.ω y, hYC ⟨y, hy, rfl⟩, Φ.sec_ω_of_mem_link (hYS hy)⟩, hsecC,
    fun j => ?_⟩
  · have := hcol.image isCompact_singleton (isPiecewiseAffineOn_affineMap Φ.sec _)
      Φ.sec_injective.injOn
    rwa [Set.image_singleton] at this
  · rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
    have hzS := hsecC ⟨w, hw, rfl⟩
    obtain ⟨y, hy, hyw⟩ := hCZ j ⟨hw, ⟨_, ⟨hz, hzS⟩, Φ.ω_sec w⟩⟩
    rw [← hyw, Φ.sec_ω_of_mem_link (hYS hy)]
    exact hy

end TubeFrame

end Link

end TopComb.HW
