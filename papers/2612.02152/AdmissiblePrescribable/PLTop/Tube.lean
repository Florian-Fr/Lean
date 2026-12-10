module

public import AdmissiblePrescribable.PLTop.PolyBasic
public import AdmissiblePrescribable.PLTop.Codim

@[expose] public section

/-!
# Tubes around two-segment paths (C3(a))

The proof of Thm 6.1 moves sheets inside thin PL balls around paths. This file gives the paths and
the balls.

* `exists_two_segment_avoiding_indep`: the generic two-segment paths of `Codim.lean`, with the
  two directions linearly independent (the corner `c` is also kept off the line `a b`).
* `exists_path_openFace_indep`, `exists_path_cube`: such paths in an open face and in the open
  unit cube.
* `exists_tube` (**C3(a)**): for a path `a → c → b` with independent directions in an affine
  slice `a + range e`, a PL map `T : ℝ^n → a + range e` with PL inverse that maps the unit cube
  into a given open set, contains the path in the image of the open cube, and is affine near the
  parameters `uA`, `uB` of `a`, `b`, with linear parts `e ∘ R_A`, `e ∘ R_B`, `det R_A > 0`,
  `det R_B > 0`.

  Construction: pick `ν` with `⟨ν, c - a⟩ > 0` and `⟨ν, b - c⟩ > 0` (independence), a basis
  `w₁, …, w_{n-1}` of `ker ν ∩ range e` oriented so that `det_e (c - a, w) > 0` (then also
  `det_e (b - c, w) > 0`, since `c - a` and `b - c` lie on the same side of `ker ν`), and the
  path `γ` extended affinely beyond its ends. Then `(s, h) ↦ γ(s) + ∑ hₖ wₖ` is injective
  (`⟨ν, γ(s)⟩` increases with `s`), PL with two pieces, onto `a + range e`, and its inverse is
  PL. Rescale `[-η, 1 + η] × [-ε, ε]^{n-1}` to the unit cube, `η`, `ε` small for `O`.

  In coordinates: write `c - a = e u`, `b - c = e w`, and extend `u`, `w - u` to a linear
  automorphism `B` of `ℝ^n` with `B e₀ = u`, `B e₁ = w - u` (so `ν = x₀ ∘ B⁻¹` and
  `wₖ = B eₖ`). Then `T = a + e ∘ B ∘ tubeShear ∘ tubeCube`: the shear
  `tubeShear x = x + max (x₀ - 1) 0 • e₁` bends the axis `s ↦ s e₀` into the path
  (`0 ≤ s ≤ 2`), and the diagonal affine map `tubeCube` takes the unit cube onto the box
  `{|y₀ - 1| ≤ 1 + δ / 2, |yᵢ| ≤ δ / 2}`, `δ` small by compactness; the sign of its first
  diagonal entry fixes the orientation. Near `uA` and `uB` the linear parts are `B ∘ D` and
  `B ∘ (z ↦ z + z₀ • e₁) ∘ D`, `D` the diagonal, with the same determinant `det B · det D`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-! ### Generic two-segment paths with independent directions -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points `a ≠ b` and a point `c` off the line `a b`: `c - a`, `b - c` are independent. -/
theorem linearIndependent_sub_of_notMem_line {a b c : E} (hab : a ≠ b)
    (hc : c ∉ affineSpan ℝ {a, b}) : LinearIndependent ℝ ![c - a, b - c] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases hts : t - s = 0
  · have hs : s • (b - a) = 0 := by
      have : t = s := by linarith
      subst this
      rw [← hst]
      module
    rcases smul_eq_zero.1 hs with h | h
    · exact ⟨h, by linarith⟩
    · exact absurd (sub_eq_zero.1 h).symm hab
  · exfalso
    apply hc
    have hcm : c = AffineMap.lineMap a b (t / (t - s)) := by
      apply smul_right_injective E hts
      simp only [AffineMap.lineMap_apply_module', smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hts]
      linear_combination (norm := module) -hst
    rw [hcm]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- **Generic two-segment paths, with independent directions**, with the corner off finitely
many given affine subspaces `R j`. -/
theorem exists_two_segment_avoiding_indep' [FiniteDimensional ℝ E] {O : Set E}
    {W : Submodule ℝ E} {c₀ : E} (hO : ∀ v ∈ W, ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, c₀ + t • v ∈ O)
    {S : Set E} {k : ℤ} (hS : DimLE S k) (hk : k + 2 ≤ finrank ℝ W) (hW : 2 ≤ finrank ℝ W)
    {a b : E} (hab : a ≠ b) {m : ℕ} (R : Fin m → AffineSubspace ℝ E)
    (hR : ∀ j, ¬ W ≤ (R j).direction) :
    ∃ c ∈ O, LinearIndependent ℝ ![c - a, b - c] ∧ (∀ j, c ∉ R j) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  have hdim : ∀ (e : E) (j : Fin n), ¬ W ≤ (affineSpan ℝ (insert e (P j : Set E))).direction := by
    intro e j hW
    have h1 := Submodule.finrank_mono hW
    have h2 := finrank_direction_affineSpan_insert_le e (P j)
    have h3 := hP j
    have h4 : (finrank ℝ W : ℤ) ≤ finrank ℝ (P j).direction + 1 := by exact_mod_cast h1.trans h2
    omega
  -- the line `a b` has dimension `1 < dim W`
  have hline : ¬ W ≤ (affineSpan ℝ ({a, b} : Set E)).direction := by
    intro hW'
    have h1 := Submodule.finrank_mono hW'
    rw [direction_affineSpan, vectorSpan_pair] at h1
    have h2 : finrank ℝ (ℝ ∙ (a -ᵥ b)) ≤ 1 := (finrank_span_le_card _).trans (by simp)
    omega
  -- the cones from `a` and from `b` over the subspaces covering `S`, and the line `a b`
  let Q : Fin (n + n + 1) → AffineSubspace ℝ E :=
    Fin.cons (affineSpan ℝ {a, b}) (Fin.append (fun j => affineSpan ℝ (insert a (P j : Set E)))
      (fun j => affineSpan ℝ (insert b (P j : Set E))))
  have hQa : ∀ j, Q (Fin.castAdd n j).succ = affineSpan ℝ (insert a (P j : Set E)) := fun j => by
    simp only [Q, Fin.cons_succ, Fin.append_left]
  have hQb : ∀ j, Q (Fin.natAdd n j).succ = affineSpan ℝ (insert b (P j : Set E)) := fun j => by
    simp only [Q, Fin.cons_succ, Fin.append_right]
  have hQ : ∀ i, ¬ W ≤ (Q i).direction := by
    intro i
    induction i using Fin.cases with
    | zero => exact hline
    | succ i =>
      induction i using Fin.addCases with
      | left j => rw [hQa]; exact hdim a j
      | right j => rw [hQb]; exact hdim b j
  obtain ⟨c, hcO, hc'⟩ := exists_mem_forall_not_mem hO (Fin.append Q R) (by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hQ i
    | right j => rw [Fin.append_right]; exact hR j)
  have hc : ∀ i, c ∉ Q i := fun i => by simpa using hc' (Fin.castAdd m i)
  have hcR : ∀ j, c ∉ R j := fun j => by simpa using hc' (Fin.natAdd _ j)
  -- a point of `S` on the segment from `e` to `c` puts `c` into a cone from `e`
  have hcone : ∀ (e : E) (t : ℝ), 0 < t → ∀ j, AffineMap.lineMap e c t ∈ P j →
      c ∈ affineSpan ℝ (insert e (P j : Set E)) := by
    intro e t ht j hj
    have hmem : AffineMap.lineMap e (AffineMap.lineMap e c t) t⁻¹ ∈
        affineSpan ℝ (insert e (P j : Set E)) :=
      AffineMap.lineMap_mem _ (subset_affineSpan _ _ (Set.mem_insert _ _))
        (subset_affineSpan _ _ (Set.mem_insert_of_mem _ hj))
    convert hmem using 1
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel]
  refine ⟨c, hcO, linearIndependent_sub_of_notMem_line hab (hc 0), hcR, fun t ht hS' => ?_,
    fun t ht hS' => ?_⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hSP hS')
    exact hc (Fin.castAdd n j).succ (by rw [hQa]; exact hcone a t ht.1 j hj)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hSP hS')
    rw [← AffineMap.lineMap_apply_one_sub] at hj
    exact hc (Fin.natAdd n j).succ (by rw [hQb]; exact hcone b (1 - t) (by linarith [ht.2]) j hj)

/-- **Generic two-segment paths, with independent directions.** As
`exists_two_segment_avoiding`, and moreover `c - a` and `b - c` are linearly independent. -/
theorem exists_two_segment_avoiding_indep [FiniteDimensional ℝ E] {O : Set E}
    {W : Submodule ℝ E} {c₀ : E} (hO : ∀ v ∈ W, ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, c₀ + t • v ∈ O)
    {S : Set E} {k : ℤ} (hS : DimLE S k) (hk : k + 2 ≤ finrank ℝ W) (hW : 2 ≤ finrank ℝ W)
    {a b : E} (hab : a ≠ b) :
    ∃ c ∈ O, LinearIndependent ℝ ![c - a, b - c] ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  obtain ⟨c, hcO, hind, -, h1, h2⟩ :=
    exists_two_segment_avoiding_indep' hO hS hk hW hab Fin.elim0 fun j => j.elim0
  exact ⟨c, hcO, hind, h1, h2⟩

end Generic

variable {N : ℕ}

/-- **The paths `θ₊`**, with independent directions: two points `a ≠ b` of `relint σ` are
joined by a path `a → c → b` of two segments in `relint σ` that meets a set of dimension
`≤ dim σ - 2` at most in `a` and `b`, with `c - a`, `b - c` linearly independent
(`dim σ ≥ 2`). -/
theorem exists_path_openFace_indep {σ : Finset (Fin (N + 1))} {S : Set (Fin (N + 1) → ℝ)}
    (hS : DimLE S ((σ.card : ℤ) - 3)) (hσ : 3 ≤ σ.card) {a b : Fin (N + 1) → ℝ}
    (ha : a ∈ openFace σ) (hb : b ∈ openFace σ) (hab : a ≠ b) :
    ∃ c ∈ openFace σ, LinearIndependent ℝ ![c - a, b - c] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a c t ∈ openFace σ ∧
        AffineMap.lineMap c b t ∈ openFace σ) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  have h := le_finrank_faceDir σ
  obtain ⟨c, hc, hind, hac, hcb⟩ := exists_two_segment_avoiding_indep
    (fun v hv => exists_add_smul_mem_openFace ha hv) hS (by omega) (by omega) hab
  exact ⟨c, hc, hind, fun t ht => ⟨(convex_openFace σ).lineMap_mem ha hc ht,
    (convex_openFace σ).lineMap_mem hc hb ht⟩, hac, hcb⟩

/-- **The paths `γ`**: two points `a ≠ b` of the open unit cube `I^q`, `q ≥ 2`, are joined by
a path `a → c → b` of two segments in the open cube that meets a set of dimension `≤ q - 2` at
most in `a` and `b`, with `c - a`, `b - c` linearly independent. -/
theorem exists_path_cube' {q : ℕ} (hq : 2 ≤ q) {S : Set (Fin q → ℝ)} (hS : DimLE S ((q : ℤ) - 2))
    {a b : Fin q → ℝ} (ha : a ∈ interior (unitCube q)) (hb : b ∈ interior (unitCube q))
    (hab : a ≠ b) {m : ℕ} (R : Fin m → AffineSubspace ℝ (Fin q → ℝ))
    (hR : ∀ j, (R j).direction ≠ ⊤) :
    ∃ c ∈ interior (unitCube q), LinearIndependent ℝ ![c - a, b - c] ∧ (∀ j, c ∉ R j) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a c t ∈ interior (unitCube q) ∧
        AffineMap.lineMap c b t ∈ interior (unitCube q)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  have hO : ∀ v ∈ (⊤ : Submodule ℝ (Fin q → ℝ)), ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      a + t • v ∈ interior (unitCube q) := by
    intro v _
    have hc : Continuous fun t : ℝ => a + t • v := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), a + t • v ∈ interior (unitCube q) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds ha)
    obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun t ht => hεt ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hfin : finrank ℝ (⊤ : Submodule ℝ (Fin q → ℝ)) = q := by simp
  obtain ⟨c, hc, hind, hcR, hac, hcb⟩ := exists_two_segment_avoiding_indep' hO hS
    (by rw [hfin]; omega) (by rw [hfin]; exact hq) hab R fun j h => hR j (top_le_iff.1 h)
  have hconv := (convex_unitCube q).interior
  exact ⟨c, hc, hind, hcR, fun t ht => ⟨hconv.lineMap_mem ha hc ht, hconv.lineMap_mem hc hb ht⟩,
    hac, hcb⟩


/-- **The paths `γ`**: two points `a ≠ b` of the open unit cube `I^q`, `q ≥ 2`, are joined by
a path `a → c → b` of two segments in the open cube that meets a set of dimension `≤ q - 2` at
most in `a` and `b`, with `c - a`, `b - c` linearly independent. -/
theorem exists_path_cube {q : ℕ} (hq : 2 ≤ q) {S : Set (Fin q → ℝ)} (hS : DimLE S ((q : ℤ) - 2))
    {a b : Fin q → ℝ} (ha : a ∈ interior (unitCube q)) (hb : b ∈ interior (unitCube q))
    (hab : a ≠ b) :
    ∃ c ∈ interior (unitCube q), LinearIndependent ℝ ![c - a, b - c] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a c t ∈ interior (unitCube q) ∧
        AffineMap.lineMap c b t ∈ interior (unitCube q)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S := by
  obtain ⟨c, hc, hind, -, h⟩ := exists_path_cube' hq hS ha hb hab Fin.elim0 fun j => j.elim0
  exact ⟨c, hc, hind, h⟩

/-! ### Tubes -/

/-- A map `x ↦ p + L (x - q)`, `L` linear on a finite-dimensional space, is PL. -/
theorem isPiecewiseAffineOn_add_linearMap_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (p : F)
    (L : E →ₗ[ℝ] F) (q : E) (V : Set E) :
    TauCeti.IsPiecewiseAffineOn (fun x => p + L (x - q)) V :=
  (isPiecewiseAffineOn_affineMap (AffineMap.const ℝ E (p - L q) + L.toAffineMap) V).congr
    fun x _ => by
      simp only [map_sub, FunLike.coe_add, Pi.add_apply, AffineMap.const_apply,
        LinearMap.coe_toAffineMap]
      abel

/-- Two independent vectors of `ℝ^{k+2}` are the images of `e₀`, `e₁` under a linear
automorphism: extend them to a basis. -/
theorem exists_linearEquiv_single_zero_one {k : ℕ} {x y : Fin (k + 2) → ℝ}
    (h : LinearIndependent ℝ ![x, y]) :
    ∃ B : (Fin (k + 2) → ℝ) ≃ₗ[ℝ] (Fin (k + 2) → ℝ),
      B (Pi.single 0 1) = x ∧ B (Pi.single 1 1) = y := by
  have hext : ∀ j ≤ k, ∃ f : Fin (j + 2) → (Fin (k + 2) → ℝ),
      LinearIndependent ℝ f ∧ f 0 = x ∧ f 1 = y := by
    intro j
    induction j with
    | zero => intro _; exact ⟨![x, y], h, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hf, hf0, hf1⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hf (by simp; omega)
      refine ⟨Fin.snoc f z, hz, ?_, ?_⟩
      · rw [← hf0]
        exact Fin.snoc_castSucc (α := fun _ => Fin (k + 2) → ℝ) z f 0
      · rw [← hf1]
        exact Fin.snoc_castSucc (α := fun _ => Fin (k + 2) → ℝ) z f 1
  obtain ⟨f, hf, hf0, hf1⟩ := hext k le_rfl
  let b := basisOfLinearIndependentOfCardEqFinrank hf (by simp)
  refine ⟨b.equivFun.symm, ?_, ?_⟩
  · rw [Basis.equivFun_symm_apply]
    simp [Pi.single_apply, b, hf0]
  · rw [Basis.equivFun_symm_apply]
    simp [Pi.single_apply, b, hf1]

section Shear

variable (k : ℕ)

/-- The shear of the standard tube, `x ↦ x + max (x₀ - 1) 0 • e₁`: it bends the axis `ℝ e₀` at
`e₀` into the direction `e₀ + e₁`, and it preserves the height `x₀`. -/
def tubeShear (x : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  x + max (x 0 - 1) 0 • Pi.single 1 1

/-- The inverse shear `y ↦ y - max (y₀ - 1) 0 • e₁`. -/
def tubeShearInv (y : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  y - max (y 0 - 1) 0 • Pi.single 1 1

/-- The transvection `z ↦ z + z₀ • e₁`, the linear part of `tubeShear` on `{x₀ ≥ 1}`. -/
def tubeTransv : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) :=
  Matrix.toLin' (Matrix.transvection 1 0 1)

variable {k}

@[simp]
theorem tubeShear_apply_zero (x : Fin (k + 2) → ℝ) : tubeShear k x 0 = x 0 := by
  simp [tubeShear]

@[simp]
theorem tubeShearInv_apply_zero (y : Fin (k + 2) → ℝ) : tubeShearInv k y 0 = y 0 := by
  simp [tubeShearInv]

@[simp]
theorem tubeShearInv_tubeShear (x : Fin (k + 2) → ℝ) : tubeShearInv k (tubeShear k x) = x := by
  rw [tubeShearInv, tubeShear_apply_zero, tubeShear, add_sub_cancel_right]

@[simp]
theorem tubeShear_tubeShearInv (y : Fin (k + 2) → ℝ) : tubeShear k (tubeShearInv k y) = y := by
  rw [tubeShear, tubeShearInv_apply_zero, tubeShearInv, sub_add_cancel]

theorem tubeShear_of_le (x : Fin (k + 2) → ℝ) (h : x 0 ≤ 1) : tubeShear k x = x := by
  rw [tubeShear, max_eq_right (by linarith), zero_smul, add_zero]

theorem tubeShear_of_ge (x : Fin (k + 2) → ℝ) (h : 1 ≤ x 0) :
    tubeShear k x = x + (x 0 - 1) • Pi.single 1 1 := by
  rw [tubeShear, max_eq_left (by linarith)]

theorem continuous_tubeShear : Continuous (tubeShear k) := by
  unfold tubeShear
  fun_prop

theorem tubeTransv_apply (z : Fin (k + 2) → ℝ) : tubeTransv k z = z + z 0 • Pi.single 1 1 := by
  rw [tubeTransv, Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq, one_mul]

theorem det_tubeTransv : LinearMap.det (tubeTransv k) = 1 := by
  rw [tubeTransv, LinearMap.det_toLin', Matrix.det_transvection_of_ne _ _ (by simp)]

variable (k) in
/-- `x ↦ x + max (x₀ - 1) 0 • v` is PL: glue the identity on `{x₀ ≤ 1}` and an affine map on
`{x₀ ≥ 1}`. -/
theorem isPiecewiseAffineOn_add_max_coord_smul (v : Fin (k + 2) → ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x : Fin (k + 2) → ℝ => x + max (x 0 - 1) 0 • v) univ := by
  have hφ : TauCeti.IsPiecewiseAffineOn (fun x : Fin (k + 2) → ℝ => x 0 - 1) univ :=
    (isPiecewiseAffineOn_add_linearMap_sub (-1 : ℝ) (LinearMap.proj 0) 0 univ).congr
      fun x _ => by simp only [LinearMap.coe_proj, sub_zero, Function.eval]; ring
  have hf : TauCeti.IsPiecewiseAffineOn (fun x : Fin (k + 2) → ℝ => x)
      (univ ∩ {x | x 0 - 1 ≤ 0}) :=
    (isPiecewiseAffineOn_add_linearMap_sub 0 LinearMap.id 0 _).congr fun x _ => by simp
  have hg : TauCeti.IsPiecewiseAffineOn (fun x : Fin (k + 2) → ℝ => x + (x 0 - 1) • v)
      (univ ∩ {x | 0 ≤ x 0 - 1}) :=
    (isPiecewiseAffineOn_add_linearMap_sub (-v)
      (LinearMap.id + (LinearMap.proj 0).smulRight v) 0 _).congr fun x _ => by
        simp only [sub_zero, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
          LinearMap.coe_proj, Function.eval, sub_smul, one_smul]
        abel
  refine (TauCeti.IsPiecewiseAffineOn.glue_le isPolyhedron_univ hφ hf hg
    fun x _ hx => by simp [hx]).congr fun x _ => ?_
  by_cases h : x 0 - 1 ≤ 0
  · simp only [h, ite_true, max_eq_right h, zero_smul, add_zero]
  · simp only [h, ite_false, max_eq_left (le_of_not_ge h)]

variable (k) in
theorem isPiecewiseAffineOn_tubeShear : TauCeti.IsPiecewiseAffineOn (tubeShear k) univ :=
  isPiecewiseAffineOn_add_max_coord_smul k _

variable (k) in
theorem isPiecewiseAffineOn_tubeShearInv : TauCeti.IsPiecewiseAffineOn (tubeShearInv k) univ :=
  (isPiecewiseAffineOn_add_max_coord_smul k (-Pi.single 1 1)).congr fun y _ => by
    simp only [tubeShearInv, smul_neg, sub_eq_add_neg]

end Shear

section Cube

variable (k : ℕ) (δ σ : ℝ)

/-- The diagonal of the cube parametrization: `σ (2 + δ)` along the axis, `δ` across it. -/
def tubeDiag : Fin (k + 2) → ℝ := fun i => if i = 0 then σ * (2 + δ) else δ

/-- The linear part `diag (tubeDiag)` of the cube parametrization. -/
def tubeLin : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (tubeDiag k δ σ))

/-- The cube parametrization `x ↦ e₀ + D (x - m)`, `D = diag (tubeDiag)`, `m` the centre of the
unit cube. For `σ = ±1` it maps the unit cube onto the box `{|y₀ - 1| ≤ 1 + δ / 2, |yᵢ| ≤ δ / 2}`;
the sign `σ` fixes the orientation. -/
def tubeCube (x : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  Pi.single 0 1 + tubeLin k δ σ (x - fun _ => 1 / 2)

/-- The inverse of the cube parametrization. -/
def tubeCubeInv (y : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  (fun _ => 1 / 2) + Matrix.toLin' (Matrix.diagonal (tubeDiag k δ σ)⁻¹) (y - Pi.single 0 1)

variable {k δ σ}

theorem tubeCube_apply (x : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    tubeCube k δ σ x i = (if i = 0 then 1 else 0) + tubeDiag k δ σ i * (x i - 1 / 2) := by
  simp [tubeCube, tubeLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.single_apply]

theorem tubeCubeInv_apply (y : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    tubeCubeInv k δ σ y i = 1 / 2 + (tubeDiag k δ σ i)⁻¹ * (y i - if i = 0 then 1 else 0) := by
  simp [tubeCubeInv, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.single_apply]

theorem tubeDiag_ne_zero (hδ : 0 < δ) (hσ : σ ≠ 0) (i : Fin (k + 2)) : tubeDiag k δ σ i ≠ 0 := by
  unfold tubeDiag
  split_ifs
  · exact mul_ne_zero hσ (by linarith)
  · exact hδ.ne'

theorem tubeCubeInv_tubeCube (hδ : 0 < δ) (hσ : σ ≠ 0) (x : Fin (k + 2) → ℝ) :
    tubeCubeInv k δ σ (tubeCube k δ σ x) = x := by
  funext i
  rw [tubeCubeInv_apply, tubeCube_apply, add_sub_cancel_left, ← mul_assoc,
    inv_mul_cancel₀ (tubeDiag_ne_zero hδ hσ i)]
  ring

theorem tubeCube_tubeCubeInv (hδ : 0 < δ) (hσ : σ ≠ 0) (y : Fin (k + 2) → ℝ) :
    tubeCube k δ σ (tubeCubeInv k δ σ y) = y := by
  funext i
  rw [tubeCube_apply, tubeCubeInv_apply, add_sub_cancel_left, ← mul_assoc,
    mul_inv_cancel₀ (tubeDiag_ne_zero hδ hσ i)]
  ring

theorem tubeCube_sub (x x' : Fin (k + 2) → ℝ) :
    tubeCube k δ σ x - tubeCube k δ σ x' = tubeLin k δ σ (x - x') := by
  rw [tubeCube, tubeCube, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

theorem continuous_tubeCube : Continuous (tubeCube k δ σ) :=
  continuous_const.add ((LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_id.sub continuous_const))

variable (k δ σ) in
theorem isPiecewiseAffineOn_tubeCube : TauCeti.IsPiecewiseAffineOn (tubeCube k δ σ) univ :=
  isPiecewiseAffineOn_add_linearMap_sub _ _ _ _

variable (k δ σ) in
theorem isPiecewiseAffineOn_tubeCubeInv :
    TauCeti.IsPiecewiseAffineOn (tubeCubeInv k δ σ) univ :=
  isPiecewiseAffineOn_add_linearMap_sub _ _ _ _

variable (k δ σ) in
theorem det_tubeLin : LinearMap.det (tubeLin k δ σ) = σ * (2 + δ) * δ ^ (k + 1) := by
  rw [tubeLin, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [tubeDiag, Fin.succ_ne_zero]

/-- The cube parametrization maps the unit cube into the box
`{|y₀ - 1| ≤ 1 + δ / 2, |yᵢ| ≤ δ / 2}`. -/
theorem tubeCube_mem_box (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ unitCube (k + 2)) :
    |tubeCube k δ σ x 0 - 1| ≤ 1 + δ / 2 ∧ ∀ i ≠ 0, |tubeCube k δ σ x i| ≤ δ / 2 := by
  have h0 : ∀ i, 0 ≤ x i := fun i => hx.1 i
  have h1 : ∀ i, x i ≤ 1 := fun i => hx.2 i
  refine ⟨?_, fun i hi => ?_⟩
  · rw [tubeCube_apply]
    simp only [tubeDiag, ite_true]
    have := h0 0
    have := h1 0
    rcases hσ with rfl | rfl
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  · rw [tubeCube_apply]
    simp only [tubeDiag, hi, ite_false, zero_add]
    have := h0 i
    have := h1 i
    rw [abs_le]; constructor <;> nlinarith

/-- The axis points `s e₀`, `0 ≤ s ≤ 2`, come from the open cube. -/
theorem tubeCubeInv_smul_mem_interior (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) :
    tubeCubeInv k δ σ (s • Pi.single 0 1) ∈ interior (unitCube (k + 2)) := by
  rw [mem_interior_unitCube]
  intro i
  rw [tubeCubeInv_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [tubeDiag, ite_true, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hs1 : |s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht : |(σ * (2 + δ))⁻¹ * (s - 1)| < 1 / 2 := by
      rw [abs_mul, abs_inv, abs_mul, hσabs, one_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 + δ)]
      calc (2 + δ)⁻¹ * |s - 1| ≤ (2 + δ)⁻¹ * 1 := by gcongr
        _ < 1 / 2 := by
          rw [mul_one, inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
    constructor <;> linarith [(abs_lt.1 ht).1, (abs_lt.1 ht).2]
  · norm_num [hi]

end Cube

/-- **C3(a): a tube around a two-segment path.** Let `e : ℝ^n → ℝ^M` be injective linear, and
let `a → c → b` be a path whose directions `c - a`, `b - c` are linearly independent and lie in
`range e`, inside an open set `O`. Then there is a PL map `T : ℝ^n → a + range e`, with PL
inverse `Tinv` on the slice, such that `T` maps the unit cube into `O`, the path lies in the image
of the open cube, and `T` is affine near the parameters `uA`, `uB` of `a`, `b`, with linear parts
`e ∘ R_A`, `e ∘ R_B` of positive determinant. -/
theorem exists_tube_two {M n : ℕ} (e : (Fin n → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (he : Function.Injective e)
    {a b c : Fin M → ℝ} (hca : c - a ∈ LinearMap.range e) (hbc : b - c ∈ LinearMap.range e)
    (hind : LinearIndependent ℝ ![c - a, b - c]) {O : Set (Fin M → ℝ)} (hO : IsOpen O)
    (hac : segment ℝ a c ⊆ O) (hcb : segment ℝ c b ⊆ O) :
    ∃ (T : (Fin n → ℝ) → Fin M → ℝ) (Tinv : (Fin M → ℝ) → Fin n → ℝ) (uA uB : Fin n → ℝ)
      (RA RB : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      TauCeti.IsPiecewiseAffineOn T univ ∧ TauCeti.IsPiecewiseAffineOn Tinv univ ∧
      (∀ u, T u - a ∈ LinearMap.range e) ∧ (∀ u, Tinv (T u) = u) ∧
      (∀ z, z - a ∈ LinearMap.range e → T (Tinv z) = z) ∧
      T '' unitCube n ⊆ O ∧ segment ℝ a c ∪ segment ℝ c b ⊆ T '' interior (unitCube n) ∧
      uA ∈ interior (unitCube n) ∧ uB ∈ interior (unitCube n) ∧ T uA = a ∧ T uB = b ∧
      (∀ᶠ u in 𝓝 uA, T u = a + e (RA (u - uA))) ∧ (∀ᶠ u in 𝓝 uB, T u = b + e (RB (u - uB))) ∧
      0 < LinearMap.det RA ∧ 0 < LinearMap.det RB ∧
      T '' segment ℝ uA uB = segment ℝ a c ∪ segment ℝ c b ∧
      ∃ (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (T₁ T₂ : (Fin n → ℝ) →ᵃ[ℝ] (Fin M → ℝ)),
        φ.linear (uB - uA) ≠ 0 ∧ (∀ x, φ x ≤ 0 → T x = T₁ x) ∧ (∀ x, 0 ≤ φ x → T x = T₂ x) ∧
        (∀ t : ℝ, φ (AffineMap.lineMap uA uB t) = 2 * t - 1) ∧
        (∀ t : ℝ, t ≤ 1 / 2 → T (AffineMap.lineMap uA uB t) = AffineMap.lineMap a c (2 * t)) ∧
        (∀ t : ℝ, 1 / 2 ≤ t → T (AffineMap.lineMap uA uB t) = AffineMap.lineMap c b (2 * t - 1)) := by
  -- the directions in the coordinates of `e`
  obtain ⟨u, hu⟩ := hca
  obtain ⟨w, hw⟩ := hbc
  have hind' : LinearIndependent ℝ ![u, w] := by
    refine LinearIndependent.of_comp e ?_
    convert hind using 1
    ext i : 1
    fin_cases i <;> simp [hu, hw]
  have hind'' : LinearIndependent ℝ ![u, w - u] := by
    rw [LinearIndependent.pair_iff] at hind' ⊢
    intro s t h
    obtain ⟨h1, h2⟩ := hind' (s - t) t (by rw [← h]; module)
    exact ⟨by linarith, h2⟩
  have hn : 2 ≤ n := by simpa using hind'.fintype_card_le_finrank
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  -- a linear automorphism `B` with `B e₀ = u`, `B e₁ = w - u`, and a left inverse `ℓ` of `e`
  obtain ⟨B, hB0, hB1⟩ := exists_linearEquiv_single_zero_one hind''
  obtain ⟨ℓ, hℓ⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 he)
  have hℓe : ∀ v, ℓ (e v) = v := fun v => by simpa using LinearMap.congr_fun hℓ v
  have hBe : ∀ s t : ℝ, a + e (B (s • (Pi.single 0 1 : Fin (k + 2) → ℝ) + t • Pi.single 1 1)) =
      a + s • (c - a) + t • ((b - c) - (c - a)) := by
    intro s t
    rw [map_add, map_smul, map_smul, hB0, hB1, map_add, map_smul, map_smul, map_sub, hu, hw]
    abel
  -- `F` maps the bent axis `s ↦ s e₀`, `0 ≤ s ≤ 2`, onto the path `a → c → b`
  let F : (Fin (k + 2) → ℝ) → Fin M → ℝ := fun y => a + e (B (tubeShear k y))
  have hFc : Continuous F := by
    have h1 := LinearMap.continuous_of_finiteDimensional e
    have h2 := LinearMap.continuous_of_finiteDimensional B.toLinearMap
    exact continuous_const.add (h1.comp (h2.comp continuous_tubeShear))
  have hF1 : ∀ s : ℝ, s ≤ 1 →
      F (s • (Pi.single 0 1 : Fin (k + 2) → ℝ)) = AffineMap.lineMap a c s := by
    intro s hs
    have h0 : (s • (Pi.single 0 1 : Fin (k + 2) → ℝ)) 0 = s := by simp
    simp only [F]
    rw [tubeShear_of_le _ (by rw [h0]; exact hs)]
    have := hBe s 0
    rw [zero_smul, add_zero] at this
    rw [this, AffineMap.lineMap_apply_module']
    module
  have hF2 : ∀ s : ℝ, 0 ≤ s →
      F ((1 + s) • (Pi.single 0 1 : Fin (k + 2) → ℝ)) = AffineMap.lineMap c b s := by
    intro s hs
    have h0 : ((1 + s) • (Pi.single 0 1 : Fin (k + 2) → ℝ)) 0 = 1 + s := by simp
    simp only [F]
    rw [tubeShear_of_ge _ (by rw [h0]; linarith), h0, hBe, AffineMap.lineMap_apply_module']
    module
  have hK : (fun s : ℝ => s • (Pi.single 0 1 : Fin (k + 2) → ℝ)) '' Icc 0 2 ⊆ F ⁻¹' O := by
    rintro _ ⟨s, ⟨hs0, hs2⟩, rfl⟩
    rcases le_total s 1 with hs1 | hs1
    · rw [mem_preimage, hF1 s hs1]
      exact hac (segment_eq_image_lineMap ℝ a c ▸ ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · have h := hF2 (s - 1) (by linarith)
      rw [add_sub_cancel] at h
      rw [mem_preimage, h]
      exact hcb (segment_eq_image_lineMap ℝ c b ▸ ⟨s - 1, ⟨by linarith, by linarith⟩, rfl⟩)
  -- a box around the axis segment `[0, 2] e₀` that `F` maps into `O`
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_Icc.image (continuous_id.smul continuous_const))
    |>.exists_thickening_subset_open (hO.preimage hFc) hK
  have hbox : ∀ y : Fin (k + 2) → ℝ, |y 0 - 1| ≤ 1 + δ / 2 → (∀ i ≠ 0, |y i| ≤ δ / 2) →
      F y ∈ O := by
    intro y hy0 hyi
    obtain ⟨s, hs, hys⟩ : ∃ s ∈ Icc (0 : ℝ) 2, |y 0 - s| ≤ δ / 2 := by
      have := abs_le.1 hy0
      rcases le_total (y 0) 0 with h | h
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rcases le_total (y 0) 2 with h' | h'
      · exact ⟨y 0, ⟨h, h'⟩, by rw [sub_self, abs_zero]; positivity⟩
      · exact ⟨2, ⟨by norm_num, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine hδO (Metric.mem_thickening_iff.2 ⟨s • Pi.single 0 1, ⟨s, hs, rfl⟩, ?_⟩)
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul, mul_zero, sub_zero]
      linarith [hyi i hi]
  -- the orientation sign `σ`
  have hdB : LinearMap.det B.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  obtain ⟨σ, hσ, hσdB⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * LinearMap.det B.toLinearMap := by
    rcases hdB.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdet : ∀ L : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ), LinearMap.det L = 1 →
      0 < LinearMap.det (B.toLinearMap ∘ₗ L ∘ₗ tubeLin k δ σ) := by
    intro L hL
    rw [LinearMap.det_comp, LinearMap.det_comp, hL, det_tubeLin, one_mul]
    have : LinearMap.det B.toLinearMap * (σ * (2 + δ) * δ ^ (k + 1)) =
        (σ * LinearMap.det B.toLinearMap) * ((2 + δ) * δ ^ (k + 1)) := by ring
    rw [this]
    exact mul_pos hσdB (mul_pos (by linarith) (pow_pos hδ (k + 1)))
  have hcont : Continuous fun x => tubeCube k δ σ x 0 :=
    (continuous_apply 0).comp continuous_tubeCube
  have hA : tubeCube k δ σ (tubeCubeInv k δ σ 0) = 0 := tubeCube_tubeCubeInv hδ hσ0 0
  have hB : tubeCube k δ σ (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)) =
      (2 : ℝ) • Pi.single 0 1 := tubeCube_tubeCubeInv hδ hσ0 _
  have hx' : ∀ t : ℝ, tubeCube k δ σ (AffineMap.lineMap (tubeCubeInv k δ σ 0)
      (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)) t) = (2 * t) • Pi.single 0 1 := by
    intro t
    have h1 := tubeCube_sub (k := k) (δ := δ) (σ := σ) (AffineMap.lineMap (tubeCubeInv k δ σ 0)
      (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)) t) (tubeCubeInv k δ σ 0)
    have h2 := tubeCube_sub (k := k) (δ := δ) (σ := σ)
      (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)) (tubeCubeInv k δ σ 0)
    rw [hA, sub_zero] at h1 h2
    rw [hB] at h2
    rw [h1, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, ← h2, smul_smul,
      mul_comm]
  refine ⟨fun x => F (tubeCube k δ σ x),
    fun z => tubeCubeInv k δ σ (tubeShearInv k (B.symm (ℓ (z - a)))),
    tubeCubeInv k δ σ 0, tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1),
    B.toLinearMap ∘ₗ tubeLin k δ σ, B.toLinearMap ∘ₗ tubeTransv k ∘ₗ tubeLin k δ σ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `T` is PL
    exact ((isPiecewiseAffineOn_add_linearMap_sub a (e ∘ₗ B.toLinearMap) 0 univ).comp
      (isPiecewiseAffineOn_tubeShear k) (mapsTo_univ _ _)).comp
      (isPiecewiseAffineOn_tubeCube k δ σ) (mapsTo_univ _ _) |>.congr fun x _ => by simp [F]
  · -- `Tinv` is PL
    exact ((isPiecewiseAffineOn_tubeCubeInv k δ σ).comp (isPiecewiseAffineOn_tubeShearInv k)
      (mapsTo_univ _ _)).comp (isPiecewiseAffineOn_add_linearMap_sub 0
        (B.symm.toLinearMap ∘ₗ ℓ) a univ) (mapsTo_univ _ _) |>.congr fun z _ => by simp
  · intro x
    exact ⟨B (tubeShear k (tubeCube k δ σ x)), by simp [F]⟩
  · intro x
    simp [F, hℓe, tubeCubeInv_tubeCube hδ hσ0]
  · rintro z ⟨y, hy⟩
    simp only [F]
    rw [← hy, hℓe, tubeCube_tubeCubeInv hδ hσ0, tubeShear_tubeShearInv,
      LinearEquiv.apply_symm_apply, hy, add_sub_cancel]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, hi⟩ := tubeCube_mem_box hσ hδ hx
    exact hbox _ h0 hi
  · rintro p (hp | hp)
    · rw [segment_eq_image_lineMap] at hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
      refine ⟨tubeCubeInv k δ σ (t • Pi.single 0 1),
        tubeCubeInv_smul_mem_interior hσ hδ ⟨ht0, by linarith⟩, ?_⟩
      simp only
      rw [tubeCube_tubeCubeInv hδ hσ0, hF1 t ht1]
    · rw [segment_eq_image_lineMap] at hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
      refine ⟨tubeCubeInv k δ σ ((1 + t) • Pi.single 0 1),
        tubeCubeInv_smul_mem_interior hσ hδ ⟨by linarith, by linarith⟩, ?_⟩
      simp only
      rw [tubeCube_tubeCubeInv hδ hσ0, hF2 t ht0]
  · simpa using tubeCubeInv_smul_mem_interior (s := 0) hσ hδ ⟨le_rfl, by norm_num⟩
  · exact tubeCubeInv_smul_mem_interior hσ hδ ⟨by norm_num, le_rfl⟩
  · simp only
    rw [hA]
    simpa using hF1 0 (by norm_num)
  · simp only
    rw [hB, show (2 : ℝ) = 1 + 1 by norm_num, hF2 1 zero_le_one, AffineMap.lineMap_apply_one]
  · -- near `uA`, `T` is linear: `tubeShear` is the identity on `{x₀ ≤ 1}`
    have hev : ∀ᶠ x in 𝓝 (tubeCubeInv k δ σ 0), tubeCube k δ σ x 0 < 1 :=
      hcont.continuousAt.eventually_lt continuousAt_const (by rw [hA]; norm_num)
    filter_upwards [hev] with x hx
    have hx' : tubeCube k δ σ x = tubeLin k δ σ (x - tubeCubeInv k δ σ 0) := by
      rw [← tubeCube_sub, hA, sub_zero]
    simp only [F]
    rw [tubeShear_of_le _ hx.le, hx']
    rfl
  · -- near `uB`, `T` is affine: `tubeShear` is `y ↦ y + (y₀ - 1) • e₁` on `{x₀ ≥ 1}`
    have hev : ∀ᶠ x in 𝓝 (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)),
        1 < tubeCube k δ σ x 0 :=
      continuousAt_const.eventually_lt hcont.continuousAt (by rw [hB]; norm_num)
    filter_upwards [hev] with x hx
    set z := tubeLin k δ σ (x - tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1)) with hz
    have hx' : tubeCube k δ σ x = (2 : ℝ) • Pi.single 0 1 + z := by
      rw [hz, ← tubeCube_sub, hB]
      abel
    have h0 : ((2 : ℝ) • (Pi.single 0 1 : Fin (k + 2) → ℝ) + z) 0 = 2 + z 0 := by simp
    have h2 : (2 : ℝ) • (Pi.single 0 1 : Fin (k + 2) → ℝ) + z + ((2 + z 0) - 1) • Pi.single 1 1 =
        ((2 : ℝ) • Pi.single 0 1 + (1 : ℝ) • Pi.single 1 1) + (z + z 0 • Pi.single 1 1) := by
      module
    simp only [F]
    rw [tubeShear_of_ge _ hx.le, hx', LinearMap.comp_apply, LinearMap.comp_apply,
      tubeTransv_apply, h0, h2, map_add, map_add, ← add_assoc, hBe 2 1, LinearEquiv.coe_coe]
    congr 1
    module
  · simpa using hdet LinearMap.id LinearMap.det_id
  · exact hdet _ det_tubeTransv
  · -- the axis segment `[uA, uB]` goes onto the path `a → c → b`
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
      simp only
      rw [hx']
      rcases le_total (2 * t) 1 with h | h
      · rw [hF1 _ h]
        exact .inl (segment_eq_image_lineMap ℝ a c ▸ ⟨2 * t, ⟨by linarith, h⟩, rfl⟩)
      · have h' := hF2 (2 * t - 1) (by linarith)
        rw [add_sub_cancel] at h'
        rw [h']
        exact .inr (segment_eq_image_lineMap ℝ c b ▸ ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩)
    · rintro p (hp | hp)
      · rw [segment_eq_image_lineMap] at hp
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
        refine ⟨AffineMap.lineMap (tubeCubeInv k δ σ 0) (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1))
          (s / 2), by
            rw [segment_eq_image_lineMap]
            exact ⟨s / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        simp only
        rw [hx', show 2 * (s / 2) = s by ring, hF1 s hs1]
      · rw [segment_eq_image_lineMap] at hp
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
        refine ⟨AffineMap.lineMap (tubeCubeInv k δ σ 0) (tubeCubeInv k δ σ ((2 : ℝ) • Pi.single 0 1))
          ((1 + s) / 2), by
            rw [segment_eq_image_lineMap]
            exact ⟨(1 + s) / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        simp only
        rw [hx', show 2 * ((1 + s) / 2) = 1 + s by ring, hF2 s hs0]
  · -- `T` is two-piece across the hyperplane `{(tubeCube x)₀ = 1}`, transverse to the axis
    have hcube : ∀ x, tubeCube k δ σ x = tubeLin k δ σ (x - tubeCubeInv k δ σ 0) := fun x => by
      rw [← tubeCube_sub, hA, sub_zero]
    let L0 : (Fin (k + 2) → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (tubeLin k δ σ)
    let φ : (Fin (k + 2) → ℝ) →ᵃ[ℝ] ℝ :=
      L0.toAffineMap + AffineMap.const ℝ _ (-1 - L0 (tubeCubeInv k δ σ 0))
    have hφ : ∀ x, φ x = tubeCube k δ σ x 0 - 1 := fun x => by
      simp only [φ, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        AffineMap.const_apply]
      rw [hcube, map_sub]
      simp only [L0, LinearMap.comp_apply, LinearMap.proj_apply, Pi.sub_apply]
      ring
    let L1 : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin M → ℝ) := e ∘ₗ B.toLinearMap ∘ₗ tubeLin k δ σ
    let T₁ : (Fin (k + 2) → ℝ) →ᵃ[ℝ] (Fin M → ℝ) :=
      L1.toAffineMap + AffineMap.const ℝ _ (a - L1 (tubeCubeInv k δ σ 0))
    have hT₁ : ∀ x, T₁ x = a + e (B (tubeCube k δ σ x)) := fun x => by
      simp only [T₁, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        AffineMap.const_apply]
      rw [hcube]
      simp only [L1, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub]
      abel
    let L2 : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
      e ∘ₗ B.toLinearMap ∘ₗ tubeTransv k ∘ₗ tubeLin k δ σ
    let T₂ : (Fin (k + 2) → ℝ) →ᵃ[ℝ] (Fin M → ℝ) := L2.toAffineMap +
      AffineMap.const ℝ _ (a - e (B (Pi.single 1 1)) - L2 (tubeCubeInv k δ σ 0))
    have hT₂ : ∀ x, T₂ x = a + e (B (tubeCube k δ σ x +
        (tubeCube k δ σ x 0 - 1) • Pi.single 1 1)) := fun x => by
      simp only [T₂, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        AffineMap.const_apply]
      have h1 : tubeCube k δ σ x + (tubeCube k δ σ x 0 - 1) • (Pi.single 1 1 : Fin (k + 2) → ℝ) =
          tubeTransv k (tubeCube k δ σ x) - Pi.single 1 1 := by
        rw [tubeTransv_apply, sub_smul, one_smul]
        abel
      rw [h1, hcube]
      simp only [L2, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub]
      abel
    refine ⟨φ, T₁, T₂, ?_, fun x hx => ?_, fun x hx => ?_, fun t => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · rw [← vsub_eq_sub, φ.linear_apply_vsub, vsub_eq_sub, hφ, hφ, hB, hA]
      norm_num
    · rw [hφ] at hx
      show F (tubeCube k δ σ x) = T₁ x
      simp only [F]
      rw [tubeShear_of_le _ (by linarith), hT₁]
    · rw [hφ] at hx
      show F (tubeCube k δ σ x) = T₂ x
      simp only [F]
      rw [tubeShear_of_ge _ (by linarith), hT₂]
    · rw [hφ, hx' t]
      simp
    · show F (tubeCube k δ σ _) = _
      rw [hx' t]
      exact hF1 _ (by linarith)
    · show F (tubeCube k δ σ _) = _
      rw [hx' t]
      have := hF2 (2 * t - 1) (by linarith)
      rwa [show (1 : ℝ) + (2 * t - 1) = 2 * t by ring] at this

/-- **C3(a): a tube around a two-segment path** (`exists_tube_two` without the two pieces). -/
theorem exists_tube_eq {M n : ℕ} (e : (Fin n → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (he : Function.Injective e)
    {a b c : Fin M → ℝ} (hca : c - a ∈ LinearMap.range e) (hbc : b - c ∈ LinearMap.range e)
    (hind : LinearIndependent ℝ ![c - a, b - c]) {O : Set (Fin M → ℝ)} (hO : IsOpen O)
    (hac : segment ℝ a c ⊆ O) (hcb : segment ℝ c b ⊆ O) :
    ∃ (T : (Fin n → ℝ) → Fin M → ℝ) (Tinv : (Fin M → ℝ) → Fin n → ℝ) (uA uB : Fin n → ℝ)
      (RA RB : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      TauCeti.IsPiecewiseAffineOn T univ ∧ TauCeti.IsPiecewiseAffineOn Tinv univ ∧
      (∀ u, T u - a ∈ LinearMap.range e) ∧ (∀ u, Tinv (T u) = u) ∧
      (∀ z, z - a ∈ LinearMap.range e → T (Tinv z) = z) ∧
      T '' unitCube n ⊆ O ∧ segment ℝ a c ∪ segment ℝ c b ⊆ T '' interior (unitCube n) ∧
      uA ∈ interior (unitCube n) ∧ uB ∈ interior (unitCube n) ∧ T uA = a ∧ T uB = b ∧
      (∀ᶠ u in 𝓝 uA, T u = a + e (RA (u - uA))) ∧ (∀ᶠ u in 𝓝 uB, T u = b + e (RB (u - uB))) ∧
      0 < LinearMap.det RA ∧ 0 < LinearMap.det RB ∧
      T '' segment ℝ uA uB = segment ℝ a c ∪ segment ℝ c b := by
  obtain ⟨T, Tinv, uA, uB, RA, RB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, -⟩ := exists_tube_two e he hca hbc hind hO hac hcb
  exact ⟨T, Tinv, uA, uB, RA, RB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16⟩

/-- **C3(a): a tube around a two-segment path** (`exists_tube_eq`, with the axis segment going
into the path). -/
theorem exists_tube {M n : ℕ} (e : (Fin n → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (he : Function.Injective e)
    {a b c : Fin M → ℝ} (hca : c - a ∈ LinearMap.range e) (hbc : b - c ∈ LinearMap.range e)
    (hind : LinearIndependent ℝ ![c - a, b - c]) {O : Set (Fin M → ℝ)} (hO : IsOpen O)
    (hac : segment ℝ a c ⊆ O) (hcb : segment ℝ c b ⊆ O) :
    ∃ (T : (Fin n → ℝ) → Fin M → ℝ) (Tinv : (Fin M → ℝ) → Fin n → ℝ) (uA uB : Fin n → ℝ)
      (RA RB : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      TauCeti.IsPiecewiseAffineOn T univ ∧ TauCeti.IsPiecewiseAffineOn Tinv univ ∧
      (∀ u, T u - a ∈ LinearMap.range e) ∧ (∀ u, Tinv (T u) = u) ∧
      (∀ z, z - a ∈ LinearMap.range e → T (Tinv z) = z) ∧
      T '' unitCube n ⊆ O ∧ segment ℝ a c ∪ segment ℝ c b ⊆ T '' interior (unitCube n) ∧
      uA ∈ interior (unitCube n) ∧ uB ∈ interior (unitCube n) ∧ T uA = a ∧ T uB = b ∧
      (∀ᶠ u in 𝓝 uA, T u = a + e (RA (u - uA))) ∧ (∀ᶠ u in 𝓝 uB, T u = b + e (RB (u - uB))) ∧
      0 < LinearMap.det RA ∧ 0 < LinearMap.det RB ∧
      T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b := by
  obtain ⟨T, Tinv, uA, uB, RA, RB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16⟩ := exists_tube_eq e he hca hbc hind hO hac hcb
  exact ⟨T, Tinv, uA, uB, RA, RB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16.subset⟩

/-- **The axis direction at the start of a tube.** If `T` is affine near `uA` with linear part
`L` and maps the axis segment `[uA, uB]` into the path `a → c → b` (directions independent), then
`L (uB - uA)` is a nonnegative multiple of `c - a`. -/
theorem exists_dir_eq_smul_of_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {T : (Fin n → ℝ) → E} {a b c : E} (hind : LinearIndependent ℝ ![c - a, b - c])
    {uA uB : Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E} (hT : ∀ᶠ u in 𝓝 uA, T u = a + L (u - uA))
    (hseg : T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b) :
    ∃ s : ℝ, 0 ≤ s ∧ L (uB - uA) = s • (c - a) := by
  -- `a` is off the second segment
  have ha : a ∉ segment ℝ c b := by
    rw [segment_eq_image_lineMap]
    rintro ⟨t, -, ht⟩
    rw [AffineMap.lineMap_apply_module'] at ht
    have h0 : (1 : ℝ) • (c - a) + t • (b - c) = 0 := by rw [← ht]; module
    have := LinearIndependent.pair_iff.1 hind 1 t h0
    norm_num at this
  have hcl : IsClosed (segment ℝ c b) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  -- small parameters `t > 0`
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap uA uB t) (𝓝[>] 0) (𝓝 uA) := by
    exact ((AffineMap.lineMap_continuous (p := uA) (q := uB)).tendsto' 0 uA
      (AffineMap.lineMap_apply_zero _ _)).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ => a + t • L (uB - uA)) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun t : ℝ => a + t • L (uB - uA)) (𝓝 0) (𝓝 (a + (0 : ℝ) • L (uB - uA))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev := (((hlim.eventually hT).and
    (hlim2.eventually (hcl.isOpen_compl.mem_nhds ha))).and
    ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
  obtain ⟨t, ⟨⟨hTt, hoff⟩, ht1⟩, ht0⟩ := hev.exists
  replace ht0 : 0 < t := ht0
  have hmem : T (AffineMap.lineMap uA uB t) ∈ segment ℝ a c ∪ segment ℝ c b :=
    hseg ⟨_, segment_eq_image_lineMap ℝ uA uB ▸ ⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩, rfl⟩, rfl⟩
  have heq : T (AffineMap.lineMap uA uB t) = a + t • L (uB - uA) := by
    rw [hTt, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul]
  rw [heq] at hmem
  rcases hmem with h | h
  · rw [segment_eq_image_lineMap] at h
    obtain ⟨s, ⟨hs0, -⟩, hs⟩ := h
    rw [AffineMap.lineMap_apply_module'] at hs
    refine ⟨s / t, div_nonneg hs0 ht0.le, ?_⟩
    have h1 : t • L (uB - uA) = s • (c - a) := by
      calc t • L (uB - uA) = (a + t • L (uB - uA)) - a := by abel
        _ = (s • (c - a) + a) - a := by rw [hs]
        _ = s • (c - a) := by abel
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  · exact absurd h hoff

end AdmissiblePrescribable
