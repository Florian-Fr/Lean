module

public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TopComb.AntiVietorisRips.CoveringDimension
public import TopComb.AntiVietorisRips.Sphere
public import TopComb.MetricThickening.Mass

@[expose] public section

/-!
# Anti-Vietoris–Rips metric thickenings of spheres at scale `2π/3`: the solid triangles

Three points of the round sphere `Sⁿ` with pairwise angular distances at least `2π/3` are the
vertices of an equilateral triangle in a plane through the origin. The parameters of the laws with
at most three atoms in `AVR^m(Sⁿ; 2π/3)` are thus a product of the Stiefel manifold of orthonormal
two-frames in `ℝⁿ⁺¹`, of dimension `2n - 1`, and a triangle
(`TopComb.AntiVietorisRips.Triangle.homeomorph`).

* `TopComb.AntiVietorisRips.isLocallyEuclideanAt_two_pi_div_three`: a law with three atoms has a
  neighbourhood in `AVR^m(Sⁿ; 2π/3)` that is homeomorphic to `ℝ²ⁿ⁺¹`.
* `TopComb.AntiVietorisRips.coveringDim_two_pi_div_three`: for `n ≥ 1` the covering dimension of
  `AVR^m(Sⁿ; 2π/3)` is `2n + 1`.
* `TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three`: its Čech cohomology with
  coefficients in every module vanishes in all degrees `k ≥ 2n + 2`. This is the statement on
  cohomology of Theorem 7.1 of H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips
  metric thickenings and Borsuk graphs*, arXiv:2503.08862, for Čech cohomology.
-/

noncomputable section

open Real Set Topology TauCeti Module TopComb.Rips TopComb.FiniteProbability

namespace TopComb.AntiVietorisRips

variable {n : ℕ}

theorem two_pi_div_three_pos : 0 < 2 * π / 3 := by positivity

variable (n) in
/-- The parameters of laws with three atoms at pairwise angular distances at least `2π/3`. -/
abbrev Triangle : Type := Params (GeoSphere n) (2 * π / 3) 3

namespace Triangle

theorem inner_le (p : Triangle n) {i j : Fin 3} (h : i ≠ j) :
    inner ℝ (vec (p.pt i)) (vec (p.pt j)) ≤ -(1 / 2) := by
  rw [← cos_two_pi_div_three]
  exact (inner_le_cos_iff two_pi_div_three_pos.le (by linarith [pi_pos])).2 (p.le_dist h)

/-- The three points have pairwise scalar products `-1/2`. -/
theorem inner_eq (p : Triangle n) {i j : Fin 3} (h : i ≠ j) :
    inner ℝ (vec (p.pt i)) (vec (p.pt j)) = -(1 / 2) := by
  have h0 := neg_three_div_two_le_sum_inner (p.pt 0) (p.pt 1) (p.pt 2)
  have h1 := p.inner_le (i := 0) (j := 1) (by decide)
  have h2 := p.inner_le (i := 0) (j := 2) (by decide)
  have h3 := p.inner_le (i := 1) (j := 2) (by decide)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [real_inner_comm]; linarith)

/-- The three points have sum zero. -/
theorem vec_two (p : Triangle n) : vec (p.pt 2) = -vec (p.pt 0) - vec (p.pt 1) := by
  have h : ‖vec (p.pt 0) + vec (p.pt 1) + vec (p.pt 2)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_vec, norm_vec, norm_vec,
      p.inner_eq (by decide), p.inner_eq (by decide), p.inner_eq (by decide)]
    norm_num
  rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← h]
  congr 2
  abel

/-- The orthonormal frame `(y₀, (y₁ - y₂)/√3)` of a triangle. -/
def frame (p : Triangle n) : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 := by
  refine ⟨![vec (p.pt 0), (√3)⁻¹ • (vec (p.pt 1) - vec (p.pt 2))],
    mem_stiefel_two_iff.2 ⟨?_, ?_, ?_⟩⟩
  · exact norm_vec _
  · have h : ‖vec (p.pt 1) - vec (p.pt 2)‖ = √3 := by
      rw [eq_comm, sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq, norm_sub_sq_real,
        norm_vec, norm_vec, p.inner_eq (by decide)]
      norm_num
    change ‖(√3)⁻¹ • (vec (p.pt 1) - vec (p.pt 2))‖ = 1
    rw [norm_smul, h, norm_inv, norm_of_nonneg (sqrt_nonneg 3)]
    exact inv_mul_cancel₀ (by positivity)
  · change inner ℝ (vec (p.pt 0)) ((√3)⁻¹ • (vec (p.pt 1) - vec (p.pt 2))) = 0
    rw [real_inner_smul_right, inner_sub_right, p.inner_eq (by decide), p.inner_eq (by decide)]
    ring

theorem continuous_frame : Continuous (frame : Triangle n → _) := by
  have h (i : Fin 3) : Continuous fun p : Triangle n => vec (p.pt i) :=
    continuous_vec.comp ((continuous_apply i).comp Params.continuous_pt)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact h 0
  · exact ((h 1).sub (h 2)).const_smul (√3)⁻¹

/-- The vertices `u`, `-u/2 + (√3/2)v`, `-u/2 - (√3/2)v` of the triangle of a frame `(u, v)`. -/
def vertex (f : Fin 2 → EuclideanSpace ℝ (Fin (n + 1))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ![(1 : ℝ), -(1 / 2), -(1 / 2)] i • f 0 + ![0, √3 / 2, -(√3 / 2)] i • f 1

theorem inner_vertex {f : Fin 2 → EuclideanSpace ℝ (Fin (n + 1))} (hf : f ∈ stiefel _ 2)
    (i j : Fin 3) : inner ℝ (vertex f i) (vertex f j) = if i = j then 1 else -(1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := mem_stiefel_two_iff.1 hf
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  simp only [vertex, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h0, h1, h2, real_inner_comm (f 0) (f 1)]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- The triangle of an orthonormal frame, with given weights. -/
def ofFrame (q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × simplexWeights 3) : Triangle n := by
  refine ⟨(fun i => GeoSphere.ofSphere ⟨vertex q.1.1 i, ?_⟩, q.2.1), q.2.2, fun i j hij => ?_⟩
  · rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← real_inner_self_eq_norm_sq, inner_vertex q.1.2, ite_eq_left rfl]
  · refine (inner_le_cos_iff two_pi_div_three_pos.le (by linarith [pi_pos])).1 ?_
    rw [cos_two_pi_div_three]
    exact ((inner_vertex q.1.2 i j).trans (ite_eq_right hij)).le

theorem vec_pt_ofFrame (q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × simplexWeights 3)
    (i : Fin 3) : vec ((ofFrame q).pt i) = vertex q.1.1 i := rfl

theorem wt_ofFrame (q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × simplexWeights 3) :
    (ofFrame q).wt = q.2.1 := rfl

theorem vertex_frame (p : Triangle n) (i : Fin 3) : vertex p.frame.1 i = vec (p.pt i) := by
  have h3 : √3 / 2 * (√3)⁻¹ = 1 / 2 := by field_simp
  have h : vertex p.frame.1 i = ![(1 : ℝ), -(1 / 2), -(1 / 2)] i • vec (p.pt 0) +
      ![0, √3 / 2, -(√3 / 2)] i • (√3)⁻¹ • (vec (p.pt 1) - vec (p.pt 2)) := rfl
  rw [h, p.vec_two]
  fin_cases i
  · simp
  · change (-(1 / 2) : ℝ) • vec (p.pt 0) + (√3 / 2) • (√3)⁻¹ •
      (vec (p.pt 1) - (-vec (p.pt 0) - vec (p.pt 1))) = vec (p.pt 1)
    rw [smul_smul, h3]
    module
  · change (-(1 / 2) : ℝ) • vec (p.pt 0) + (-(√3 / 2)) • (√3)⁻¹ •
      (vec (p.pt 1) - (-vec (p.pt 0) - vec (p.pt 1))) = vec (p.pt 2)
    rw [smul_smul, neg_mul, h3, p.vec_two]
    module

theorem frame_ofFrame (q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × simplexWeights 3) :
    (ofFrame q).frame = q.1 := by
  have h3 : √3 * (√3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change vec ((ofFrame q).pt 0) = q.1.1 0
    rw [vec_pt_ofFrame]
    simp [vertex]
  · change (√3)⁻¹ • (vec ((ofFrame q).pt 1) - vec ((ofFrame q).pt 2)) = q.1.1 1
    rw [vec_pt_ofFrame, vec_pt_ofFrame]
    change (√3)⁻¹ • (((-(1 / 2) : ℝ) • q.1.1 0 + (√3 / 2) • q.1.1 1) -
      ((-(1 / 2) : ℝ) • q.1.1 0 + (-(√3 / 2)) • q.1.1 1)) = q.1.1 1
    rw [show ((-(1 / 2) : ℝ) • q.1.1 0 + (√3 / 2) • q.1.1 1) -
      ((-(1 / 2) : ℝ) • q.1.1 0 + (-(√3 / 2)) • q.1.1 1) = √3 • q.1.1 1 by module, smul_smul,
      mul_comm, h3, one_smul]

variable (n) in
/-- **The triangles**: the parameters of laws with three atoms are pairs of an orthonormal
two-frame in `ℝⁿ⁺¹` and a point of the triangle. -/
def homeomorph : Triangle n ≃ₜ
    stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × simplexWeights 3 :=
  Continuous.homeoOfEquivCompactToT2 (f := {
    toFun p := (p.frame, ⟨p.wt, p.wt_mem⟩)
    invFun := ofFrame
    left_inv p := Params.ext (funext fun i => vec_injective (vertex_frame p i)) rfl
    right_inv q := Prod.ext (frame_ofFrame q) rfl })
    (continuous_frame.prodMk (Params.continuous_wt.subtype_mk _))

/-- The Stiefel manifold of two-frames in `ℝⁿ⁺¹` is locally Euclidean of dimension `2n - 1`. -/
theorem isLocallyEuclideanAt_stiefel (f : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2) :
    IsLocallyEuclideanAt f (2 * n - 1) := by
  have h := isLocallyEuclideanAt_of_chartedSpace
    (E := Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - (2 + 1).choose 2) → ℝ) f
  rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at h
  exact (show 2 * (n + 1) - (2 + 1).choose 2 = 2 * n - 1 by
    have h3 : Nat.choose (2 + 1) 2 = 3 := rfl
    omega) ▸ h

/-- For `n ≥ 1` the space of triangles has dimension at most `2n + 1`. -/
theorem hasCoveringDimLE (hn : 1 ≤ n) : HasCoveringDimLE (Triangle n) (2 * n + 1) := by
  have h1 : HasCoveringDimLE (stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2) (2 * n - 1) :=
    coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt fun f =>
      ⟨_, le_rfl, isLocallyEuclideanAt_stiefel f⟩)
  have h2 := hasCoveringDimLE_prod h1 (hasCoveringDimLE_simplexWeights 3 (by norm_num))
  exact (homeomorph n).isEmbedding.hasCoveringDimLE (h2.mono (by omega))

/-- The triangles with positive weights. -/
def positive (n : ℕ) : Set (Triangle n) := {p | ∀ i, 0 < p.wt i}

theorem isOpen_positive : IsOpen (positive n) := by
  simp only [positive, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp Params.continuous_wt)

/-- For `n ≥ 1` the triangles with positive weights are locally Euclidean of dimension `2n + 1`. -/
theorem isLocallyEuclideanAt (hn : 1 ≤ n) (p : positive n) :
    IsLocallyEuclideanAt p (2 * n + 1) := by
  let g : Triangle n → stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × (Fin 2 → ℝ) :=
    fun p => (p.frame, ![p.wt 0, p.wt 1])
  have hw (i : Fin 3) : Continuous fun p : Triangle n => p.wt i :=
    (continuous_apply i).comp Params.continuous_wt
  have hg : Continuous g := by
    refine continuous_frame.prodMk (continuous_pi fun i => ?_)
    fin_cases i
    · exact hw 0
    · exact hw 1
  have hinj : Function.Injective g := by
    intro p q h
    have h1 : p.frame = q.frame := congrArg Prod.fst h
    have h2 : p.wt 0 = q.wt 0 := congrFun (congrArg Prod.snd h) 0
    have h3 : p.wt 1 = q.wt 1 := congrFun (congrArg Prod.snd h) 1
    have hp := p.sum_wt
    have hq := q.sum_wt
    rw [Fin.sum_univ_three] at hp hq
    refine (homeomorph n).injective (Prod.ext h1 (Subtype.ext (funext fun i => ?_)))
    change p.wt i = q.wt i
    fin_cases i
    · exact h2
    · exact h3
    · change p.wt 2 = q.wt 2
      linarith
  have hr : range (g ∘ Subtype.val : positive n → _) =
      {q | 0 < q.2 0 ∧ 0 < q.2 1 ∧ q.2 0 + q.2 1 < 1} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      have hp := p.1.sum_wt
      rw [Fin.sum_univ_three] at hp
      refine ⟨p.2 0, p.2 1, ?_⟩
      change p.1.wt 0 + p.1.wt 1 < 1
      linarith [p.2 2]
    · rintro ⟨h0, h1, h2⟩
      have hpos : ∀ i, 0 < ![q.2 0, q.2 1, 1 - q.2 0 - q.2 1] i := by
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · change 0 < 1 - q.2 0 - q.2 1
          linarith
      refine ⟨⟨ofFrame (q.1, ⟨![q.2 0, q.2 1, 1 - q.2 0 - q.2 1], fun i => (hpos i).le, ?_⟩),
        hpos⟩, Prod.ext (frame_ofFrame _) (funext fun i => ?_)⟩
      · rw [Fin.sum_univ_three]
        change q.2 0 + q.2 1 + (1 - q.2 0 - q.2 1) = 1
        ring
      · fin_cases i <;> rfl
  have ho : IsOpen {q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 × (Fin 2 → ℝ) |
      0 < q.2 0 ∧ 0 < q.2 1 ∧ q.2 0 + q.2 1 < 1} := by
    have h (i : Fin 2) : Continuous fun q : stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 ×
        (Fin 2 → ℝ) => q.2 i := (continuous_apply i).comp continuous_snd
    exact (isOpen_lt continuous_const (h 0)).and ((isOpen_lt continuous_const (h 1)).and
      (isOpen_lt ((h 0).add (h 1)) continuous_const))
  have hemb : IsOpenEmbedding (g ∘ Subtype.val : positive n → _) :=
    ⟨(hg.isClosedEmbedding hinj).isEmbedding.comp .subtypeVal, hr ▸ ho⟩
  refine .of_map hemb ?_
  have h1 : IsLocallyEuclideanAt (g p.1).2 2 := by
    simpa using isLocallyEuclideanAt_finiteDimensional (g p.1).2
  have h2 := (isLocallyEuclideanAt_stiefel (g p.1).1).prod h1
  rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h2

end Triangle

/-! ### Laws with three atoms -/

theorem isClosed_card_support_le_two :
    IsClosed {μ : Thickening (GeoSphere n) (2 * π / 3) | μ.1.weights.support.card ≤ 2} := by
  have := (FiniteProbability.isOpen_lt_card_support (X := GeoSphere n) 2).preimage
    (continuous_subtype_val (p := fun μ : FiniteProbability (GeoSphere n) =>
      μ.weights.support ∈ complex (GeoSphere n) (2 * π / 3)))
  rw [← isOpen_compl_iff]
  convert this using 1
  ext μ
  simp

theorem exists_triangle {μ : Thickening (GeoSphere n) (2 * π / 3)}
    (h : 2 < μ.1.weights.support.card) : ∃ p ∈ Triangle.positive n, p.law = μ := by
  have h3 : μ.1.weights.support.card = 3 := le_antisymm (card_support_le_three le_rfl μ) h
  have h4 := Params.exists_law_eq μ
  rw [h3] at h4
  obtain ⟨p, hp, hpos⟩ := h4
  exact ⟨p, hpos, hp⟩

theorem card_support_law_of_positive {p : Triangle n} (hp : p ∈ Triangle.positive n) :
    p.law.1.weights.support.card = 3 := by
  classical
  have h : p.law.1.weights.support = Finset.univ.image p.pt := by
    ext x
    rw [p.mem_support_law two_pi_div_three_pos]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => and_iff_left (hp i).ne'
  rw [h, Finset.card_image_of_injective _ (p.injective_pt two_pi_div_three_pos)]
  simp

/-- The laws of an open set of triangles with positive weights form an open set. -/
theorem isOpen_image_law {W : Set (Triangle n)} (hW : IsOpen W) (hpos : W ⊆ Triangle.positive n) :
    IsOpen (Params.law '' W) := by
  let S : Set (Triangle n) := {p | ∃ σ : Equiv.Perm (Fin 3), Params.perm σ p ∈ W}
  have hS : IsOpen S := by
    have : S = ⋃ σ : Equiv.Perm (Fin 3), Params.perm σ ⁻¹' W := by ext; simp [S]
    rw [this]
    exact isOpen_iUnion fun σ => hW.preimage (Params.continuous_perm σ)
  have h : (Params.law '' W)ᶜ = {μ : Thickening (GeoSphere n) (2 * π / 3) |
      μ.1.weights.support.card ≤ 2} ∪ Params.law '' Sᶜ := by
    ext μ
    constructor
    · intro hμ
      by_cases h2 : μ.1.weights.support.card ≤ 2
      · exact Or.inl h2
      · obtain ⟨p, hp, rfl⟩ := exists_triangle (not_le.1 h2)
        refine Or.inr ⟨p, fun ⟨σ, hσ⟩ => hμ ⟨_, hσ, Params.law_perm two_pi_div_three_pos σ p⟩, rfl⟩
    · rintro (h2 | ⟨p, hp, rfl⟩) ⟨q, hq, hqμ⟩
      · rw [← hqμ, Set.mem_ofPred_eq, card_support_law_of_positive (hpos hq)] at h2
        omega
      · obtain ⟨σ, h3, h4⟩ := Params.exists_perm_of_law_eq two_pi_div_three_pos (hpos hq) hqμ
        refine hp ⟨σ, ?_⟩
        rwa [← show q = Params.perm σ p from Params.ext (funext h3) (funext h4)]
  rw [← isClosed_compl_iff, h]
  exact isClosed_card_support_le_two.union
    (hS.isClosed_compl.isCompact.image Params.continuous_law).isClosed

/-- **Laws with three atoms**: for `n ≥ 1` a law with three atoms has an open neighbourhood in
`AVR^m(Sⁿ; 2π/3)` that is homeomorphic to `ℝ²ⁿ⁺¹`. -/
theorem isLocallyEuclideanAt_two_pi_div_three (hn : 1 ≤ n)
    {μ : Thickening (GeoSphere n) (2 * π / 3)} (h : 2 < μ.1.weights.support.card) :
    IsLocallyEuclideanAt μ (2 * n + 1) := by
  obtain ⟨p, hp, rfl⟩ := exists_triangle h
  let O : Set (Triangle.positive n) :=
    {q | ∀ i, dist (q.1.pt i) (p.pt i) < 2 * π / 3 / 2}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt (Continuous.dist ?_ continuous_const)
      continuous_const
    exact (continuous_apply i).comp (Params.continuous_pt.comp continuous_subtype_val)
  have hpO : (⟨p, hp⟩ : Triangle.positive n) ∈ O := fun i => by
    rw [dist_self]
    exact half_pos two_pi_div_three_pos
  let f : O → Thickening (GeoSphere n) (2 * π / 3) := fun q => q.1.1.law
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (Params.continuous_law.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun a b hab => Subtype.ext (Subtype.ext (Params.eq_of_law_eq two_pi_div_three_pos
        a.1.2 a.2 b.2 hab))) fun W hW => ?_
    have h1 : f '' W = Params.law '' (Subtype.val '' (Subtype.val '' W)) := by
      rw [image_image, image_image]
    rw [h1]
    refine isOpen_image_law (Triangle.isOpen_positive.isOpenMap_subtype_val _
      (hO.isOpenMap_subtype_val _ hW)) ?_
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  exact IsLocallyEuclideanAt.map hf (x := ⟨⟨p, hp⟩, hpO⟩)
    (.of_map hO.isOpenEmbedding_subtypeVal (Triangle.isLocallyEuclideanAt hn ⟨p, hp⟩))

/-! ### Dimension -/

/-- The covering dimension of the round sphere `Sⁿ` is at most `n`. -/
theorem hasCoveringDimLE_geoSphere (n : ℕ) : HasCoveringDimLE (GeoSphere n) n := by
  have h : HasCoveringDimLE (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    refine coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt fun x =>
      ⟨n, le_rfl, ?_⟩)
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  exact (GeoSphere.homeomorph n).isEmbedding.hasCoveringDimLE h

theorem pack_geoSphere_two_pi_div_three_le (n : ℕ) : pack (GeoSphere n) (2 * π / 3) ≤ 3 := by
  refine pack_le fun T hT => ?_
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hc : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, hx⟩)
    -- the uniform law on `T`
    let e := T.equivFin.symm
    let p : Params (GeoSphere n) (2 * π / 3) T.card :=
      ⟨(fun i => (e i : GeoSphere n), fun _ => (T.card : ℝ)⁻¹), ⟨fun _ => by positivity, by
        simp [hc.ne']⟩, fun i j hij => hT _ (e i).2 _ (e j).2
          fun h => hij (e.injective (Subtype.ext h))⟩
    refine (Finset.card_le_card fun y hy => ?_).trans (card_support_le_three le_rfl p.law)
    refine (p.mem_support_law two_pi_div_three_pos).2 ⟨e.symm ⟨y, hy⟩, ?_, by
      change (T.card : ℝ)⁻¹ ≠ 0; positivity⟩
    change (e (e.symm ⟨y, hy⟩) : GeoSphere n) = y
    rw [e.apply_symm_apply]

/-- For `n ≥ 1` the covering dimension of `AVR^m(Sⁿ; 2π/3)` is at most `2n + 1`. -/
theorem hasCoveringDimLE_two_pi_div_three (hn : 1 ≤ n) :
    HasCoveringDimLE (Thickening (GeoSphere n) (2 * π / 3)) (2 * n + 1) := by
  refine hasCoveringDimLE_of_params two_pi_div_three_pos fun m hm hmp => ?_
  have h3 := hmp.trans (pack_geoSphere_two_pi_div_three_le n)
  interval_cases m
  · exact (hasCoveringDimLE_params (hasCoveringDimLE_geoSphere n) le_rfl).mono (by omega)
  · exact (hasCoveringDimLE_params (hasCoveringDimLE_geoSphere n) (by norm_num)).mono (by omega)
  · exact Triangle.hasCoveringDimLE hn

/-- For `n ≥ 1` there is a law with three equal weights. -/
theorem exists_mem_positive (hn : 1 ≤ n) : ∃ p : Triangle n, ∀ i, p.wt i = 1 / 3 := by
  obtain ⟨f, hf⟩ := (nonempty_stiefel (E := EuclideanSpace ℝ (Fin (n + 1))) (k := 2)).2
    (by simpa using hn)
  exact ⟨Triangle.ofFrame (⟨f, hf⟩, ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩), fun _ => rfl⟩

/-- **The covering dimension of `AVR^m(Sⁿ; 2π/3)`** is `2n + 1` for `n ≥ 1`. -/
theorem coveringDim_two_pi_div_three (hn : 1 ≤ n) :
    coveringDim (Thickening (GeoSphere n) (2 * π / 3)) = 2 * n + 1 := by
  refine le_antisymm
    (by exact_mod_cast coveringDim_le_iff.2 (hasCoveringDimLE_two_pi_div_three hn)) ?_
  obtain ⟨p, hp⟩ := exists_mem_positive hn
  have h := (isLocallyEuclideanAt_two_pi_div_three hn (μ := p.law) (by
    rw [card_support_law_of_positive fun i => by rw [hp i]; norm_num]
    norm_num)).le_coveringDim
  exact_mod_cast h

/-- **Čech cohomology at scale `2π/3`**: for `n ≥ 1` the Čech cohomology of `AVR^m(Sⁿ; 2π/3)` with
coefficients in every module vanishes in all degrees `k ≥ 2n + 2` (Theorem 7.1 of arXiv:2503.08862,
for Čech cohomology). -/
theorem subsingleton_cohomology_two_pi_div_three (hn : 1 ≤ n) {R : Type} [CommRing R]
    (A : ModuleCat.{0} R) {k : ℕ} (hk : 2 * n + 2 ≤ k) :
    Subsingleton (Cech.cohomology PUnit.{1} (Thickening (GeoSphere n) (2 * π / 3)) ∅ A k) :=
  Cech.subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2
    (hasCoveringDimLE_two_pi_div_three hn)) _ A (by omega)

end TopComb.AntiVietorisRips
