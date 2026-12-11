module

public import TopComb.MW.GenPos.Affine
public import TopComb.MW.LinearFrame.Bridge.PushOff
public import TopComb.PLMfd.Link

@[expose] public section

/-!
# Push-off of a sphere off an obstacle inside a PL manifold: `k = 0`

**Endpoint** `TopComb.MW.LinearFrame.pushOffStmt_zero : TopComb.MW.LinearFrame.PushOffStmt 0` (the
statement of `MW/LinearFrame/Bridge/PushOff.lean`). Here `∂I¹` is two points `yp ≠ yn` of the
obstacle `Ξ`, and the annulus is two short straight segments.

**The general step** (`TopComb.MW.GenPosFam.exists_generic_segment`), stated for later use with
`k ≥ 1`. Let `y` be a point of a PL `m`-manifold `M ⊆ ℝ^s`, and let `𝓡` be finitely many affine
subspaces of dimension `≤ m - 2`. Then there is a point `z` near `y` such that:
* the segment `[y, z]` lies in `M`;
* `(y, z]` misses every member of `𝓡`.

Proof:
* Triangulate `M` with `y` as a vertex. The star of `y` is a neighbourhood of `y` in `M`, and
  every segment from `y` to a point of the star lies in one simplex.
* A neighbourhood of a point in a PL `m`-ball is not covered by finitely many affine subspaces of
  dimension `< m` (`TopComb.MW.GenPosFam.not_dimLE_of_mem_nhdsWithin`). Pull it back by the chart to
  the cube, where it contains an open ball.
* So the star contains a point `z` outside the subspaces `Q ⊔ {y}` (`Q ∈ 𝓡`), which have
  dimension `≤ m - 1`. If `y + t (z - y) ∈ Q` with `t > 0`, then `z ∈ Q ⊔ {y}`.

The covering subspaces of `Ξ` (`DimLE Ξ (w + 1)`, `w + 3 ≤ m`) and of `O ∩ M`
(`DimLE (m - 3)`) qualify.
-/

noncomputable section

open Set Metric Module Geometry Topology TopComb

namespace TopComb.MW

namespace GenPosFam

variable {s : ℕ}

/-! ### Thin sets -/

/-- A set containing an open ball of `ℝ^m` is not covered by finitely many affine subspaces of
dimension `< m`. -/
theorem not_dimLE_of_ball_subset {m : ℕ} {S : Set (Fin m → ℝ)} {p : Fin m → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hS : ball p ρ ⊆ S) : ¬ DimLE S ((m : ℤ) - 1) := by
  rintro ⟨n, Q, hSQ, hQ⟩
  have hO : ∀ v ∈ (⊤ : Submodule ℝ (Fin m → ℝ)), ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      p + t • v ∈ ball p ρ := by
    intro v _
    refine ⟨ρ / (‖v‖ + 1), div_pos hρ (by positivity), fun t ht => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    calc t * ‖v‖ ≤ ρ / (‖v‖ + 1) * ‖v‖ := by gcongr; exact ht.2.le
      _ < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  have hQ' : ∀ i, ¬ (⊤ : Submodule ℝ (Fin m → ℝ)) ≤ (Q i).direction := fun i htop => by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at h1
    have := hQ i
    omega
  obtain ⟨c, hc, hcQ⟩ := exists_mem_forall_not_mem hO Q hQ'
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hSQ (hS hc))
  exact hcQ i hi

/-- A neighbourhood of a point of the unit cube `[0,1]^m` within the cube is not covered by
finitely many affine subspaces of dimension `< m`. -/
theorem not_dimLE_of_mem_nhdsWithin_unitCube {m : ℕ} {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ unitCube m)
    {S : Set (Fin m → ℝ)} (hS : S ∈ 𝓝[unitCube m] x₀) : ¬ DimLE S ((m : ℤ) - 1) := by
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhdsWithin_iff.1 hS
  set c : Fin m → ℝ := fun _ => 1 / 2
  set l : ℝ := min 1 (r / 2)
  have hl : 0 < l := lt_min one_pos (half_pos hr)
  set p : Fin m → ℝ := x₀ + l • (c - x₀)
  have hx₀i : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1 := fun i => ⟨hx₀.1 i, hx₀.2 i⟩
  refine not_dimLE_of_ball_subset (p := p) (half_pos hl) fun q hq => hrS ⟨?_, ?_⟩
  · -- `ball p (l/2) ⊆ ball x₀ r`
    rw [mem_ball] at hq ⊢
    have hpx : dist p x₀ ≤ l / 2 := by
      rw [dist_eq_norm]
      simp only [p, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
      have : ‖c - x₀‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
        simp only [c, Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx₀i i]
      nlinarith
    calc dist q x₀ ≤ dist q p + dist p x₀ := dist_triangle _ _ _
      _ < l / 2 + l / 2 := add_lt_add_of_lt_of_le hq hpx
      _ = l := by ring
      _ ≤ r / 2 := min_le_right _ _
      _ < r := half_lt_self hr
  · -- `ball p (l/2) ⊆ [0,1]^m`
    have hl1 : l ≤ 1 := min_le_left _ _
    have hpi : ∀ i, |q i - p i| < l / 2 := fun i => by
      have := lt_of_le_of_lt (norm_le_pi_norm (q - p) i) (by rwa [← dist_eq_norm])
      simpa [Real.norm_eq_abs] using this
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (abs_lt.1 (hpi i)).1
      have : p i = x₀ i + l * (1 / 2 - x₀ i) := by simp [p, c]
      simp only [Pi.zero_apply]
      nlinarith [hx₀i i]
    · have h1 := (abs_lt.1 (hpi i)).2
      have : p i = x₀ i + l * (1 / 2 - x₀ i) := by simp [p, c]
      simp only [Pi.one_apply]
      nlinarith [hx₀i i]

/-- The image of a set of dimension `≤ k` under a map piecewise affine on a superset. -/
theorem dimLE_image_of_isPiecewiseAffineOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {V S : Set E} (hg : TauCeti.IsPiecewiseAffineOn g V) (hSV : S ⊆ V) {k : ℤ}
    (hS : DimLE S k) : DimLE (g '' S) k := by
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  have hsub : g '' S ⊆ ⋃ i ∈ (univ : Set (Fin n)), (A i).toAffineMap '' S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSV hx))
    exact mem_biUnion (mem_univ i) ⟨x, hx, (heq i ⟨hSV hx, hi⟩).symm⟩
  exact (DimLE.biUnion finite_univ fun i _ => hS.image (A i).toAffineMap).mono hsub le_rfl

/-- **PL balls are not thin.** A neighbourhood of a point of a PL `m`-ball within the ball is not
covered by finitely many affine subspaces of dimension `< m`. -/
theorem not_dimLE_of_mem_nhdsWithin {m : ℕ} {B N : Set (Fin s → ℝ)} (hB : IsPLBallE m B)
    {y : Fin s → ℝ} (hy : y ∈ B) (hN : N ∈ 𝓝[B] y) : ¬ DimLE N ((m : ℤ) - 1) := by
  intro hdim
  obtain ⟨e⟩ := hB
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hx₀ : g y ∈ unitCube m := by rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  set x₀ := g y
  have hfx₀ : f x₀ = y := by
    have h1 : x₀ = (e.toHomeomorph.symm ⟨y, hy⟩ : Fin m → ℝ) := hge ⟨y, hy⟩
    rw [h1, hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]
    simp
  have hfB : MapsTo f (unitCube m) B := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hgf : ∀ x ∈ unitCube m, g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge ⟨_, (e.toHomeomorph ⟨x, hx⟩).2⟩]
    simp
  obtain ⟨V, hV, hgV⟩ := TauCeti.isPLOn_iff.1 hg y hy
  have hNV : N ∩ V ∈ 𝓝[B] y := Filter.inter_mem hN hV
  have hS : unitCube m ∩ f ⁻¹' (N ∩ V) ∈ 𝓝[unitCube m] x₀ := by
    have hc : ContinuousWithinAt f (unitCube m) x₀ := hf.continuousOn x₀ hx₀
    have h1 : f ⁻¹' (N ∩ V) ∈ 𝓝[unitCube m] x₀ :=
      hc.preimage_mem_nhdsWithin' (nhdsWithin_mono _ (image_subset_iff.2 hfB) (hfx₀ ▸ hNV))
    exact Filter.inter_mem self_mem_nhdsWithin h1
  refine not_dimLE_of_mem_nhdsWithin_unitCube hx₀ hS ?_
  have himg := dimLE_image_of_isPiecewiseAffineOn hgV inter_subset_right
    (hdim.mono inter_subset_left le_rfl)
  refine himg.mono (fun x hx => ⟨f x, hx.2, hgf x hx.1⟩) le_rfl

/-! ### The generic segment -/

/-- The join of an affine subspace with a point has dimension at most one more. -/
theorem finrank_sup_affineSpan_singleton_le (Q : AffineSubspace ℝ (Fin s → ℝ))
    (y : Fin s → ℝ) :
    finrank ℝ (Q ⊔ affineSpan ℝ {y}).direction ≤ finrank ℝ Q.direction + 1 := by
  rcases (Q : Set (Fin s → ℝ)).eq_empty_or_nonempty with hQ | ⟨p, hp⟩
  · rw [(AffineSubspace.coe_eq_bot_iff Q).1 hQ, bot_sup_eq, direction_affineSpan,
      vectorSpan_singleton, finrank_bot]
    omega
  · rw [AffineSubspace.direction_sup hp (mem_affineSpan ℝ (mem_singleton y)),
      direction_affineSpan, vectorSpan_singleton, sup_bot_eq]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    have := finrank_span_le_card (R := ℝ) ({y -ᵥ p} : Set (Fin s → ℝ))
    simpa using this

/-- **The generic segment.** Near a point `y` of a PL `m`-manifold there is a point `z` such that
`[y, z] ⊆ M`, `(y, z]` misses finitely many affine subspaces of dimension `≤ m - 2`, and `z`
avoids finitely many affine subspaces of dimension `≤ m - 1`. -/
theorem exists_generic_segment {m : ℕ} {M : Set (Fin s → ℝ)} (hM : IsPLManifold m M)
    {y : Fin s → ℝ} (hy : y ∈ M) {𝓡 𝓢 : Set (AffineSubspace ℝ (Fin s → ℝ))} (h𝓡 : 𝓡.Finite)
    (h𝓢 : 𝓢.Finite) (h𝓡dim : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 2 ≤ m)
    (h𝓢dim : ∀ Q ∈ 𝓢, finrank ℝ Q.direction + 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist z y < ε ∧ segment ℝ y z ⊆ M ∧
      (∀ Q ∈ 𝓡, ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap y z t ∉ Q) ∧ ∀ Q ∈ 𝓢, z ∉ Q := by
  classical
  -- a triangulation with `y` as a vertex
  obtain ⟨K, hK, hKy, -⟩ := hM.1.exists_triangulation (ι := Unit) (M := Empty)
    (Y := fun _ => ({y} : Set (Fin s → ℝ)))
    (fun _ => by
      have := isCompactPolyhedron_convexHull_finset ({y} : Finset (Fin s → ℝ))
      simpa using this)
    (fun _ => singleton_subset_iff.2 hy) (F := ℝ) (f := Empty.elim) (fun e => e.elim)
  have hyK : y ∈ K.vertices := by
    have hy' : y ∈ (subcomplexIn K {y}).space := by rw [(hKy ()).2]; rfl
    obtain ⟨t, ⟨ht, htY⟩, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy'
    have hty : t = {y} := by
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
      have hvy : v = y := htY (subset_convexHull ℝ _ hv)
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hvy ▸ hv, fun w hw => ?_⟩
      exact htY (subset_convexHull ℝ _ hw)
    rw [SimplicialComplex.mem_vertices]
    exact hty ▸ ht
  have hstar : (faceStar K {y}).space ∈ 𝓝[M] y := by
    have := faceStar_mem_nhdsWithin hK.1 hyK
    rwa [hK.2] at this
  obtain ⟨B, hBM, hB, hBy⟩ := hM.2 y hy
  have hyB : y ∈ B := mem_of_mem_nhdsWithin hy hBy
  have hN : (faceStar K {y}).space ∩ ball y ε ∩ B ∈ 𝓝[B] y :=
    Filter.inter_mem (Filter.inter_mem (nhdsWithin_mono _ hBM hstar)
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hε))) self_mem_nhdsWithin
  -- the bad subspaces
  set bad : Set (AffineSubspace ℝ (Fin s → ℝ)) :=
    ((fun Q => Q ⊔ affineSpan ℝ {y}) '' 𝓡) ∪ 𝓢
  have hbad : bad.Finite := (h𝓡.image _).union h𝓢
  have hbaddim : DimLE (⋃ Q ∈ bad, (Q : Set (Fin s → ℝ))) ((m : ℤ) - 1) := by
    refine DimLE.biUnion hbad fun Q hQ => dimLE_of_subset subset_rfl ?_
    rcases hQ with ⟨Q', hQ', rfl⟩ | hQ
    · have h1 := finrank_sup_affineSpan_singleton_le Q' y
      have h2 := h𝓡dim Q' hQ'
      dsimp only
      omega
    · have := h𝓢dim Q hQ
      omega
  obtain ⟨z, hz, hzbad⟩ : ∃ z ∈ (faceStar K {y}).space ∩ ball y ε ∩ B,
      z ∉ ⋃ Q ∈ bad, (Q : Set (Fin s → ℝ)) := by
    by_contra hcon
    push Not at hcon
    exact not_dimLE_of_mem_nhdsWithin hB hyB hN (hbaddim.mono hcon le_rfl)
  obtain ⟨⟨hzstar, hzball⟩, -⟩ := hz
  refine ⟨z, mem_ball.1 hzball, ?_, fun Q hQ t ht hmem => ?_, fun Q hQ hzQ => ?_⟩
  · -- the segment lies in one simplex of the star
    obtain ⟨ρ, ⟨hρ, hρy⟩, hzρ⟩ := SimplicialComplex.mem_space_iff.1 hzstar
    have hsub : segment ℝ y z ⊆ convexHull ℝ ((ρ ∪ {y} : Finset (Fin s → ℝ)) : Set _) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (convexHull_mono (by simp) hzρ)
    exact hsub.trans (hK.2 ▸ K.convexHull_subset_space hρy)
  · -- `(y, z]` misses `Q`: otherwise `z ∈ Q ⊔ {y}`
    apply hzbad
    refine mem_iUnion₂.2 ⟨Q ⊔ affineSpan ℝ {y}, Or.inl ⟨Q, hQ, rfl⟩, ?_⟩
    set M' := Q ⊔ affineSpan ℝ {y}
    have hyM : y ∈ M' := le_sup_right (a := Q) (mem_affineSpan ℝ (mem_singleton y))
    have hpM : AffineMap.lineMap y z t ∈ M' := le_sup_left (b := affineSpan ℝ {y}) hmem
    have hdir : t⁻¹ • (AffineMap.lineMap y z t -ᵥ y) ∈ M'.direction :=
      M'.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hpM hyM)
    have heq : t⁻¹ • (AffineMap.lineMap y z t -ᵥ y) +ᵥ y = z := by
      rw [AffineMap.lineMap_vsub_left, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul,
        vsub_vadd]
    rw [← heq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hyM
  · exact hzbad (mem_iUnion₂.2 ⟨Q, Or.inr hQ, hzQ⟩)

end GenPosFam

namespace LinearFrame

open GenPosFam

/-- **`PushOffStmt 0` holds**: two short generic segments. -/
theorem pushOffStmt_zero : PushOffStmt 0 := by
  intro s m w M Ξ O hM _ hwm _ hΞdim hΞM hΞball _ hOdim u _ hu huΞ
  classical
  -- the two points of `∂I¹`
  set ep : Fin (0 + 1) → ℝ := fun _ => 1
  set en : Fin (0 + 1) → ℝ := fun _ => -1
  have hsph : ∀ x : Fin (0 + 1) → ℝ, x ∈ CubeBd (0 + 1) ↔ |x 0| = 1 := by
    intro x
    rw [CubeBd, mem_sphere_zero_iff_norm]
    have : ‖x‖ = ‖x 0‖ := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
        rw [show i = 0 from Fin.ext (by omega)]
      · exact norm_le_pi_norm x 0
    rw [this, Real.norm_eq_abs]
  have hep : ep ∈ CubeBd (0 + 1) := (hsph ep).2 (by simp [ep])
  have hen : en ∈ CubeBd (0 + 1) := (hsph en).2 (by simp [en])
  have hxp : ∀ x ∈ CubeBd (0 + 1), 0 ≤ x 0 → x = ep := fun x hx h0 => by
    funext i
    rw [show i = 0 from Fin.ext (by omega)]
    have := (hsph x).1 hx
    simp only [ep]
    rcases abs_eq (zero_le_one' ℝ) |>.1 this with h | h <;> linarith
  have hxn : ∀ x ∈ CubeBd (0 + 1), ¬ 0 ≤ x 0 → x = en := fun x hx h0 => by
    funext i
    rw [show i = 0 from Fin.ext (by omega)]
    have := (hsph x).1 hx
    simp only [en]
    rcases abs_eq (zero_le_one' ℝ) |>.1 this with h | h <;> linarith
  set yp := u ep
  set yn := u en
  have hne : yp ≠ yn := fun h => by
    have := hu hep hen h
    have := congrFun this 0
    simp [ep, en] at this
    linarith
  -- the subspaces to avoid
  obtain ⟨nΞ, QΞ, hΞQ, hQΞ⟩ := hΞdim
  obtain ⟨nO, QO, hOQ, hQO⟩ := hOdim
  set 𝓡 : Set (AffineSubspace ℝ (Fin s → ℝ)) := range QΞ ∪ range QO
  have h𝓡 : 𝓡.Finite := (finite_range _).union (finite_range _)
  have h𝓡dim : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 2 ≤ m := by
    rintro Q (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := hQΞ i; omega
    · have := hQO i; omega
  have hmiss : ∀ p ∈ M, (∀ Q ∈ 𝓡, p ∉ Q) → p ∉ Ξ ∪ O := by
    rintro p hpM h𝓡p (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hΞQ hp)
      exact h𝓡p _ (Or.inl ⟨i, rfl⟩) hi
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hOQ ⟨hp, hpM⟩)
      exact h𝓡p _ (Or.inr ⟨i, rfl⟩) hi
  -- a segment at each point
  have hseg : ∀ y ∈ Ξ, ∀ ε > 0, ∃ z, dist z y < ε ∧ z ≠ y ∧ segment ℝ y z ⊆ M ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap y z t ∉ Ξ ∪ O := by
    intro y hy ε hε
    obtain ⟨z, hzd, hzM, hz𝓡, hz𝓢⟩ := exists_generic_segment hM (hΞM hy) h𝓡
      (finite_singleton (affineSpan ℝ {y})) h𝓡dim
      (by
        rintro Q rfl
        rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
        omega)
      hε
    refine ⟨z, hzd, fun h => hz𝓢 _ rfl (by rw [h]; exact mem_affineSpan ℝ (mem_singleton y)), hzM,
      fun t ht => hmiss _ (hzM ?_) fun Q hQ => hz𝓡 Q hQ t ht⟩
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  set δ := dist yp yn / 3
  have hδ : 0 < δ := div_pos (dist_pos.2 hne) (by norm_num)
  have hbp : ‖yp‖ < 1 := mem_ball_zero_iff.1 (hΞball (huΞ hep))
  have hbn : ‖yn‖ < 1 := mem_ball_zero_iff.1 (hΞball (huΞ hen))
  obtain ⟨zp, hzpd, hzpne, hzpM, hzp⟩ := hseg yp (huΞ hep) (min δ (1 - ‖yp‖))
    (lt_min hδ (by linarith))
  obtain ⟨zn, hznd, hznne, hznM, hzn⟩ := hseg yn (huΞ hen) (min δ (1 - ‖yn‖))
    (lt_min hδ (by linarith))
  -- points of a segment are close to its start
  have hnear : ∀ (y z : Fin s → ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      dist (AffineMap.lineMap y z t) y ≤ dist z y := fun y z t ht => by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  set A : (Fin (0 + 1) → ℝ) × ℝ → Fin s → ℝ := fun p =>
    if 0 ≤ p.1 0 then AffineMap.lineMap yp zp p.2 else AffineMap.lineMap yn zn p.2
  -- the affine pieces
  let aff : (Fin s → ℝ) → (Fin s → ℝ) → ((Fin (0 + 1) → ℝ) × ℝ) →ᴬ[ℝ] (Fin s → ℝ) := fun y z =>
    { toAffineMap := (LinearMap.smulRight (LinearMap.snd ℝ (Fin (0 + 1) → ℝ) ℝ) (z - y)).toAffineMap +
        AffineMap.const ℝ _ y
      cont := by
        change Continuous fun p : (Fin (0 + 1) → ℝ) × ℝ => p.2 • (z - y) + y
        fun_prop }
  have haff : ∀ y z p, aff y z p = AffineMap.lineMap y z p.2 := fun y z p => by
    change p.2 • (z - y) + y = _
    rw [AffineMap.lineMap_apply]
    rfl
  let g : ((Fin (0 + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
    { toAffineMap := ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (0 + 1) => ℝ) 0).comp
        (LinearMap.fst ℝ (Fin (0 + 1) → ℝ) ℝ)).toAffineMap
      cont := by
        change Continuous fun p : (Fin (0 + 1) → ℝ) × ℝ => p.1 0
        fun_prop }
  have hg : ∀ p, g p = p.1 0 := fun _ => rfl
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · -- piecewise affine
    refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Bool)
      (C := fun b => if b then {p | -(g p) ≤ 0} else {p | g p ≤ 0})
      (A := fun b => if b then aff yp zp else aff yn zn) (fun b => ?_) (fun p _ => ?_)
      (fun b p hp => ?_)
    · cases b
      · exact TauCeti.isConvexPolyhedron_setOf_le g
      · exact TauCeti.isConvexPolyhedron_setOf_le (-g)
    · rcases le_total 0 (p.1 0) with h | h
      · exact mem_iUnion.2 ⟨true, by simp [hg, h]⟩
      · exact mem_iUnion.2 ⟨false, by simp [hg, h]⟩
    · obtain ⟨⟨hp1, -⟩, hp⟩ := hp
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, hg] at hp ⊢
        have hx := hxn p.1 hp1
        by_cases h0 : 0 ≤ p.1 0
        · have h1 : p.1 0 = 0 := le_antisymm hp h0
          have := (hsph p.1).1 hp1
          rw [h1, abs_zero] at this
          exact absurd this zero_ne_one
        · simp only [A, h0, ↓reduceIte, haff]
      · simp only [↓reduceIte, mem_ofPred_eq, hg, neg_nonpos] at hp ⊢
        simp only [A, hp, ↓reduceIte, haff]
  · -- injective
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ h
    simp only [A] at h
    have hlm : ∀ (y z : Fin s → ℝ), z ≠ y → ∀ t t' : ℝ,
        AffineMap.lineMap y z t = AffineMap.lineMap y z t' → t = t' := by
      intro y z hzy t t' h
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_right_cancel_iff] at h
      have h2 : (t - t') • (z -ᵥ y) = 0 := by rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.1 h2 with h1 | h1
      · linarith
      · exact absurd (vsub_eq_zero_iff_eq.1 h1) hzy
    -- distance estimates
    have hdp : ∀ t ∈ Icc (0 : ℝ) 1, dist (AffineMap.lineMap yp zp t) yp < δ := fun t ht =>
      (hnear _ _ t ht).trans_lt (hzpd.trans_le (min_le_left _ _))
    have hdn : ∀ t ∈ Icc (0 : ℝ) 1, dist (AffineMap.lineMap yn zn t) yn < δ := fun t ht =>
      (hnear _ _ t ht).trans_lt (hznd.trans_le (min_le_left _ _))
    have hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap yp zp t ≠ AffineMap.lineMap yn zn t' := fun t ht t' ht' heq => by
      have h1 := hdp t ht
      have h2 := hdn t' ht'
      rw [heq] at h1
      have := dist_triangle_left yp yn (AffineMap.lineMap yn zn t')
      have hpos : 0 < dist yp yn := dist_pos.2 hne
      simp only [δ] at h1 h2
      linarith
    by_cases h0 : 0 ≤ x 0 <;> by_cases h0' : 0 ≤ x' 0 <;> simp only [h0, h0', ↓reduceIte] at h
    · rw [hxp x hx h0, hxp x' hx' h0', hlm _ _ hzpne t t' h]
    · exact (hfar t ht t' ht' h).elim
    · exact (hfar t' ht' t ht h.symm).elim
    · rw [hxn x hx h0, hxn x' hx' h0', hlm _ _ hznne t t' h]
  · -- starts at `u`
    intro x hx
    simp only [A]
    by_cases h0 : 0 ≤ x 0
    · simp only [h0, ↓reduceIte]
      rw [AffineMap.lineMap_apply_zero, hxp x hx h0]
    · simp only [h0, ↓reduceIte]
      rw [AffineMap.lineMap_apply_zero, hxn x hx h0]
  · -- into `M ∩ ball 0 1`
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hball : ∀ (y z : Fin s → ℝ), ‖y‖ < 1 → dist z y < 1 - ‖y‖ →
        AffineMap.lineMap y z t ∈ ball (0 : Fin s → ℝ) 1 := fun y z hy hz => by
      rw [mem_ball_zero_iff]
      have h1 := hnear y z t ht
      have h2 := norm_le_norm_add_norm_sub' (AffineMap.lineMap y z t) y
      rw [← dist_eq_norm] at h2
      linarith
    have hseg' : ∀ (y z : Fin s → ℝ), AffineMap.lineMap y z t ∈ segment ℝ y z := fun y z => by
      rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
    simp only [A]
    by_cases h0 : 0 ≤ x 0
    · simp only [h0, ↓reduceIte]
      exact ⟨hzpM (hseg' _ _), hball _ _ hbp (hzpd.trans_le (min_le_right _ _))⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨hznM (hseg' _ _), hball _ _ hbn (hznd.trans_le (min_le_right _ _))⟩
  · -- meets `Ξ ∪ O` only in `u`
    rintro _ ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, hmem⟩
    simp only [A] at hmem ⊢
    by_cases h0 : 0 ≤ x 0
    · simp only [h0, ↓reduceIte] at hmem ⊢
      rcases ht.1.eq_or_lt with h | h
      · rw [show t = 0 from h.symm, AffineMap.lineMap_apply_zero]; exact ⟨ep, hep, rfl⟩
      · exact (hzp t ⟨h, ht.2⟩ hmem).elim
    · simp only [h0, ↓reduceIte] at hmem ⊢
      rcases ht.1.eq_or_lt with h | h
      · rw [show t = 0 from h.symm, AffineMap.lineMap_apply_zero]; exact ⟨en, hen, rfl⟩
      · exact (hzn t ⟨h, ht.2⟩ hmem).elim

end LinearFrame

end TopComb.MW
