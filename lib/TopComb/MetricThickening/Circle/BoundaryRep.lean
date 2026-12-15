module

public import TopComb.MetricThickening.Circle.FaceDiameter
public import TopComb.MetricThickening.Circle.OddMaps
public import TopComb.MetricThickening.FiniteProbability

@[expose] public section

/-!
# Boundary points of `B_2` and `B_4` as laws on the circle

Section 5 of arXiv:1907.06276 defines the map `ι : ∂B_{2k} → VR^m(S¹; r)` by
`ι(Σ λ_i sm_{2k}(t_i)) = Σ λ_i δ_{t_i}` for a convex combination with all `λ_i > 0` over the
vertices of a face; it is well defined by Corollary 12. For `k ∈ {1, 2}` this file proves the facts
behind that definition, for finitely supported probability laws `μ` on the geodesic circle
(`TopComb.FiniteProbability (GeoSphere 1)`) and the point `Σ_y μ(y) sm_{2k}(y)` of `B_{2k}`:

* every boundary point `x` of `B_{2k}` is `Σ_y μ(y) sm_{2k}(y)` for exactly one law `μ`
  (`exists_unique_rep_of_mem_frontier`, `exists_unique_rep_of_mem_frontier_two`,
  `exists_unique_rep_of_mem_frontier_one`);
* the support of such a law has diameter at most `2π(k − 1)/(2k − 1)` on the circle, that is,
  `2π/3` for `k = 2` (`dist_le_of_mem_support_rep`, `dist_le_of_mem_support_rep_two`), and it is
  a single point for `k = 1` (`rep_eq_dirac_of_mem_frontier_one`);
* its support lies in the vertex set of a proper face, whose moment points are affinely
  independent (`exists_face_vertices_of_mem_frontier`).

Uniqueness holds among all finitely supported probability laws, not only among those supported on
a face: if `x` is a boundary point, a supporting raked polynomial is maximal at every point of the
support of any law representing `x`.
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb TopComb.Circle TopComb.Rips

/-- The point `circlePoint t` of the geodesic circle depends only on the angle `t` modulo `2π`. -/
theorem circlePoint_congr_angle {s t : ℝ} (h : (s : Real.Angle) = t) :
    circlePoint s = circlePoint t := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hs : s = t + n * (2 * π) := by linarith
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, hs, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- If a linear functional is at most `M` on `sm_{2k}(S¹)` and equals `M` at
`x = Σ_y μ(y) sm_{2k}(y)`, it equals `M` at every point of the support of `μ`. -/
theorem inner_eq_of_mem_support {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k))} {M : ℝ}
    (hle : ∀ y, inner ℝ z (symMomentGeo k y) ≤ M) (μ : FiniteProbability (GeoSphere 1))
    (hμ : inner ℝ z (μ.weights.sum fun y a => a • symMomentGeo k y) = M) :
    ∀ y ∈ μ.weights.support, inner ℝ z (symMomentGeo k y) = M := by
  classical
  have htot : ∑ y ∈ μ.weights.support, μ.weights y = 1 := μ.total
  have hsum : ∑ y ∈ μ.weights.support, μ.weights y * (M - inner ℝ z (symMomentGeo k y)) = 0 := by
    rw [Finsupp.sum, inner_sum] at hμ
    simp only [inner_smul_right] at hμ
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htot, one_mul, hμ, sub_self]
  intro y hy
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (μ.nonneg y) (sub_nonneg.2 (hle y))).1 hsum y hy
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (Finsupp.mem_support_iff.1 hy)
  · linarith

/-- Affine independence on a finite set, in terms of sums over that set. -/
theorem AffineIndepOn.eq_zero_of_finset_sum {ι P : Type*} [AddCommGroup P] [Module ℝ P]
    {p : ι → P} {V : Finset ι} (h : AffineIndepOn ℝ p (V : Set ι)) {w : ι → ℝ}
    (hw : ∑ i ∈ V, w i = 0) (hwp : ∑ i ∈ V, w i • p i = 0) : ∀ i ∈ V, w i = 0 := by
  intro i hi
  have h' := affineIndependent_iff.1 h Finset.univ (fun j => w j)
    (by rw [← hw]; exact Finset.sum_coe_sort V w)
    (by rw [← hwp]; exact Finset.sum_coe_sort V (fun j => w j • p j))
  exact h' ⟨i, hi⟩ (Finset.mem_univ _)

/-- A boundary point `x` of `B_{2k}`, `k ∈ {1, 2}`, lies in the convex hull of the moment points of
a finite set `V` of points of the circle, affinely independent and of diameter at most
`2π(k − 1)/(2k − 1)`, which contains the support of every law representing `x`. -/
theorem exists_face_vertices_of_mem_frontier {k : ℕ} (hk : k = 1 ∨ k = 2)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ frontier (orbitope k)) :
    ∃ V : Finset (GeoSphere 1), AffineIndepOn ℝ (symMomentGeo k) (V : Set (GeoSphere 1)) ∧
      (∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ 2 * π * ((k : ℝ) - 1) / (2 * k - 1)) ∧
      x ∈ convexHull ℝ (symMomentGeo k '' V) ∧
      ∀ μ : FiniteProbability (GeoSphere 1),
        (μ.weights.sum fun y a => a • symMomentGeo k y) = x → μ.weights.support ⊆ V := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2 := by omega
  rw [frontier_orbitope] at hx
  obtain ⟨hxB, hxi⟩ := hx
  obtain ⟨z, hz0, hz⟩ := exists_support_orbitope hxi
  set M := inner ℝ z x
  have hle : ∀ t, rakedPoly k z t ≤ M := fun t => hz _ (symTrigMoment_mem_orbitope k t)
  have hmem := mem_convexHull_rakedPoly_max hle hxB rfl
  have hne : ∃ t, rakedPoly k z t = M := by
    obtain ⟨_, ⟨t, ht, -⟩⟩ := (convexHull_nonempty_iff.1 ⟨x, hmem⟩)
    exact ⟨t, ht⟩
  set F := convexHull ℝ (symTrigMoment k '' {t | rakedPoly k z t = M})
  have hF := (isProperFace_of_rakedPoly_max hz0 hle hne).1
  obtain ⟨Z, hFZ, hind, hdiam⟩ := exists_vertices_properFace_le_two hk2 hF
  set g : ℝ → GeoSphere 1 := fun t => GeoSphere.ofSphere (circlePoint t)
  have hg : ∀ t, symMomentGeo k (g t) = symTrigMoment k t := symMomentGeo_circlePoint k
  have hgc : symMomentGeo k ∘ g = symTrigMoment k := funext hg
  have hkey : ∀ t, rakedPoly k z t = M → ∃ t' ∈ Z, (t : Real.Angle) = t' := by
    intro t ht
    have hmF : symTrigMoment k t ∈ F := subset_convexHull ℝ _ ⟨t, ht, rfl⟩
    have hext := inter_extremePoints_subset_extremePoints_of_subset hF.2.2.1.subset
      ⟨hmF, symTrigMoment_mem_extremePoints hk t⟩
    rw [hFZ] at hext
    obtain ⟨t', ht', he⟩ := extremePoints_convexHull_subset hext
    exact ⟨t', ht', (angle_eq_of_symTrigMoment_eq hk1 he).symm⟩
  refine ⟨Z.image g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    refine AffineIndepOn.image_of_comp g (symMomentGeo k) ?_
    rwa [hgc]
  · intro y hy y' hy'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy'
    refine le_trans ?_ hdiam
    exact Metric.dist_le_diam_of_mem ((Z.finite_toSet.image _).isBounded)
      ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩
  · rw [Finset.coe_image, image_image]
    simp only [g, hg]
    rw [← hFZ]
    exact hmem
  · intro μ hμ y hy
    have hlegeo : ∀ y, inner ℝ z (symMomentGeo k y) ≤ M := by
      intro y
      obtain ⟨t, ht⟩ := circlePoint_surjective y.toSphere
      have : symMomentGeo k y = symTrigMoment k t := by
        rw [← hg t, show y = g t from ht.symm]
      rw [this]
      exact hle t
    have hyM := inner_eq_of_mem_support hlegeo μ (by rw [hμ]) y hy
    obtain ⟨t, ht⟩ := circlePoint_surjective y.toSphere
    have hyt : y = g t := ht.symm
    rw [hyt, hg] at hyM
    obtain ⟨t', ht', he⟩ := hkey t hyM
    rw [hyt]
    exact Finset.mem_image.2 ⟨t', ht', by simp only [g, circlePoint_congr_angle he]⟩

/-- Every boundary point `x` of `B_{2k}`, `k ∈ {1, 2}`, is `Σ_y μ(y) sm_{2k}(y)` for exactly one
finitely supported probability law `μ` on the circle. -/
theorem exists_unique_rep_of_mem_frontier {k : ℕ} (hk : k = 1 ∨ k = 2)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ frontier (orbitope k)) :
    ∃! μ : FiniteProbability (GeoSphere 1),
      (μ.weights.sum fun y a => a • symMomentGeo k y) = x := by
  classical
  obtain ⟨V, hind, -, hxV, hsupp⟩ := exists_face_vertices_of_mem_frontier hk hx
  set sm := symMomentGeo k
  have hsumV : ∀ μ : FiniteProbability (GeoSphere 1), μ.weights.support ⊆ V →
      (μ.weights.sum fun y a => a • sm y) = ∑ y ∈ V, μ.weights y • sm y ∧
        ∑ y ∈ V, μ.weights y = 1 := by
    intro μ hμ
    refine ⟨Finsupp.sum_of_support_subset _ hμ _ fun _ _ => zero_smul ℝ _, ?_⟩
    rw [← μ.total]
    exact (Finsupp.sum_of_support_subset μ.weights hμ (fun _ a => a) fun _ _ => rfl).symm
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- A convex combination over `V`.
    have hinj : Set.InjOn sm (V : Set (GeoSphere 1)) := hind.injOn
    rw [← Finset.coe_image, Finset.mem_convexHull'] at hxV
    obtain ⟨w, hw0, hw1, hwx⟩ := hxV
    rw [Finset.sum_image hinj] at hw1 hwx
    set W : GeoSphere 1 →₀ ℝ := Finsupp.onFinset V (fun y => if y ∈ V then w (sm y) else 0)
      (fun y hy => by by_contra h; exact hy (ite_eq_right_iff.2 fun h' => absurd h' h))
    have hWV : ∀ y ∈ V, W y = w (sm y) := fun y hy => by simp [W, hy]
    have hW0 : ∀ y, 0 ≤ W y := fun y => by
      simp only [W, Finsupp.onFinset_apply]
      split_ifs with h
      · exact hw0 _ (Finset.mem_image_of_mem _ h)
      · exact le_rfl
    have hWsupp : W.support ⊆ V := Finsupp.support_onFinset_subset
    have htot : W.sum (fun _ a => a) = 1 := by
      rw [Finsupp.sum_of_support_subset W hWsupp (fun _ a => a) fun _ _ => rfl, ← hw1]
      exact Finset.sum_congr rfl hWV
    refine ⟨⟨⟨W, fun y => hW0 y, htot⟩⟩, ?_⟩
    change (W.sum fun y a => a • sm y) = x
    rw [Finsupp.sum_of_support_subset W hWsupp (fun y a => a • sm y) fun _ _ => zero_smul ℝ _,
      ← hwx]
    exact Finset.sum_congr rfl fun y hy => by rw [hWV y hy]
  · intro μ ν hμ hν
    obtain ⟨hμ1, hμ2⟩ := hsumV μ (hsupp μ hμ)
    obtain ⟨hν1, hν2⟩ := hsumV ν (hsupp ν hν)
    have h0 := AffineIndepOn.eq_zero_of_finset_sum hind
      (w := fun y => μ.weights y - ν.weights y)
      (by rw [Finset.sum_sub_distrib, hμ2, hν2, sub_self])
      (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hμ1, ← hν1, hμ, hν, sub_self])
    apply FiniteProbability.ext
    ext y
    by_cases hy : y ∈ V
    · exact sub_eq_zero.1 (h0 y hy)
    · rw [Finsupp.notMem_support_iff.1 fun h => hy (hsupp μ hμ h),
        Finsupp.notMem_support_iff.1 fun h => hy (hsupp ν hν h)]

/-- The support of a law representing a boundary point of `B_{2k}`, `k ∈ {1, 2}`, has diameter at
most `2π(k − 1)/(2k − 1)` on the circle. -/
theorem dist_le_of_mem_support_rep {k : ℕ} (hk : k = 1 ∨ k = 2)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ frontier (orbitope k))
    {μ : FiniteProbability (GeoSphere 1)} (hμ : (μ.weights.sum fun y a => a • symMomentGeo k y) = x)
    {y y' : GeoSphere 1} (hy : y ∈ μ.weights.support) (hy' : y' ∈ μ.weights.support) :
    dist y y' ≤ 2 * π * ((k : ℝ) - 1) / (2 * k - 1) := by
  obtain ⟨V, -, hdist, -, hsupp⟩ := exists_face_vertices_of_mem_frontier hk hx
  exact hdist y (hsupp μ hμ hy) y' (hsupp μ hμ hy')

/-- Every boundary point of `B_4` is `Σ_y μ(y) sm_4(y)` for exactly one finitely supported
probability law `μ` on the circle (Corollary 12 of arXiv:1907.06276 and Theorem 11). -/
theorem exists_unique_rep_of_mem_frontier_two {x : EuclideanSpace ℝ (Fin (2 * 2))}
    (hx : x ∈ frontier (orbitope 2)) :
    ∃! μ : FiniteProbability (GeoSphere 1),
      (μ.weights.sum fun y a => a • symMomentGeo 2 y) = x :=
  exists_unique_rep_of_mem_frontier (Or.inr rfl) hx

/-- The support of the law representing a boundary point of `B_4` has diameter at most `2π/3`. -/
theorem dist_le_of_mem_support_rep_two {x : EuclideanSpace ℝ (Fin (2 * 2))}
    (hx : x ∈ frontier (orbitope 2)) {μ : FiniteProbability (GeoSphere 1)}
    (hμ : (μ.weights.sum fun y a => a • symMomentGeo 2 y) = x) {y y' : GeoSphere 1}
    (hy : y ∈ μ.weights.support) (hy' : y' ∈ μ.weights.support) : dist y y' ≤ 2 * π / 3 := by
  have := dist_le_of_mem_support_rep (Or.inr rfl) hx hμ hy hy'
  norm_num at this
  linarith

/-- Every boundary point of the disk `B_2` is `Σ_y μ(y) sm_2(y)` for exactly one finitely
supported probability law `μ` on the circle. -/
theorem exists_unique_rep_of_mem_frontier_one {x : EuclideanSpace ℝ (Fin (2 * 1))}
    (hx : x ∈ frontier (orbitope 1)) :
    ∃! μ : FiniteProbability (GeoSphere 1),
      (μ.weights.sum fun y a => a • symMomentGeo 1 y) = x :=
  exists_unique_rep_of_mem_frontier (Or.inl rfl) hx

/-- The law representing a boundary point of `B_2` is a Dirac mass. -/
theorem rep_eq_dirac_of_mem_frontier_one {x : EuclideanSpace ℝ (Fin (2 * 1))}
    (hx : x ∈ frontier (orbitope 1)) {μ : FiniteProbability (GeoSphere 1)}
    (hμ : (μ.weights.sum fun y a => a • symMomentGeo 1 y) = x) :
    ∃ y, μ = FiniteProbability.dirac y := by
  classical
  obtain ⟨y, hy⟩ := μ.support_nonempty
  have hsingle : μ.weights.support = {y} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun y' hy' => ?_⟩
    have := dist_le_of_mem_support_rep (Or.inl rfl) hx hμ hy' hy
    norm_num at this
    exact this
  refine ⟨y, FiniteProbability.ext ?_⟩
  have h1 : μ.weights y = 1 := by
    have := μ.total
    rw [Finsupp.sum, hsingle, Finset.sum_singleton] at this
    exact this
  rw [FiniteProbability.weights_dirac]
  ext y'
  by_cases h : y' = y
  · subst h
    simp [h1]
  · rw [Finsupp.single_eq_of_ne h, Finsupp.notMem_support_iff.1]
    rw [hsingle, Finset.mem_singleton]
    exact h

end TopComb.CircleThickening
