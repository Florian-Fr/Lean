module

public import TopComb.MW.GenPos.Inj
public import TopComb.Homotopy.Cube
public import TopComb.PLGen.Derived
public import TopComb.PLGen.Triangulate
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import TauCeti.Topology.PL.Map

@[expose] public section

/-!
# One sheet: triangulation and moved vertex values (part 3)

For a map `f : [-1,1]^m → [-1,1]^d` that is PL, injective and proper (boundary sphere to boundary
sphere, interior to interior):

* `TopComb.MW.GenPosFam.exists_sheetTri`: a finite triangulation `K` of the cube on whose simplices `f`
  is affine, in which the boundary sphere is a *full* subcomplex: a simplex meets the sphere in the
  hull of its vertices on the sphere, and that hull lies in the sphere. (Triangulate the cube along
  the pieces of `f` and the `2m` facets, `exists_triangulation_cells`, then take the centroid
  subdivision, which makes subcomplexes full.)
* `TopComb.MW.GenPosFam.exists_sheetMap`: new vertex values `P` that agree with `f` on the sphere, keep
  the interior vertices in the open cube, are `ε`-close to `f` and satisfy the injectivity criterion
  `TopComb.MW.GenPosFam.PairInj` give, by simplexwise affine interpolation, a map `g` that is PL,
  injective, proper, equal to `f` on the sphere and `ε`-close to `f`; it carries every simplex into
  the affine span of the new values of its vertices.
-/

noncomputable section

open Set Metric Module Geometry TopComb TopComb.PLGen

namespace TopComb.MW

namespace GenPosFam

variable {m d : ℕ}

/-! ### The facets of the cube -/

/-- A point of the unit sphere of the sup norm has a coordinate of absolute value one. -/
theorem exists_abs_eq_one {x : Fin m → ℝ} (hx : ‖x‖ = 1) : ∃ j, |x j| = 1 := by
  by_contra hcon
  push Not at hcon
  have hlt : ‖x‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]
    intro j
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne (by simpa [Real.norm_eq_abs] using hx ▸ norm_le_pi_norm x j) (hcon j)
  exact hlt.ne hx

/-- The facet `{x ∈ [-1,1]^m | x j = ±1}` (sign `+` for `b = true`), a box. -/
def facet (j : Fin m) (b : Bool) : Set (Fin m → ℝ) :=
  univ.pi fun k => Icc (if k = j ∧ b = true then 1 else -1) (if k = j ∧ b = false then -1 else 1)

theorem isConvexPolyhedron_facet (j : Fin m) (b : Bool) : TauCeti.IsConvexPolyhedron (facet j b) :=
  TauCeti.isConvexPolyhedron_pi_Icc _ _

theorem facet_subset_sphere (j : Fin m) (b : Bool) : facet j b ⊆ sphere 0 1 := by
  intro x hx
  simp only [facet, mem_pi, mem_univ, forall_const, mem_Icc] at hx
  have hle : ∀ k, |x k| ≤ 1 := fun k => by
    obtain ⟨h1, h2⟩ := hx k
    rw [abs_le]
    constructor
    · refine le_trans ?_ h1
      split_ifs <;> norm_num
    · refine h2.trans ?_
      split_ifs <;> norm_num
  have hj : |x j| = 1 := by
    obtain ⟨h1, h2⟩ := hx j
    cases b
    · have h1' : -1 ≤ x j := by simpa using h1
      have h2' : x j ≤ -1 := by simpa using h2
      rw [show x j = -1 by linarith, abs_neg, abs_one]
    · have h1' : 1 ≤ x j := by simpa using h1
      have h2' : x j ≤ 1 := by simpa using h2
      rw [show x j = 1 by linarith, abs_one]
  rw [mem_sphere_zero_iff_norm]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
      rw [Real.norm_eq_abs]; exact hle k
  · rw [← hj, ← Real.norm_eq_abs]
    exact norm_le_pi_norm x j

theorem sphere_subset_iUnion_facet : sphere (0 : Fin m → ℝ) 1 ⊆ ⋃ q : Fin m × Bool, facet q.1 q.2 := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx
  obtain ⟨j, hj⟩ := exists_abs_eq_one hx
  have hle : ∀ k, |x k| ≤ 1 := fun k => by
    rw [← hx, ← Real.norm_eq_abs]; exact norm_le_pi_norm x k
  rcases abs_eq (zero_le_one' ℝ) |>.1 hj with h | h
  · refine mem_iUnion.2 ⟨(j, true), ?_⟩
    simp only [facet, mem_pi, mem_univ, forall_const, mem_Icc]
    intro k
    have := abs_le.1 (hle k)
    by_cases hk : k = j
    · subst hk; simp [h]
    · simp [hk, this.1, this.2]
  · refine mem_iUnion.2 ⟨(j, false), ?_⟩
    simp only [facet, mem_pi, mem_univ, forall_const, mem_Icc]
    intro k
    have := abs_le.1 (hle k)
    by_cases hk : k = j
    · subst hk; simp [h]
    · simp [hk, this.1, this.2]

/-! ### Triangulating one sheet -/

/-- **The triangulation of a sheet.** -/
theorem exists_sheetTri {f : (Fin m → ℝ) → Fin d → ℝ}
    (hf : TauCeti.IsPiecewiseAffineOn f (Cube m)) :
    ∃ K : SimplicialComplex ℝ (Fin m → ℝ), K.faces.Finite ∧ K.space = Cube m ∧
      IsSubOf K (sphere 0 1) ∧
      (∀ t ∈ K.faces, convexHull ℝ (t : Set (Fin m → ℝ)) ∩ sphere 0 1 ⊆
          convexHull ℝ ((t : Set (Fin m → ℝ)) ∩ sphere 0 1) ∧
        convexHull ℝ ((t : Set (Fin m → ℝ)) ∩ sphere 0 1) ⊆ sphere 0 1) ∧
      ∀ t ∈ K.faces, ∃ A : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
        EqOn f A (convexHull ℝ (t : Set (Fin m → ℝ))) := by
  classical
  obtain ⟨nh, Ph, Ah, hPh, hcovh, heqh⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  let D : Fin nh ⊕ (Fin m × Bool) → Set (Fin m → ℝ) := Sum.elim Ph fun q => facet q.1 q.2
  have hD : ∀ k, TauCeti.IsConvexPolyhedron (D k) := by
    rintro (k | q)
    exacts [hPh k, isConvexPolyhedron_facet q.1 q.2]
  obtain ⟨K, hKf, hKsp, -, hKD⟩ := exists_triangulation_cells (fun _ : Unit => Cube m)
    (fun _ => isCompact_closedBall _ _)
    (fun _ => TauCeti.isConvexPolyhedron_closedBall_pi 0 zero_le_one) D hD
  rw [iUnion_const] at hKsp
  have hKsub : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ Cube m := fun s hs =>
    hKsp ▸ K.convexHull_subset_space hs
  have hKh : ∀ s ∈ K.faces, ∃ A : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn f A (convexHull ℝ (s : Set (Fin m → ℝ))) := by
    intro s hs
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovh (hKsub s hs (intrinsicInterior_subset hy)))
    have hsk := hKD (.inl k) s hs ⟨y, hy, hk⟩
    exact ⟨(Ah k).toAffineMap, fun x hx => heqh k ⟨hKsub s hs hx, hsk hx⟩⟩
  have hKS : IsSubOf K (sphere 0 1) := by
    rintro s hs ⟨y, hy, hyS⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (sphere_subset_iUnion_facet hyS)
    exact (hKD (.inr q) s hs ⟨y, hy, hq⟩).trans (facet_subset_sphere q.1 q.2)
  obtain ⟨L, hLf, hLsp, hL⟩ := exists_centroidSub K hKf
  refine ⟨L, hLf, hLsp.trans hKsp, hL.isSubOf hKS, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hL.full hKS ht
    have he : ((t.filter (· ∈ sphere (0 : Fin m → ℝ) 1) : Finset (Fin m → ℝ)) :
        Set (Fin m → ℝ)) = (t : Set (Fin m → ℝ)) ∩ sphere 0 1 := by
      rw [Finset.coe_filter]; rfl
    rw [he] at h
    exact h
  · obtain ⟨s, hs, hts, -⟩ := hL.hull ht
    obtain ⟨A, hA⟩ := hKh s hs
    exact ⟨A, hA.mono hts⟩

/-! ### The moved sheet -/

/-- The conditions on new vertex values `P` for a sheet `f`: equal to `f` on the sphere, interior
vertices in the open cube, `ε`-close to `f`, and the injectivity criterion. -/
def SheetOK (K : SimplicialComplex ℝ (Fin m → ℝ)) (f P : (Fin m → ℝ) → Fin d → ℝ) (ε : ℝ) :
    Prop :=
  (∀ v ∈ sphere (0 : Fin m → ℝ) 1, P v = f v) ∧
    (∀ v ∈ Cube m, v ∉ sphere (0 : Fin m → ℝ) 1 → P v ∈ ball (0 : Fin d → ℝ) 1) ∧
    (∀ v, dist (P v) (f v) < ε) ∧ PairInj K P

/-- Barycentric coordinates of a point of the cube in some simplex. -/
theorem exists_bary {K : SimplicialComplex ℝ (Fin m → ℝ)} (hKsp : K.space = Cube m) {u : Fin m → ℝ}
    (hu : u ∈ Cube m) :
    ∃ t ∈ K.faces, ∃ w : (Fin m → ℝ) → ℝ, (∀ v ∈ t, 0 ≤ w v) ∧ ∑ v ∈ t, w v = 1 ∧
      ∑ v ∈ t, w v • v = u := by
  obtain ⟨t, ht, hut⟩ := SimplicialComplex.mem_space_iff.1 (hKsp ▸ hu)
  exact ⟨t, ht, Finset.mem_convexHull'.1 hut⟩

/-- **The moved sheet.** -/
theorem exists_sheetMap {K : SimplicialComplex ℝ (Fin m → ℝ)} (hKf : K.faces.Finite)
    (hKsp : K.space = Cube m)
    (hKfull : ∀ t ∈ K.faces, convexHull ℝ (t : Set (Fin m → ℝ)) ∩ sphere 0 1 ⊆
          convexHull ℝ ((t : Set (Fin m → ℝ)) ∩ sphere 0 1) ∧
        convexHull ℝ ((t : Set (Fin m → ℝ)) ∩ sphere 0 1) ⊆ sphere 0 1)
    {f : (Fin m → ℝ) → Fin d → ℝ}
    (hfaff : ∀ t ∈ K.faces, ∃ A : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn f A (convexHull ℝ (t : Set (Fin m → ℝ))))
    (hfsph : MapsTo f (sphere 0 1) (sphere 0 1))
    {P : (Fin m → ℝ) → Fin d → ℝ} {ε : ℝ} (hP : SheetOK K f P ε) :
    ∃ g : (Fin m → ℝ) → Fin d → ℝ, ContinuousOn g (Cube m) ∧
      TauCeti.IsPiecewiseAffineOn g (Cube m) ∧ MapsTo g (Cube m) (Cube d) ∧
      (∀ u ∈ Cube m, (g u ∈ sphere 0 1 ↔ u ∈ sphere 0 1)) ∧ EqOn g f (sphere 0 1) ∧
      (∀ u ∈ Cube m, dist (g u) (f u) < ε) ∧ InjOn g (Cube m) ∧
      ∀ t ∈ K.faces, g '' convexHull ℝ (t : Set (Fin m → ℝ)) ⊆
        affineSpan ℝ (P '' (t : Set (Fin m → ℝ))) := by
  obtain ⟨hfix, hin, hdist, hinj⟩ := hP
  have : Finite K.faces := hKf.to_subtype
  obtain ⟨g, hgc, -, hgA⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine K
    (locallyFinite_of_finite _) P
  have hgaff : ∀ t ∈ K.faces, ∃ A : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn g A (convexHull ℝ (t : Set (Fin m → ℝ))) := fun t ht => by
    obtain ⟨B, -, hB⟩ := hgA t ht
    exact ⟨B.toAffineMap, hB⟩
  have hgvert : ∀ t ∈ K.faces, ∀ v ∈ t, g v = P v := fun t ht v hv => by
    obtain ⟨B, hBP, hB⟩ := hgA t ht
    rw [hB (subset_convexHull ℝ _ hv)]
    exact hBP hv
  have hvcube : ∀ t ∈ K.faces, ∀ v ∈ t, v ∈ Cube m := fun t ht v hv =>
    hKsp ▸ K.convexHull_subset_space ht (subset_convexHull ℝ _ hv)
  have hPle : ∀ v ∈ Cube m, ‖P v‖ ≤ 1 := fun v hv => by
    by_cases hvS : v ∈ sphere (0 : Fin m → ℝ) 1
    · rw [hfix v hvS]; exact (mem_sphere_zero_iff_norm.1 (hfsph hvS)).le
    · exact (mem_ball_zero_iff.1 (hin v hv hvS)).le
  -- the values in barycentric coordinates
  have hval : ∀ t ∈ K.faces, ∀ w : (Fin m → ℝ) → ℝ, (∀ v ∈ t, 0 ≤ w v) → ∑ v ∈ t, w v = 1 →
      g (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v • P v ∧ f (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v • f v :=
    fun t ht w hw0 hw1 => by
      have hx : ∑ v ∈ t, w v • v ∈ convexHull ℝ (t : Set (Fin m → ℝ)) :=
        (convex_convexHull ℝ _).sum_mem hw0 hw1 fun v hv => subset_convexHull ℝ _ hv
      obtain ⟨Ag, hAg⟩ := hgaff t ht
      obtain ⟨Af, hAf⟩ := hfaff t ht
      exact ⟨apply_eq_sum hAg (hgvert t ht) hw1 hx, apply_eq_sum hAf (fun _ _ => rfl) hw1 hx⟩
  have hnorm : ∀ t ∈ K.faces, ∀ w : (Fin m → ℝ) → ℝ, (∀ v ∈ t, 0 ≤ w v) →
      ‖∑ v ∈ t, w v • P v‖ ≤ ∑ v ∈ t, w v * ‖P v‖ := fun t _ w hw0 =>
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun v hv => by
      rw [norm_smul, Real.norm_of_nonneg (hw0 v hv)]))
  -- `g = f` on the sphere
  have hgf : EqOn g f (sphere 0 1) := by
    classical
    intro u hu
    have hucube : u ∈ Cube m := sphere_subset_closedBall hu
    obtain ⟨t, ht, hut⟩ := SimplicialComplex.mem_space_iff.1 (hKsp ▸ hucube)
    have hu' := (hKfull t ht).1 ⟨hut, hu⟩
    set t' := t.filter (· ∈ sphere (0 : Fin m → ℝ) 1)
    have he : ((t' : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) = (t : Set (Fin m → ℝ)) ∩ sphere 0 1 := by
      rw [Finset.coe_filter]; rfl
    rw [← he] at hu'
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hu'
    have ht'f : t' ∈ K.faces ∨ t' = ∅ := by
      rcases t'.eq_empty_or_nonempty with h | h
      · exact Or.inr h
      · exact Or.inl (K.down_closed ht (Finset.filter_subset _ _) h)
    rcases ht'f with ht' | ht'
    · rw [(hval t' ht' w hw0 hw1).1, (hval t' ht' w hw0 hw1).2]
      exact Finset.sum_congr rfl fun v hv => by
        rw [hfix v (Finset.mem_filter.1 hv).2]
    · rw [ht', Finset.sum_empty] at hw1
      exact (zero_ne_one hw1).elim
  refine ⟨g, hKsp ▸ hgc, ?_, ?_, ?_, hgf, ?_, ?_, ?_⟩
  · -- piecewise affine
    choose B _ hB using hgA
    exact TauCeti.isPiecewiseAffineOn_of_finite (ι := K.faces)
      (C := fun t => convexHull ℝ ((t : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)))
      (A := fun t => B t.1 t.2) (fun t => (K.indep t.2).isConvexPolyhedron_convexHull)
      (fun x hx => by
        obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hKsp ▸ hx)
        exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩)
      fun t x hx => hB t.1 t.2 hx.2
  · -- maps the cube into the cube
    intro u hu
    obtain ⟨t, ht, w, hw0, hw1, rfl⟩ := exists_bary hKsp hu
    rw [(hval t ht w hw0 hw1).1, mem_closedBall_zero_iff]
    refine (hnorm t ht w hw0).trans ?_
    calc ∑ v ∈ t, w v * ‖P v‖ ≤ ∑ v ∈ t, w v * 1 :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hPle v (hvcube t ht v hv))
            (hw0 v hv)
      _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
  · -- proper
    intro u hu
    refine ⟨fun hgu => ?_, fun huS => hgf huS ▸ hfsph huS⟩
    by_contra huS
    obtain ⟨t, ht, w, hw0, hw1, rfl⟩ := exists_bary hKsp hu
    -- some vertex with positive weight is interior
    obtain ⟨v₀, hv₀t, hwv₀, hv₀S⟩ : ∃ v ∈ t, w v ≠ 0 ∧ v ∉ sphere (0 : Fin m → ℝ) 1 := by
      by_contra hcon
      push Not at hcon
      apply huS
      apply (hKfull t ht).2
      set t' := t.filter fun v => w v ≠ 0
      have h1 : ∑ v ∈ t', w v = 1 := by rw [Finset.sum_filter_ne_zero, hw1]
      have h2 : ∑ v ∈ t', w v • v = ∑ v ∈ t, w v • v := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => by split_ifs with h <;> simp_all
      rw [← h2]
      exact (convex_convexHull ℝ _).sum_mem (fun v hv => hw0 v (Finset.mem_filter.1 hv).1) h1
        fun v hv => subset_convexHull ℝ _
          ⟨(Finset.mem_filter.1 hv).1, hcon v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2⟩
    have hpos : 0 < w v₀ := lt_of_le_of_ne (hw0 v₀ hv₀t) (Ne.symm hwv₀)
    have hlt : ‖g (∑ v ∈ t, w v • v)‖ < 1 := by
      rw [(hval t ht w hw0 hw1).1]
      refine (hnorm t ht w hw0).trans_lt ?_
      calc ∑ v ∈ t, w v * ‖P v‖ < ∑ v ∈ t, w v * 1 := by
            refine Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left
              (hPle v (hvcube t ht v hv)) (hw0 v hv)) ⟨v₀, hv₀t, ?_⟩
            exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1
              (hin v₀ (hvcube t ht v₀ hv₀t) hv₀S)) hpos
        _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
    exact hlt.ne (mem_sphere_zero_iff_norm.1 hgu)
  · -- close to `f`
    intro u hu
    obtain ⟨t, ht, w, hw0, hw1, rfl⟩ := exists_bary hKsp hu
    rw [(hval t ht w hw0 hw1).1, (hval t ht w hw0 hw1).2, dist_eq_norm, ← Finset.sum_sub_distrib]
    obtain ⟨v₀, hv₀t, hwv₀⟩ : ∃ v ∈ t, 0 < w v := by
      by_contra hcon
      push Not at hcon
      have : ∑ v ∈ t, w v ≤ 0 := Finset.sum_nonpos hcon
      linarith
    calc ‖∑ v ∈ t, (w v • P v - w v • f v)‖ ≤ ∑ v ∈ t, ‖w v • P v - w v • f v‖ :=
          norm_sum_le _ _
      _ < ∑ v ∈ t, w v * ε := by
          refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀t, ?_⟩
          · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 v hv), ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hdist v).le (hw0 v hv)
          · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 v₀ hv₀t), ← dist_eq_norm]
            exact mul_lt_mul_of_pos_left (hdist v₀) hwv₀
      _ = ε := by rw [← Finset.sum_mul, hw1, one_mul]
  · -- injective
    exact hKsp ▸ injOn_of_pairInj hgaff hgvert hinj
  · -- simplices into the affine spans of the new values
    rintro t ht _ ⟨x, hx, rfl⟩
    obtain ⟨B, hBP, hB⟩ := hgA t ht
    rw [hB hx]
    have h1 : (B : (Fin m → ℝ) → Fin d → ℝ) '' convexHull ℝ (t : Set (Fin m → ℝ)) =
        convexHull ℝ (B '' (t : Set (Fin m → ℝ))) :=
      B.toAffineMap.image_convexHull _
    have h2 : (B : (Fin m → ℝ) → Fin d → ℝ) '' (t : Set (Fin m → ℝ)) = P '' (t : Set _) :=
      image_congr hBP
    have hmem : B x ∈ (B : (Fin m → ℝ) → Fin d → ℝ) '' convexHull ℝ (t : Set (Fin m → ℝ)) :=
      mem_image_of_mem _ hx
    rw [h1, h2] at hmem
    exact convexHull_subset_affineSpan _ hmem

end GenPosFam

end TopComb.MW
