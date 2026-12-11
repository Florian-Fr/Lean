module

public import TopComb.PLMfd.Polyhedron
public import TopComb.PLMfd.DerivedNbhd
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import TauCeti.Analysis.Convex.OpenSimplex
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Relative PL approximation on the cube

The shared relative PL approximation lemma, in the shape of `TopComb.MW.L4.RelPLApproxStmt`
(component C10 of the PL-B proof) and of the relative PL approximation used by the linear frames.

* `TopComb.exists_pl_approx_rel_ball` (C10, relative to `A`): `f` continuous on `[-1,1]^n`, PL on a
  compact polyhedron `A ⊆ [-1,1]^n`, mapping `[-1,1]^n − A` into the open unit ball, is uniformly
  approximated by PL maps equal to it on `A` that still map `[-1,1]^n − A` into the open ball.
  Simplicial interpolation on the **derived** subdivision (`derived`), in which `A` is full
  (`derivedPoint_mem_space_iff`, `derived_full`).
* `TopComb.exists_pl_approx_rel` (C10 relative to `[-1,1]^n − int P`, as the linear frames use it):
let `P` be a compact polyhedron in the open unit ball of `ℝ^n` (sup norm), and `f : [-1,1]^n → V`
continuous and PL on `[-1,1]^n − int P`. For every `ε > 0` there is a PL `g` on `[-1,1]^n` equal to
`f` on `[-1,1]^n − int P` with `‖g − f‖ < ε` on the cube.

*Proof.*
1. Triangulate the cube (`TopComb.exists_triangulation_cells`) so that every simplex lies in each
   convex polyhedron its open simplex meets, for three families: the pieces `Cᵢ` of `f` on
   `[-1,1]^n − int P`, the cells of `P`, and the boxes of a grid of mesh `1/M`. The last family
   makes every simplex small (`dist ≤ 1/M`), with no subdivision machinery.
2. Let `g` interpolate `f` at the vertices, simplexwise affinely (TauCeti's
   `SimplicialComplex.exists_continuousOn_simplexwise_affine`). It is PL, and close to `f` by
   uniform continuity: `g x` is a convex combination of values of `f` at points within `1/M`.
3. `g = f` off `int P`. A point `x ∉ int P` is a limit of points of the cube outside `P`
   (`P ⊆ ball 0 1`), so it lies in a closed simplex `t` whose open simplex misses `P` (the cells of
   `P` are adapted). That open simplex lies in `[-1,1]^n − int P` and meets a piece `Cᵢ`, so `t ⊆ Cᵢ`
   and `f = Aᵢ` on the open simplex, hence on `t` by density
   (`convexHull_subset_closure_intrinsicInterior`). Both `g` and `Aᵢ` are affine on `t` and agree
   with `f` at its vertices.
-/

noncomputable section

namespace TopComb

open Set Metric Geometry TauCeti

/-! ### Boxes -/

section Boxes

variable {n : ℕ}

/-- The coordinate box `∏ [lo i, hi i]`. -/
def coordBox (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

theorem isConvexPolyhedron_coordBox (lo hi : Fin n → ℝ) : IsConvexPolyhedron (coordBox lo hi) := by
  let pr : Fin n → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap
  let g : Fin n × Bool → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun p =>
    if p.2 then pr p.1 - ContinuousAffineMap.const ℝ _ (hi p.1)
    else ContinuousAffineMap.const ℝ _ (lo p.1) - pr p.1
  convert isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [coordBox, mem_ofPred_eq, Prod.forall, Bool.forall_bool, g, pr]
  simp [forall_and]

theorem closedBall_eq_coordBox :
    closedBall (0 : Fin n → ℝ) 1 = coordBox (fun _ => -1) (fun _ => 1) := by
  ext x
  simp [coordBox, pi_norm_le_iff_of_nonneg zero_le_one, abs_le]

theorem isCell_closedBall_one : IsConvexCell (closedBall (0 : Fin n → ℝ) 1) :=
  ⟨closedBall_eq_coordBox ▸ isConvexPolyhedron_coordBox _ _, isCompact_closedBall _ _⟩

/-- The boxes of the grid of mesh `1/M` on `[-1,1]^n`. -/
def gridBox (M : ℕ) (a : Fin n → Fin (2 * M)) : Set (Fin n → ℝ) :=
  coordBox (fun i => -1 + (a i : ℝ) / M) (fun i => -1 + ((a i : ℝ) + 1) / M)

theorem exists_mem_gridBox {M : ℕ} (hM : 0 < M) {x : Fin n → ℝ}
    (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) : ∃ a, x ∈ gridBox M a := by
  rw [closedBall_eq_coordBox] at hx
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨min ⌊(x i + 1) * M⌋₊ (2 * M - 1), by omega⟩, fun i => ?_⟩
  have hxi := hx i
  have h0 : 0 ≤ (x i + 1) * M := mul_nonneg (by linarith [hxi.1]) hMr.le
  have hfl := Nat.floor_le h0
  have hlt := Nat.lt_floor_add_one ((x i + 1) * M)
  simp only
  rcases le_total ⌊(x i + 1) * M⌋₊ (2 * M - 1) with hk | hk
  · rw [min_eq_left hk]
    constructor
    · rw [neg_add_le_iff_le_add, div_le_iff₀ hMr]
      linarith
    · rw [le_neg_add_iff_add_le, le_div_iff₀ hMr]
      linarith
  · rw [min_eq_right hk]
    have h2M : ((2 * M - 1 : ℕ) : ℝ) = 2 * M - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hk' : (2 * M - 1 : ℝ) ≤ ⌊(x i + 1) * M⌋₊ := by rw [← h2M]; exact_mod_cast hk
    rw [h2M]
    constructor
    · rw [neg_add_le_iff_le_add, div_le_iff₀ hMr]
      nlinarith
    · rw [le_neg_add_iff_add_le, le_div_iff₀ hMr]
      nlinarith [hxi.2]

theorem dist_le_of_mem_gridBox {M : ℕ} (hM : 0 < M) {a : Fin n → Fin (2 * M)} {x y : Fin n → ℝ}
    (hx : x ∈ gridBox M a) (hy : y ∈ gridBox M a) : dist x y ≤ 1 / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have h1 := hx i
  have h2 := hy i
  rw [Real.dist_eq, abs_le]
  have e : -1 + ((a i : ℝ) + 1) / M - (-1 + (a i : ℝ) / M) = 1 / M := by
    field_simp
    ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Boxes

/-! ### Open simplices are dense in closed ones -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexHull_subset_closure_intrinsicInterior {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty) :
    convexHull ℝ (s : Set E) ⊆ closure (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
  have : Nonempty s := hne.to_subtype
  have hc := hs.centroid_mem_intrinsicInterior_convexHull
  have hr : range ((↑) : s → E) = (s : Set E) := by ext; simp
  rw [hr] at hc
  intro y hy
  have hseg := (convex_convexHull ℝ (s : Set E)).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hc (subset_intrinsicClosure hy)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

end Density

/-! ### The approximation -/

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Relative PL approximation on the cube** (the shape of `TopComb.MW.L4.RelPLApproxStmt`):
a map continuous on `[-1,1]^n` and PL off the interior of a compact polyhedron `P ⊆ ball 0 1` is
uniformly approximated by PL maps equal to it off `int P`. -/
theorem exists_pl_approx_rel {P : Set (Fin n → ℝ)} (hP : IsCompactPolyhedron P)
    (hPb : P ⊆ ball 0 1) (f : (Fin n → ℝ) → V) (hfc : ContinuousOn f (closedBall 0 1))
    (hfpl : IsPiecewiseAffineOn f (closedBall 0 1 \ interior P)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin n → ℝ) → V, IsPiecewiseAffineOn g (closedBall 0 1) ∧
      EqOn g f (closedBall 0 1 \ interior P) ∧ ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ‖g x - f x‖ < ε := by
  classical
  set B := closedBall (0 : Fin n → ℝ) 1 with hB
  obtain ⟨N, C, A, hC, hcov, hEq⟩ := isPiecewiseAffineOn_iff.1 hfpl
  obtain ⟨S, hSf, hScell, hPS⟩ := isCompactPolyhedron_iff_cells.1 hP
  have : Finite S := hSf.to_subtype
  -- uniform continuity and the mesh
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Fin n → ℝ) 1).uniformContinuousOn_of_continuous hfc) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  have hMδ : 1 / (M : ℝ) < δ := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    rw [div_lt_iff₀ hMr]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  -- 1. the triangulation
  set D : Fin N ⊕ (S ⊕ (Fin n → Fin (2 * M))) → Set (Fin n → ℝ) :=
    Sum.elim C (Sum.elim (fun T : S => (T : Set (Fin n → ℝ))) (gridBox M)) with hD
  have hDpoly : ∀ j, IsConvexPolyhedron (D j) := by
    rintro (i | T | a)
    · exact hC i
    · exact (hScell T T.2).1
    · exact isConvexPolyhedron_coordBox _ _
  obtain ⟨K, hK, -, hKD, -⟩ := exists_triangulation_cells (ι := Unit) (C := fun _ => B)
    (fun _ => isCell_closedBall_one) hDpoly (M := Empty) (F := ℝ) (f := Empty.elim)
    (fun m => m.elim)
  have hspace : K.space = B := by rw [hK.2]; exact iUnion_const B
  have : Finite K.faces := hK.1.to_subtype
  -- 2. the interpolation
  obtain ⟨g, -, -, hgA⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine K
    (locallyFinite_of_finite _) f
  choose Af hAfv hAfg using hgA
  have hne : ∀ s ∈ K.faces, (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))).Nonempty := by
    intro s hs
    have hsn : s.Nonempty := K.nonempty_of_mem_faces hs
    have : Nonempty s := hsn.to_subtype
    have hc := (K.indep hs).centroid_mem_intrinsicInterior_convexHull
    have hr : range ((↑) : s → (Fin n → ℝ)) = (s : Set (Fin n → ℝ)) := by ext; simp
    rw [hr] at hc
    exact ⟨_, hc⟩
  have hsubB : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ B := fun s hs =>
    hspace ▸ K.convexHull_subset_space hs
  have hcarrier : ∀ x ∈ B, ∃ t ∈ K.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin n → ℝ))) := fun x hx =>
    (SimplicialComplex.existsUnique_mem_intrinsicInterior (hspace ▸ hx)).exists
  refine ⟨g, ?_, ?_, ?_⟩
  · -- PL
    refine isPiecewiseAffineOn_of_finite (ι := K.faces)
      (C := fun s => convexHull ℝ ((s : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)))
      (A := fun s => Af s.1 s.2) (fun s => AffineIndependent.isConvexPolyhedron_convexHull (K.indep s.2)) ?_ ?_
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hspace ▸ hx)
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
    · intro s x hx
      exact hAfg s.1 s.2 hx.2
  · -- 3. `g = f` off `int P`
    intro x hx
    set W := ⋃ s ∈ {s | s ∈ K.faces ∧
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) P},
      convexHull ℝ (s : Set (Fin n → ℝ)) with hW
    have hWc : IsClosed W := by
      refine Set.Finite.isClosed_biUnion (hK.1.subset fun s hs => hs.1) fun s _ =>
        (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hWsub : B \ P ⊆ W := by
      rintro y ⟨hyB, hyP⟩
      obtain ⟨t, ht, hyt⟩ := hcarrier y hyB
      refine mem_iUnion₂.2 ⟨t, ⟨ht, ?_⟩, intrinsicInterior_subset hyt⟩
      rw [Set.disjoint_left]
      intro z hz hzP
      rw [hPS] at hzP
      obtain ⟨T, hT, hzT⟩ := mem_sUnion.1 hzP
      have := hKD t ht (Sum.inr (Sum.inl ⟨T, hT⟩)) ⟨z, hz, hzT⟩
      exact hyP (hPS ▸ mem_sUnion.2 ⟨T, hT, this (intrinsicInterior_subset hyt)⟩)
    have hxcl : x ∈ closure (B \ P) := by
      by_cases hxP : x ∈ P
      · have h1 : x ∈ closure Pᶜ := by
          rw [closure_compl]
          exact hx.2
        have h2 := isOpen_ball.inter_closure ⟨hPb hxP, h1⟩
        refine closure_mono ?_ h2
        rintro y ⟨hy1, hy2⟩
        exact ⟨ball_subset_closedBall hy1, hy2⟩
      · exact subset_closure ⟨hx.1, hxP⟩
    obtain ⟨t, ⟨ht, hdisj⟩, hxt⟩ := mem_iUnion₂.1 (closure_minimal hWsub hWc hxcl)
    -- the open simplex of `t` lies off `P`, hence in one piece `Cᵢ`
    have hopenQ : intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin n → ℝ))) ⊆ B \ interior P :=
      fun z hz => ⟨hsubB t ht (intrinsicInterior_subset hz),
        fun hzP => Set.disjoint_left.1 hdisj hz (interior_subset hzP)⟩
    obtain ⟨c, hc⟩ := hne t ht
    obtain ⟨i, hci⟩ := mem_iUnion.1 (hcov (hopenQ hc))
    have htC := hKD t ht (Sum.inl i) ⟨c, hc, hci⟩
    have hfA : EqOn f (A i) (convexHull ℝ (t : Set (Fin n → ℝ))) := by
      refine EqOn.of_subset_closure (s := intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin n → ℝ))))
        (fun z hz => hEq i ⟨hopenQ hz, htC (intrinsicInterior_subset hz)⟩)
        (hfc.mono (hsubB t ht)) (A i).continuous.continuousOn intrinsicInterior_subset
        (convexHull_subset_closure_intrinsicInterior (K.indep ht) (K.nonempty_of_mem_faces ht))
    -- `g` and `Aᵢ` are affine on `t` and agree at its vertices
    have hvert : EqOn (Af t ht) (A i) (t : Set (Fin n → ℝ)) := fun v hv =>
      (hAfv t ht hv).trans (hfA (subset_convexHull ℝ _ hv))
    have := AffineMap.eqOn_affineSpan (f := (Af t ht).toAffineMap) (g := (A i).toAffineMap) hvert
      (convexHull_subset_affineSpan _ hxt)
    rw [hAfg t ht hxt, hfA hxt]
    exact this
  · -- 2'. closeness
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcarrier x hx
    obtain ⟨a, hxa⟩ := exists_mem_gridBox hM0 hx
    have hta := hKD t ht (Sum.inr (Sum.inr a)) ⟨x, hxt, hxa⟩
    have hball : (f '' (t : Set (Fin n → ℝ))) ⊆ ball (f x) ε := by
      rintro _ ⟨v, hv, rfl⟩
      have hvt := subset_convexHull ℝ _ hv
      rw [mem_ball]
      exact huc v (hsubB t ht hvt) x hx
        (lt_of_le_of_lt (dist_le_of_mem_gridBox hM0 (hta hvt) hxa) hMδ)
    have hxch := intrinsicInterior_subset hxt
    have h1 : g x ∈ (Af t ht) '' convexHull ℝ (t : Set (Fin n → ℝ)) :=
      ⟨x, hxch, (hAfg t ht hxch).symm⟩
    have h2 : (Af t ht) '' (t : Set (Fin n → ℝ)) = f '' (t : Set (Fin n → ℝ)) :=
      image_congr fun v hv => hAfv t ht hv
    have h3 : (Af t ht) '' convexHull ℝ (t : Set (Fin n → ℝ)) =
        convexHull ℝ ((Af t ht) '' (t : Set (Fin n → ℝ))) :=
      AffineMap.image_convexHull (Af t ht).toAffineMap _
    rw [h3, h2] at h1
    have h4 := (convex_ball (f x) ε).convexHull_subset_iff.2 hball h1
    rw [mem_ball, dist_eq_norm] at h4
    exact h4

/-- **Relative PL approximation into an open set** (as the linear frames use it):
if moreover `f` maps the cube into an open set `O` (e.g. `GL⁺_n` or a Stiefel set), the PL
approximation can be chosen equal to `f` off `int P` and such that the straight-line homotopy from
`f` to it stays in `O`. -/
theorem exists_pl_approx_rel_mapsTo {P : Set (Fin n → ℝ)} (hP : IsCompactPolyhedron P)
    (hPb : P ⊆ ball 0 1) (f : (Fin n → ℝ) → V) (hfc : ContinuousOn f (closedBall 0 1))
    (hfpl : IsPiecewiseAffineOn f (closedBall 0 1 \ interior P)) {O : Set V} (hO : IsOpen O)
    (hfO : MapsTo f (closedBall 0 1) O) :
    ∃ g : (Fin n → ℝ) → V, IsPiecewiseAffineOn g (closedBall 0 1) ∧
      EqOn g f (closedBall 0 1 \ interior P) ∧
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x ∈ O := by
  have hK : IsCompact (f '' closedBall (0 : Fin n → ℝ) 1) :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).image_of_continuousOn hfc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO (image_subset_iff.2 hfO)
  obtain ⟨g, hg, hge, hgd⟩ := exists_pl_approx_rel hP hPb f hfc hfpl hδ
  refine ⟨g, hg, hge, fun x hx t ht => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨f x, mem_image_of_mem f hx, ?_⟩
  rw [dist_eq_norm]
  have e : (1 - t) • f x + t • g x - f x = t • (g x - f x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [e, norm_smul, Real.norm_of_nonneg ht.1]
  calc t * ‖g x - f x‖ ≤ 1 * ‖g x - f x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ < δ := by rw [one_mul]; exact hgd x hx

/-! ### Relative to a polyhedron, keeping the rest in the open ball (C10, revised) -/

/-- If some face of a chain is not in the subcomplex `L`, the open derived simplex of the chain
misses `|L|` (from `derived_full`: a point of `|L|` lies in the face spanned by the derived
points of the faces in `L`, which is a proper face). -/
theorem intrinsicInterior_derived_disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {K L : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b : Finset E → E}
    (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
    (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (hLK : L ≤ K)
    {c : Finset (Finset E)} (hc : IsChainIn Fs c) {s₀ : Finset E} (hs₀ : s₀ ∈ c)
    (hs₀L : s₀ ∉ L.faces) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ ((c.image b : Finset E) : Set E))) L.space := by
  classical
  rw [Set.disjoint_left]
  intro y hy hyL
  have hfull := derived_full hFs hb hLK hc (intrinsicInterior_subset hy) hyL
  set t : Finset E := c.image b
  have hind : AffineIndependent ℝ ((↑) : t → E) := hc.affineIndependent hFs hb
  have hr : range ((↑) : t → E) = (t : Set E) := by ext; simp
  rw [← hr] at hy
  set I : Set t := {v | (v : E) ∈ ((c.filter fun s => s ∈ L.faces).image b : Finset E)}
  have himg : ((↑) : t → E) '' I = (((c.filter fun s => s ∈ L.faces).image b : Finset E) : Set E) := by
    ext v
    simp only [mem_image, Finset.mem_coe, I, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      have hvt : v ∈ t := by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_image_of_mem b (Finset.mem_filter.1 hs).1
      exact ⟨⟨v, hvt⟩, hv, rfl⟩
  rw [← himg] at hfull
  have huniv := hind.eq_univ_of_mem_intrinsicInterior_convexHull hy hfull
  have hv₀ : (⟨b s₀, Finset.mem_image_of_mem b hs₀⟩ : t) ∈ I := huniv ▸ mem_univ _
  obtain ⟨s', hs', hbs'⟩ := Finset.mem_image.1 hv₀
  have := hc.injOn hFs hb (Finset.mem_coe.2 (Finset.mem_filter.1 hs').1) (Finset.mem_coe.2 hs₀) hbs'
  exact hs₀L (this ▸ (Finset.mem_filter.1 hs').2)

/-- **Relative PL approximation, keeping the complement in the open ball** (`TopComb.MW.L4`'s
C10): a map continuous on `[-1,1]^n`, PL on a compact polyhedron `A ⊆ [-1,1]^n`, and mapping
`[-1,1]^n − A` into the open unit ball, is uniformly approximated by PL maps equal to it on `A` that
still map `[-1,1]^n − A` into the open unit ball.

Simplicial interpolation on the derived subdivision of a triangulation adapted to `A`, `f`'s pieces
and a fine grid: in the derived subdivision `A` is full, so the carrier of a point off `A` has a
vertex off `A` with positive weight, and its other vertices are limits of points off `A`. -/
theorem exists_pl_approx_rel_ball {A : Set (Fin n → ℝ)} (hA : IsCompactPolyhedron A)
    (hAB : A ⊆ closedBall 0 1) (f : (Fin n → ℝ) → V) (hfc : ContinuousOn f (closedBall 0 1))
    (hfA : IsPiecewiseAffineOn f A) (hfB : MapsTo f (closedBall 0 1 \ A) (ball 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : (Fin n → ℝ) → V, IsPiecewiseAffineOn g (closedBall 0 1) ∧ EqOn g f A ∧
      MapsTo g (closedBall 0 1 \ A) (ball 0 1) ∧
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ‖g x - f x‖ < ε := by
  classical
  set B := closedBall (0 : Fin n → ℝ) 1 with hB
  obtain ⟨N, C, Af0, hC, hcov, hEq⟩ := isPiecewiseAffineOn_iff.1 hfA
  obtain ⟨S, hSf, hScell, hAS⟩ := isCompactPolyhedron_iff_cells.1 hA
  have : Finite S := hSf.to_subtype
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Fin n → ℝ) 1).uniformContinuousOn_of_continuous hfc) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  have hMδ : 1 / (M : ℝ) < δ := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    rw [div_lt_iff₀ hMr]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  -- 1. the triangulation `K`, adapted to `f`'s pieces, `A`'s cells and the grid
  set D : Fin N ⊕ (S ⊕ (Fin n → Fin (2 * M))) → Set (Fin n → ℝ) :=
    Sum.elim C (Sum.elim (fun T : S => (T : Set (Fin n → ℝ))) (gridBox M)) with hD
  have hDpoly : ∀ j, IsConvexPolyhedron (D j) := by
    rintro (i | T | a)
    · exact hC i
    · exact (hScell T T.2).1
    · exact isConvexPolyhedron_coordBox _ _
  obtain ⟨K, hK, -, hKD, -⟩ := exists_triangulation_cells (ι := Unit) (C := fun _ => B)
    (fun _ => isCell_closedBall_one) hDpoly (M := Empty) (F := ℝ) (f := Empty.elim)
    (fun m => m.elim)
  have hspace : K.space = B := by rw [hK.2]; exact iUnion_const B
  have hcarrier : ∀ x ∈ B, ∃ t ∈ K.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (Fin n → ℝ))) := fun x hx =>
    (SimplicialComplex.existsUnique_mem_intrinsicInterior (hspace ▸ hx)).exists
  -- the subcomplex `L` of `A`
  have hcarA : ∀ x ∈ A, ∀ u ∈ K.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (u : Set (Fin n → ℝ))) →
      convexHull ℝ (u : Set (Fin n → ℝ)) ⊆ A := by
    intro x hx u hu hxu
    rw [hAS] at hx
    obtain ⟨T, hT, hxT⟩ := mem_sUnion.1 hx
    have := hKD u hu (Sum.inr (Sum.inl ⟨T, hT⟩)) ⟨x, hxu, hxT⟩
    exact this.trans fun y hy => hAS ▸ mem_sUnion.2 ⟨T, hT, hy⟩
  set L := subcomplexIn K A with hL
  have hLK : L ≤ K := subcomplexIn_le K A
  have hLspace : L.space = A := space_subcomplexIn_eq fun x hx => by
    obtain ⟨u, hu, hxu⟩ := hcarrier x (hAB hx)
    exact ⟨u, hu, intrinsicInterior_subset hxu, hcarA x hx u hu hxu⟩
  -- 2. the derived subdivision `K'`
  set Fs := hK.1.toFinset with hFsdef
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces := fun s => hK.1.mem_toFinset
  set b : Finset (Fin n → ℝ) → Fin n → ℝ := fun s => s.centroid ℝ id with hbdef
  have hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set K' := derived hFs hb with hK'
  have hK'sub := isSubdivision_derived hFs hb
  have hK'space : K'.space = B := hK'sub.1.trans hspace
  have : Finite K'.faces := (finite_faces_derived hFs hb).to_subtype
  -- 3. the interpolation
  obtain ⟨g, -, -, hgA⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine K'
    (locallyFinite_of_finite _) f
  choose Af hAfv hAfg using hgA
  have hsubB : ∀ t ∈ K'.faces, convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ B := fun t ht =>
    hK'space ▸ K'.convexHull_subset_space ht
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · -- PL
    refine isPiecewiseAffineOn_of_finite (ι := K'.faces)
      (C := fun s => convexHull ℝ ((s : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)))
      (A := fun s => Af s.1 s.2) (fun s => AffineIndependent.isConvexPolyhedron_convexHull (K'.indep s.2))
      ?_ fun s x hx => hAfg s.1 s.2 hx.2
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hK'space ▸ hx)
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · -- `g = f` on `A`
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hcarrier x (hAB hx)
    have huA := hcarA x hx u hu hxu
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hx)
    have huC := hKD u hu (Sum.inl i) ⟨x, hxu, hxi⟩
    have hfu : EqOn f (Af0 i) (convexHull ℝ (u : Set (Fin n → ℝ))) := fun y hy =>
      hEq i ⟨huA hy, huC hy⟩
    obtain ⟨W, hW, hWu⟩ := TopComb.RegNbhd.exists_isRep hb
      (fun s hs => (hFs s).2 hs) u.card u hu le_rfl x (intrinsicInterior_subset hxu)
    set c := Fs.filter fun s => W s ≠ 0 with hcdef
    have hc : IsChainIn Fs c := by
      refine ⟨?_, Finset.filter_subset _ _, fun s hs t ht => hW.chain s t
        (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 ht).2⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h1 := hW.sum_one
      rw [Finset.sum_eq_zero fun s hs => not_not.1 (hemp hs)] at h1
      exact zero_ne_one h1
    have hxt : x ∈ convexHull ℝ ((c.image b : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      (mem_convexHull_image_chain_iff hFs hb hc).2 ⟨W, hW, fun s hs =>
        Finset.mem_filter.2 ⟨hW.supp s hs, hs⟩⟩
    have ht : c.image b ∈ K'.faces := image_mem_derived_faces hFs hb hc
    have hvert : EqOn (Af _ ht) (Af0 i) ((c.image b : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      have hsu : s ⊆ u := hWu s (Finset.mem_filter.1 hs).2
      have hbs : b s ∈ convexHull ℝ (u : Set (Fin n → ℝ)) :=
        convexHull_mono (Finset.coe_subset.2 hsu)
          (intrinsicInterior_subset (hb s ((hFs s).1 (Finset.mem_filter.1 hs).1)))
      exact (hAfv _ ht hv).trans (hfu hbs)
    have := AffineMap.eqOn_affineSpan (f := (Af _ ht).toAffineMap) (g := (Af0 i).toAffineMap) hvert
      (convexHull_subset_affineSpan _ hxt)
    rw [hAfg _ ht hxt, hfu (intrinsicInterior_subset hxu)]
    exact this
  · -- `[-1,1]^n − A` goes into the open ball
    rintro x ⟨hxB, hxA⟩
    obtain ⟨t, ht, hxt⟩ :=
      (SimplicialComplex.existsUnique_mem_intrinsicInterior (hK'space ▸ hxB)).exists
    obtain ⟨c, hc, rfl⟩ := (mem_derived_faces hFs hb).1 ht
    -- some face of the chain is not in `L`
    obtain ⟨s₀, hs₀, hs₀L⟩ : ∃ s₀ ∈ c, s₀ ∉ L.faces := by
      by_contra hall
      push Not at hall
      obtain ⟨s, hs, htop⟩ := hc.exists_top
      have := convexHull_image_subset_top hFs hb hc htop (intrinsicInterior_subset hxt)
      exact hxA (hLspace ▸ L.convexHull_subset_space (hall s hs) this)
    have hs₀K : s₀ ∈ K.faces := (hFs s₀).1 (hc.2.1 hs₀)
    set v₀ := b s₀
    have hv₀t : v₀ ∈ ((c.image b : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem b hs₀)
    have hv₀A : v₀ ∉ A := fun h =>
      hs₀L ((derivedPoint_mem_space_iff hb hLK hs₀K).1 (hLspace ▸ h))
    -- the open simplex misses `A`; so `f` maps the closed simplex into the closed ball
    have hdisj := intrinsicInterior_derived_disjoint hFs hb hLK hc hs₀ hs₀L
    rw [hLspace] at hdisj
    set T := ((c.image b : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
    have hTB := hsubB _ ht
    have hfcl : ∀ v ∈ convexHull ℝ T, f v ∈ closedBall (0 : V) 1 := by
      intro v hv
      have hvcl := convexHull_subset_closure_intrinsicInterior (K'.indep ht)
        (K'.nonempty_of_mem_faces ht) hv
      have hcw : ContinuousWithinAt f (intrinsicInterior ℝ (convexHull ℝ T)) v :=
        (hfc v (hTB hv)).mono fun z hz => hTB (intrinsicInterior_subset hz)
      have h1 := hcw.mem_closure_image hvcl
      refine closure_minimal ?_ isClosed_closedBall h1
      rintro _ ⟨z, hz, rfl⟩
      exact ball_subset_closedBall
        (hfB ⟨hTB (intrinsicInterior_subset hz), Set.disjoint_left.1 hdisj hz⟩)
    -- write `x` on the open segment from a point `y` of the simplex to `v₀`
    have hdir : x - v₀ ∈ (affineSpan ℝ (convexHull ℝ T)).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (intrinsicInterior_subset hxt))
        (mem_affineSpan ℝ (subset_convexHull ℝ T hv₀t))
    obtain ⟨δ', hyT, hδ'⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxt
      hdir).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
    set y := x + δ' • (x - v₀)
    set lam : ℝ := δ' / (1 + δ')
    have hlam0 : 0 < lam := div_pos hδ' (by linarith)
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hxline : x = AffineMap.lineMap y v₀ lam := by
      have h1 : (1 : ℝ) + δ' ≠ 0 := by linarith
      funext i
      simp only [AffineMap.lineMap_apply_module, y, lam, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hgx : g x = AffineMap.lineMap (Af _ ht y) (Af _ ht v₀) lam := by
      rw [hAfg _ ht (intrinsicInterior_subset hxt), hxline]
      exact ((Af _ ht).toAffineMap.apply_lineMap y v₀ lam)
    have hAy : Af _ ht y ∈ closedBall (0 : V) 1 := by
      have h1 : Af _ ht y ∈ (Af _ ht) '' convexHull ℝ T := ⟨y, hyT, rfl⟩
      have h3 : (Af _ ht) '' convexHull ℝ T = convexHull ℝ ((Af _ ht) '' T) :=
        AffineMap.image_convexHull (Af _ ht).toAffineMap _
      rw [h3] at h1
      refine (convex_closedBall (0 : V) 1).convexHull_subset_iff.2 ?_ h1
      rintro _ ⟨v, hv, rfl⟩
      rw [show (Af _ ht) v = f v from hAfv _ ht hv]
      exact hfcl v (subset_convexHull ℝ T hv)
    have hAv : Af _ ht v₀ ∈ ball (0 : V) 1 := by
      rw [show Af _ ht v₀ = f v₀ from hAfv _ ht hv₀t]
      exact hfB ⟨hTB (subset_convexHull ℝ T hv₀t), hv₀A⟩
    rw [hgx, mem_ball_zero_iff, AffineMap.lineMap_apply_module]
    rw [mem_closedBall_zero_iff] at hAy
    rw [mem_ball_zero_iff] at hAv
    calc ‖(1 - lam) • Af _ ht y + lam • Af _ ht v₀‖
        ≤ (1 - lam) * ‖Af _ ht y‖ + lam * ‖Af _ ht v₀‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hlam0.le]
      _ < 1 := by nlinarith
  · -- closeness
    intro x hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hK'space ▸ hx)
    obtain ⟨s, hs, hts⟩ := hK'sub.exists_convexHull_subset ht
    have hsc := centroid_mem_intrinsicInterior hs
    obtain ⟨a, hca⟩ := exists_mem_gridBox hM0
      (hspace ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hsc))
    have hsa := hKD s hs (Sum.inr (Sum.inr a)) ⟨_, hsc, hca⟩
    have hxa := hsa (hts hxt)
    have hball : (f '' (t : Set (Fin n → ℝ))) ⊆ ball (f x) ε := by
      rintro _ ⟨v, hv, rfl⟩
      have hvt := subset_convexHull ℝ _ hv
      rw [mem_ball]
      exact huc v (hsubB t ht hvt) x hx
        (lt_of_le_of_lt (dist_le_of_mem_gridBox hM0 (hsa (hts hvt)) hxa) hMδ)
    have h1 : g x ∈ (Af t ht) '' convexHull ℝ (t : Set (Fin n → ℝ)) :=
      ⟨x, hxt, (hAfg t ht hxt).symm⟩
    have h2 : (Af t ht) '' (t : Set (Fin n → ℝ)) = f '' (t : Set (Fin n → ℝ)) :=
      image_congr fun v hv => hAfv t ht hv
    have h3 : (Af t ht) '' convexHull ℝ (t : Set (Fin n → ℝ)) =
        convexHull ℝ ((Af t ht) '' (t : Set (Fin n → ℝ))) :=
      AffineMap.image_convexHull (Af t ht).toAffineMap _
    rw [h3, h2] at h1
    have h4 := (convex_ball (f x) ε).convexHull_subset_iff.2 hball h1
    rw [mem_ball, dist_eq_norm] at h4
    exact h4

end TopComb
