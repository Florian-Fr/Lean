module

public import TopComb.FiberPolytopes.MonotonePathPolytopes
public import TopComb.Polytopes.Bipyramids

/-!
# The vertices of monotone path polytopes

Let `P` be a polytope and `a` a linear functional that is not constant on `P`.

* `TopComb.FiberPolytopes.exists_isMonotoneEdgePath_of_mem_extremePoints`: every vertex of the
  monotone path polytope is the average of a coherent monotone edge path.
* `TopComb.FiberPolytopes.bijOn_pathPoint`: **the coherent monotone edge paths correspond to the
  vertices of the monotone path polytope**; the vertex of a path is the average of its section.
* `TopComb.FiberPolytopes.pathPoint_mem_extremePoints_iff`: the point of an increasing path of
  vertices is a vertex if and only if the path is a coherent path of edges.

The proof follows the faces of a tight coherent subdivision of the interval `a(P)` from the minimum
to the maximum of `a`.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Section 9.2.
-/

@[expose] public section

open MeasureTheory Set Convex TopComb.Subdivisions

namespace TopComb.FiberPolytopes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V →ₗ[ℝ] ℝ} {P : Set V}

/-- An extreme point of `P` on a segment in `P` is an end of the segment. -/
theorem eq_or_eq_of_mem_segment {x y z : V} (hz : z ∈ P.extremePoints ℝ) (hx : x ∈ P) (hy : y ∈ P)
    (h : z ∈ segment ℝ x y) : z = x ∨ z = y := by
  rcases (mem_extremePoints_iff_forall_segment.1 hz).2 x hx y hy h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The ends of an edge are vertices. -/
theorem mem_extremePoints_of_isFace_segment {x y : V} (h : IsFace P (segment ℝ x y)) :
    x ∈ P.extremePoints ℝ ∧ y ∈ P.extremePoints ℝ := by
  have h1 := Polytopes.extremePoints_segment_eq x y
  exact ⟨((Polytopes.mem_extremePoints_face h).1 (h1 ▸ mem_insert x {y})).1,
    ((Polytopes.mem_extremePoints_face h).1 (h1 ▸ mem_insert_of_mem x rfl)).1⟩

/-! ### Following the faces of a tight subdivision -/

section Steps

variable {ι : Type*} [Fintype ι] {p : ι → V} {S : Subdivision fun i => a (p i)} {γ : ℝ → V}
  {m M t : ℝ}

/-- Above every point `t` other than the maximum there is an edge of a tight subdivision whose
projection contains `t` and larger values. -/
theorem exists_edge (hS : S.IsInduced p) (hP : a '' convexHull ℝ (range p) = Icc m M)
    (hγ : ∀ C ∈ S.cells, ∀ y ∈ convexHull ℝ (p '' (C : Set ι)), y = γ (a y))
    (ht : t ∈ Icc m M) (htM : t < M) :
    ∃ α β, m ≤ α ∧ α ≤ t ∧ t < β ∧ β ≤ M ∧
      IsFace (convexHull ℝ (range p)) (segment ℝ (γ α) (γ β)) ∧ a (γ α) = α ∧ a (γ β) = β ∧
        ∀ y ∈ segment ℝ (γ α) (γ β), y = γ (a y) := by
  have hQ : convexHull ℝ (range fun i => a (p i)) = Icc m M := by
    rw [← image_convexHull_range, hP]
  obtain ⟨C, hC, htC, ε, hε, -, hεC⟩ := S.exists_mem_segment (x := t) (y := M) (hQ ▸ ht)
    (hQ ▸ ⟨ht.1.trans ht.2, le_rfl⟩)
  have hFP := (hS C hC).isFace_convexHull
  rw [Finset.coe_univ, image_univ] at hFP
  set F := convexHull ℝ (p '' (C : Set ι)) with hF
  have himg : convexHull ℝ ((fun i => a (p i)) '' (C : Set ι)) = a '' F := by
    rw [hF, LinearMap.image_convexHull, image_image]
  rw [himg] at htC hεC
  have hFc : IsCompact F := (isPolytope_convexHull_image p C).isCompact
  have hFconv : Convex ℝ F := convex_convexHull ℝ _
  have hne : F.Nonempty := image_nonempty.1 ⟨t, htC⟩
  have hca : ContinuousOn a F := a.continuous_of_finiteDimensional.continuousOn
  obtain ⟨x, hx, hxmin⟩ := hFc.exists_isMinOn hne hca
  obtain ⟨y, hy, hymax⟩ := hFc.exists_isMaxOn hne hca
  have hmem {z : V} (hz : z ∈ F) : a z ∈ Icc m M := hP ▸ mem_image_of_mem a (hFP.subset hz)
  have hxγ := hγ C hC x hx
  have hyγ := hγ C hC y hy
  have h1 : a x ≤ t := by
    obtain ⟨z, hz, rfl⟩ := htC
    exact hxmin hz
  have h2 : t < a y := by
    obtain ⟨z, hz, h⟩ := hεC
    have h3 : a z ≤ a y := hymax hz
    rw [h, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h3
    nlinarith
  have hseg : segment ℝ x y = F := by
    refine (hFconv.segment_subset hx hy).antisymm fun z hz => ?_
    have h3 : a z ∈ a '' segment ℝ x y := by
      have h4 := image_segment ℝ a.toAffineMap x y
      rw [LinearMap.coe_toAffineMap] at h4
      rw [h4, segment_eq_Icc (h1.trans h2.le)]
      exact ⟨hxmin hz, hymax hz⟩
    obtain ⟨z', hz', h⟩ := h3
    have h4 := hγ C hC z' (hFconv.segment_subset hx hy hz')
    rw [h, ← hγ C hC z hz] at h4
    exact h4 ▸ hz'
  refine ⟨a x, a y, (hmem hx).1, h1, h2, (hmem hy).2, ?_, ?_, ?_, ?_⟩
  · rw [← hxγ, ← hyγ, hseg]
    exact hFP
  · rw [← hxγ]
  · rw [← hyγ]
  · rw [← hxγ, ← hyγ, hseg]
    exact hγ C hC

/-- An edge of a tight subdivision begins at every vertex other than the maximum. -/
theorem exists_edge_of_mem_extremePoints (hS : S.IsInduced p)
    (hP : a '' convexHull ℝ (range p) = Icc m M)
    (hγ : ∀ C ∈ S.cells, ∀ y ∈ convexHull ℝ (p '' (C : Set ι)), y = γ (a y))
    (hγt : a (γ t) = t) (ht : γ t ∈ (convexHull ℝ (range p)).extremePoints ℝ) (htM : t < M) :
    ∃ β, t < β ∧ β ≤ M ∧ IsFace (convexHull ℝ (range p)) (segment ℝ (γ t) (γ β)) ∧
      a (γ β) = β ∧ ∀ y ∈ segment ℝ (γ t) (γ β), y = γ (a y) := by
  have htI : t ∈ Icc m M := hP ▸ ⟨γ t, ht.1, hγt⟩
  obtain ⟨α, β, -, h1, h2, h3, hF, hα, hβ, hseg⟩ := exists_edge hS hP hγ htI htM
  have h4 : γ t ∈ segment ℝ (γ α) (γ β) := by
    have h5 : t ∈ a '' segment ℝ (γ α) (γ β) := by
      have h6 := image_segment ℝ a.toAffineMap (γ α) (γ β)
      rw [LinearMap.coe_toAffineMap] at h6
      rw [h6, hα, hβ, segment_eq_Icc (h1.trans h2.le)]
      exact ⟨h1, h2.le⟩
    obtain ⟨y, hy, hyt⟩ := h5
    have h6 := hseg y hy
    rw [hyt] at h6
    exact h6 ▸ hy
  have hends := mem_extremePoints_of_isFace_segment hF
  rcases eq_or_eq_of_mem_segment ht hends.1.1 hends.2.1 h4 with h | h
  · have h5 : t = α := by rw [← hγt, h, hα]
    subst h5
    exact ⟨β, h2, h3, hF, hβ, hseg⟩
  · exact absurd (by rw [← hγt, h, hβ] : t = β) h2.ne

/-- From every vertex on the section of a tight subdivision there is a path of edges to the
maximum. -/
theorem exists_edge_sequence (hS : S.IsInduced p) (hP : a '' convexHull ℝ (range p) = Icc m M)
    (hγ : ∀ C ∈ S.cells, ∀ y ∈ convexHull ℝ (p '' (C : Set ι)), y = γ (a y))
    (hγt : a (γ t) = t) (ht : γ t ∈ (convexHull ℝ (range p)).extremePoints ℝ) :
    ∃ (n : ℕ) (u : ℕ → V), u 0 = γ t ∧ a (u n) = M ∧
      (∀ k ≤ n, u k ∈ (convexHull ℝ (range p)).extremePoints ℝ) ∧
      ∀ k < n, a (u k) < a (u (k + 1)) ∧
        IsFace (convexHull ℝ (range p)) (segment ℝ (u k) (u (k + 1))) ∧
        ∀ y ∈ segment ℝ (u k) (u (k + 1)), y = γ (a y) := by
  have hfin : ((convexHull ℝ (range p)).extremePoints ℝ).Finite := by
    refine (Set.finite_range p).subset extremePoints_convexHull_subset
  induction hN : ({w ∈ (convexHull ℝ (range p)).extremePoints ℝ | t < a w}).ncard using
    Nat.strong_induction_on generalizing t with
  | _ N ih =>
    have htI : t ∈ Icc m M := hP ▸ ⟨γ t, ht.1, hγt⟩
    rcases htI.2.eq_or_lt with rfl | htM
    · exact ⟨0, fun _ => γ t, rfl, hγt, fun _ _ => ht, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    obtain ⟨β, h1, h2, hF, hβ, hseg⟩ := exists_edge_of_mem_extremePoints hS hP hγ hγt ht htM
    have hβe := (mem_extremePoints_of_isFace_segment hF).2
    have hlt : ({w ∈ (convexHull ℝ (range p)).extremePoints ℝ | β < a w}).ncard < N := by
      rw [← hN]
      refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, h1.trans hw.2⟩, fun h => ?_⟩
        (hfin.subset fun w hw => hw.1)
      have := (h ⟨hβe, hβ.symm ▸ h1⟩ : γ β ∈ {w ∈ _ | β < a w}).2
      rw [hβ] at this
      exact lt_irrefl _ this
    obtain ⟨n, u, hu0, hun, hue, hu⟩ := ih _ hlt hβ hβe rfl
    refine ⟨n + 1, fun k => Nat.casesOn k (γ t) u, rfl, hun, fun k hk => ?_, fun k hk => ?_⟩
    · cases k with
      | zero => exact ht
      | succ k => exact hue k (by omega)
    · cases k with
      | zero =>
        change a (γ t) < a (u 0) ∧ IsFace _ (segment ℝ (γ t) (u 0)) ∧
          ∀ y ∈ segment ℝ (γ t) (u 0), y = γ (a y)
        rw [hu0, hγt, hβ]
        exact ⟨h1, hF, hseg⟩
      | succ k => exact hu k (by omega)

end Steps

/-! ### The vertices -/

omit [FiniteDimensional ℝ V] in
/-- Every polytope is the convex hull of a finite family of points. -/
theorem exists_family (hP : IsPolytope P) :
    ∃ s : Finset V, convexHull ℝ (range ((↑) : s → V)) = P := by
  obtain ⟨s, hs⟩ := hP
  exact ⟨s, by rwa [Subtype.range_coe]⟩

omit [FiniteDimensional ℝ V] in
theorem affineSpan_range_eq_top {ι : Type*} {p : ι → V}
    (ha : ∃ x ∈ convexHull ℝ (range p), ∃ y ∈ convexHull ℝ (range p), a x ≠ a y) :
    affineSpan ℝ (range fun i => a (p i)) = ⊤ := by
  obtain ⟨x, hx, y, hy, hne⟩ := ha
  have h1 : ∀ z ∈ convexHull ℝ (range p), a z ∈ affineSpan ℝ (range fun i => a (p i)) :=
    fun z hz => convexHull_subset_affineSpan _ (image_convexHull_range p a ▸ mem_image_of_mem a hz)
  refine eq_top_iff.2 fun z _ => ?_
  have h2 := AffineMap.lineMap_mem ((z - a x) / (a y - a x)) (h1 x hx) (h1 y hy)
  rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul,
    div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm), sub_add_cancel] at h2

/-- **Every vertex of the monotone path polytope comes from a coherent monotone edge path.** -/
theorem exists_isMonotoneEdgePath_of_mem_extremePoints (hP : IsPolytope P)
    (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y) {w : V}
    (hw : w ∈ (fiberPolytope volume P a).extremePoints ℝ) :
    ∃ (n : ℕ) (v : Fin (n + 1) → V), IsMonotoneEdgePath P a v ∧ IsCoherentPath P a v ∧
      pathPoint a v = w := by
  obtain ⟨s, hs⟩ := exists_family hP
  subst hs
  have hconv := convex_convexHull ℝ (range ((↑) : s → V))
  have hspan := affineSpan_range_eq_top ha
  -- the tight coherent subdivision of the vertex, and its section
  let F : {F : Set V // F ∈ PaperLib.polytopeFaces
    (fiberPolytope volume (convexHull ℝ (range ((↑) : s → V))) a)} :=
    ⟨{w}, singleton_mem_polytopeFaces volume hspan hw⟩
  have hFw : (fiberFaceOrderIso volume hspan ((fiberFaceOrderIso volume hspan).symm F) : Set V) =
      {w} := by rw [OrderIso.apply_symm_apply]
  obtain ⟨γ, ⟨hγ, c, hc⟩, hγS, havg⟩ := exists_fiberFaceOrderIso_eq_singleton volume hspan _
    (isTight_of_fiberFaceOrderIso_eq_singleton volume hspan _ hFw)
  have hSi := ((fiberFaceOrderIso volume hspan).symm F).2.isInduced
  rw [hFw] at havg
  have havg := Set.singleton_injective havg
  -- the interval
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := ha
  have hca := a.continuous_of_finiteDimensional.continuousOn
    (s := convexHull ℝ (range ((↑) : s → V)))
  obtain ⟨x, hx, hxmin⟩ := hP.isCompact.exists_isMinOn ⟨x₀, hx₀⟩ hca
  obtain ⟨y, hy, hymax⟩ := hP.isCompact.exists_isMaxOn ⟨x₀, hx₀⟩ hca
  have himg : a '' convexHull ℝ (range ((↑) : s → V)) = Icc (a x) (a y) := by
    refine Subset.antisymm ?_ ((hconv.linear_image a).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hxmin hz, hymax hz⟩
  have hxy : a x < a y := by
    have h1 : a x ≤ a x₀ := hxmin hx₀
    have h2 : a x ≤ a y₀ := hxmin hy₀
    have h3 : a x₀ ≤ a y := hymax hx₀
    have h4 : a y₀ ≤ a y := hymax hy₀
    rcases hne.lt_or_gt with h | h <;> linarith
  have hγx : a (γ (a x)) = a x := hγ.map_eq ⟨x, hx, rfl⟩
  -- the first vertex
  have hstart : γ (a x) ∈ (convexHull ℝ (range ((↑) : s → V))).extremePoints ℝ := by
    obtain ⟨α, β, h1, h2, -, -, hF', -⟩ := exists_edge hSi himg hγS ⟨le_rfl, hxy.le⟩ hxy
    rw [le_antisymm h1 h2]
    exact (mem_extremePoints_of_isFace_segment hF').1
  obtain ⟨n, u, hu0, hun, hue, hu⟩ := exists_edge_sequence hSi himg hγS hγx hstart
  let v : Fin (n + 1) → V := fun i => u i
  have hv0 : a (v 0) = a x := by
    change a (u 0) = a x
    rw [hu0, hγx]
  have hvn : a (v (Fin.last n)) = a y := hun
  have hv : IsMonotoneEdgePath (convexHull ℝ (range ((↑) : s → V))) a v :=
    { mem := fun i => (hue i (by omega)).1
      strictMono := Fin.strictMono_iff_lt_succ.2 fun i => (hu i i.2).1
      isMinOn := fun z hz => (hv0.trans_le (hxmin hz) : a (v 0) ≤ a z)
      isMaxOn := fun z hz => ((hymax hz).trans_eq hvn.symm : a z ≤ a (v (Fin.last n)))
      mem_extremePoints := fun i => hue i (by omega)
      isFace_segment := fun i => (hu i i.2).2.1 }
  -- the section of the path is the section of the subdivision
  have heq : EqOn (pathSection a v) γ (a '' convexHull ℝ (range ((↑) : s → V))) := by
    intro t ht
    rw [hv.toIsIncreasingPath.image_eq hconv] at ht
    obtain ⟨h1, h2 | ⟨i, h2⟩⟩ := exists_pathSection_mem_segment hv.strictMono ht
    · have h3 : t = a x := by rw [← h1, h2, hv0]
      rw [h2, h3]
      exact hu0
    · have h3 := (hu i i.2).2.2 _ h2
      rwa [h1] at h3
  refine ⟨n, v, hv, ⟨c, fun z hz hle => ?_⟩, ?_⟩
  · rw [heq ⟨z, hz, rfl⟩] at hle ⊢
    exact hc z hz hle
  · have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    rw [← hv.toIsIncreasingPath.setAverage_pathSection hconv, havg, setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun ?_ heq
    rw [himg]
    exact measurableSet_Icc

omit [FiniteDimensional ℝ V] in
/-- The points of an increasing path of vertices are the vertices of `P` on its section. -/
theorem IsIncreasingPath.range_eq (hP : Convex ℝ P) {n : ℕ} {v : Fin (n + 1) → V}
    (h : IsIncreasingPath P a v) (hve : ∀ i, v i ∈ P.extremePoints ℝ) :
    range v = P.extremePoints ℝ ∩ pathSection a v '' (a '' P) := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨hve i, _, ⟨v i, h.mem i, rfl⟩, pathSection_apply h.strictMono i⟩
  · rintro ⟨hw, t, ht, rfl⟩
    rw [h.image_eq hP] at ht
    rcases (exists_pathSection_mem_segment h.strictMono ht).2 with h1 | ⟨i, h1⟩
    · exact ⟨0, h1.symm⟩
    · rcases eq_or_eq_of_mem_segment hw (h.mem _) (h.mem _) h1 with h2 | h2
      · exact ⟨_, h2.symm⟩
      · exact ⟨_, h2.symm⟩

omit [FiniteDimensional ℝ V] in
/-- **An increasing path of vertices is determined by its section.** -/
theorem IsIncreasingPath.eq_of_eqOn (hP : Convex ℝ P) {n m : ℕ} {v : Fin (n + 1) → V}
    {w : Fin (m + 1) → V} (hv : IsIncreasingPath P a v) (hve : ∀ i, v i ∈ P.extremePoints ℝ)
    (hw : IsIncreasingPath P a w) (hwe : ∀ i, w i ∈ P.extremePoints ℝ)
    (h : EqOn (pathSection a v) (pathSection a w) (a '' P)) :
    (⟨n, v⟩ : Σ n, Fin (n + 1) → V) = ⟨m, w⟩ := by
  have h1 : range v = range w := by rw [hv.range_eq hP hve, hw.range_eq hP hwe, h.image_eq]
  have hinj {k : ℕ} {u : Fin (k + 1) → V} (hu : StrictMono fun i => a (u i)) :
      Function.Injective u := fun i j hij => hu.injective (congrArg a hij)
  have h2 : n = m := by
    have h3 := congrArg Set.ncard h1
    rw [← image_univ, ← image_univ, Set.ncard_image_of_injective _ (hinj hv.strictMono),
      Set.ncard_image_of_injective _ (hinj hw.strictMono), Set.ncard_univ, Set.ncard_univ,
      Nat.card_fin, Nat.card_fin] at h3
    omega
  subst h2
  have h3 : (fun i => a (v i)) = fun i => a (w i) := by
    refine (hv.strictMono.range_inj_of_wellFoundedLT hw.strictMono).1 ?_
    change range (a ∘ v) = range (a ∘ w)
    rw [range_comp, range_comp, h1]
  refine congrArg _ (funext fun i => ?_)
  rw [← pathSection_apply hv.strictMono i, h ⟨v i, hv.mem i, rfl⟩, congrFun h3 i,
    pathSection_apply hw.strictMono i]

/-- **The vertices of the monotone path polytope** of a polytope `P` and a linear functional `a`
that is not constant on `P` correspond to the coherent monotone edge paths: the map that sends a
path to the average of its section is a bijection. -/
theorem bijOn_pathPoint (hP : IsPolytope P) (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y) :
    BijOn (fun φ : Σ n, Fin (n + 1) → V => pathPoint a φ.2)
      {φ | IsMonotoneEdgePath P a φ.2 ∧ IsCoherentPath P a φ.2}
      ((fiberPolytope volume P a).extremePoints ℝ) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hconv := hP.convex
  obtain ⟨s, hs⟩ := exists_family hP
  subst hs
  have hspan := affineSpan_range_eq_top ha
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, v⟩ ⟨hv, hc⟩
    have h1 := (hv.toIsIncreasingPath.isCoherentSection hconv hc).average_mem_extremePoints volume
      hspan
    rwa [hv.toIsIncreasingPath.setAverage_pathSection hconv] at h1
  · rintro ⟨n, v⟩ ⟨hv, hc⟩ ⟨m, w⟩ ⟨hw, -⟩ h
    refine (hw.toIsIncreasingPath.eq_of_eqOn hconv hw.mem_extremePoints hv.toIsIncreasingPath
      hv.mem_extremePoints ?_).symm
    refine (hv.toIsIncreasingPath.isCoherentSection hconv hc).eqOn_of_average_eq volume hspan
      (hw.toIsIncreasingPath.isSection hconv) ?_
    rw [hv.toIsIncreasingPath.setAverage_pathSection hconv,
      hw.toIsIncreasingPath.setAverage_pathSection hconv]
    exact h.symm
  · intro w hw
    obtain ⟨n, v, hv, hc, h⟩ := exists_isMonotoneEdgePath_of_mem_extremePoints hP ha hw
    exact ⟨⟨n, v⟩, ⟨hv, hc⟩, h⟩

/-- **Which paths give vertices**: the point of an increasing path of vertices of `P` is a vertex of
the monotone path polytope if and only if consecutive points are joined by edges of `P` and the path
is coherent. -/
theorem pathPoint_mem_extremePoints_iff (hP : IsPolytope P) (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y)
    {n : ℕ} {v : Fin (n + 1) → V} (hv : IsIncreasingPath P a v)
    (hve : ∀ i, v i ∈ P.extremePoints ℝ) :
    pathPoint a v ∈ (fiberPolytope volume P a).extremePoints ℝ ↔
      IsMonotoneEdgePath P a v ∧ IsCoherentPath P a v := by
  refine ⟨fun h => ?_, fun h => (bijOn_pathPoint hP ha).mapsTo (x := ⟨n, v⟩) h⟩
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hconv := hP.convex
  obtain ⟨m, w, hw, hwc, hwv⟩ := exists_isMonotoneEdgePath_of_mem_extremePoints hP ha h
  have hcs := hw.toIsIncreasingPath.isCoherentSection hconv hwc
  have heq : EqOn (pathSection a v) (pathSection a w) (a '' P) := by
    obtain ⟨s, hs⟩ := exists_family hP
    subst hs
    refine hcs.eqOn_of_average_eq volume (affineSpan_range_eq_top ha) (hv.isSection hconv) ?_
    rw [hv.setAverage_pathSection hconv, hw.toIsIncreasingPath.setAverage_pathSection hconv, hwv]
  have h1 := hv.eq_of_eqOn hconv hve hw.toIsIncreasingPath hw.mem_extremePoints heq
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
  rw [eq_of_heq h2]
  exact ⟨hw, hwc⟩

end TopComb.FiberPolytopes
