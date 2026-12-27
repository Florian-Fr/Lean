module

public import TopComb.Basic.Defs
public import TopComb.Polytope.HalfspaceDescription
public import TopComb.Polytope.Skeleton
import Mathlib.Analysis.Convex.KreinMilman
import TopComb.PLMfd.LinearSimplicial

/-!
# Maps from a simplex to a polytope that separate disjoint faces

Let `P` be a nonempty polytope of dimension at least `m`. There is a continuous map
`g : Δ_m → P` such that points `x`, `y` of the simplex with disjoint supports are sent to points
with disjoint minimal faces: `minimalFace P (g x) ∩ minimalFace P (g y) = ∅`
(`exists_simplexMap`). So Tverberg-type theorems for continuous maps on simplices carry over to
polytopes. By a theorem of B. Grünbaum (*Convex Polytopes*, Wiley, 1967) every polytope is a
refinement of a simplex of the same dimension; for Tverberg-type theorems the map `g` is sufficient.

## The proof

The proof is by induction on `m`. Let `v` be a vertex of `P` and let `ℓ = c` be a hyperplane that
separates `v` from the other vertices. The section `Q = P ∩ {ℓ = c}` is a polytope of dimension at
least `m - 1`. Let `g' : Δ_{m-1} → Q` be the map for `Q`.

* `inter_subset_of_disjoint_minimalFace`: if the minimal faces in `Q` of `q, q' ∈ Q` are disjoint,
  then the minimal faces `G`, `G'` of `q`, `q'` in `P` meet at most in `v`. Indeed `G` and `G'`
  contain `v`, as all other vertices are on one side of the hyperplane. If they have another common
  vertex `u`, then the segment from `v` to `u` meets the hyperplane in a point of both minimal faces
  in `Q`.
* `exists_exitMap`: there is a continuous map `e : Q → P` such that `q` lies on the segment from `v`
  to `e q`, and the minimal face of `e q` lies in the minimal face of `q` and does not contain `v`.
  The point `e q` is the last point of `P` on the ray from `v` through `q`. If `P` is given by the
  inequalities `l_i ≤ c_i`, its parameter is the inverse of the maximum of the functions
  `(l_i q - l_i v) / (c_i - l_i v)` with `l_i v < c_i`.

For `x = (1 - s) e₀ + s w` with `w` in the facet of `Δ_m` opposite to `e₀`, let
`g x = v + s (e (g' w) - v)`. The minimal face of `g x` lies in the minimal face of `g' w` in `P`,
and for `s = 1` it does not contain `v`. Two points `x`, `y` with disjoint supports cannot both have
`s < 1`, so their minimal faces are disjoint.
-/

@[expose] public section

open Set Topology

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-! ### Sections near a vertex -/

/-- The linear functional `l` and the number `c` separate the vertex `v` of `P` from the other
vertices of `P`. -/
structure Separates (P : Set E) (v : E) (l : StrongDual ℝ E) (c : ℝ) : Prop where
  mem : v ∈ P
  lt : c < l v
  gt : ∀ u ∈ P.extremePoints ℝ, u ≠ v → l u < c

/-- Every vertex of a polytope can be separated from the other vertices. -/
theorem exists_separates (hP : Convex.IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    ∃ l c, Separates P v l c := by
  have hvP : v ∈ P := hv.1
  have hface : Convex.IsFace P {v} := by
    rw [← (Convex.minimalFace_eq_singleton_iff hP hvP).2 hv]
    exact Convex.isFace_minimalFace hP hvP
  obtain ⟨l, hl⟩ := hface ⟨v, rfl⟩
  have hlt : ∀ u ∈ P.extremePoints ℝ, u ≠ v → l u < l v := by
    intro u hu hne
    by_contra h
    have hmax : ∀ y ∈ P, l y ≤ l v := by
      have h1 : v ∈ ({v} : Set E) := rfl
      rw [hl] at h1
      exact h1.2
    have h2 : u ∈ ({v} : Set E) := by
      rw [hl]
      exact ⟨hu.1, fun y hy => (hmax y hy).trans (not_lt.1 h)⟩
    exact hne h2
  have hfin : (P.extremePoints ℝ \ {v}).Finite := hP.extremePoints_finite.sdiff
  have hc : ∀ᶠ c in 𝓝[<] (l v), ∀ u ∈ P.extremePoints ℝ \ {v}, l u < c := by
    rw [Filter.eventually_all_finite hfin]
    exact fun u hu => Filter.mem_of_superset (Ioo_mem_nhdsLT (hlt u hu.1 hu.2)) fun c hc => hc.1
  obtain ⟨c, hc, hcv⟩ := (hc.and self_mem_nhdsWithin).exists
  exact ⟨l, c, hvP, hcv, fun u hu hne => hc u ⟨hu, hne⟩⟩

variable {v : E} {l : StrongDual ℝ E} {c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The segment from the vertex `v` to a point `u` on the other side of the hyperplane `l = c`
meets the hyperplane. -/
theorem Separates.exists_mem_segment (hs : Separates P v l c) {u : E} (hu : l u ≤ c) :
    ∃ z ∈ segment ℝ v u, l z = c ∧ z ≠ v := by
  have h1 : 0 < l v - l u := by linarith [hs.lt]
  refine ⟨v + ((l v - c) / (l v - l u)) • (u - v), ?_, ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨_, ⟨div_nonneg (by linarith [hs.lt]) h1.le, (div_le_one h1).2 (by linarith)⟩, rfl⟩
  · simp only [map_add, map_smul, map_sub, smul_eq_mul]
    field_simp
    ring
  · intro h
    have h2 := congrArg l h
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h2
    have h3 : (l v - c) / (l v - l u) * (l u - l v) = -(l v - c) := by
      field_simp
      ring
    linarith [hs.lt]

/-- The section of a polytope by a hyperplane is a polytope. -/
theorem isPolytope_section (hP : Convex.IsPolytope P) (l : StrongDual ℝ E) (c : ℝ) :
    Convex.IsPolytope {x ∈ P | l x = c} := by
  obtain ⟨hb, r, a, b, hab⟩ :=
    TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.1 hP
  refine TopComb.Polytope.isPolytope_iff_isBounded_and_exists_equations.2
    ⟨hb.subset fun x hx => hx.1, 1, r, fun _ => l, fun _ => c, a, b, ?_⟩
  ext x
  simp [hab, and_comm]

omit [FiniteDimensional ℝ E] in
/-- A face of `P` that contains a point of the hyperplane contains the separated vertex. -/
theorem Separates.mem_of_isFace (hs : Separates P v l c) (hP : Convex.IsPolytope P) {F : Set E}
    (hF : Convex.IsFace P F) {q : E} (hqF : q ∈ F) (hq : l q = c) : v ∈ F := by
  by_contra hv
  have h1 : F ⊆ {x | l x < c} := by
    rw [hF.eq_convexHull_extremePoints hP]
    refine convexHull_min (fun u hu => hs.gt u hu.1 fun h => hv (h ▸ hu.2)) ?_
    exact convex_halfSpace_lt l.toLinearMap.isLinear c
  exact (h1 hqF).ne hq

/-- A point of the hyperplane in the minimal face of `q` in `P` lies in the minimal face of `q` in
the section. -/
theorem mem_minimalFace_section (hP : Convex.IsPolytope P) {q z : E}
    (hq : q ∈ {x ∈ P | l x = c}) (hz : z ∈ Convex.minimalFace P q) (hzc : l z = c) :
    z ∈ Convex.minimalFace {x ∈ P | l x = c} q := by
  have hzP := Convex.minimalFace_subset_self hq.1 hz
  obtain ⟨y, hy, t, ht, hqy⟩ : ∃ y ∈ P, ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • z + t • y = q := by
    obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem
      (Convex.mem_intrinsicInterior_minimalFace hP hq.1) hz).and self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hε0
    have hε1 : 0 < 1 + ε := by linarith
    refine ⟨_, Convex.minimalFace_subset_self hq.1 hε, (1 + ε)⁻¹,
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
    have h1 : (1 - (1 + ε)⁻¹) = (1 + ε)⁻¹ * ε := by field_simp; ring
    rw [h1, mul_smul, ← smul_add,
      show ε • z + (q + ε • (q - z)) = (1 + ε) • q by module, smul_smul,
      inv_mul_cancel₀ hε1.ne', one_smul]
  have hyc : l y = c := by
    have h := congrArg l hqy
    simp only [map_add, map_smul, smul_eq_mul, hzc, hq.2] at h
    have h2 : t * (l y - c) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_left ht.1.ne']
  refine Convex.IsFace.mem_left_of_open_combo
    (Convex.isFace_minimalFace (isPolytope_section hP l c) hq) (y := y) ⟨hzP, hzc⟩ ⟨hy, hyc⟩ ht ?_
  rw [hqy]
  exact Convex.mem_minimalFace _ q

/-- If the minimal faces of `q` and `q'` in the section are disjoint, then their minimal faces in
`P` have at most the vertex `v` in common. -/
theorem Separates.inter_subset_of_disjoint_minimalFace (hs : Separates P v l c)
    (hP : Convex.IsPolytope P) {q q' : E} (hq : q ∈ {x ∈ P | l x = c})
    (hq' : q' ∈ {x ∈ P | l x = c})
    (hd : Disjoint (Convex.minimalFace {x ∈ P | l x = c} q)
      (Convex.minimalFace {x ∈ P | l x = c} q')) :
    Convex.minimalFace P q ∩ Convex.minimalFace P q' ⊆ {v} := by
  have hF := Convex.isFace_minimalFace hP hq.1
  have hF' := Convex.isFace_minimalFace hP hq'.1
  have hK := hF.inter hF'
  rw [hK.eq_convexHull_extremePoints hP]
  refine convexHull_min (fun u hu => ?_) (convex_singleton v)
  by_contra hne
  obtain ⟨z, hz, hzc, -⟩ := hs.exists_mem_segment (hs.gt u hu.1 hne).le
  have hv := hs.mem_of_isFace hP hF (Convex.mem_minimalFace P q) hq.2
  have hv' := hs.mem_of_isFace hP hF' (Convex.mem_minimalFace P q') hq'.2
  have hzK := (hK.convex hP.convex).segment_subset ⟨hv, hv'⟩ hu.2 hz
  exact Set.disjoint_left.1 hd (mem_minimalFace_section hP hq hzK.1 hzc)
    (mem_minimalFace_section hP hq' hzK.2 hzc)

/-- The section has dimension at least `dim P - 1`. -/
theorem Separates.affineDim_le (hs : Separates P v l c) (hP : Convex.IsPolytope P) :
    Convex.affineDim P ≤ Convex.affineDim {x ∈ P | l x = c} + 1 := by
  refine le_trans ?_ (finrank_vectorSpan_insert_le_set ℝ {x ∈ P | l x = c} v)
  refine Submodule.finrank_mono ?_
  rw [← direction_affineSpan, ← direction_affineSpan]
  refine AffineSubspace.direction_le (affineSpan_le.2 ?_)
  refine hP.convexHull_extremePoints.subset.trans
    (convexHull_min (fun u hu => ?_) (AffineSubspace.convex _))
  have hvS : v ∈ affineSpan ℝ (insert v {x ∈ P | l x = c}) :=
    mem_affineSpan ℝ (mem_insert _ _)
  rcases eq_or_ne u v with rfl | hne
  · exact hvS
  · obtain ⟨z, hz, hzc, hzv⟩ := hs.exists_mem_segment (hs.gt u hu hne).le
    have hzP : z ∈ P := hP.convex.segment_subset hs.mem hu.1 hz
    have hzS : z ∈ affineSpan ℝ (insert v {x ∈ P | l x = c}) :=
      mem_affineSpan ℝ (mem_insert_of_mem _ ⟨hzP, hzc⟩)
    rw [segment_eq_image'] at hz
    obtain ⟨t, -, rfl⟩ := hz
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hzv
    have h1 := AffineMap.lineMap_mem (k := ℝ) t⁻¹ hvS hzS
    rw [AffineMap.lineMap_apply] at h1
    simpa [smul_smul, ht] using h1

/-! ### The exit map -/

/-- The last point of `P` on the ray from `v` through a point `q ≠ v` depends continuously on `q`.
It lies in the minimal face of `q`, and its minimal face does not contain `v`. -/
theorem exists_exitMap (hP : Convex.IsPolytope P) (hv : v ∈ P) :
    ∃ e : E → E, ContinuousOn e (P \ {v}) ∧ ∀ q ∈ P \ {v},
      e q ∈ Convex.minimalFace P q ∧ v ∉ Convex.minimalFace P (e q) := by
  classical
  obtain ⟨hb, r, a, b, hab⟩ :=
    TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.1 hP
  have hle : ∀ x, x ∈ P ↔ ∀ i, a i x ≤ b i := fun x => by rw [hab]; rfl
  rcases (P \ {v}).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · exact ⟨id, by simp [h0], by simp [h0]⟩
  set N : Finset (Fin r) := Finset.univ.filter fun i => a i v < b i with hN
  have hpos : ∀ q ∈ P \ {v}, ∃ i ∈ N, 0 < (a i q - a i v) / (b i - a i v) := by
    intro q hq
    by_contra! hcon
    refine hq.2 (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    by_contra hne
    have hray : ∀ t : ℝ, 0 ≤ t → v + t • (q - v) ∈ P := by
      intro t ht
      rw [hle]
      intro i
      have hvi := (hle v).1 hv i
      have hqi := (hle q).1 hq.1 i
      have h1 : a i q - a i v ≤ 0 := by
        rcases hvi.lt_or_eq with h | h
        · have := hcon i (by simp [hN, h])
          rw [div_nonpos_iff] at this
          rcases this with ⟨-, h2⟩ | ⟨h2, -⟩
          · linarith
          · exact h2
        · linarith
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      nlinarith
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hn : 0 < ‖q - v‖ := (norm_nonneg _).lt_of_ne' hne
    have h1 := hR _ (hray ((|R| + ‖v‖ + 1) / ‖q - v‖) (by positivity))
    have h2 : ‖((|R| + ‖v‖ + 1) / ‖q - v‖) • (q - v)‖ = |R| + ‖v‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h3 := norm_sub_le (v + ((|R| + ‖v‖ + 1) / ‖q - v‖) • (q - v)) v
    rw [add_sub_cancel_left, h2] at h3
    linarith [le_abs_self R]
  have hNne : N.Nonempty := (hpos q₀ hq₀).imp fun i hi => hi.1
  set M : E → ℝ := fun q => N.sup' hNne fun i => (a i q - a i v) / (b i - a i v) with hM
  have hMc : Continuous M := by
    refine Continuous.finset_sup'_apply hNne fun i _ => ?_
    exact (((a i).continuous.sub continuous_const).div_const _)
  have hMpos : ∀ q ∈ P \ {v}, 0 < M q := fun q hq => by
    obtain ⟨i, hi, h⟩ := hpos q hq
    exact h.trans_le (Finset.le_sup' (fun i => (a i q - a i v) / (b i - a i v)) hi)
  have hM1 : ∀ q ∈ P, M q ≤ 1 := fun q hq => Finset.sup'_le _ _ fun i hi => by
    have hi' : a i v < b i := by simpa [hN] using hi
    rw [div_le_one (by linarith)]
    linarith [(hle q).1 hq i]
  refine ⟨fun q => v + (M q)⁻¹ • (q - v), ?_, fun q hq => ?_⟩
  · exact continuousOn_const.add ((hMc.continuousOn.inv₀ fun q hq => (hMpos q hq).ne').smul
      (continuousOn_id.sub continuousOn_const))
  have hMq := hMpos q hq
  have heP : v + (M q)⁻¹ • (q - v) ∈ P := by
    rw [hle]
    intro i
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rcases ((hle v).1 hv i).lt_or_eq with h | h
    · have h1 : (a i q - a i v) / (b i - a i v) ≤ M q :=
        Finset.le_sup' (fun i => (a i q - a i v) / (b i - a i v)) (by simp [hN, h])
      rw [div_le_iff₀ (by linarith)] at h1
      have h2 : (M q)⁻¹ * (a i q - a i v) ≤ b i - a i v := by
        rw [inv_mul_le_iff₀ hMq]
        exact h1
      linarith
    · have h1 := (hle q).1 hq.1 i
      have h2 : (M q)⁻¹ * (a i q - a i v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
  constructor
  · refine Convex.IsFace.mem_right_of_Ioc_combo (Convex.isFace_minimalFace hP hq.1) hv heP
      (t := M q) ⟨hMq, hM1 q hq.1⟩ ?_
    have : (1 - M q) • v + M q • (v + (M q)⁻¹ • (q - v)) = q := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hMq.ne']
      module
    rw [this]
    exact Convex.mem_minimalFace P q
  · obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup' hNne
      fun i => (a i q - a i v) / (b i - a i v)
    have hi' : a i v < b i := by simpa [hN] using hi
    have hiM' : M q = (a i q - a i v) / (b i - a i v) := hiM
    have hface : Convex.IsFace P {x ∈ P | ∀ y ∈ P, a i y ≤ a i x} := fun _ => ⟨a i, rfl⟩
    have hval : a i (v + (M q)⁻¹ • (q - v)) = b i := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      have h1 : a i q - a i v = M q * (b i - a i v) := by
        rw [hiM', div_mul_cancel₀ _ (by linarith)]
      rw [h1, inv_mul_cancel_left₀ hMq.ne']
      ring
    intro hvm
    have h1 := Convex.minimalFace_subset hface
      ⟨heP, fun y hy => by rw [hval]; exact (hle y).1 hy i⟩ hvm
    have h2 := h1.2 _ heP
    rw [hval] at h2
    exact absurd hi' (not_lt.2 h2)

/-! ### The map from the simplex -/

omit [FiniteDimensional ℝ E] in
/-- The minimal face of a point on the segment from `v` to `y` lies in the minimal face of `q`, if
`v` and `y` lie in the minimal face of `q`. -/
theorem minimalFace_cone_subset (hP : Convex.IsPolytope P) {q y : E} (hq : q ∈ P)
    (hv : v ∈ Convex.minimalFace P q) (hy : y ∈ Convex.minimalFace P q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Convex.minimalFace P (v + s • (y - v)) ⊆ Convex.minimalFace P q := by
  have hF := Convex.isFace_minimalFace hP hq
  refine Convex.minimalFace_subset hF ?_
  exact (hF.convex hP.convex).segment_subset hv hy (by
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩)

/-- The inductive step: a map for the section by a hyperplane near a vertex gives a map for the
polytope. -/
private theorem exists_simplexMap_succ (hP : Convex.IsPolytope P) (hvP : v ∈ P.extremePoints ℝ)
    (hs : Separates P v l c) {m : ℕ} {g' : (Fin (m + 1) → ℝ) → E}
    (hg' : ContinuousOn g' (Simplex m)) (hmap : MapsTo g' (Simplex m) {x ∈ P | l x = c})
    (hd : ∀ x ∈ Simplex m, ∀ y ∈ Simplex m, Disjoint (supp x) (supp y) →
      Disjoint (Convex.minimalFace {x ∈ P | l x = c} (g' x))
        (Convex.minimalFace {x ∈ P | l x = c} (g' y))) :
    ∃ g : (Fin (m + 1 + 1) → ℝ) → E, ContinuousOn g (Simplex (m + 1)) ∧
      MapsTo g (Simplex (m + 1)) P ∧
      ∀ x ∈ Simplex (m + 1), ∀ y ∈ Simplex (m + 1), Disjoint (supp x) (supp y) →
        Disjoint (Convex.minimalFace P (g x)) (Convex.minimalFace P (g y)) := by
  obtain ⟨e, hec, he⟩ := exists_exitMap hP hs.mem
  have hQ : MapsTo g' (Simplex m) (P \ {v}) := fun w hw =>
    ⟨(hmap hw).1, fun h => hs.lt.ne ((hmap hw).2.symm.trans (congrArg l h))⟩
  have hvG : ∀ w ∈ Simplex m, v ∈ Convex.minimalFace P (g' w) := fun w hw =>
    hs.mem_of_isFace hP (Convex.isFace_minimalFace hP (hmap hw).1) (Convex.mem_minimalFace P _)
      (hmap hw).2
  -- the sum of the last coordinates and the normalized last coordinates
  let σ : (Fin (m + 1 + 1) → ℝ) → ℝ := fun x => ∑ i : Fin (m + 1), x i.succ
  let w : (Fin (m + 1 + 1) → ℝ) → Fin (m + 1) → ℝ := fun x i => (σ x)⁻¹ * x i.succ
  have hσc : Continuous σ := by fun_prop
  have hσ0 : ∀ x ∈ Simplex (m + 1), 0 ≤ σ x := fun x hx => Finset.sum_nonneg fun i _ => hx.1 _
  have hσ1 : ∀ x ∈ Simplex (m + 1), x 0 + σ x = 1 := fun x hx => by
    rw [← hx.2, Fin.sum_univ_succ]
  have hw : ∀ x ∈ Simplex (m + 1), σ x ≠ 0 → w x ∈ Simplex m := fun x hx h =>
    ⟨fun i => mul_nonneg (inv_nonneg.2 (hσ0 x hx)) (hx.1 _), by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ h⟩
  have hIcc : ∀ x ∈ Simplex (m + 1), σ x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hσ0 x hx, by linarith [hσ1 x hx, hx.1 0]⟩
  let g : (Fin (m + 1 + 1) → ℝ) → E := fun x => v + σ x • (e (g' (w x)) - v)
  have hsub : ∀ x ∈ Simplex (m + 1), σ x ≠ 0 →
      Convex.minimalFace P (g x) ⊆ Convex.minimalFace P (g' (w x)) := fun x hx h =>
    minimalFace_cone_subset hP (hQ (hw x hx h)).1 (hvG _ (hw x hx h)) (he _ (hQ (hw x hx h))).1
      (hIcc x hx)
  have hgv : ∀ x, σ x = 0 → g x = v := fun x h => by simp [g, h]
  have hgP : MapsTo g (Simplex (m + 1)) P := by
    intro x hx
    by_cases h : σ x = 0
    · rw [hgv x h]
      exact hs.mem
    · exact Convex.minimalFace_subset_self (hQ (hw x hx h)).1
        (hsub x hx h (Convex.mem_minimalFace P _))
  refine ⟨g, ?_, hgP, ?_⟩
  · intro x hx
    by_cases h : σ x = 0
    · obtain ⟨R, hR⟩ := hP.isCompact.isBounded.exists_norm_le
      rw [ContinuousWithinAt, hgv x h, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Filter.Tendsto (fun y => σ y * (R + ‖v‖)) (𝓝[Simplex (m + 1)] x) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun y => σ y * (R + ‖v‖)) (𝓝[Simplex (m + 1)] x)
            (𝓝 (σ x * (R + ‖v‖))) :=
          ((hσc.mul continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
        rwa [h, zero_mul] at h1
      refine squeeze_zero' (Filter.Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y hy
      by_cases hy0 : σ y = 0
      · simp [hgv y hy0, hy0]
      · have h2 : e (g' (w y)) ∈ P := Convex.minimalFace_subset_self (hQ (hw y hy hy0)).1
          (he _ (hQ (hw y hy hy0))).1
        have h3 : g y - v = σ y • (e (g' (w y)) - v) := by simp [g]
        rw [h3, norm_smul, Real.norm_of_nonneg (hσ0 y hy)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by gcongr; exact hR _ h2))
          (hσ0 y hy)
    · have hwc : ContinuousAt w x := by
        refine continuousAt_pi.2 fun i => ?_
        exact (hσc.continuousAt.inv₀ h).mul (continuous_apply _).continuousAt
      have hU : Simplex (m + 1) ∩ {y | σ y ≠ 0} ∈ 𝓝[Simplex (m + 1)] x :=
        Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hσc continuous_const).mem_nhds h))
      have h1 : ContinuousWithinAt (fun y => e (g' (w y))) (Simplex (m + 1) ∩ {y | σ y ≠ 0}) x := by
        have h2 : ContinuousOn (e ∘ g') (Simplex m) := hec.comp hg' hQ
        exact (h2 _ (hw x hx h)).comp hwc.continuousWithinAt fun y hy => hw y hy.1 hy.2
      have h2 : ContinuousWithinAt (fun y => e (g' (w y))) (Simplex (m + 1)) x :=
        h1.mono_of_mem_nhdsWithin hU
      exact continuousWithinAt_const.add
        (hσc.continuousWithinAt.smul (h2.sub continuousWithinAt_const))
  · -- one of the two points has first coordinate `0`
    have key : ∀ x ∈ Simplex (m + 1), ∀ y ∈ Simplex (m + 1), Disjoint (supp x) (supp y) →
        y 0 = 0 → Disjoint (Convex.minimalFace P (g x)) (Convex.minimalFace P (g y)) := by
      intro x hx y hy hxy hy0
      have hy1 : σ y = 1 := by linarith [hσ1 y hy]
      have hy1' : σ y ≠ 0 := by rw [hy1]; exact one_ne_zero
      have hgy : g y = e (g' (w y)) := by simp [g, hy1]
      have hvy : v ∉ Convex.minimalFace P (g y) := by
        rw [hgy]
        exact (he _ (hQ (hw y hy hy1'))).2
      by_cases h : σ x = 0
      · rw [hgv x h, (Convex.minimalFace_eq_singleton_iff hP hs.mem).2 hvP]
        exact Set.disjoint_singleton_left.2 hvy
      · have hdisj : Disjoint (supp (w x)) (supp (w y)) := by
          rw [Finset.disjoint_left] at hxy ⊢
          intro i hi hi'
          refine @hxy i.succ ?_ ?_
          · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact right_ne_zero_of_mul hi
          · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
            exact right_ne_zero_of_mul hi'
        have h1 := hs.inter_subset_of_disjoint_minimalFace hP (hmap (hw x hx h))
          (hmap (hw y hy hy1')) (hd _ (hw x hx h) _ (hw y hy hy1') hdisj)
        rw [Set.disjoint_left]
        intro u hu hu'
        have h2 : u = v := h1 ⟨hsub x hx h hu, hsub y hy hy1' hu'⟩
        exact hvy (h2 ▸ hu')
    intro x hx y hy hxy
    by_cases hy0 : y 0 = 0
    · exact key x hx y hy hxy hy0
    · refine (key y hy x hx hxy.symm ?_).symm
      by_contra hx0
      exact Finset.disjoint_left.1 hxy (by simpa [supp] using hx0) (by simpa [supp] using hy0)

/-- **Maps from a simplex to a polytope that separate disjoint faces.** Let `P` be a nonempty
polytope of dimension at least `m`. There is a continuous map `g : Δ_m → P` such that points of the
simplex with disjoint supports are sent to points of `P` with disjoint minimal faces. In
Theorem 1.2 of arXiv:2404.11533 it takes the place of Grünbaum's theorem that every polytope is a
refinement of a simplex. -/
theorem exists_simplexMap (hP : Convex.IsPolytope P) (hne : P.Nonempty) {m : ℕ}
    (hm : m ≤ Convex.affineDim P) :
    ∃ g : (Fin (m + 1) → ℝ) → E, ContinuousOn g (Simplex m) ∧ MapsTo g (Simplex m) P ∧
      ∀ x ∈ Simplex m, ∀ y ∈ Simplex m, Disjoint (supp x) (supp y) →
        Disjoint (Convex.minimalFace P (g x)) (Convex.minimalFace P (g y)) := by
  induction m generalizing P with
  | zero =>
    obtain ⟨p, hp⟩ := hne
    refine ⟨fun _ => p, continuousOn_const, fun _ _ => hp, fun x hx y hy hxy => ?_⟩
    have h1 : ∀ z ∈ Simplex 0, (0 : Fin 1) ∈ supp z := fun z hz => by
      have : z 0 = 1 := by simpa using hz.2
      simp [supp, this]
    exact absurd (h1 y hy) (Finset.disjoint_left.1 hxy (h1 x hx))
  | succ m ih =>
    obtain ⟨v, hv⟩ : (P.extremePoints ℝ).Nonempty := hP.isCompact.extremePoints_nonempty hne
    obtain ⟨l, c, hs⟩ := exists_separates hP hv
    have hdim := hs.affineDim_le hP
    have hQne : {x ∈ P | l x = c}.Nonempty := by
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ P.extremePoints ℝ, u ≠ v := by
        by_contra! hcon
        have h1 : P ⊆ {v} := by
          rw [hP.convexHull_extremePoints]
          exact convexHull_min hcon (convex_singleton v)
        have h2 := Convex.affineDim_eq_zero_iff_subsingleton.2 (subsingleton_singleton.anti h1)
        omega
      obtain ⟨z, hz, hzc, -⟩ := hs.exists_mem_segment (hs.gt u hu huv).le
      exact ⟨z, hP.convex.segment_subset hs.mem hu.1 hz, hzc⟩
    obtain ⟨g', hg', hmap, hd⟩ := ih (isPolytope_section hP l c) hQne (by omega)
    exact exists_simplexMap_succ hP hv hs hg' hmap hd

end TopComb.PolytopeTverberg
