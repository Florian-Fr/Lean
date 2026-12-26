module

public import TopComb.Polytope.Triangulation
public import TopComb.Combinatorics.Pseudomanifold.Carried

/-!
# The boundary complex of a simplicial polytope and its triangulations

A polytope `P` is *simplicial* (`IsSimplicial`) if the vertices of each proper face are affinely
independent. Its boundary complex `boundaryComplex P` has as faces the nonempty sets of vertices
of `P` contained in a proper face; for a simplicial polytope these are exactly the vertex sets of
the proper faces. The carrier `faceCarrier P x` of a point `x ∈ P` is the vertex set of the
minimal face of `P` containing `x`.

* `isExposed_convexHull_subset`: the convex hull of a subset of an affinely independent set is an
  exposed face of its convex hull.
* `isCarriedSubdivision_boundaryComplex`: if `T` is a finite triangulation of a simplicial
  polytope `P` of dimension `d`, the boundary `∂T` of the weak `d`-pseudomanifold `T` (the faces
  of the ridges lying in a single facet) subdivides the boundary complex of `P` with the carrier
  `faceCarrier P`, in the sense of `TopComb.Pseudomanifold.IsCarriedSubdivision`. This is the
  geometric input of the Sperner-type results of arXiv:1701.04955, §4, for polytopes.
* `isSpernerColoringWrt_of_faces`: a coloring that sends each vertex of `T` to a vertex of every
  face of `P` containing it is a Sperner coloring with respect to the boundary complex.
* `numFacets_boundaryComplex`: the facets of the boundary complex correspond to the facets of
  `P`.
-/

@[expose] public section

noncomputable section

open Set TopComb.Pseudomanifold

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Faces of simplices -/

omit [FiniteDimensional ℝ E] in
/-- Evaluation of a finite sum of affine functionals. -/
theorem affine_sum_apply {ι : Type*} (S : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- An affine functional is determined on an affinely independent set: there are affine
functionals vanishing on a prescribed part `s'` of an affinely independent set `s` and equal to
one on the rest. -/
theorem exists_affine_indicator {s s' : Set E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h : s' ⊆ s) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ v ∈ s', g v = 0) ∧ ∀ v ∈ s \ s', g v = 1 := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E := ⟨fun p => p, ht, by rw [Subtype.range_coe]; exact hspan⟩
  have htfin : t.Finite := (finiteDimensional_iff_setFinite ℝ ht).mp inferInstance
  let _ : Fintype t := htfin.fintype
  let g : E →ᵃ[ℝ] ℝ := ∑ i ∈ Finset.univ.filter (fun i : t => (i : E) ∉ s'), b.coord i
  have hg : ∀ v (hv : v ∈ t), g v = if v ∉ s' then 1 else 0 := by
    intro v hv
    have hbv : b ⟨v, hv⟩ = v := rfl
    simp only [g, affine_sum_apply]
    rw [← hbv]
    simp only [b.coord_apply]
    rw [Finset.sum_ite_eq']
    simp [hbv]
  refine ⟨g, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hg v (hst (h hv)), ite_eq_right (not_not.mpr hv)]
  · rw [hg v (hst hv.1), ite_eq_left hv.2]

/-- The convex hull of a subset of an affinely independent set is an exposed face of the convex
hull of the set. -/
theorem isExposed_convexHull_subset {s s' : Set E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h : s' ⊆ s) : IsExposed ℝ (convexHull ℝ s) (convexHull ℝ s') := by
  classical
  obtain ⟨g, hg0, hg1⟩ := exists_affine_indicator hs h
  -- `g` is nonnegative on the hull of `s` and vanishes exactly on the hull of `s'`
  have hnn : ∀ x ∈ convexHull ℝ s, 0 ≤ g x := by
    intro x hx
    have hconv : Convex ℝ {z : E | 0 ≤ g z} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hu hv ⊢
      have : g (a • u + b • v) = a * g u + b * g v := by
        have := g.apply_lineMap u v b
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
          show (1 - b) = a by linarith] at this
        simpa using this
      rw [this]
      positivity
    refine convexHull_min (fun v hv => ?_) hconv hx
    by_cases hv' : v ∈ s'
    · simp [hg0 v hv']
    · simp [hg1 v ⟨hv, hv'⟩]
  have hzero : convexHull ℝ s' = {x ∈ convexHull ℝ s | g x = 0} := by
    ext x
    refine ⟨fun hx => ⟨convexHull_mono h hx, affine_eq_zero_of_mem_convexHull hg0 hx⟩,
      fun ⟨hx, hgx⟩ => ?_⟩
    rcases (s \ s').eq_empty_or_nonempty with he | hne
    · have : s ⊆ s' := fun v hv => by
        by_contra h'
        exact (Set.eq_empty_iff_forall_notMem.mp he) v ⟨hv, h'⟩
      exact convexHull_mono this hx
    rcases s'.eq_empty_or_nonempty with he' | hne'
    · exfalso
      rw [he', Set.sdiff_empty] at hg1
      have := affine_eq_zero_of_mem_convexHull (g := g - AffineMap.const ℝ E 1)
        (fun v hv => by simp [hg1 v hv]) hx
      simp [hgx] at this
    have hsplit : s = s' ∪ (s \ s') := (Set.union_sdiff_cancel h).symm
    rw [hsplit, convexHull_union hne' hne, mem_convexJoin] at hx
    obtain ⟨a, ha, b, hb, hxab⟩ := hx
    have hga : g a = 0 := affine_eq_zero_of_mem_convexHull hg0 ha
    have hgb : g b = 1 := by
      have := affine_eq_zero_of_mem_convexHull (g := g - AffineMap.const ℝ E 1)
        (fun v hv => by simp [hg1 v hv]) hb
      simpa [sub_eq_zero] using this
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hxab
    have : g (p • a + q • b) = p * g a + q * g b := by
      have := g.apply_lineMap a b q
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        show (1 - q) = p by linarith] at this
      simpa using this
    rw [this, hga, hgb] at hgx
    have hq0 : q = 0 := by linarith
    have hp1 : p = 1 := by linarith
    rw [hq0, hp1, one_smul, zero_smul, add_zero]
    exact ha
  intro hne
  -- the exposing functional is `-g`, up to a constant
  refine ⟨-(LinearMap.toContinuousLinearMap g.linear), ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  rw [hzero] at hx₀ ⊢
  have hdec : ∀ y, g y = g.linear y + g 0 := fun y => congrFun (AffineMap.decomp g) y
  ext x
  simp only [Set.mem_ofPred_eq, neg_apply,
    LinearMap.coe_toContinuousLinearMap', neg_le_neg_iff]
  constructor
  · rintro ⟨hx, hgx⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := hnn y hy
    rw [hdec x, hdec y] at *
    linarith
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm ?_ (hnn x hx)⟩
    have h1 := hmax x₀ hx₀.1
    have h2 := hx₀.2
    rw [hdec x] at *
    rw [hdec x₀] at h2
    linarith

omit [FiniteDimensional ℝ E] in
/-- The vector span of a convex hull is the vector span of the set. -/
theorem vectorSpan_convexHull (s : Set E) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

omit [FiniteDimensional ℝ E] in
/-- The hull of an affinely independent finite set with `m + 1` points has an `m`-dimensional
vector span. -/
theorem finrank_vectorSpan_convexHull {τ : Finset E}
    (hτ : AffineIndependent ℝ ((↑) : ((τ : Set E)) → E)) {m : ℕ} (hm : τ.card = m + 1) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (τ : Set E))) = m := by
  rw [vectorSpan_convexHull]
  have h := hτ.finrank_vectorSpan (n := m) (by simpa using hm)
  rwa [Subtype.range_coe] at h

/-! ### Simplicial polytopes and their boundary complexes -/

/-- A polytope is simplicial if the vertices of each proper face are affinely independent. For
simplicial arrangements of hyperplanes see `TopComb.AffineArrangement.IsSimplicial`. -/
def IsSimplicial (P : Set E) : Prop :=
  ∀ G, Convex.IsFace P G → G ≠ P → AffineIndependent ℝ ((↑) : ↥(P.extremePoints ℝ ∩ G) → E)

/-- The boundary complex of a polytope `P`: the nonempty sets of vertices of `P` contained in a
proper face of `P`. For a simplicial polytope these are the vertex sets of the proper faces. -/
def boundaryComplex (P : Set E) : PreAbstractSimplicialComplex E where
  faces := {τ | τ.Nonempty ∧ (τ : Set E) ⊆ P.extremePoints ℝ ∧
    ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ (τ : Set E) ⊆ G}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hV, G, hG, hGP, hτG⟩
    exact ⟨hne, fun τ' h h' => ⟨h', (Finset.coe_subset.mpr h).trans hV, G, hG, hGP,
      (Finset.coe_subset.mpr h).trans hτG⟩⟩

omit [FiniteDimensional ℝ E] in
theorem mem_boundaryComplex {P : Set E} {τ : Finset E} :
    τ ∈ boundaryComplex P ↔ τ.Nonempty ∧ (τ : Set E) ⊆ P.extremePoints ℝ ∧
      ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ (τ : Set E) ⊆ G := Iff.rfl

/-- The carrier of a point `x`: the vertices of the minimal face of `P` containing `x`. -/
def faceCarrier (P : Set E) (x : E) : Finset E := by
  classical
  exact if h : (P.extremePoints ℝ).Finite then
    h.toFinset.filter (· ∈ Convex.minimalFace P x) else ∅

omit [FiniteDimensional ℝ E] in
theorem mem_faceCarrier {P : Set E} (hP : Convex.IsPolytope P) {x v : E} :
    v ∈ faceCarrier P x ↔ v ∈ P.extremePoints ℝ ∧ v ∈ Convex.minimalFace P x := by
  classical
  unfold faceCarrier
  rw [dite_eq_left hP.extremePoints_finite, Finset.mem_filter, Set.Finite.mem_toFinset]

variable {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- A nonempty face of a polytope has a vertex. -/
theorem exists_vertex_of_isFace (hP : Convex.IsPolytope P) {G : Set E} (hG : Convex.IsFace P G)
    (hne : G.Nonempty) : ∃ v ∈ P.extremePoints ℝ, v ∈ G := by
  by_contra h
  push Not at h
  have heq := Convex.IsFace.eq_convexHull_extremePoints hP hG
  have : P.extremePoints ℝ ∩ G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv => h v hv.1 hv.2
  rw [this, convexHull_empty] at heq
  exact hne.ne_empty heq

/-- The vertices of a face of a simplicial polytope inside a proper face span a face. -/
theorem isFace_convexHull (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) {τ : Finset E}
    (hτ : τ ∈ boundaryComplex P) :
    Convex.IsFace P (convexHull ℝ (τ : Set E)) ∧ convexHull ℝ (τ : Set E) ≠ P ∧
      AffineIndependent ℝ ((↑) : ((τ : Set E)) → E) := by
  obtain ⟨-, hV, G, hG, hGP, hτG⟩ := hτ
  have hind := hsimp G hG hGP
  have hτW : (τ : Set E) ⊆ P.extremePoints ℝ ∩ G := fun v hv => ⟨hV hv, hτG hv⟩
  have hGeq := Convex.IsFace.eq_convexHull_extremePoints hP hG
  refine ⟨?_, fun heq => hGP ?_, hind.mono hτW⟩
  · have h1 : Convex.IsFace G (convexHull ℝ (τ : Set E)) := by
      have := isExposed_convexHull_subset hind hτW
      rwa [← hGeq] at this
    exact hG.trans hP h1
  · refine Subset.antisymm hG.subset ?_
    rw [← heq]
    exact convexHull_min hτG (hG.convex hP.convex)

/-- For a face `τ` of the boundary complex, a point of `P` has carrier in `τ` if and only if it
lies in the hull of `τ`. -/
theorem faceCarrier_subset_iff (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    {τ : Finset E} (hτ : τ ∈ boundaryComplex P) {x : E} (hx : x ∈ P) :
    faceCarrier P x ⊆ τ ↔ x ∈ convexHull ℝ (τ : Set E) := by
  obtain ⟨hF, -, -⟩ := isFace_convexHull hP hsimp hτ
  constructor
  · intro h
    have hmin := Convex.IsFace.eq_convexHull_extremePoints hP (Convex.isFace_minimalFace hP hx)
    have hxm := Convex.mem_minimalFace P x
    rw [hmin] at hxm
    refine convexHull_mono (fun v hv => ?_) hxm
    exact Finset.mem_coe.mpr (h ((mem_faceCarrier hP).mpr hv))
  · intro hxτ v hv
    obtain ⟨hvV, hvm⟩ := (mem_faceCarrier hP).mp hv
    have hvconv : v ∈ convexHull ℝ (τ : Set E) := Convex.minimalFace_subset hF hxτ hvm
    have hext : v ∈ (convexHull ℝ (τ : Set E)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset (convexHull_min
        (fun w hw => (Finset.mem_coe.mp hw |> fun _ => hF.subset (subset_convexHull ℝ _ hw)))
        hP.convex) ⟨hvconv, hvV⟩
    exact Finset.mem_coe.mp (extremePoints_convexHull_subset hext)

/-! ### Triangulations of simplicial polytopes -/

section Triangulation

open Triangulation

variable {T : Geometry.SimplicialComplex ℝ E} {d : ℕ}

/-- A face of the boundary `∂T` of a triangulation lies in a proper face of the polytope. -/
theorem exists_face_of_mem_boundary (hfin : T.faces.Finite) (hspace : T.space = P)
    (hconv : Convex ℝ P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) {ρ : Finset E}
    (hρ : ρ ∈ T.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d) :
    ρ ∈ T.faces ∧ ∃ G, Convex.IsFace P G ∧ G ≠ P ∧ (ρ : Set E) ⊆ G := by
  subst hspace
  obtain ⟨hne, r, hr, hρr⟩ := PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mp hρ
  have hrT : r ∈ T.faces := (PreAbstractSimplicialComplex.isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hr).1).1
  obtain ⟨G, hG, hGP, hrG⟩ := exists_isExposed_of_isBoundaryRidge hfin hconv hd hr
  exact ⟨T.down_closed hrT hρr hne, G, hG, hGP, (Finset.coe_subset.mpr hρr).trans hrG⟩

/-- A face of a triangulation lying in a proper face of the polytope is a face of `∂T`. -/
theorem mem_boundary_of_subset_face (hP : Convex.IsPolytope P) (hfin : T.faces.Finite)
    (hspace : T.space = P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) {ρ : Finset E}
    (hρ : ρ ∈ T.faces) {G : Set E} (hG : Convex.IsFace P G) (hGP : G ≠ P)
    (hρG : (ρ : Set E) ⊆ G) : ρ ∈ T.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d := by
  have hne := T.nonempty_of_mem_faces hρ
  obtain ⟨H, hH, hGH⟩ := Convex.exists_isFacet_superset hP hG
    (hne.coe_sort.elim fun v => ⟨v, hρG v.2⟩) hGP
  obtain ⟨hHf, -, hHP, hHdim⟩ := hH
  rw [Convex.affineDim_def, Convex.affineDim_def, hd] at hHdim
  have hconv : Convex ℝ T.space := hspace ▸ hP.convex
  have hHf' : IsExposed ℝ T.space H := hspace ▸ hHf
  have hspR : (restrict T H).space = H := space_restrict hconv hHf'
  have hkR : Module.finrank ℝ (vectorSpan ℝ (restrict T H).space) = d - 1 := by
    rw [hspR]; omega
  obtain ⟨r, hr, hρr, hrc⟩ := (isPure (finite_restrict hfin H)
    (by rw [hspR]; exact hHf.convex hP.convex) hkR).exists_coface
      (show ρ ∈ (restrict T H).faces from ⟨hρ, (hρG.trans hGH)⟩)
  have hrT : r ∈ T.faces := hr.1
  have hrc' : r.card = d := by omega
  have hbr := (isBoundaryRidge_iff hfin hconv (hspace ▸ hd) hrT hrc').mpr
    ⟨H, hHf', hspace ▸ hHP, hr.2⟩
  exact PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mpr ⟨hne, r, hbr, hρr⟩

variable (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) (hfin : T.faces.Finite)
  (hspace : T.space = P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d)
include hP hsimp hfin hspace hd

/-- The piece of `∂T` carried by a face `τ` of the boundary complex is the triangulation of the
simplex spanned by `τ` induced by `T`. -/
theorem carriedSub_eq {τ : Finset E} (hτ : τ ∈ boundaryComplex P) :
    carriedSub (T.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d) (faceCarrier P) τ =
      (restrict T (convexHull ℝ (τ : Set E))).toPreAbstractSimplicialComplex := by
  obtain ⟨hF, hFP, -⟩ := isFace_convexHull hP hsimp hτ
  refine PreAbstractSimplicialComplex.ext (Set.ext fun ρ => ?_)
  change ρ ∈ carriedSub _ _ τ ↔ ρ ∈ (restrict T _).faces
  rw [mem_carriedSub, mem_restrict]
  constructor
  · rintro ⟨hρ, hκ⟩
    have hρT := (exists_face_of_mem_boundary hfin hspace hP.convex hd hρ).1
    refine ⟨hρT, fun x hx => ?_⟩
    exact (faceCarrier_subset_iff hP hsimp hτ (hspace ▸ T.subset_space hρT hx)).mp (hκ x hx)
  · rintro ⟨hρT, hρτ⟩
    refine ⟨mem_boundary_of_subset_face hP hfin hspace hd hρT hF hFP hρτ, fun x hx => ?_⟩
    exact (faceCarrier_subset_iff hP hsimp hτ (hspace ▸ T.subset_space hρT hx)).mpr (hρτ hx)

omit hd in
/-- The triangulation induced on the simplex spanned by a face `τ` of the boundary complex is a
weak `(#τ - 1)`-pseudomanifold. -/
theorem isWeakPseudomanifold_restrict {τ : Finset E} (hτ : τ ∈ boundaryComplex P) :
    (restrict T (convexHull ℝ (τ : Set E))).toPreAbstractSimplicialComplex.IsWeakPseudomanifold
      (τ.card - 1) := by
  obtain ⟨hF, -, hind⟩ := isFace_convexHull hP hsimp hτ
  have hF' : IsExposed ℝ T.space (convexHull ℝ (τ : Set E)) := hspace ▸ hF
  have hsp := space_restrict (hspace ▸ hP.convex) hF'
  refine isWeakPseudomanifold (finite_restrict hfin _) (by rw [hsp]; exact convex_convexHull ℝ _) ?_
  rw [hsp]
  exact finrank_vectorSpan_convexHull hind (by have := hτ.1.card_pos; omega)

omit hd in
/-- The boundary of the triangulation induced on the simplex spanned by a face `τ` of the
boundary complex consists of the triangulations induced on the facets of the simplex. -/
theorem mem_boundary_restrict_iff [DecidableEq E] {τ : Finset E} (hτ : τ ∈ boundaryComplex P)
    (h2 : 2 ≤ τ.card) (ρ : Finset E) :
    ρ ∈ PreAbstractSimplicialComplex.pseudomanifoldBoundary
        (restrict T (convexHull ℝ (τ : Set E))).toPreAbstractSimplicialComplex (τ.card - 1) ↔
      ∃ b ∈ τ, ρ ∈ (restrict T (convexHull ℝ ((τ.erase b : Finset E) : Set E))).faces := by
  obtain ⟨hF, -, hind⟩ := isFace_convexHull hP hsimp hτ
  set C := convexHull ℝ (τ : Set E)
  have hF' : IsExposed ℝ T.space C := hspace ▸ hF
  have hsp : (restrict T C).space = C := space_restrict (hspace ▸ hP.convex) hF'
  have hCconv : Convex ℝ (restrict T C).space := by rw [hsp]; exact convex_convexHull ℝ _
  have hk : Module.finrank ℝ (vectorSpan ℝ (restrict T C).space) = τ.card - 1 := by
    rw [hsp]; exact finrank_vectorSpan_convexHull hind (by omega)
  constructor
  · intro hρ
    obtain ⟨hne, r, hr, hρr⟩ :=
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mp hρ
    have hrR : r ∈ (restrict T C).faces := (PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hr).1).1
    obtain ⟨G', hG', hG'C, hrG'⟩ :=
      exists_isExposed_of_isBoundaryRidge (finite_restrict hfin C) hCconv hk hr
    rw [hsp] at hG' hG'C
    obtain ⟨b, hbτ, hbG'⟩ : ∃ b ∈ τ, b ∉ G' := by
      by_contra hall
      push Not at hall
      exact hG'C (Subset.antisymm hG'.subset
        (convexHull_min (fun v hv => hall v hv) (hG'.convex (convex_convexHull ℝ _))))
    refine ⟨b, hbτ, T.down_closed hrR.1 hρr hne, ?_⟩
    have hG'eq := Convex.IsFace.eq_convexHull_extremePoints ⟨τ, rfl⟩ hG'
    refine (Finset.coe_subset.mpr hρr).trans (hrG'.trans ?_)
    rw [hG'eq]
    refine convexHull_mono fun v hv => ?_
    have hvτ : v ∈ (τ : Set E) := extremePoints_convexHull_subset hv.1
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hbG' (h ▸ hv.2), hvτ⟩)
  · rintro ⟨b, hbτ, hρT, hρb⟩
    have hτb : τ.erase b ∈ boundaryComplex P :=
      (boundaryComplex P).isRelLowerSet_faces hτ |>.2 (Finset.erase_subset b τ)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbτ]; omega))
    have hwp := isWeakPseudomanifold_restrict hP hsimp hfin hspace hτb
    obtain ⟨r, hr, hρr, hrc⟩ := hwp.isPure.exists_coface (show ρ ∈ (restrict T _).faces from
      ⟨hρT, hρb⟩)
    rw [Finset.card_erase_of_mem hbτ] at hrc
    have hsub : convexHull ℝ ((τ.erase b : Finset E) : Set E) ⊆ C :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset b τ))
    have hrR : r ∈ (restrict T C).faces := ⟨hr.1, hr.2.trans hsub⟩
    have hG : IsExposed ℝ (restrict T C).space (convexHull ℝ ((τ.erase b : Finset E) : Set E)) := by
      rw [hsp]
      exact isExposed_convexHull_subset hind (Finset.coe_subset.mpr (Finset.erase_subset b τ))
    have hGC : convexHull ℝ ((τ.erase b : Finset E) : Set E) ≠ (restrict T C).space := by
      rw [hsp]
      intro heq
      have h1 := finrank_vectorSpan_convexHull (hind.mono
        (Finset.coe_subset.mpr (Finset.erase_subset b τ))) (m := τ.card - 2)
        (by rw [Finset.card_erase_of_mem hbτ]; omega)
      rw [heq, finrank_vectorSpan_convexHull hind (m := τ.card - 1) (by omega)] at h1
      omega
    have hbr := (isBoundaryRidge_iff (finite_restrict hfin C) hCconv hk hrR (by omega)).mpr
      ⟨_, hG, hGC, hr.2⟩
    exact PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mpr
      ⟨T.nonempty_of_mem_faces hρT, r, hbr, hρr⟩

/-- **Triangulations of simplicial polytopes.** Let `T` be a finite triangulation of a simplicial
polytope `P` whose affine span has dimension `d`. Then the boundary `∂T` of the weak
`d`-pseudomanifold `T` is a carried subdivision of the boundary complex of `P`, the carrier of a
vertex being the vertex set of the minimal face of `P` containing it. -/
theorem isCarriedSubdivision_boundaryComplex [DecidableEq E] :
    IsCarriedSubdivision (T.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d)
      (boundaryComplex P) (faceCarrier P) where
  finite := hfin.subset fun _ hρ => (exists_face_of_mem_boundary hfin hspace hP.convex hd hρ).1
  carrier_mem := by
    intro x hx
    obtain ⟨hxT, G, hG, hGP, hxG⟩ := exists_face_of_mem_boundary hfin hspace hP.convex hd hx
    have hxG' : x ∈ G := hxG (by simp)
    have hxP : x ∈ P := hG.subset hxG'
    have hM := Convex.isFace_minimalFace hP hxP
    have hMG := Convex.minimalFace_subset hG hxG'
    obtain ⟨v, hvV, hvM⟩ := exists_vertex_of_isFace hP hM ⟨x, Convex.mem_minimalFace P x⟩
    refine ⟨⟨v, (mem_faceCarrier hP).mpr ⟨hvV, hvM⟩⟩, fun w hw => ((mem_faceCarrier hP).mp hw).1,
      _, hM, fun heq => hGP (Subset.antisymm hG.subset (heq ▸ hMG)),
      fun w hw => ((mem_faceCarrier hP).mp hw).2⟩
  exists_carrier := by
    intro ρ hρ
    obtain ⟨hρT, G, hG, hGP, hρG⟩ := exists_face_of_mem_boundary hfin hspace hP.convex hd hρ
    classical
    let τ := hP.extremePoints_finite.toFinset.filter (· ∈ G)
    have hmemτ : ∀ v, v ∈ τ ↔ v ∈ P.extremePoints ℝ ∧ v ∈ G := fun v => by
      simp [τ, Set.Finite.mem_toFinset]
    obtain ⟨x, hx⟩ := T.nonempty_of_mem_faces hρT
    obtain ⟨v, hvV, hvG⟩ := exists_vertex_of_isFace hP hG ⟨x, hρG hx⟩
    refine ⟨τ, ⟨⟨v, (hmemτ v).mpr ⟨hvV, hvG⟩⟩, fun w hw => ((hmemτ w).mp hw).1, G, hG, hGP,
      fun w hw => ((hmemτ w).mp hw).2⟩, fun y hy w hw => ?_⟩
    obtain ⟨hwV, hwM⟩ := (mem_faceCarrier hP).mp hw
    exact (hmemτ w).mpr ⟨hwV, Convex.minimalFace_subset hG (hρG hy) hwM⟩
  isWeakPseudomanifold := by
    intro τ hτ
    rw [carriedSub_eq hP hsimp hfin hspace hd hτ]
    exact isWeakPseudomanifold_restrict hP hsimp hfin hspace hτ
  mem_boundary_iff := by
    intro τ hτ h2 ρ
    rw [carriedSub_eq hP hsimp hfin hspace hd hτ, mem_boundary_restrict_iff hP hsimp hfin hspace
      hτ h2]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    have hτb : τ.erase b ∈ boundaryComplex P :=
      (boundaryComplex P).isRelLowerSet_faces hτ |>.2 (Finset.erase_subset b τ)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb]; omega))
    rw [carriedSub_eq hP hsimp hfin hspace hd hτb]
    rfl
  odd_vertices := by
    intro b hb
    rw [carriedSub_eq hP hsimp hfin hspace hd hb]
    have hbT : ({b} : Finset E) ∈ T.faces := by
      obtain ⟨hF, -, -⟩ := isFace_convexHull hP hsimp hb
      have hsp := space_restrict (hspace ▸ hP.convex) (show IsExposed ℝ T.space _ from hspace ▸ hF)
      have hbsp : b ∈ (restrict T (convexHull ℝ (({b} : Finset E) : Set E))).space := by
        rw [hsp]; exact subset_convexHull ℝ _ (by simp)
      obtain ⟨s, hs, -⟩ := (restrict T _).mem_space_iff.mp hbsp
      have hsb : s ⊆ {b} := by
        intro y hy
        have := hs.2 hy
        simpa using this
      have hsne := T.nonempty_of_mem_faces hs.1
      rw [← (Finset.Nonempty.subset_singleton_iff hsne).mp hsb]
      exact hs.1
    have : {x | ({x} : Finset E) ∈ (restrict T (convexHull ℝ (({b} : Finset E) : Set E))).faces} =
        {b} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_restrict, Finset.coe_singleton, convexHull_singleton,
        Set.singleton_subset_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hx⟩; exact hx
      · rintro rfl; exact ⟨hbT, rfl⟩
    change Odd (Set.ncard {x | ({x} : Finset E) ∈ (restrict T _).faces})
    rw [this, Set.ncard_singleton]
    exact odd_one

omit hsimp in
/-- A coloring sending each vertex of `T` to a vertex of every face of `P` containing it is a
Sperner coloring of `∂T` with respect to the boundary complex of `P`. -/
theorem isSpernerColoringWrt_of_faces {c : E → E}
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ) :
    IsSpernerColoringWrt (T.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d)
      (faceCarrier P) c := by
  intro x hx
  have hxT := (exists_face_of_mem_boundary hfin hspace hP.convex hd hx).1
  have hxP : x ∈ P := hspace ▸ T.subset_space hxT (Finset.mem_singleton_self x)
  have hM := Convex.isFace_minimalFace hP hxP
  have h := hc x hxT _ hM (Convex.mem_minimalFace P x)
  rw [hM.extremePoints_eq] at h
  exact (mem_faceCarrier hP).mpr h

omit hsimp in
/-- A finite triangulation of a polytope whose affine span has dimension `d` is a weak
`d`-pseudomanifold. -/
theorem isWeakPseudomanifold_of_space :
    T.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d :=
  isWeakPseudomanifold hfin (hspace ▸ hP.convex) (hspace ▸ hd)

end Triangulation

/-! ### Facets -/

/-- The vertices of `P` in a set `G`. -/
def faceVertices (P G : Set E) : Finset E := by
  classical
  exact if h : (P.extremePoints ℝ).Finite then h.toFinset.filter (· ∈ G) else ∅

omit [FiniteDimensional ℝ E] in
theorem mem_faceVertices (hP : Convex.IsPolytope P) {G : Set E} {v : E} :
    v ∈ faceVertices P G ↔ v ∈ P.extremePoints ℝ ∧ v ∈ G := by
  classical
  unfold faceVertices
  rw [dite_eq_left hP.extremePoints_finite, Finset.mem_filter, Set.Finite.mem_toFinset]

omit [FiniteDimensional ℝ E] in
theorem coe_faceVertices (hP : Convex.IsPolytope P) (G : Set E) :
    (faceVertices P G : Set E) = P.extremePoints ℝ ∩ G := by
  ext v
  exact mem_faceVertices hP

/-- **The facets of the boundary complex are the facets of `P`.** For a simplicial polytope `P`
whose affine span has dimension `d ≥ 1`, the number of faces of the boundary complex with `d`
vertices is the number of facets of `P`. -/
theorem numFacets_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    numFacets (boundaryComplex P) (d - 1) = {H : Set E | Convex.IsFacet P H}.ncard := by
  have hcard : ∀ H, Convex.IsFacet P H → faceVertices P H ∈ boundaryComplex P ∧
      (faceVertices P H).card = d := by
    intro H hH
    obtain ⟨hHf, hHne, hHP, hHdim⟩ := hH
    rw [Convex.affineDim_def, Convex.affineDim_def, hd] at hHdim
    obtain ⟨v, hvV, hvH⟩ := exists_vertex_of_isFace hP hHf hHne
    have hmem : faceVertices P H ∈ boundaryComplex P :=
      ⟨⟨v, (mem_faceVertices hP).mpr ⟨hvV, hvH⟩⟩, fun w hw => ((mem_faceVertices hP).mp hw).1,
        H, hHf, hHP, fun w hw => ((mem_faceVertices hP).mp hw).2⟩
    refine ⟨hmem, ?_⟩
    obtain ⟨-, -, hind⟩ := isFace_convexHull hP hsimp hmem
    have hpos : 0 < (faceVertices P H).card := hmem.1.card_pos
    have h := finrank_vectorSpan_convexHull hind (m := (faceVertices P H).card - 1) (by omega)
    rw [coe_faceVertices hP, ← Convex.IsFace.eq_convexHull_extremePoints hP hHf] at h
    omega
  symm
  refine Set.ncard_congr (fun H _ => faceVertices P H) (fun H hH => ⟨(hcard H hH).1, ?_⟩)
    (fun H H' hH hH' heq => ?_) (fun τ hτ => ?_)
  · rw [(hcard H hH).2]; omega
  · rw [Convex.IsFace.eq_convexHull_extremePoints hP hH.1,
      Convex.IsFace.eq_convexHull_extremePoints hP hH'.1, ← coe_faceVertices hP,
      ← coe_faceVertices hP]
    exact congrArg (fun τ : Finset E => convexHull ℝ (τ : Set E)) heq
  · obtain ⟨⟨hne, hV, G, hG, hGP, hτG⟩, hτc⟩ := hτ
    obtain ⟨H, hH, hGH⟩ := Convex.exists_isFacet_superset hP hG
      (hne.coe_sort.elim fun v => ⟨v, hτG v.2⟩) hGP
    refine ⟨H, hH, (Finset.eq_of_subset_of_card_le (fun v hv => (mem_faceVertices hP).mpr
      ⟨hV hv, hGH (hτG hv)⟩) ?_).symm⟩
    rw [(hcard H hH).2]
    omega

end TopComb.Polytope
