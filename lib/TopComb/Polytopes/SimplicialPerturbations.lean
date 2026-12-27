module

public import Mathlib.Analysis.Convex.KreinMilman
public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.Polytopes.GenericPolytopes
public import TopComb.Polytopes.RepresentedFaces

/-!
# Perturbing the vertices of a polytope to a simplicial polytope

* `TopComb.Polytopes.exists_simplicial_perturbation`: **the vertices of a polytope `P` of dimension
  `d` can be moved by less than any `ε > 0` such that they become the vertices of a simplicial
  polytope `P'` of the same dimension with `f_j(P) ≤ f_j(P')` for all `j < d`. If `P` is not
  simplicial, then this is possible with `f_j(P) < f_j(P')` for all `j` with `⌊d/2⌋ ≤ j < d`.**

For the strict inequality the vertices are moved in two steps. The first step makes an affinely
independent set of at most `(d + 1) / 2` vertices of `P`, whose convex hull is not a face of `P`, to
the vertex set of a face; the second step is a small generic perturbation.

## References

* V. Klee, *The number of vertices of a convex polytope*, Canadian J. Math. 16 (1964), 701-720.
* P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179-184.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemma 8.24.
-/

public section

open Set Convex Filter Topology PreAbstractSimplicialComplex TopComb.Polytope
open TopComb.SimplicialPolytopes

namespace TopComb.Polytopes

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ}
  {p q : Fin (N + 1) → E}

/-- For a simplicial polytope with interior points the faces of dimension `j` correspond to the
faces of the boundary complex with `j + 1` elements. -/
theorem ncard_isKFace_eq_facesOfCard (hq : ConvexIndependent ℝ q)
    (hint : (interior (hull q)).Nonempty) (hs : IsSimplicial (hull q)) {j : ℕ}
    (hj : j < Module.finrank ℝ E) :
    {G | IsKFace (hull q) j G}.ncard = (facesOfCard q (j + 1)).ncard := by
  classical
  have hP : IsPolytope (hull q) := isPolytope_convexHull_range q
  obtain ⟨hqi, hext⟩ := convexIndependent_iff_extremePoints.1 hq
  have hd : Module.finrank ℝ (vectorSpan ℝ (hull q)) = Module.finrank ℝ E - 1 + 1 := by
    rw [← affineDim_def, affineDim_eq_finrank hint]
    omega
  rw [← faceCount_boundaryComplex_eq hP hs hd (by omega),
    PreAbstractSimplicialComplex.faceCount_def]
  have hbij := bijOn_image_boundaryCx hqi (fun v => hext.ge ⟨v, rfl⟩) hint
  rw [← ((Finset.image_injective hqi).injOn (s := facesOfCard q (j + 1))).ncard_image]
  congr 1
  ext τ
  constructor
  · rintro ⟨hτ, hc⟩
    obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hτ
    exact ⟨σ, ⟨hσ, by rwa [Finset.card_image_of_injective _ hqi] at hc⟩, rfl⟩
  · rintro ⟨σ, ⟨hσ, hc⟩, rfl⟩
    exact ⟨hbij.mapsTo hσ, by rwa [Finset.card_image_of_injective _ hqi]⟩

/-- In a simplicial polytope with interior points every face of the boundary complex with at most
`k ≤ d` elements is contained in one with `k` elements. -/
theorem exists_mem_facesOfCard_superset (hq : ConvexIndependent ℝ q)
    (hint : (interior (hull q)).Nonempty) (hs : IsSimplicial (hull q)) {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {A : Finset (Fin (N + 1))} (hA : A ∈ (boundaryCx q).faces)
    (hAk : A.card ≤ k) : ∃ σ ∈ facesOfCard q k, A ⊆ σ := by
  classical
  have hP : IsPolytope (hull q) := isPolytope_convexHull_range q
  obtain ⟨hqi, hext⟩ := convexIndependent_iff_extremePoints.1 hq
  have hbij := bijOn_image_boundaryCx hqi (fun v => hext.ge ⟨v, rfl⟩) hint
  obtain ⟨hAne, hAV, G, hG, hGP, hAG⟩ := mem_boundaryComplex.1 (hbij.mapsTo hA)
  obtain ⟨H, hH, hGH⟩ := exists_isFacet_superset hP hG ((Finset.coe_nonempty.2 hAne).mono hAG) hGP
  have hHmem := faceVertices_mem_boundaryComplex hP hH.1 hH.2.1 hH.2.2.1
  obtain ⟨J, hJ, hJH⟩ := hbij.surjOn hHmem
  have hAJ : A ⊆ J := by
    rw [← Finset.image_subset_image_iff hqi, hJH]
    intro v hv
    rw [mem_faceVertices hP]
    exact ⟨hAV hv, hGH (hAG hv)⟩
  have hJc : k ≤ J.card := by
    have h1 := hs H hH.1 hH.2.2.1
    rw [← coe_faceVertices hP] at h1
    have h2 : (faceVertices (hull q) H).card = affineDim H + 1 := by
      have h3 : (faceVertices (hull q) H).card = (faceVertices (hull q) H).card - 1 + 1 :=
        (Nat.sub_add_cancel hHmem.1.card_pos).symm
      have h4 := finrank_vectorSpan_convexHull h1 h3
      rw [convexHull_faceVertices hP hH.1, ← affineDim_def] at h4
      omega
    have h3 := hH.2.2.2
    rw [affineDim_eq_finrank hint] at h3
    rw [← hJH, Finset.card_image_of_injective _ hqi] at h2
    omega
  obtain ⟨σ, hAσ, hσJ, hσ⟩ := Finset.exists_subsuperset_card_eq hAJ hAk hJc
  exact ⟨σ, ⟨(boundaryCx q).down_closed J hJ σ hσJ
    (((boundaryCx q).nonempty_of_mem A hA).mono hAσ), hσ⟩, hAσ⟩

/-- An affinely independent set of points that is cut out by a supporting hyperplane stays in a
supporting hyperplane if the points move slightly. -/
theorem eventually_mem_boundaryCx (hp : Function.Injective p) (hint : (interior (hull p)).Nonempty)
    {A : Finset (Fin (N + 1))} (hne : A.Nonempty) (hA : AffineIndependent ℝ fun i : A => p i)
    {l : StrongDual ℝ E} {c : ℝ} (hl : l ≠ 0) (hle : ∀ i, l (p i) ≤ c)
    (heq : ∀ i, l (p i) = c ↔ i ∈ A) : ∀ᶠ q in 𝓝 p, A ∈ (boundaryCx q).faces := by
  set G := convexHull ℝ (p '' (A : Set (Fin (N + 1)))) with hGdef
  have hG : IsFace (hull p) G :=
    PolytopeTverberg.isFace_convexHull_image (Finset.coe_nonempty.2 hne) l hle heq
  have hGc : ∀ x ∈ G, l x = c := by
    have h1 : G ⊆ {x | l x = c} := convexHull_min
      (by rintro _ ⟨i, hi, rfl⟩; exact (heq i).2 hi)
      (convex_hyperplane (𝕜 := ℝ) l.toLinearMap.isLinear c)
    exact fun x hx => h1 hx
  have hGne : G.Nonempty := ((Finset.coe_nonempty.2 hne).image p).convexHull
  have hGP : G ≠ hull p := by
    intro h
    obtain ⟨o, ho⟩ := hint
    have hoG : o ∈ G := h ▸ interior_subset ho
    exact not_mem_interior_of_isMaxOn hl
      (fun y hy => (map_le_of_mem_hull hle hy).trans_eq (hGc o hoG).symm) ho
  refine (eventually_exists_spanning_mem_boundaryCx hp hint hG hGP isClosed_empty
    (fun h => hGne.ne_empty (subset_empty_iff.1 h))).mono fun q ⟨σ, hσ, hσG, hσi, hσs, _⟩ => ?_
  have hσA : σ ⊆ A := fun i hi => (heq i).1 (hGc _ (hσG i hi))
  have h1 := (Represents.mk hσG hσi hσs).card_eq hGne
  have h2 : Represents p A G := ⟨fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩, hA, by
    rw [hGdef, affineSpan_convexHull]⟩
  rwa [Finset.eq_of_subset_of_card_le hσA (by rw [h1, h2.card_eq hGne])] at hσ

omit [FiniteDimensional ℝ E] in
/-- The first step of the perturbation: all points `p i` with `i ∉ A` move towards the point `o`. -/
theorem exists_exact_perturbation (o : E) {A : Finset (Fin (N + 1))} {l : StrongDual ℝ E} {c : ℝ}
    (hle : ∀ i, l (p i) ≤ c) (hA : ∀ i ∈ A, l (p i) = c) (ho : l o < c)
    {U : Set (Fin (N + 1) → E)} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, (∀ i ∈ A, q i = p i) ∧ (∀ i, l (q i) ≤ c) ∧ ∀ i, l (q i) = c ↔ i ∈ A := by
  classical
  let f : ℝ → Fin (N + 1) → E := fun t i => if i ∈ A then p i else p i + t • (o - p i)
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ A
    · simp only [f, hi, ite_true]
      exact continuous_const
    · simp only [f, hi, ite_false]
      fun_prop
  have hf0 : f 0 = p := by
    funext i
    simp [f]
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ U :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by rw [hf0]; exact hU)
  obtain ⟨t, htU, ht0, ht1⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
  have h2 : ∀ i ∉ A, l (f t i) < c := by
    intro i hi
    simp only [f, hi, ite_false, map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith [hle i, mul_lt_mul_of_pos_left ho ht0]
  have h3 : ∀ i ∈ A, f t i = p i := fun i hi => ite_eq_left hi
  refine ⟨f t, htU, h3, fun i => ?_, fun i => ⟨fun h => ?_, fun hi => ?_⟩⟩
  · by_cases hi : i ∈ A
    · rw [h3 i hi, hA i hi]
    · exact (h2 i hi).le
  · by_contra hi
    exact (h2 i hi).ne h
  · rw [h3 i hi, hA i hi]

end General

section Euclidean

variable {d N : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}

/-- Points in general position whose convex hull has interior points span a simplicial polytope. -/
theorem isSimplicial_of_inGeneralPosition (hgen : EuclideanSpace.InGeneralPosition p)
    (hint : (interior (hull p)).Nonempty) : IsSimplicial (hull p) := by
  classical
  have hP : IsPolytope (hull p) := isPolytope_convexHull_range p
  have hdim := affineDim_eq_finrank hint
  rw [finrank_euclideanSpace_fin] at hdim
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact isSimplicial_of_affineDim_le_two hP (by omega)
  have hpi : Function.Injective p := hgen.injective hd
  have hcoe : ((Finset.univ.image p : Finset _) : Set (EuclideanSpace ℝ (Fin d))) = range p := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  have h1 := isSimplicial_convexHull_of_generic (S := Finset.univ.image p) ?_ ?_
  · rwa [hcoe] at h1
  · rw [Finset.card_image_of_injective _ hpi, Finset.card_univ, Fintype.card_fin]
    have h2 := finrank_vectorSpan_range_le ℝ p (n := N) (Fintype.card_fin _)
    rw [affineDim_def, hull, vectorSpan_convexHull] at hdim
    rw [finrank_euclideanSpace_fin]
    omega
  · intro l c hl
    rw [finrank_euclideanSpace_fin]
    by_contra! hcon
    set T := Finset.univ.filter fun i => l (p i) = c with hT
    have h2 : {x | x ∈ Finset.univ.image p ∧ l x = c} = (T.image p : Finset _) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_ofPred_eq, Finset.coe_image,
        mem_image, Finset.mem_coe, hT, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    rw [h2, ncard_coe_finset, Finset.card_image_of_injective _ hpi] at hcon
    obtain ⟨σ, hσT, hσ⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
    have h3 : affineSpan ℝ (range fun i : σ => p i) = ⊤ :=
      (hgen σ hσ.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
        (by rw [Fintype.card_coe, hσ, finrank_euclideanSpace_fin])
    have h4 : ∀ x, l x = c := by
      let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
        (AffineSubspace.mk' c ⊥).comap l.toLinearMap.toAffineMap
      have h5 : affineSpan ℝ (range fun i : σ => p i) ≤ H := by
        rw [affineSpan_le]
        rintro _ ⟨i, rfl⟩
        have h6 : l (p i) = c := (Finset.mem_filter.1 (hσT i.2)).2
        simp [H, h6]
      intro x
      have h6 : x ∈ H := h5 (h3 ▸ AffineSubspace.mem_top ℝ _ x)
      simpa [H, sub_eq_zero] using h6
    refine hl (ContinuousLinearMap.ext fun x => ?_)
    rw [h4 x, ← h4 0, map_zero, zero_apply]

/-- A family of points whose convex hull has interior points can be approximated by families of
points whose convex hulls are simplicial polytopes. -/
theorem exists_isSimplicial_mem_nhds (hint : (interior (hull p)).Nonempty)
    {U : Set (Fin (N + 1) → EuclideanSpace ℝ (Fin d))} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, IsSimplicial (hull q) := by
  obtain ⟨o, ho⟩ := hint
  have h1 : ∀ᶠ q in 𝓝 p, o ∈ interior (hull q) :=
    eventually_mem_interior_convexHull continuousAt_const ho
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h1)
  obtain ⟨q, hq, hqp⟩ := EuclideanSpace.exists_inGeneralPosition_dist_lt p hη
  obtain ⟨hqU, hqo⟩ := hball (Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 hqp))
  exact ⟨q, hqU, isSimplicial_of_inGeneralPosition hq ⟨o, hqo⟩⟩

/-- **Perturbation to a simplicial polytope**, for a polytope with interior points whose vertices
are the points `p i`. In each neighborhood of `p` there are the vertices `q i` of a simplicial
polytope that has at least as many faces of each dimension, and more faces of the dimensions `j`
with `⌊d/2⌋ ≤ j < d` if the polytope is not simplicial. -/
theorem exists_simplicial_perturbation_mem_nhds (hp : ConvexIndependent ℝ p)
    (hint : (interior (hull p)).Nonempty) {U : Set (Fin (N + 1) → EuclideanSpace ℝ (Fin d))}
    (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, ConvexIndependent ℝ q ∧ (interior (hull q)).Nonempty ∧ IsSimplicial (hull q) ∧
      ∀ j < d, {G | IsKFace (hull p) j G}.ncard ≤ {G | IsKFace (hull q) j G}.ncard ∧
        (¬IsSimplicial (hull p) → d / 2 ≤ j →
          {G | IsKFace (hull p) j G}.ncard < {G | IsKFace (hull q) j G}.ncard) := by
  classical
  obtain ⟨o, ho⟩ := id hint
  have h1 : ∀ᶠ q in 𝓝 p, o ∈ interior (hull q) :=
    eventually_mem_interior_convexHull continuousAt_const ho
  have hV := ((eventually_mem_set.2 hU).and hp.eventually).and
    (h1.and (eventually_ncard_isKFace hp.injective hint))
  simp only [finrank_euclideanSpace_fin] at hV
  by_cases hs : IsSimplicial (hull p)
  · obtain ⟨q, ⟨⟨hqU, hqc⟩, hqo, hq⟩, hqs⟩ := exists_isSimplicial_mem_nhds hint hV
    refine ⟨q, hqU, hqc, ⟨o, hqo⟩, hqs, fun j hj => ⟨?_, fun h => absurd hs h⟩⟩
    rw [ncard_isKFace_eq_facesOfCard hqc ⟨o, hqo⟩ hqs (by rwa [finrank_euclideanSpace_fin])]
    exact (hq j hj).1
  -- the first step: a set of vertices that is not a face of `P` becomes a face
  obtain ⟨A, hAne, hAc, hAi, ⟨F, hF, hFP, hAF⟩, hAs⟩ := exists_small_nonface hp hint hs
  rw [finrank_euclideanSpace_fin] at hAc
  obtain ⟨a, ha⟩ := id hAne
  obtain ⟨l, hl⟩ := hF ⟨p a, hAF a ha⟩
  have hmem : ∀ i, p i ∈ hull p := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have haF := hAF a ha
  rw [hl] at haF
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hFP (by rw [hl]; ext x; simp)
  have hlo : l o < l (p a) := by
    refine (haF.2 o (interior_subset ho)).lt_of_ne fun h => ?_
    exact not_mem_interior_of_isMaxOn hl0 (fun y hy => (haF.2 y hy).trans_eq h.symm) ho
  obtain ⟨p', hp', hpA, hle, heq⟩ := exists_exact_perturbation (p := p) o (A := A) (l := l)
    (c := l (p a)) (fun i => haF.2 _ (hmem i)) (fun i hi => by
      have h2 := hAF i hi
      rw [hl] at h2
      exact (haF.2 _ (hmem i)).antisymm (h2.2 _ (hmem a))) hlo
    (eventually_eventually_nhds.2 hV)
  have hp'V := mem_of_mem_nhds (mem_ofPred_eq ▸ hp')
  -- the second step: a generic perturbation
  have h2 : ∀ᶠ q in 𝓝 p', A ∈ (boundaryCx q).faces :=
    eventually_mem_boundaryCx hp'V.1.2.injective ⟨o, hp'V.2.1⟩ hAne
      (by
        have h3 : (fun i : A => p' i) = fun i : A => p i := funext fun i => hpA i i.2
        rw [h3]
        exact hAi) hl0 hle heq
  obtain ⟨q, ⟨⟨⟨hqU, hqc⟩, hqo, hq⟩, hqA⟩, hqs⟩ :=
    exists_isSimplicial_mem_nhds ⟨o, hp'V.2.1⟩ (inter_mem hp' h2)
  refine ⟨q, hqU, hqc, ⟨o, hqo⟩, hqs, fun j hj => ?_⟩
  rw [ncard_isKFace_eq_facesOfCard hqc ⟨o, hqo⟩ hqs (by rwa [finrank_euclideanSpace_fin])]
  exact ⟨(hq j hj).1, fun _ hdj => (hq j hj).2 A hAs (exists_mem_facesOfCard_superset hqc
    ⟨o, hqo⟩ hqs (by rwa [finrank_euclideanSpace_fin]) hqA (by omega))⟩

end Euclidean

/-- **Perturbing the vertices of a polytope to a simplicial polytope** (V. Klee, P. McMullen; G. M.
Ziegler, *Lectures on Polytopes*, Lemma 8.24). Let `P` be a polytope of dimension `d` and `ε > 0`.
The vertices `v` of `P` can be moved to points `g v` with distance less than `ε` from `v` such that
these are the vertices of a simplicial polytope `P'` of dimension `d` with the same affine hull and
`f_j(P) ≤ f_j(P')` for all `j < d`. If `P` is not simplicial, then this is possible with
`f_j(P) < f_j(P')` for all `j` with `⌊d/2⌋ ≤ j < d`. -/
theorem exists_simplicial_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (g : E → E) (P' : Set E), (∀ v ∈ P.extremePoints ℝ, dist (g v) v < ε) ∧
      InjOn g (P.extremePoints ℝ) ∧ P' = convexHull ℝ (g '' P.extremePoints ℝ) ∧
      P'.extremePoints ℝ = g '' P.extremePoints ℝ ∧ IsPolytope P' ∧ IsSimplicial P' ∧
      affineSpan ℝ P' = affineSpan ℝ P ∧
      ∀ j < affineDim P, {G | IsKFace P j G}.ncard ≤ {G | IsKFace P' j G}.ncard ∧
        (¬IsSimplicial P → affineDim P / 2 ≤ j →
          {G | IsKFace P j G}.ncard < {G | IsKFace P' j G}.ncard) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, affineDim P = d := ⟨_, rfl⟩
  rw [hd]
  obtain ⟨φ, Q, hφ, rfl, hQ'⟩ := exists_image_eq hne ((affineDim_def P).symm.trans hd)
  have hQ := hQ' hP
  have hQne : Q.Nonempty := image_nonempty.1 hne
  have hQd : Module.finrank ℝ (vectorSpan ℝ Q) = d := by
    rw [← finrank_vectorSpan_image φ hφ, ← affineDim_def, hd]
  -- the vertices as a family
  obtain ⟨N, hN⟩ : ∃ N, (Q.extremePoints ℝ).ncard = N + 1 := Nat.exists_eq_succ_of_ne_zero
    ((ncard_pos hQ.extremePoints_finite).2 (hQ.isCompact.extremePoints_nonempty hQne)).ne'
  have hfin := hQ.extremePoints_finite.fintype
  let e : Fin (N + 1) ≃ Q.extremePoints ℝ := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hN])).symm
  let p : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun i => e i
  have hrange : range p = Q.extremePoints ℝ := by
    change range (((↑) : Q.extremePoints ℝ → EuclideanSpace ℝ (Fin d)) ∘ e) = _
    rw [e.surjective.range_comp, Subtype.range_coe]
  have hpQ : hull p = Q := by
    rw [hull, hrange, ← hQ.convexHull_extremePoints]
  have hpc : ConvexIndependent ℝ p := convexIndependent_iff_extremePoints.2
    ⟨Subtype.val_injective.comp e.injective, (congrArg (extremePoints ℝ) hpQ).trans hrange.symm⟩
  have hspan : affineSpan ℝ Q = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hQne]
    exact Submodule.eq_top_of_finrank_eq (by rw [hQd, finrank_euclideanSpace_fin])
  have hint : (interior (hull p)).Nonempty := by
    rw [hull, interior_convexHull_nonempty_iff_affineSpan_eq_top, ← affineSpan_convexHull]
    exact (congrArg (affineSpan ℝ) hpQ).trans hspan
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  have hU : {q : Fin (N + 1) → EuclideanSpace ℝ (Fin d) | ∀ i, dist (φ (q i)) (φ (p i)) < ε} ∈
      𝓝 p := by
    refine eventually_all.2 fun i => ?_
    have h1 : Continuous fun q : Fin (N + 1) → EuclideanSpace ℝ (Fin d) =>
        dist (φ (q i)) (φ (p i)) := by fun_prop
    exact h1.continuousAt.eventually_lt_const (by simpa using hε)
  obtain ⟨q, hqU, hqc, hqo, hqs, hq⟩ := exists_simplicial_perturbation_mem_nhds hpc hint hU
  obtain ⟨hqi, hqext⟩ := convexIndependent_iff_extremePoints.1 hqc
  have hqP : IsPolytope (hull q) := isPolytope_convexHull_range q
  rw [hpQ] at hq
  let g : E → E := fun v => if h : ∃ i, φ (p i) = v then φ (q h.choose) else v
  have hg : ∀ i, g (φ (p i)) = φ (q i) := by
    intro i
    have h : ∃ j, φ (p j) = φ (p i) := ⟨i, rfl⟩
    have h1 : h.choose = i := hpc.injective (hφ h.choose_spec)
    simp only [g, dite_eq_left h, h1]
  have hext : (φ '' Q).extremePoints ℝ = range fun i => φ (p i) := by
    rw [TopComb.SimplicialPolytopes.extremePoints_image hQ φ hφ, ← hrange, ← range_comp]
    rfl
  have himage : g '' (φ '' Q).extremePoints ℝ = φ '' range q := by
    rw [hext, ← range_comp, ← range_comp]
    exact congrArg range (funext hg)
  refine ⟨g, φ '' hull q, ?_, ?_, ?_, ?_, isPolytope_image_affineMap hqP φ,
    (isSimplicial_image_iff hqP φ hφ).2 hqs, ?_, fun j hj => ?_⟩
  · rw [hext]
    rintro _ ⟨i, rfl⟩
    simp only [hg]
    exact hqU i
  · rw [hext]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simp only [hg] at h
    simp only [hqi (hφ h)]
  · rw [himage, hull, AffineMap.image_convexHull]
  · rw [himage, TopComb.SimplicialPolytopes.extremePoints_image hqP φ hφ]
    exact congrArg _ hqext
  · have h1 : affineSpan ℝ (hull q) = ⊤ := by
      rw [hull, affineSpan_convexHull]
      exact interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hqo
    rw [← AffineSubspace.map_span, ← AffineSubspace.map_span, h1, hspan]
  · rw [ncard_isKFace_image hQ φ hφ, ncard_isKFace_image hqP φ hφ,
      isSimplicial_image_iff hQ φ hφ]
    exact hq j hj

end TopComb.Polytopes
