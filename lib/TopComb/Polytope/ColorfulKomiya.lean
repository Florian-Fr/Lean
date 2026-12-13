module

public import TopComb.Polytope.Surjective
public import TopComb.Polytope.FineTriangulation
public import TopComb.Polytope.DerivedColoring
public import TopComb.Polytope.Pebbles
public import TopComb.FairDivision.Interpolation

/-!
# The colorful polytopal KKMS theorem

Let `P` be a polytope of dimension at most `m` in a finite-dimensional real inner product space.
Families indexed by the faces of `P` are functions on `NonemptyFace P`, the (finitely many)
nonempty faces of `P`, `P` itself included.

* `exists_mem_convexHull_image` (the polytopal Sperner–Shapley theorem, in the form of
  arXiv:1710.07722, Theorem 2.2, with points in place of labels): if `T` triangulates `P` and a
  map `g` sends every vertex `v` of `T` into the minimal face of `P` containing `v`, then every
  point `p ∈ P` lies in the convex hull of the `g`-images of the vertices of a simplex of `T`.
  The piecewise affine interpolation of `g` maps every face of `P` into itself, hence onto `P`
  (`surjOn_of_mem_minimalFace`), and a preimage of `p` gives the simplex.
* `colorful_komiya` (the colorful polytopal KKMS theorem, a general form of Theorem 1.1 of
  arXiv:1710.07722): for every color `j ∈ Fin (m + 1)` and nonempty face `σ` let `y j σ ∈ σ` and
  let `A j σ` be closed, with `σ ⊆ ⋃_{τ ⊆ σ} A j τ` for all `j` and `σ`. Then for every `p ∈ P`
  there are faces `σ 0, …, σ m` with `p ∈ conv {y i (σ i)}` and `⋂ i, A i (σ i) ≠ ∅`.
  `colorful_komiya_isOpen` is the same statement for sets that are open in `P`.

The proof of `colorful_komiya` follows the paper. For `ε > 0` take a triangulation of `P` with
simplices of diameter at most `ε` (`exists_fine_triangulation_of_isPolytope`) and its colored
derived subdivision (`exists_derived_coloring`), in which every simplex is rainbow. A vertex `v`
of color `j` is labeled by a face `τ ⊆ minimalFace P v` with `v ∈ A j τ`, and sent to `y j τ`;
the simplex of the Sperner–Shapley theorem then gives faces for the colors it uses, with `p` in
the convex hull of their points and the corresponding sets `ε`-close (`exists_approx`). As there are
finitely many such data, one of them occurs for arbitrarily small `ε`; compactness and
closedness give a common point `x`, and the colors that are not used are given any face `τ` with
`x ∈ A j τ` (the covering condition at `σ = P`), which keeps `p` in the convex hull.

The open version shrinks every `A j σ` to the closed set of points of `P` whose `δ`-neighborhood
in `P` lies in `A j σ`, with `δ` a common Lebesgue number of the open covers of the faces `σ` by
the sets `A j τ`, `τ ⊆ σ`; the covering condition persists and the conclusion transfers.
-/

@[expose] public section

noncomputable section

open Set Geometry Metric
open scoped BigOperators

namespace TopComb.Polytope

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonempty faces of `P` (with `P` itself when `P` is nonempty). -/
abbrev NonemptyFace (P : Set E) : Type _ := {σ : Set E // Convex.IsFace P σ ∧ σ.Nonempty}

/-- A polytope has finitely many nonempty faces. -/
theorem NonemptyFace.finite {P : Set E} (hP : Convex.IsPolytope P) : Finite (NonemptyFace P) :=
  (hP.finite_faces.subset (t := {σ | Convex.IsFace P σ ∧ σ.Nonempty}) fun _ h => h.1).to_subtype

/-- `P` as a nonempty face of itself. -/
def NonemptyFace.top {P : Set E} (hne : P.Nonempty) : NonemptyFace P :=
  ⟨P, Convex.isFace_self P, hne⟩

/-- The minimal face of `P` containing a point `x ∈ P`. -/
def NonemptyFace.minimal {P : Set E} (hP : Convex.IsPolytope P) {x : E} (hx : x ∈ P) :
    NonemptyFace P :=
  ⟨Convex.minimalFace P x, Convex.isFace_minimalFace hP hx, Convex.minimalFace_nonempty P x⟩

theorem NonemptyFace.subset {P : Set E} (σ : NonemptyFace P) : σ.1 ⊆ P := σ.2.1.subset

end Faces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The polytopal Sperner–Shapley theorem.** Let `T` triangulate a polytope `P` and let `g` map
every vertex `v` of `T` into the minimal face of `P` containing `v`. Then every point of `P`
lies in the convex hull of the `g`-images of the vertices of some simplex of `T`. -/
theorem exists_mem_convexHull_image {P : Set E} (hP : Convex.IsPolytope P)
    {T : SimplicialComplex ℝ E} (hT : Triangulates T P) {g : E → E}
    (hg : ∀ t ∈ T.faces, ∀ v ∈ t, g v ∈ Convex.minimalFace P v) {p : E} (hp : p ∈ P) :
    ∃ t ∈ T.faces, p ∈ convexHull ℝ (g '' (t : Set E)) := by
  classical
  set I := FairDivision.vertexInterpolation T hT.1 g
  have hcont : ContinuousOn I.toFun P := hT.2 ▸ I.continuousOn
  have hface : ∀ x ∈ P, I.toFun x ∈ Convex.minimalFace P x := by
    intro x hx
    have hxT : x ∈ T.space := hT.2.symm ▸ hx
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxT
    obtain ⟨w, hw0, hw1, hwx⟩ :=
      FairDivision.VertexInterpolation.exists_weights (intrinsicInterior_subset hxt)
    have htP : convexHull ℝ (t : Set E) ⊆ P := hT.2 ▸ T.convexHull_subset_space ht
    have htM := subset_minimalFace_of_mem_intrinsicInterior hP htP hxt
    have hIx : I.toFun x = ∑ v ∈ t, w v • g v := by
      rw [← I.combination t ht w hw0 hw1, hwx]
    rw [hIx]
    refine ((Convex.isFace_minimalFace hP hx).convex hP.convex).sum_mem hw0 hw1 fun v hv => ?_
    exact minimalFace_subset_minimalFace hP hx (htM (subset_convexHull ℝ _ hv)) (hg t ht v hv)
  obtain ⟨x, hxP, hxp⟩ := surjOn_of_mem_minimalFace hP hcont hface hp
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hT.2.symm ▸ hxP : x ∈ T.space)
  obtain ⟨w, hw0, hw1, hwx⟩ := FairDivision.VertexInterpolation.exists_weights hxt
  refine ⟨t, ht, ?_⟩
  rw [← hxp, ← hwx, I.combination t ht w hw0 hw1]
  exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun v hv =>
    subset_convexHull ℝ _ (mem_image_of_mem g hv)

variable {P : Set E} {m : ℕ}

/-- The approximate colorful KKMS theorem: for `ε > 0`, some colors `S` and faces `σ` with `p` in
the convex hull of the points `y i (σ i)`, `i ∈ S`, and the sets `A i (σ i)`, `i ∈ S`, all
meeting the closed `ε`-ball around one point of `P`. -/
theorem exists_approx (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ m)
    (y : Fin (m + 1) → NonemptyFace P → E) (hy : ∀ j σ, y j σ ∈ σ.1)
    (A : Fin (m + 1) → NonemptyFace P → Set E)
    (hcov : ∀ j (σ : NonemptyFace P), σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), A j τ)
    {p : E} (hp : p ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin (m + 1))) (σ : Fin (m + 1) → NonemptyFace P),
      p ∈ convexHull ℝ ((fun i => y i (σ i)) '' (S : Set (Fin (m + 1)))) ∧
      ∃ x ∈ P, ∀ i ∈ S, ∃ z ∈ A i (σ i), dist x z ≤ ε := by
  classical
  have hne : P.Nonempty := ⟨p, hp⟩
  -- labels: a face below the minimal face whose set contains the vertex
  have hlab : ∀ (j : Fin (m + 1)) (v : E), ∃ τ : NonemptyFace P,
      v ∈ P → τ.1 ⊆ Convex.minimalFace P v ∧ v ∈ A j τ := by
    intro j v
    by_cases hv : v ∈ P
    · have h := hcov j (NonemptyFace.minimal hP hv) (Convex.mem_minimalFace P v)
      obtain ⟨τ, hτ, hvτ⟩ := mem_iUnion₂.1 h
      exact ⟨τ, fun _ => ⟨hτ, hvτ⟩⟩
    · exact ⟨NonemptyFace.top hne, fun h => absurd h hv⟩
  choose lab hlab using hlab
  -- a fine triangulation and its colored derived subdivision
  obtain ⟨T, hT, -, hmesh⟩ := exists_fine_triangulation_of_isPolytope hP hε
  obtain ⟨T', col, hsub, hfin, hcol⟩ := exists_derived_coloring hT.1
  have hT' : Triangulates T' P := ⟨hfin, hsub.space_eq.trans hT.2⟩
  let c : E → Fin (m + 1) := fun v => ⟨min (col v) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let g : E → E := fun v => y (c v) (lab (c v) v)
  have hvP : ∀ t ∈ T'.faces, ∀ v ∈ t, v ∈ P := fun t ht v hv =>
    hT'.2 ▸ T'.subset_space ht hv
  have hg : ∀ t ∈ T'.faces, ∀ v ∈ t, g v ∈ Convex.minimalFace P v := fun t ht v hv =>
    (hlab _ v (hvP t ht v hv)).1 (hy _ _)
  obtain ⟨t, ht, hpt⟩ := exists_mem_convexHull_image hP hT' hg hp
  obtain ⟨hinj, s, hs, hts, hlt⟩ := hcol t ht
  have hcm : ∀ v ∈ t, col v ≤ m := fun v hv => by
    have h1 := hlt v hv
    have h2 := card_le_affineDim_add_one (T.indep hs) ((T.subset_space hs).trans hT.2.subset)
    omega
  have hc_inj : InjOn c (t : Set E) := by
    intro v hv w hw hvw
    apply hinj hv hw
    have h := congrArg Fin.val hvw
    simp only [c, min_eq_left (hcm v hv), min_eq_left (hcm w hw)] at h
    exact h
  obtain ⟨v0, hv0⟩ := T'.nonempty_of_mem_faces ht
  -- the vertex of `t` of a given color
  let vert : Fin (m + 1) → E := fun i => if h : ∃ v ∈ t, c v = i then h.choose else v0
  have hvert : ∀ v ∈ t, vert (c v) = v := by
    intro v hv
    have h : ∃ w ∈ t, c w = c v := ⟨v, hv, rfl⟩
    simp only [vert, h, ↓reduceDIte]
    exact hc_inj h.choose_spec.1 hv h.choose_spec.2
  refine ⟨t.image c, fun i => lab i (vert i), ?_, v0, hvP t ht v0 hv0, ?_⟩
  · convert hpt using 2
    ext z
    simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, by simp only [g, hvert v hv]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨c v, ⟨v, hv, rfl⟩, by simp only [g, hvert v hv]⟩
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    refine ⟨v, ?_, ?_⟩
    · show v ∈ A (c v) (lab (c v) (vert (c v)))
      rw [hvert v hv]
      exact (hlab _ v (hvP t ht v hv)).2
    · exact hmesh s hs v0 (hts (subset_convexHull ℝ _ hv0)) v (hts (subset_convexHull ℝ _ hv))

/-- **The colorful polytopal KKMS theorem**, general form (arXiv:1710.07722, Theorem 1.1, for all
nonempty faces, points in the faces and any target point). Let `P` be a polytope of dimension at
most `m`. For every color `j ∈ Fin (m + 1)` and every nonempty face `σ` of `P` (including `P`)
let `y j σ ∈ σ` and let `A j σ` be a closed set, such that `σ ⊆ ⋃_{τ ⊆ σ} A j τ` for every `j`
and `σ`. Then for every `p ∈ P` there are nonempty faces `σ 0, …, σ m` with
`p ∈ conv {y 0 (σ 0), …, y m (σ m)}` and `A 0 (σ 0) ∩ ⋯ ∩ A m (σ m) ≠ ∅`. -/
theorem colorful_komiya (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ m)
    (y : Fin (m + 1) → NonemptyFace P → E) (hy : ∀ j σ, y j σ ∈ σ.1)
    (A : Fin (m + 1) → NonemptyFace P → Set E) (hA : ∀ j σ, IsClosed (A j σ))
    (hcov : ∀ j (σ : NonemptyFace P), σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), A j τ)
    {p : E} (hp : p ∈ P) :
    ∃ σ : Fin (m + 1) → NonemptyFace P,
      p ∈ convexHull ℝ (range fun i => y i (σ i)) ∧ (⋂ i, A i (σ i)).Nonempty := by
  classical
  have : Finite (NonemptyFace P) := NonemptyFace.finite hP
  have : Nonempty (NonemptyFace P) := ⟨NonemptyFace.top ⟨p, hp⟩⟩
  let D := Finset (Fin (m + 1)) × (Fin (m + 1) → NonemptyFace P)
  have : Fintype D := Fintype.ofFinite D
  let Good : D → Prop := fun d =>
    p ∈ convexHull ℝ ((fun i => y i (d.2 i)) '' (d.1 : Set (Fin (m + 1))))
  let Appr : D → ℝ → Prop := fun d ε =>
    ∃ x ∈ P, ∀ i ∈ d.1, ∃ z ∈ A i (d.2 i), dist x z ≤ ε
  -- one datum occurs for arbitrarily small `ε`
  have key : ∃ d, Good d ∧ ∀ ε > 0, Appr d ε := by
    by_contra hcon
    have hbad : ∀ d, ∃ ε > 0, Good d → ¬ Appr d ε := by
      intro d
      by_cases hd : Good d
      · by_contra h
        exact hcon ⟨d, hd, fun ε hε => by
          by_contra h'
          exact h ⟨ε, hε, fun _ => h'⟩⟩
      · exact ⟨1, one_pos, fun h => absurd h hd⟩
    choose εf hεf hεf' using hbad
    set ε0 := Finset.univ.inf' Finset.univ_nonempty εf
    have hε0 : 0 < ε0 := (Finset.lt_inf'_iff _).2 fun d _ => hεf d
    obtain ⟨S, σ, hgood, x, hx, happr⟩ := exists_approx hP hdim y hy A hcov hp hε0
    refine hεf' (S, σ) hgood ⟨x, hx, fun i hi => ?_⟩
    obtain ⟨z, hz, hd⟩ := happr i hi
    exact ⟨z, hz, hd.trans (Finset.inf'_le _ (Finset.mem_univ _))⟩
  obtain ⟨⟨S, σ0⟩, hgood, happr⟩ := key
  -- a common point, by compactness
  have hPc : IsCompact P := hP.isCompact
  let C : ℕ → Set E := fun n =>
    P ∩ ⋂ i ∈ S, {x | infDist x (A i (σ0 i)) ≤ 1 / ((n : ℝ) + 1)}
  have hCne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨x, hx, h⟩ := happr (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨x, hx, mem_iInter₂.2 fun i hi => ?_⟩
    obtain ⟨z, hz, hd⟩ := h i hi
    show infDist x (A i (σ0 i)) ≤ 1 / ((n : ℝ) + 1)
    exact (infDist_le_dist_of_mem hz).trans hd
  have hCmono : ∀ n, C (n + 1) ⊆ C n := by
    rintro n x ⟨hx, h⟩
    refine ⟨hx, mem_iInter₂.2 fun i hi => ?_⟩
    have h' := mem_iInter₂.1 h i hi
    simp only [mem_ofPred_eq] at h' ⊢
    refine h'.trans ?_
    gcongr
    linarith
  have hCcl : ∀ n, IsClosed (C n) := fun n =>
    hPc.isClosed.inter (isClosed_biInter fun i _ =>
      isClosed_le (continuous_infDist_pt _) continuous_const)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCmono
    hCne (hPc.of_isClosed_subset (hCcl 0) inter_subset_left) hCcl
  rw [mem_iInter] at hx
  have hxP : x ∈ P := (hx 0).1
  have hxA : ∀ i ∈ S, x ∈ A i (σ0 i) := by
    intro i hi
    obtain ⟨x1, -, h1⟩ := happr 1 one_pos
    obtain ⟨z, hz, -⟩ := h1 i hi
    rw [← (hA i (σ0 i)).closure_eq, mem_closure_iff_infDist_zero ⟨z, hz⟩]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h := mem_iInter₂.1 (hx n).2 i hi
    simp only [mem_ofPred_eq] at h
    linarith
  -- the colors not used get any face whose set contains `x`
  have hfill : ∀ i, ∃ τ : NonemptyFace P, x ∈ A i τ := by
    intro i
    obtain ⟨τ, -, h⟩ := mem_iUnion₂.1 (hcov i (NonemptyFace.top ⟨p, hp⟩) hxP)
    exact ⟨τ, h⟩
  choose τf hτf using hfill
  refine ⟨fun i => if i ∈ S then σ0 i else τf i, ?_, x, mem_iInter.2 fun i => ?_⟩
  · refine convexHull_mono ?_ hgood
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, by simp only [Finset.mem_coe.1 hi, ite_true]⟩
  · by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      exact hxA i hi
    · simp only [hi, ite_false]
      exact hτf i

/-- **The colorful polytopal KKMS theorem for open sets.** The statement of `colorful_komiya`
for sets `A j σ` that are open in `P`. -/
theorem colorful_komiya_isOpen (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ m)
    (y : Fin (m + 1) → NonemptyFace P → E) (hy : ∀ j σ, y j σ ∈ σ.1)
    (A : Fin (m + 1) → NonemptyFace P → Set E)
    (hA : ∀ j σ, IsOpen (((↑) : P → E) ⁻¹' A j σ))
    (hcov : ∀ j (σ : NonemptyFace P), σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), A j τ)
    {p : E} (hp : p ∈ P) :
    ∃ σ : Fin (m + 1) → NonemptyFace P,
      p ∈ convexHull ℝ (range fun i => y i (σ i)) ∧ (⋂ i, A i (σ i)).Nonempty := by
  classical
  have hPc : IsCompact P := hP.isCompact
  have : Finite (NonemptyFace P) := NonemptyFace.finite hP
  have : Nonempty (NonemptyFace P) := ⟨NonemptyFace.top ⟨p, hp⟩⟩
  -- open sets of `E` cutting out the `A j σ` in `P`
  have hU : ∀ j σ, ∃ U : Set E, IsOpen U ∧ ∀ x ∈ P, x ∈ U ↔ x ∈ A j σ := by
    intro j σ
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (hA j σ)
    refine ⟨U, hU, fun x hx => ?_⟩
    have h := congrArg (fun s : Set P => (⟨x, hx⟩ : P) ∈ s) hUeq
    simpa using h
  choose U hUo hUA using hU
  -- Lebesgue numbers of the covers of the faces
  have hleb : ∀ (j : Fin (m + 1)) (σ : NonemptyFace P), ∃ δ > 0, ∀ x ∈ σ.1,
      ∃ τ : NonemptyFace P, τ.1 ⊆ σ.1 ∧ ball x δ ⊆ U j τ := by
    intro j σ
    have hσc : IsCompact σ.1 := σ.2.1.isCompact hPc
    have hcov' : σ.1 ⊆ ⋃ τ : {τ : NonemptyFace P // τ.1 ⊆ σ.1}, U j τ.1 := by
      intro x hx
      obtain ⟨τ, hτ, hxA⟩ := mem_iUnion₂.1 (hcov j σ hx)
      exact mem_iUnion.2 ⟨⟨τ, hτ⟩, (hUA j τ x (σ.subset hx)).2 hxA⟩
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hσc
      (fun τ : {τ : NonemptyFace P // τ.1 ⊆ σ.1} => hUo j τ.1) hcov'
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨τ, hτ⟩ := h x hx
    exact ⟨τ.1, τ.2, hτ⟩
  choose δf hδf hδf' using hleb
  have : Fintype (Fin (m + 1) × NonemptyFace P) := Fintype.ofFinite _
  set δ := Finset.univ.inf' Finset.univ_nonempty fun q : Fin (m + 1) × NonemptyFace P =>
    δf q.1 q.2
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun q _ => hδf q.1 q.2
  have hδle : ∀ j σ, δ ≤ δf j σ := fun j σ => Finset.inf'_le _ (Finset.mem_univ (j, σ))
  -- the closed shrinkings
  let B : Fin (m + 1) → NonemptyFace P → Set E := fun j σ => P \ ⋃ z ∈ P \ A j σ, ball z δ
  have hBcl : ∀ j σ, IsClosed (B j σ) := fun j σ =>
    hPc.isClosed.sdiff (isOpen_biUnion fun _ _ => isOpen_ball)
  have hBA : ∀ j σ, B j σ ⊆ A j σ := by
    rintro j σ x ⟨hxP, hx⟩
    by_contra hxA
    exact hx (mem_biUnion ⟨hxP, hxA⟩ (mem_ball_self hδ))
  have hBcov : ∀ j (σ : NonemptyFace P), σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), B j τ := by
    intro j σ x hx
    obtain ⟨τ, hτσ, hball⟩ := hδf' j σ x hx
    refine mem_iUnion₂.2 ⟨τ, hτσ, σ.subset hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    rintro z ⟨hzP, hzA⟩ hxz
    apply hzA
    have hz : z ∈ ball x (δf j σ) := by
      rw [mem_ball']
      exact (mem_ball.1 hxz).trans_le (hδle j σ)
    exact (hUA j τ z hzP).1 (hball hz)
  obtain ⟨σ, h1, x, hx⟩ := colorful_komiya hP hdim y hy B hBcl hBcov hp
  exact ⟨σ, h1, x, mem_iInter.2 fun i => hBA i (σ i) (mem_iInter.1 hx i)⟩

end TopComb.Polytope
