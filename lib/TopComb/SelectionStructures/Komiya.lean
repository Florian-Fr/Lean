module

public import TopComb.SelectionStructures.CarrierMap
public import TopComb.Polytope.ColorfulKomiya

/-!
# Komiya's theorem for selection structures

Let `(K, L)` be a `d`-admissible selection structure on the finite set `W` and let `P` be a polytope
of dimension at most `d`. Families indexed by the faces of `P` are functions on `NonemptyFace P`,
the nonempty faces of `P`, `P` itself included.

* `IsSpernerShapleyLabelling`, `IsKomiyaCover`: sets `A w τ`, for `w ∈ W` and the faces `τ` of `P`,
  such that for every `W'` with `W \ W' ∉ L` and every face `σ` of `P`, the vertices of a
  triangulation in `σ`, or all points of `σ`, are covered by the sets `A w τ` with `w ∈ W'` and
  `τ ⊆ σ`.
* `IsSelectionStructure.exists_facet_mem_convexHull_of_labelling`, a theorem of Sperner–Shapley
  type: given points `y w τ ∈ τ` and `p ∈ P`, there are a facet `I` of `K`, faces `τ w` of `P` and a
  simplex of the triangulation that contains a point of every set `A w (τ w)`, `w ∈ I`, such that
  `p` lies in the convex hull of the points `y w (τ w)`, `w ∈ I`.
* `IsSelectionStructure.exists_facet_mem_convexHull`, a theorem of Komiya type: for a Komiya cover
  the sets `A w (τ w)`, `w ∈ I`, have a common point in `P`.

The barycentric coordinates of a triangulation of `P` are a partition of unity, so the labels give a
map from `P` to a parallel expansion of `K` (`IsSelectionStructure.exists_weights`). Together with
the points `y w τ` it defines a map `P → P` that preserves all faces. Such a map is surjective
(`Polytope.surjOn_of_mem_minimalFace`), and a point over `p` gives the statement for labellings. The
statement for covers follows with triangulations of mesh tending to `0`.

The results are Theorems 10 and 2 of P. Soberón, *KKM theorems and discrete geometry beyond
matroids*, arXiv:2606.16832.
-/

@[expose] public section

noncomputable section

open Set Geometry Metric Filter Topology
open TopComb.Polytope

namespace TopComb.SelectionStructures

section Barycentric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The barycentric coordinates of a finite triangulation** are a partition of unity, indexed by
the vertices. At a point of the simplex `t` only the functions of the vertices of `t` are
nonzero. -/
theorem exists_partitionOfUnity_barycentric (T : SimplicialComplex ℝ E) (hfin : T.faces.Finite) :
    ∃ ρ : PartitionOfUnity T.vertices T.space, ∀ t ∈ T.faces, ∀ x : T.space,
      (x : E) ∈ convexHull ℝ (t : Set E) → ∀ v, ρ v x ≠ 0 → (v : E) ∈ t := by
  classical
  have hmem : ∀ t ∈ T.faces, ∀ v ∈ t, v ∈ T.vertices := fun t ht v hv =>
    T.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hV : T.vertices.Finite := by
    refine (hfin.biUnion fun t _ => t.finite_toSet).subset fun v hv => ?_
    exact mem_biUnion (show ({v} : Finset E) ∈ T.faces from hv) (by simp)
  have : Finite T.vertices := hV.to_subtype
  let g : ∀ v : T.vertices, FairDivision.VertexInterpolation T
      (fun u : E => if u = v then (1 : ℝ) else 0) := fun v =>
    FairDivision.vertexInterpolation T hfin _
  have key : ∀ t ∈ T.faces, ∀ x : E, x ∈ convexHull ℝ (t : Set E) →
      ∃ w : E → ℝ, (∀ v ∈ t, 0 ≤ w v) ∧ (∑ v ∈ t, w v = 1) ∧
        ∀ v : T.vertices, (g v).toFun x = if (v : E) ∈ t then w v else 0 := by
    intro t ht x hx
    obtain ⟨w, hw0, hw1, rfl⟩ := FairDivision.VertexInterpolation.exists_weights hx
    refine ⟨w, hw0, hw1, fun v => ?_⟩
    rw [(g v).combination t ht w hw0 hw1]
    simp [Finset.sum_ite_eq']
  have hspace : ∀ x : T.space, ∃ t ∈ T.faces, (x : E) ∈ convexHull ℝ (t : Set E) := fun x =>
    SimplicialComplex.mem_space_iff.1 x.2
  have hnn : ∀ v (x : T.space), 0 ≤ (g v).toFun x := by
    intro v x
    obtain ⟨t, ht, hx⟩ := hspace x
    obtain ⟨w, hw0, -, hw⟩ := key t ht x hx
    rw [hw]
    split_ifs with h
    exacts [hw0 _ h, le_rfl]
  have hsum : ∀ x : T.space, ∑ᶠ v, (g v).toFun x = 1 := by
    intro x
    have := Fintype.ofFinite T.vertices
    obtain ⟨t, ht, hx⟩ := hspace x
    obtain ⟨w, -, hw1, hw⟩ := key t ht x hx
    rw [finsum_eq_sum_of_fintype]
    simp_rw [hw]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ hw1
    refine Finset.sum_bij (fun v _ => (v : E)) (fun v hv => (Finset.mem_filter.1 hv).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hmem t ht v hv⟩, by simpa using hv, rfl⟩)
      fun _ _ => rfl
  refine ⟨{ toFun := fun v => ⟨fun x => (g v).toFun x, (g v).continuousOn.domRestrict⟩
            locallyFinite' := locallyFinite_of_finite _
            nonneg' := hnn
            sum_eq_one' := fun x _ => hsum x
            sum_le_one' := fun x => (hsum x).le }, fun t ht x hx v hv => ?_⟩
  obtain ⟨w, -, -, hw⟩ := key t ht x hx
  by_contra h
  exact hv ((hw v).trans (by simp [h]))

end Barycentric

variable {W : Type*} [Fintype W] [DecidableEq W]

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sperner–Shapley labellings** (Definition 4 of arXiv:2606.16832). Let `T` be a triangulation of
the polytope `P`. The sets `A w τ`, for `w ∈ W` and the nonempty faces `τ` of `P`, form a
Sperner–Shapley labelling for the family `L` of subsets of `W` if for every `W'` whose complement is
not in `L`, every vertex of `T` in a face `σ` of `P` belongs to a set `A w τ` with `w ∈ W'` and
`τ ⊆ σ`. -/
def IsSpernerShapleyLabelling (L : Set (Finset W)) (T : SimplicialComplex ℝ E) (P : Set E)
    (A : W → NonemptyFace P → Set E) : Prop :=
  ∀ W' : Finset W, W'ᶜ ∉ L → ∀ σ : NonemptyFace P,
    σ.1 ∩ T.vertices ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), ⋃ w ∈ W', A w τ

/-- **Komiya covers** (Definition 1 of arXiv:2606.16832). The closed sets `A w τ`, for `w ∈ W` and
the nonempty faces `τ` of `P`, form a Komiya cover of the polytope `P` for the family `L` of subsets
of `W` if for every `W'` whose complement is not in `L`, every face `σ` of `P` is contained in the
union of the sets `A w τ` with `w ∈ W'` and `τ ⊆ σ`. -/
structure IsKomiyaCover (L : Set (Finset W)) (P : Set E) (A : W → NonemptyFace P → Set E) :
    Prop where
  isClosed : ∀ w τ, IsClosed (A w τ)
  subset : ∀ W' : Finset W, W'ᶜ ∉ L → ∀ σ : NonemptyFace P,
    σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), ⋃ w ∈ W', A w τ

/-- The sets of a Komiya cover form a Sperner–Shapley labelling of every triangulation. -/
theorem IsKomiyaCover.isSpernerShapleyLabelling {L : Set (Finset W)} {P : Set E}
    {A : W → NonemptyFace P → Set E} (h : IsKomiyaCover L P A) (T : SimplicialComplex ℝ E) :
    IsSpernerShapleyLabelling L T P A :=
  fun W' hW' σ => inter_subset_left.trans (h.subset W' hW' σ)

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {K : PreAbstractSimplicialComplex W} {L : Set (Finset W)} {P : Set E}

/-- **The Sperner–Shapley theorem for selection structures** (Theorem 10 of P. Soberón, *KKM
theorems and discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a `d`-admissible
selection structure on `W`, let `T` be a triangulation of a polytope `P` of dimension at most `d`,
let the sets `A w τ` form a Sperner–Shapley labelling and let `y w τ ∈ τ`. Then for every `p ∈ P`
there are a facet `I` of `K`, faces `τ w` of `P` and a simplex `t` of `T` such that `p` lies in the
convex hull of the points `y w (τ w)`, `w ∈ I`, and every set `A w (τ w)`, `w ∈ I`, contains a
vertex of `t`. -/
theorem IsSelectionStructure.exists_facet_mem_convexHull_of_labelling
    (h : IsSelectionStructure d K L) (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ d)
    {T : SimplicialComplex ℝ E} (hT : Triangulates T P) {y : W → NonemptyFace P → E}
    (hy : ∀ w τ, y w τ ∈ τ.1) {A : W → NonemptyFace P → Set E}
    (hA : IsSpernerShapleyLabelling L T P A) {p : E} (hp : p ∈ P) :
    ∃ I, Maximal (· ∈ K.faces) I ∧ ∃ τ : W → NonemptyFace P,
      p ∈ convexHull ℝ ((fun w => y w (τ w)) '' (I : Set W)) ∧
      ∃ t ∈ T.faces, ∀ w ∈ I, ∃ v ∈ t, v ∈ A w (τ w) := by
  classical
  have : Finite (NonemptyFace P) := NonemptyFace.finite hP
  have := Fintype.ofFinite (NonemptyFace P)
  have hmem : ∀ t ∈ T.faces, ∀ v ∈ t, v ∈ T.vertices := fun t ht v hv =>
    T.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hvP : ∀ v ∈ T.vertices, v ∈ P := fun v hv =>
    hT.2 ▸ T.subset_space (show ({v} : Finset E) ∈ T.faces from hv) (by simp)
  obtain ⟨ρ, hρ⟩ := exists_partitionOfUnity_barycentric T hT.1
  have hspace : ∀ x : T.space, ∃ t ∈ T.faces, (x : E) ∈ convexHull ℝ (t : Set E) := fun x =>
    SimplicialComplex.mem_space_iff.1 x.2
  have hcard : ∀ x, (ρ.finsupport x).card ≤ d + 1 := by
    intro x
    obtain ⟨t, ht, hx⟩ := hspace x
    have h1 : (ρ.finsupport x).card ≤ t.card :=
      Finset.card_le_card_of_injOn (fun v => (v : E))
        (fun v hv => hρ t ht x hx v ((ρ.mem_finsupport x).1 hv)) fun _ _ _ _ h => Subtype.ext h
    have h2 := card_le_affineDim_add_one (T.indep ht) ((T.subset_space ht).trans hT.2.subset)
    omega
  let D : T.vertices → W → Finset (NonemptyFace P) := fun v w =>
    Finset.univ.filter fun τ => τ.1 ⊆ Convex.minimalFace P v ∧ (v : E) ∈ A w τ
  have hD : ∀ v, (Finset.univ.filter fun w => (D v w).Nonempty) ∈ L := by
    intro v
    by_contra hv
    have hc := hA (Finset.univ.filter fun w => (D v w).Nonempty)ᶜ (by rwa [compl_compl])
      (NonemptyFace.minimal hP (hvP v v.2)) ⟨Convex.mem_minimalFace P _, v.2⟩
    simp only [mem_iUnion] at hc
    obtain ⟨τ, hτ, w, hw, hvA⟩ := hc
    refine Finset.mem_compl.1 hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, τ, ?_⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ, hvA⟩
  obtain ⟨c, hc0, hc1, hcI⟩ := h.exists_weights ρ hcard D hD
  -- the face-preserving map
  let Y : E → E := fun x => if hx : x ∈ T.space then ∑ v, c v ⟨x, hx⟩ • y v.1 v.2 else 0
  have hY : ∀ x : T.space, Y x = ∑ v, c v x • y v.1 v.2 := fun x => by
    simp only [Y, x.2, ↓reduceDIte, Subtype.coe_eta]
  have hYc : ContinuousOn Y P := by
    rw [← hT.2, continuousOn_iff_continuous_domRestrict]
    have : T.space.domRestrict Y = fun x => ∑ v, c v x • y v.1 v.2 := funext hY
    rw [this]
    fun_prop
  have hYf : ∀ x ∈ P, Y x ∈ Convex.minimalFace P x := by
    intro x hx
    have hxT : x ∈ T.space := hT.2.symm ▸ hx
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxT
    have htM := subset_minimalFace_of_mem_intrinsicInterior hP
      (hT.2 ▸ T.convexHull_subset_space ht) hxt
    obtain ⟨I, -, l, hl, hlD⟩ := hcI ⟨x, hxT⟩
    have hconv := (Convex.isFace_minimalFace hP hx).convex hP.convex
    rw [hY ⟨x, hxT⟩, ← Finset.sum_filter_of_ne (p := fun v => c v ⟨x, hxT⟩ ≠ 0)
      fun v _ hv h0 => hv (by rw [h0, zero_smul])]
    refine hconv.sum_mem (fun v _ => hc0 v _)
      ((Finset.sum_filter_ne_zero _).trans (hc1 _)) fun v hv => ?_
    obtain ⟨hvI, hvl⟩ := (hl v).1 (Finset.mem_filter.1 hv).2
    obtain ⟨u, hu, hul⟩ := hlD v.1 hvI
    have hut := hρ t ht ⟨x, hxT⟩ (intrinsicInterior_subset hxt) u hu
    exact minimalFace_subset_minimalFace hP hx (htM (subset_convexHull ℝ _ hut))
      ((Finset.mem_filter.1 hul).2.1 (hvl ▸ hy v.1 v.2))
  obtain ⟨x, hxP, hxp⟩ := surjOn_of_mem_minimalFace hP hYc hYf hp
  have hxT : x ∈ T.space := hT.2.symm ▸ hxP
  obtain ⟨t, ht, hxt⟩ := hspace ⟨x, hxT⟩
  obtain ⟨I, hIK, l, hl, hlD⟩ := hcI ⟨x, hxT⟩
  -- completion inside the sources with a label at a vertex of `t`
  let U : Finset W := Finset.univ.filter fun w => ∃ v : T.vertices, (v : E) ∈ t ∧ (D v w).Nonempty
  have hU : U ∈ L := by
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces ht
    refine h.isUpperSet (fun w hw => ?_) (hD ⟨v, hmem t ht v hv⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hv, (Finset.mem_filter.1 hw).2⟩
  have hlt : ∀ w ∈ I, ∃ v : T.vertices, (v : E) ∈ t ∧ l w ∈ D v w := fun w hw => by
    obtain ⟨v, hv, hvl⟩ := hlD w hw
    exact ⟨v, hρ t ht ⟨x, hxT⟩ hxt v hv, hvl⟩
  obtain ⟨B, hB, hIB, hBU⟩ := h.exists_facet U hU I hIK fun w hw => by
    obtain ⟨v, hv, hvl⟩ := hlt w hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, _, hvl⟩
  have hlab : ∀ w, ∃ τ : NonemptyFace P, (w ∈ I → τ = l w) ∧ (w ∈ B → ∃ v ∈ t, v ∈ A w τ) := by
    intro w
    by_cases hwI : w ∈ I
    · obtain ⟨v, hv, hvl⟩ := hlt w hwI
      exact ⟨l w, fun _ => rfl, fun _ => ⟨v, hv, (Finset.mem_filter.1 hvl).2.2⟩⟩
    · by_cases hwB : w ∈ B
      · obtain ⟨-, v, hv, τ, hτ⟩ := Finset.mem_filter.1 (hBU hwB)
        exact ⟨τ, fun h => absurd h hwI, fun _ => ⟨v, hv, (Finset.mem_filter.1 hτ).2.2⟩⟩
      · exact ⟨NonemptyFace.top ⟨p, hp⟩, fun h => absurd h hwI, fun h => absurd h hwB⟩
  choose τ hτI hτB using hlab
  refine ⟨B, hB, τ, ?_, t, ht, hτB⟩
  rw [← hxp, hY ⟨x, hxT⟩, ← Finset.sum_filter_of_ne (p := fun v => c v ⟨x, hxT⟩ ≠ 0)
    fun v _ hv h0 => hv (by rw [h0, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => hc0 v _)
    ((Finset.sum_filter_ne_zero _).trans (hc1 _)) fun v hv => subset_convexHull ℝ _ ?_
  obtain ⟨hvI, hvl⟩ := (hl v).1 (Finset.mem_filter.1 hv).2
  exact ⟨v.1, hIB hvI, by simp only [hτI v.1 hvI, hvl]⟩

omit [Fintype W] [DecidableEq W] in
/-- If closed sets `C w`, `w ∈ I`, come arbitrarily close to common points of a compact set `P`,
then they have a common point in `P`. -/
theorem exists_mem_of_forall_exists_dist_le {X : Type*} [MetricSpace X] {Q : Set X}
    (hQ : IsCompact Q) (I : Finset W) {C : W → Set X} (hC : ∀ w ∈ I, IsClosed (C w))
    (h : ∀ ε > 0, ∃ x ∈ Q, ∀ w ∈ I, ∃ z ∈ C w, dist x z ≤ ε) : ∃ x ∈ Q, ∀ w ∈ I, x ∈ C w := by
  choose x hxQ hx using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hQ.tendsto_subseq hxQ
  refine ⟨a, ha, fun w hw => ?_⟩
  choose z hz hd using fun n => hx n w hw
  refine (hC w hw).mem_of_tendsto (f := fun n => z (φ n)) (b := atTop) ?_
    (Eventually.of_forall fun n => hz _)
  refine hlim.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => hd (φ n)) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

/-- **Komiya's theorem for selection structures** (Theorem 2 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a `d`-admissible selection
structure on `W` and let `P` be a polytope of dimension at most `d`. Let the closed sets `A w τ`,
for `w ∈ W` and the nonempty faces `τ` of `P`, form a Komiya cover and let `y w τ ∈ τ`. Then for
every `p ∈ P` there are a facet `I` of `K` and faces `τ w` of `P` such that `p` lies in the convex
hull of the points `y w (τ w)`, `w ∈ I`, and the sets `A w (τ w)`, `w ∈ I`, have a common point in
`P`. -/
theorem IsSelectionStructure.exists_facet_mem_convexHull (h : IsSelectionStructure d K L)
    (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ d) {y : W → NonemptyFace P → E}
    (hy : ∀ w τ, y w τ ∈ τ.1) {A : W → NonemptyFace P → Set E} (hA : IsKomiyaCover L P A)
    {p : E} (hp : p ∈ P) :
    ∃ I, Maximal (· ∈ K.faces) I ∧ ∃ τ : W → NonemptyFace P,
      p ∈ convexHull ℝ ((fun w => y w (τ w)) '' (I : Set W)) ∧
      ∃ x ∈ P, ∀ w ∈ I, x ∈ A w (τ w) := by
  classical
  have : Finite (NonemptyFace P) := NonemptyFace.finite hP
  let Good : Finset W × (W → NonemptyFace P) → Prop := fun q =>
    Maximal (· ∈ K.faces) q.1 ∧ p ∈ convexHull ℝ ((fun w => y w (q.2 w)) '' (q.1 : Set W))
  have key : ∀ n : ℕ, ∃ q, Good q ∧ ∃ x ∈ P, ∀ w ∈ q.1, ∃ z ∈ A w (q.2 w),
      dist x z ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨T, hT, -, hmesh⟩ := exists_fine_triangulation_of_isPolytope hP
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    obtain ⟨I, hI, τ, hpI, t, ht, hvt⟩ := h.exists_facet_mem_convexHull_of_labelling hP hdim hT hy
      (hA.isSpernerShapleyLabelling T) hp
    obtain ⟨u, hu⟩ := T.nonempty_of_mem_faces ht
    refine ⟨(I, τ), ⟨hI, hpI⟩, u, hT.2 ▸ T.subset_space ht hu, fun w hw => ?_⟩
    obtain ⟨v, hv, hvA⟩ := hvt w hw
    exact ⟨v, hvA, hmesh t ht u (subset_convexHull ℝ _ hu) v (subset_convexHull ℝ _ hv)⟩
  choose q hq hq' using key
  -- one datum occurs infinitely often
  obtain ⟨q₀, hq₀⟩ := Finite.exists_infinite_fiber q
  rw [infinite_coe_iff] at hq₀
  obtain ⟨n₀, hn₀⟩ := hq₀.nonempty
  have hn₀ : q n₀ = q₀ := hn₀
  refine ⟨q₀.1, hn₀ ▸ (hq n₀).1, q₀.2, hn₀ ▸ (hq n₀).2,
    exists_mem_of_forall_exists_dist_le hP.isCompact _ (fun w _ => hA.isClosed w _) ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hNn⟩ := hq₀.exists_gt N
  obtain ⟨x, hx, hxA⟩ := hq' n
  rw [show q n = q₀ from hn] at hxA
  refine ⟨x, hx, fun w hw => ?_⟩
  obtain ⟨z, hz, hd⟩ := hxA w hw
  refine ⟨z, hz, hd.trans (le_trans ?_ hN.le)⟩
  gcongr

end TopComb.SelectionStructures
