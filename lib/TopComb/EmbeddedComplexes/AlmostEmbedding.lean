module

public import TopComb.EmbeddedComplexes.PLEmbedding
public import TopComb.PLTop.Margin
public import TopComb.PLApprox.Unconditional
public import TopComb.VanKampen.Embedding
public import TopComb.Unknot.VerticalGP
public import TopComb.ColoredTverberg.GeneralPosition
public import TopComb.Kneser.Complex

/-!
# Topological embeddings and pairs of faces that cross

Let `K` be a finite simplicial complex and `f : |K| → ℝ^{2d}` a continuous map. A *crossing pair* of
`f` is an unordered pair of disjoint `d`-dimensional faces of `K` whose images under `f` have a
common point; `crossingPairs K d f` is the set of these pairs. For `d ≥ 3`, and for maps that are
affine on every face for all `d ≥ 1`,

`f_d(K) ≤ (d + 2) f_{d-1}(K) + #(crossing pairs of f)`.

For the proof, `f` is moved into general position by so small an amount that no crossing pair is
added, and one face of each crossing pair is deleted from the `d`-skeleton. No two disjoint faces of
the remaining complex have images with a common point. By the completeness of the van Kampen
obstruction (E. R. van Kampen, A. Shapiro, W.-T. Wu) the remaining complex has a piecewise linear
embedding in `ℝ^{2d}` if `d ≥ 3`, and the bound of Grünbaum, Kalai and Sarkaria applies. An affine
map in general position is itself an embedding of the remaining complex, for every `d ≥ 1`.

If there are no crossing pairs, this is the bound for topological embeddings and, more generally,
for continuous maps under which disjoint `d`-faces have disjoint images.

## Main declarations

* `TopComb.EmbeddedComplexes.crossingPairs`: the pairs of disjoint `d`-faces whose images meet.
* `TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs`,
  `TopComb.EmbeddedComplexes.faceCount_le_add_crossingPairs_affMap`: the inequality above, for
  continuous maps, `d ≥ 3`, and for maps that are affine on every face, `d ≥ 1`.
* `TopComb.EmbeddedComplexes.faceCount_le_of_injective`: **the bound for topological embeddings** in
  `ℝ^{2d}`, `d ≥ 3`; `TopComb.EmbeddedComplexes.faceCount_le_of_disjoint_images` for maps under
  which disjoint `d`-faces have disjoint images.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265.
* E. R. van Kampen, *Komplexe in euklidischen Räumen*, Abh. Math. Sem. Univ. Hamburg 9 (1932),
  72–78.
* A. Shapiro, *Obstructions to the imbedding of a complex in a euclidean space. I. The first
  obstruction*, Ann. of Math. 66 (1957), 256–269.
* W.-T. Wu, *A theory of imbedding, immersion, and isotopy of polytopes in a euclidean space*,
  Science Press, Peking, 1965.
-/

@[expose] public section

open Finset Set TopComb.VanKampen

namespace TopComb.EmbeddedComplexes

variable {N d m : ℕ} {K L : Cx N} {f g : (Fin (N + 1) → ℝ) → Fin m → ℝ}

/-- The *crossing pairs* of a map `f : |K| → ℝ^m` in dimension `d`: the unordered pairs of disjoint
`d`-dimensional faces of `K` whose images under `f` have a common point. A pair is counted once, for
any number of common points. Pairs of faces with a common vertex are not counted. -/
def crossingPairs (K : Cx N) (d : ℕ) (f : (Fin (N + 1) → ℝ) → Fin m → ℝ) :
    Set (Sym2 (Finset (Fin (N + 1)))) :=
  {e | ∃ σ ∈ K.faces, ∃ τ ∈ K.faces, e = s(σ, τ) ∧ #σ = d + 1 ∧ #τ = d + 1 ∧ Disjoint σ τ ∧
    ¬ Disjoint (f '' face σ) (f '' face τ)}

theorem mk_mem_crossingPairs {σ τ : Finset (Fin (N + 1))} :
    s(σ, τ) ∈ crossingPairs K d f ↔ σ ∈ K.faces ∧ τ ∈ K.faces ∧ #σ = d + 1 ∧ #τ = d + 1 ∧
      Disjoint σ τ ∧ ¬ Disjoint (f '' face σ) (f '' face τ) := by
  constructor
  · rintro ⟨σ', hσ, τ', hτ, he, h1, h2, h3, h4⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hσ, hτ, h1, h2, h3, h4⟩
    · exact ⟨hτ, hσ, h2, h1, h3.symm, fun h => h4 h.symm⟩
  · rintro ⟨hσ, hτ, h1, h2, h3, h4⟩
    exact ⟨σ, hσ, τ, hτ, rfl, h1, h2, h3, h4⟩

theorem finite_crossingPairs : (crossingPairs K d f).Finite :=
  Set.toFinite _

/-- **Margin for disjoint images.** Let `f` be continuous on `|K|`. A map that is sufficiently close
to `f` on `|K|` has disjoint images of two faces whenever `f` has. -/
theorem exists_margin_disjoint (hf : ContinuousOn f K.space) :
    ∃ ε > 0, ∀ g : (Fin (N + 1) → ℝ) → Fin m → ℝ, (∀ x ∈ K.space, ‖g x - f x‖ < ε) →
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint (f '' face σ) (f '' face τ) →
        Disjoint (g '' face σ) (g '' face τ) := by
  obtain ⟨ε, hε, h⟩ := exists_margin_of_continuousOn (r := 2) hf
    {τ | (∀ i, τ i ∈ K.faces) ∧ interPts f τ = ∅} fun τ h => h
  refine ⟨ε, hε, fun g hg σ hσ τ hτ hd => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨k, hk⟩ := h ![σ, τ] ⟨by simp [Fin.forall_fin_two, hσ, hτ], by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    exact Set.disjoint_left.1 hd ⟨z 0, hz.1 0, rfl⟩ ⟨z 1, hz.1 1, hz.2 1 0⟩⟩
    ![x, y] (by simp [Fin.forall_fin_two, hx, hy]) (g x)
  fin_cases k
  · exact absurd (hg x (K.face_subset_space hσ hx)) (not_lt.2 (by simpa [dist_eq_norm] using hk))
  · refine absurd (hg y (K.face_subset_space hτ hy)) (not_lt.2 ?_)
    rw [hxy]
    simpa [dist_eq_norm] using hk

/-- Deletion of one face from each crossing pair. If every complex `L ≤ K` of dimension at most `d`
in which disjoint `d`-faces have disjoint images under `f` has a piecewise linear embedding in
`ℝ^{2d}`, then `f_d(K) ≤ (d + 2) f_{d-1}(K) + #(crossing pairs of f)`. -/
theorem faceCount_le_add_crossingPairs_of_forall_plEmbeds (hd : 1 ≤ d)
    (h : ∀ L : Cx N, L.faces ⊆ K.faces → (∀ σ ∈ L.faces, #σ ≤ d + 1) →
      (∀ σ ∈ L.faces, ∀ τ ∈ L.faces, #σ = d + 1 → #τ = d + 1 → Disjoint σ τ →
        Disjoint (f '' face σ) (f '' face τ)) → HW.PLEmbeds L (2 * d)) :
    K.toPre.faceCount d ≤
      (d + 2) * K.toPre.faceCount (d - 1) + (crossingPairs K d f).ncard := by
  classical
  set D : Set (Finset (Fin (N + 1))) := (fun e => (Quot.out e).1) '' crossingPairs K d f with hD
  have hDcard : ∀ σ ∈ D, #σ = d + 1 := by
    rintro _ ⟨e, he, rfl⟩
    have h1 : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rw [← h1] at he
    exact (mk_mem_crossingPairs.1 he).2.2.1
  let L : Cx N :=
    { faces := {σ | σ ∈ K.faces ∧ #σ ≤ d + 1 ∧ σ ∉ D}
      nonempty_of_mem := fun σ hσ => K.nonempty_of_mem σ hσ.1
      down_closed := fun σ hσ τ hτ hne => by
        refine ⟨K.down_closed σ hσ.1 τ hτ hne, (Finset.card_le_card hτ).trans hσ.2.1, fun hτD => ?_⟩
        have : τ = σ := eq_of_subset_of_card_le hτ (hσ.2.1.trans (hDcard τ hτD).ge)
        exact hσ.2.2 (this ▸ hτD) }
  have hL := faceCount_le_of_plEmbeds (h L (fun σ hσ => hσ.1) (fun σ hσ => hσ.2.1)
    fun σ hσ τ hτ h1 h2 h3 => by
      by_contra h4
      have he : s(σ, τ) ∈ crossingPairs K d f :=
        mk_mem_crossingPairs.2 ⟨hσ.1, hτ.1, h1, h2, h3, h4⟩
      have h5 : (Quot.out s(σ, τ)).1 ∈ D := ⟨_, he, rfl⟩
      have h6 : s((Quot.out s(σ, τ)).1, (Quot.out s(σ, τ)).2) = s(σ, τ) := Quot.out_eq s(σ, τ)
      rcases Sym2.eq_iff.1 h6 with ⟨h7, -⟩ | ⟨h7, -⟩
      · exact hσ.2.2 (h7 ▸ h5)
      · exact hτ.2.2 (h7 ▸ h5)) hd
  have h1 : L.toPre.faceCount (d - 1) ≤ K.toPre.faceCount (d - 1) := by
    rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    exact Set.ncard_le_ncard (fun σ hσ => ⟨hσ.1.1, hσ.2⟩) (Set.toFinite _)
  have h2 : K.toPre.faceCount d ≤ L.toPre.faceCount d + D.ncard := by
    rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    refine (Set.ncard_le_ncard (fun σ hσ => ?_) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    by_cases h3 : σ ∈ D
    · exact Or.inr h3
    · exact Or.inl ⟨⟨hσ.1, hσ.2.le, h3⟩, hσ.2⟩
  have h3 : D.ncard ≤ (crossingPairs K d f).ncard := Set.ncard_image_le (Set.toFinite _)
  have h4 := Nat.mul_le_mul_left (d + 2) h1
  omega

/-- **The bound with crossing pairs**: for a continuous map `f : |K| → ℝ^{2d}`, `d ≥ 3`, the number
of pairs of disjoint `d`-faces whose images have a common point is at least
`f_d(K) - (d + 2) f_{d-1}(K)`. -/
theorem faceCount_le_add_crossingPairs (hd : 3 ≤ d) {f : (Fin (N + 1) → ℝ) → Fin (2 * d) → ℝ}
    (hf : ContinuousOn f K.space) : K.toPre.faceCount d ≤
      (d + 2) * K.toPre.faceCount (d - 1) + (crossingPairs K d f).ncard := by
  obtain ⟨ε, hε, hg⟩ := exists_margin_disjoint hf
  obtain ⟨g, hGP, -, hclose⟩ := exists_isGP_isStrongGP_approx 2 (2 * d) ![d, d] le_rfl
    (fun i => by rw [pair_apply]; omega) N K f hf ε hε
  replace hg := hg g hclose
  refine faceCount_le_add_crossingPairs_of_forall_plEmbeds (by omega) fun L hLK hLd hL => ?_
  have key := (vanKampen_shapiro_wu hd hLd).out 4 2
  refine key.1 ⟨g, hGP.2.1.mono (Cx.space_mono hLK), fun σ hσ τ hτ hdisj => ?_⟩
  by_contra hmeet
  obtain ⟨y, ⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩ := Set.not_disjoint_iff.1 hmeet
  have hcell : DisjFaces (![d, d] : Fin 2 → ℕ) ![σ, τ] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨L.nonempty_of_mem σ hσ, hLd σ hσ⟩
      · exact ⟨L.nonempty_of_mem τ hτ, hLd τ hτ⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
  have hfaces : ∀ i, (![σ, τ] : Fin 2 → _) i ∈ K.faces := by
    simp [Fin.forall_fin_two, hLK hσ, hLK hτ]
  have hpts : (interPts g ![σ, τ]).Nonempty := by
    refine ⟨![x, x'], by simp [Fin.forall_fin_two, hx, hx'], ?_⟩
    simp [Fin.forall_fin_two, hxx']
  rcases hcell.prodDim_lt_or_isExactCell hfaces (sum_pair_eq d) with hlt | hex
  · rw [hGP.interPts_eq_empty (hcell.isPiCell hfaces) hlt] at hpts
    exact Set.not_nonempty_empty hpts
  · exact hmeet (hg σ (hLK hσ) τ (hLK hτ) (hL σ hσ τ hτ (hex.2.2 0) (hex.2.2 1) hdisj))

/-! ### Maps that are affine on every face -/

/-- Two affine maps with close values at the vertices are close on the simplex. -/
theorem norm_affMap_sub_affMap_lt {p q : Fin (N + 1) → Fin m → ℝ} {ε : ℝ}
    (h : ∀ i, dist (q i) (p i) < ε) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    ‖affMap q x - affMap p x‖ < ε := by
  have h1 : affMap q x - affMap p x = ∑ i, x i • (q i - p i) := by
    simp [affMap, smul_sub, sum_sub_distrib]
  rw [h1, ← mem_ball_zero_iff]
  refine (convex_ball (0 : Fin m → ℝ) ε).sum_mem (fun i _ => hx.1 i) hx.2 fun i _ => ?_
  rw [mem_ball_zero_iff, ← dist_eq_norm]
  exact h i

/-- An affine map with vertices in general position in `ℝ^{2d}` is injective on a complex of
dimension at most `d` if disjoint `d`-faces have disjoint images. -/
theorem injOn_affMap_of_genPosOn {q : Fin (N + 1) → Fin (2 * d) → ℝ}
    (hq : VerticalGP.GenPosOn Finset.univ q) (hLd : ∀ σ ∈ L.faces, #σ ≤ d + 1)
    (hL : ∀ σ ∈ L.faces, ∀ τ ∈ L.faces, #σ = d + 1 → #τ = d + 1 → Disjoint σ τ →
      Disjoint (affMap q '' face σ) (affMap q '' face τ)) : InjOn (affMap q) L.space := by
  classical
  intro x hx y hy hxy
  have hsx : x ∈ face (supp x) := ⟨⟨hx.1, hx.2.1⟩, subset_rfl⟩
  have hsy : y ∈ face (supp y) := ⟨⟨hy.1, hy.2.1⟩, subset_rfl⟩
  have h1 := hLd _ hx.2.2
  have h2 := hLd _ hy.2.2
  have h3 := card_union_add_card_inter (supp x) (supp y)
  by_cases hcard : #(supp x ∪ supp y) ≤ 2 * d + 1
  · have h4 := hq _ (subset_univ (supp x ∪ supp y)) (by simpa using hcard) (fun i => x i - y i)
      (fun i hi => by
        rw [Finset.mem_union, not_or] at hi
        rw [notMem_supp.1 hi.1, notMem_supp.1 hi.2, sub_zero])
      (by rw [sum_sub_distrib, hx.2.1, hy.2.1, sub_self])
      (by simpa [sub_smul, sum_sub_distrib, sub_eq_zero, affMap] using hxy)
    exact funext fun i => sub_eq_zero.1 (h4 i)
  · exact absurd hxy fun h => Set.disjoint_left.1 (hL _ hx.2.2 _ hy.2.2 (by omega) (by omega)
      (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (by omega))))
      ⟨x, hsx, rfl⟩ ⟨y, hsy, h.symm⟩

/-- **The bound with crossing pairs for maps that are affine on every face**, `d ≥ 1`: for points
`p_0, …, p_N ∈ ℝ^{2d}`, the number of pairs of disjoint `d`-faces `σ, τ` of `K` for which the convex
hulls of the points of `σ` and of `τ` have a common point is at least
`f_d(K) - (d + 2) f_{d-1}(K)`. -/
theorem faceCount_le_add_crossingPairs_affMap (hd : 1 ≤ d) (K : Cx N)
    (p : Fin (N + 1) → Fin (2 * d) → ℝ) : K.toPre.faceCount d ≤
      (d + 2) * K.toPre.faceCount (d - 1) + (crossingPairs K d (affMap p)).ncard := by
  obtain ⟨ε, hε, hg⟩ := exists_margin_disjoint (K := K) (f := affMap p)
    (affMapLinear p).continuous_of_finiteDimensional.continuousOn
  obtain ⟨q, hq, hgen⟩ := VerticalGP.exists_genPos p hε
  replace hg := hg (affMap q) fun x hx => norm_affMap_sub_affMap_lt hq ⟨hx.1, hx.2.1⟩
  exact faceCount_le_add_crossingPairs_of_forall_plEmbeds hd fun L hLK hLd hL =>
    ⟨affMap q, isPLOn_affMap L q, injOn_affMap_of_genPosOn hgen hLd
      fun σ hσ τ hτ h1 h2 h3 => hg σ (hLK hσ) τ (hLK hτ) (hL σ hσ τ hτ h1 h2 h3)⟩

/-! ### Topological embeddings -/

/-- **The bound of Grünbaum, Kalai and Sarkaria for almost embeddings.** Let `d ≥ 3`, and let
`f : |K| → ℝ^{2d}` be a continuous map under which any two disjoint `d`-faces of `K` have disjoint
images. Then `f_d(K) ≤ (d + 2) f_{d-1}(K)`. -/
theorem faceCount_le_of_disjoint_images (hd : 3 ≤ d)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * d) → ℝ} (hf : ContinuousOn f K.space)
    (h : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, #σ = d + 1 → #τ = d + 1 → Disjoint σ τ →
      Disjoint (f '' face σ) (f '' face τ)) :
    K.toPre.faceCount d ≤ (d + 2) * K.toPre.faceCount (d - 1) := by
  have h1 : crossingPairs K d f = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨σ, hσ, τ, hτ, rfl, h1, h2, h3, h4⟩
    exact h4 (h σ hσ τ hτ h1 h2 h3)
  simpa [h1] using faceCount_le_add_crossingPairs hd hf

/-- **The bound of Grünbaum, Kalai and Sarkaria for topological embeddings.** Let `K` be a finite
simplicial complex with a continuous injective map `f : |K| → ℝ^{2d}`, `d ≥ 3`. Then
`f_d(K) ≤ (d + 2) f_{d-1}(K)`.

The step from topological to piecewise linear embeddings of the `d`-skeleton is the completeness of
the van Kampen obstruction for `d ≥ 3`, by E. R. van Kampen, A. Shapiro and W.-T. Wu. The bound for
piecewise linear embeddings is due to K. Adiprasito (arXiv:1812.10454), with the passage to
subcomplexes of spheres by K. Adiprasito and Z. Patáková (arXiv:2404.12265). -/
theorem faceCount_le_of_injective (hd : 3 ≤ d) {f : K.space → EuclideanSpace ℝ (Fin (2 * d))}
    (hf : Continuous f) (hinj : Function.Injective f) :
    K.toPre.faceCount d ≤ (d + 2) * K.toPre.faceCount (d - 1) := by
  classical
  let g : (Fin (N + 1) → ℝ) → Fin (2 * d) → ℝ := fun x =>
    if hx : x ∈ K.space then WithLp.ofLp (f ⟨x, hx⟩) else 0
  have hg : ∀ x : K.space, g x = WithLp.ofLp (f x) := fun x => dite_eq_left x.2
  refine faceCount_le_of_disjoint_images hd (f := g) ?_ fun σ hσ τ hτ _ _ hdisj => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((PiLp.continuous_ofLp 2 _).comp hf).congr fun x => (hg x).symm
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxK := K.face_subset_space hσ hx
    have hyK := K.face_subset_space hτ hy
    have h1 : y = x := congrArg Subtype.val (hinj (WithLp.ofLp_injective 2
      ((hg ⟨y, hyK⟩).symm.trans (hxy.trans (hg ⟨x, hxK⟩)))))
    subst h1
    obtain ⟨v, hv⟩ : (supp y).Nonempty := K.nonempty_of_mem _ hxK.2.2
    exact Finset.disjoint_left.1 hdisj (hx.2 hv) (hy.2 hv)

/-- The bound for topological embeddings in `ℝ^{2d}`, `d ≥ 3`, in terms of the number of vertices:
`f_d(K) ≤ (d + 2) binom n d`. -/
theorem faceCount_le_mul_choose_of_injective (hd : 3 ≤ d)
    {f : K.space → EuclideanSpace ℝ (Fin (2 * d))} (hf : Continuous f)
    (hinj : Function.Injective f) :
    K.toPre.faceCount d ≤ (d + 2) * (K.toPre.faceCount 0).choose d := by
  refine (faceCount_le_of_injective hd hf hinj).trans (Nat.mul_le_mul_left _ ?_)
  have := SubcomplexBounds.faceCount_le_choose (T := K.toPre) (Set.toFinite _) (d - 1)
  rwa [Nat.sub_add_cancel (by omega)] at this

end TopComb.EmbeddedComplexes
