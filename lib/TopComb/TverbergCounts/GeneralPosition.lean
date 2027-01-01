module

public import Mathlib.Analysis.Convex.Caratheodory
public import TopComb.Convex.GenericConfigurations
public import TopComb.LinAlg.AffineCodimensionBound
public import TopComb.PlanarSierksma.Limits
public import TopComb.Por.UnavoidableTypes
public import TopComb.Prescribable.Exact
public import TopComb.TverbergCounts.Counts

/-!
# Affine maps in general position

The discussion of general position in Section 1 of arXiv:2610.32086, for affine maps `a : Δ_N → ℝ^d`
with `N = (d + 1) (r - 1)`. An affine map is given by the images of the vertices.

* `TopComb.TverbergCounts.IsInGeneralPosition`: general position with respect to `r`;
* `TopComb.TverbergCounts.dense_isInGeneralPosition`: the configurations in general position are
  dense;
* `TopComb.TverbergCounts.IsInGeneralPosition.sum_card_eq_and_card_le`: in general position the
  faces of a Tverberg partition cover all vertices, and every face has at most `d + 1` vertices;
* `TopComb.TverbergCounts.exists_isInGeneralPosition_ncard_le`: every affine map has at least as
  many covering Tverberg partitions as some affine map in general position;
* `TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition`: a lower bound for the maps in
  general position is a lower bound for all affine maps;
* `TopComb.TverbergCounts.minTverbergCount_le`: the upper bound `Tv_r(d) ≤ ((r - 1)!) ^ d`.
-/

@[expose] public section

noncomputable section

open Finset Filter Function Topology

namespace TopComb.TverbergCounts

variable {N r d : ℕ}

/-! ### Affine maps and the images of the vertices -/

/-- The images of the vertices of `Δ_N` under an affine map. -/
def vertexImages (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Fin (N + 1) → Fin d → ℝ :=
  fun v => a (Pi.single v 1)

theorem eqOn_affMap_vertexImages (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    Set.EqOn a (affMap (vertexImages a)) (Simplex N) := by
  intro x hx
  have h1 : x = univ.affineCombination ℝ (fun v => (Pi.single v 1 : Fin (N + 1) → ℝ)) x := by
    rw [affineCombination_eq_linear_combination _ _ _ hx.2]
    ext w
    simp [Pi.single_apply]
  conv_lhs => rw [h1, map_affineCombination _ _ _ hx.2]
  rw [affineCombination_eq_linear_combination _ _ _ hx.2]
  rfl

/-- The image of a face under an affine map is the convex hull of the images of its vertices. -/
theorem image_face_eq_convexHull (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (σ : Finset (Fin (N + 1))) :
    a '' face σ = convexHull ℝ (vertexImages a '' (σ : Set (Fin (N + 1)))) := by
  rw [← affMap_image_face]
  exact Set.image_congr fun x hx => eqOn_affMap_vertexImages a hx.1

/-- Every configuration is the configuration of the images of the vertices under an affine map. -/
theorem exists_vertexImages_eq (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), vertexImages a = p := by
  refine ⟨(Fintype.linearCombination ℝ p).toAffineMap, funext fun v => ?_⟩
  simp [vertexImages, Fintype.linearCombination_apply, Pi.single_apply]

/-! ### General position -/

/-- **General position** (Section 1 of arXiv:2610.32086) of the images `p` of the vertices of `Δ_N`
in `ℝ^d`: at most `d + 1` vertices are mapped to affinely independent points, and for pairwise
disjoint nonempty sets `S_1, …, S_r` of at most `d + 1` vertices with `∑ (d + 1 - |S_j|) > d` the
affine hulls of the images of the sets `S_j` have no common point. -/
def IsInGeneralPosition (r : ℕ) (p : Fin (N + 1) → Fin d → ℝ) : Prop :=
  (∀ S : Finset (Fin (N + 1)), #S ≤ d + 1 → AffineIndependent ℝ fun v : S => p v) ∧
    ∀ S : Fin r → Finset (Fin (N + 1)), Pairwise (Disjoint on S) → (∀ j, (S j).Nonempty) →
      (∀ j, #(S j) ≤ d + 1) → d < ∑ j, (d + 1 - #(S j)) →
        ⋂ j, (affineSpan ℝ (p '' (S j : Set (Fin (N + 1)))) : Set (Fin d → ℝ)) = ∅

/-- Strong general position implies general position. -/
theorem _root_.TopComb.StrongGenPos.isInGeneralPosition {p : Fin (N + 1) → Fin d → ℝ}
    (hp : StrongGenPos p) (r : ℕ) : IsInGeneralPosition r p := by
  refine ⟨hp.genPos, fun S hS _ _ hd => Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  have h1 := hp.sum_acodim_le_of_mem S hS x (Set.mem_iInter.1 hx)
  have h2 : ∑ j, (d + 1 - #(S j)) ≤
      ∑ j, acodim d (affineSpan ℝ (p '' (S j : Set (Fin (N + 1))))) :=
    sum_le_sum fun j _ => Nat.sub_le_iff_le_add'.2 (dim_add_one_le_card_add_acodim p (S j))
  omega

/-- **The configurations in general position are dense** (Section 1 of arXiv:2610.32086). -/
theorem dense_isInGeneralPosition (N r d : ℕ) :
    Dense {p : Fin (N + 1) → Fin d → ℝ | IsInGeneralPosition r p} := by
  rcases d.eq_zero_or_pos with rfl | hd
  · obtain ⟨p, hp⟩ := exists_strongGenPos 0 (N + 1)
    refine fun q => subset_closure ?_
    rw [Subsingleton.elim q p]
    exact hp.isInGeneralPosition r
  · have h1 := MeasureTheory.Measure.dense_of_ae (ae_strongGenPos hd (N + 1))
    have h2 : Continuous fun (p : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) i =>
        (WithLp.ofLp (p i) : Fin d → ℝ) := by fun_prop
    have h3 : Surjective fun (p : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) i =>
        (WithLp.ofLp (p i) : Fin d → ℝ) := fun q => ⟨fun i => WithLp.toLp 2 (q i), rfl⟩
    refine (h3.denseRange.dense_image h2 h1).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact StrongGenPos.isInGeneralPosition hp r

/-- A point of the convex hull of the points of a finite set lies in the convex hull of the points
of a nonempty subset with at most `d + 1` elements. -/
theorem exists_subset_card_le_mem_convexHull {ι : Type*} [DecidableEq ι] (p : ι → Fin d → ℝ)
    (F : Finset ι) {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (p '' (F : Set ι))) :
    ∃ S ⊆ F, S.Nonempty ∧ #S ≤ d + 1 ∧ y ∈ convexHull ℝ (p '' (S : Set ι)) := by
  classical
  rw [convexHull_eq_union] at hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨t, htF, hti, hyt⟩ := hy
  have h1 : #t ≤ d + 1 := by
    simpa using hti.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have ht : t.Nonempty := by
    rw [← coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨y, hyt⟩
  have : Nonempty ι := ht.elim fun z hz => ⟨(htF hz).choose⟩
  choose! g hg hgp using htF
  have h2 : p '' ((t.image g : Finset ι) : Set ι) = t := by
    ext z
    simp only [coe_image, Set.mem_image, mem_coe, exists_exists_and_eq_and]
    exact ⟨fun ⟨w, hw, h⟩ => by rwa [← h, hgp hw], fun hz => ⟨z, hz, hgp hz⟩⟩
  refine ⟨t.image g, image_subset_iff.2 fun z hz => hg hz, ht.image g, card_image_le.trans h1,
    h2 ▸ hyt⟩

/-- **Tverberg partitions in general position** (Section 1 of arXiv:2610.32086): for `N = (d + 1) (r
- 1)` and vertex images in general position the faces of a Tverberg partition into `r` faces contain
all vertices of `Δ_N`, and every face has at most `d + 1` vertices. -/
theorem IsInGeneralPosition.sum_card_eq_and_card_le {p : Fin (N + 1) → Fin d → ℝ}
    (hp : IsInGeneralPosition r p) (hr : 1 ≤ r) (hN : N = (d + 1) * (r - 1))
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = r) {F : ι → Finset (Fin (N + 1))}
    (hF : Pairwise (Disjoint on F)) {y : Fin d → ℝ}
    (hy : ∀ i, y ∈ convexHull ℝ (p '' (F i : Set (Fin (N + 1))))) :
    ∑ i, #(F i) = N + 1 ∧ ∀ i, #(F i) ≤ d + 1 := by
  classical
  choose S hSF hS0 hSc hyS using fun i => exists_subset_card_le_mem_convexHull p (F i) (hy i)
  have h1 : ∑ i, (d + 1 - #(S i)) ≤ d := by
    by_contra hcon
    let e : Fin r ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    have h2 := hp.2 (fun j => S (e j))
      (fun i j hij => (hF (e.injective.ne hij)).mono (hSF _) (hSF _)) (fun j => hS0 _)
      (fun j => hSc _) (by
        rw [e.sum_comp fun i => d + 1 - #(S i)]
        omega)
    have h3 : y ∈ (∅ : Set (Fin d → ℝ)) := by
      rw [← h2]
      exact Set.mem_iInter.2 fun j => convexHull_subset_affineSpan _ (hyS (e j))
    exact h3
  have h2 : ∑ i, (d + 1 - #(S i)) + ∑ i, #(S i) = r * (d + 1) := by
    rw [← sum_add_distrib, sum_congr rfl fun i _ => Nat.sub_add_cancel (hSc i)]
    simp [hι]
  have h3 : ∑ i, #(F i) ≤ N + 1 := by
    rw [← card_biUnion fun i _ j _ hij => hF hij]
    simpa using card_le_univ (univ.biUnion F)
  have h4 : r * (d + 1) = N + 1 + d := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [hN, Nat.add_sub_cancel]
    ring
  have h5 : ∑ i, #(S i) ≤ ∑ i, #(F i) := sum_le_sum fun i _ => card_le_card (hSF i)
  have h6 : ∑ i, #(S i) = ∑ i, #(F i) := by omega
  refine ⟨by omega, fun i => ?_⟩
  rw [← (sum_eq_sum_iff_of_le fun i _ => card_le_card (hSF i)).1 h6 i (mem_univ i)]
  exact hSc i

/-! ### Labelings and partitions in general position -/

/-- Lemma 4.3 (3) of arXiv:2610.32086: for an affine map in general position every labeling that is
a Tverberg face uses each label at most `d + 1` times. -/
theorem card_filter_le_of_isGood {a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (ha : IsInGeneralPosition r (vertexImages a)) (hr : 1 ≤ r) (hN : N = (d + 1) * (r - 1))
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hΛ : Fintype.card Λ = r) {J : Fin (N + 1) → Λ}
    (hJ : HellCounting.IsGood a J) (c : Λ) : #{v | J v = c} ≤ d + 1 := by
  obtain ⟨y, hy⟩ := hJ
  refine (ha.sum_card_eq_and_card_le hr hN hΛ (F := fun c => {v | J v = c}) (fun c c' hc => ?_)
    (y := y) fun c => ?_).2 c
  · exact disjoint_left.2 fun v hv hv' => hc ((mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2)
  · rw [← image_face_eq_convexHull]
    exact Set.mem_iInter.1 hy c

/-- For an affine map in general position every Tverberg partition covers all vertices. -/
theorem tverbergPartitions_eq_tverbergSets {a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (ha : IsInGeneralPosition r (vertexImages a)) (hr : 1 ≤ r) (hN : N = (d + 1) * (r - 1)) :
    HellCounting.tverbergPartitions r N a = ManyTverberg.tverbergSets r N a := by
  refine Set.Subset.antisymm (fun T hT => hT.1) fun T hT => ⟨hT, ?_⟩
  obtain ⟨hTc, -, hTd, y, hy⟩ := hT
  have hd : Pairwise (Disjoint on fun F : T => (F : Finset (Fin (N + 1)))) := fun F F' h =>
    hTd F.2 F'.2 fun h' => h (Subtype.ext h')
  have h1 := (ha.sum_card_eq_and_card_le hr hN (by simpa using hTc) hd (y := y) fun F => by
    rw [← image_face_eq_convexHull]
    exact Set.mem_iInter₂.1 hy F.1 F.2).1
  rw [← card_biUnion fun F _ F' _ h => hd h] at h1
  have h2 := eq_univ_of_card _ (h1.trans (Fintype.card_fin _).symm)
  intro v
  obtain ⟨F, -, hF⟩ := mem_biUnion.1 (h2 ▸ mem_univ v)
  exact ⟨F.1, F.2, hF⟩

/-- The Tverberg partitions that cover the vertices are the partitions of the set of vertices for
which the convex hulls of the images of the parts have a common point. -/
theorem ncard_tverbergPartitions_vertexImages (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    (HellCounting.tverbergPartitions r N a).ncard =
      (TopComb.tverbergPartitions (vertexImages a) r).ncard := by
  classical
  have h1 : Injective fun P : Finpartition (univ : Finset (Fin (N + 1))) => P.parts :=
    fun P Q h => Finpartition.ext h
  rw [← Set.ncard_image_of_injective _ h1]
  congr 1
  ext T
  constructor
  · rintro ⟨⟨hc, hne, hd, hy⟩, hcov⟩
    refine ⟨⟨T, supIndep_iff_pairwiseDisjoint.2 hd, ?_, fun h => ?_⟩, ⟨hc, ?_⟩, rfl⟩
    · refine eq_univ_iff_forall.2 fun v => ?_
      obtain ⟨F, hF, hv⟩ := hcov v
      exact mem_sup.2 ⟨F, hF, hv⟩
    · exact not_nonempty_empty (hne _ h)
    · simpa only [← image_face_eq_convexHull] using hy
  · rintro ⟨P, ⟨hc, hy⟩, rfl⟩
    refine ⟨⟨hc, fun F hF => P.nonempty_of_mem_parts hF, P.disjoint, ?_⟩, fun v => ?_⟩
    · simpa only [← image_face_eq_convexHull] using hy
    · exact ⟨P.part v, P.part_mem.2 (mem_univ v), P.mem_part (mem_univ v)⟩

/-! ### The limit argument -/

/-- **The limit argument** (Section 1 of arXiv:2610.32086): near every affine map there is an affine
map in general position whose Tverberg partitions that cover the vertices are Tverberg partitions of
the given map. In particular it has at most as many of them. -/
theorem exists_isInGeneralPosition_ncard_le (r : ℕ)
    (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ b : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), IsInGeneralPosition r (vertexImages b) ∧
      (HellCounting.tverbergPartitions r N b).ncard ≤
        (HellCounting.tverbergPartitions r N a).ncard := by
  obtain ⟨q, hq, hqa⟩ := (dense_isInGeneralPosition N r d).inter_nhds_nonempty
    (PlanarSierksma.eventually_subset (vertexImages a) r)
  obtain ⟨b, rfl⟩ := exists_vertexImages_eq q
  refine ⟨b, hq, ?_⟩
  rw [ncard_tverbergPartitions_vertexImages, ncard_tverbergPartitions_vertexImages]
  exact Set.ncard_le_ncard hqa (Set.toFinite _)

/-- **General position does not affect lower bounds** (Section 1 of arXiv:2610.32086): a lower bound
for the number of Tverberg partitions of the affine maps in general position holds for all affine
maps. -/
theorem le_tverbergCount_of_isInGeneralPosition {m : ℝ}
    (h : ∀ b : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), IsInGeneralPosition r (vertexImages b) →
      m ≤ (HellCounting.tverbergPartitions r N b).ncard)
    (a : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : m ≤ tverbergCount r a := by
  obtain ⟨b, hb, hba⟩ := exists_isInGeneralPosition_ncard_le r a
  have h1 : (HellCounting.tverbergPartitions r N a).ncard ≤ tverbergCount r a :=
    Set.ncard_le_ncard (fun _ hT => hT.1) (Set.toFinite _)
  exact (h b hb).trans (by exact_mod_cast hba.trans h1)

/-! ### The upper bound -/

/-- **The upper bound for `Tv_r(d)`** (Section 1 of arXiv:2610.32086): there is an affine map with
at most `((r - 1)!) ^ d` unordered Tverberg partitions. The points of a stretched moment curve have
exactly `((r - 1)!) ^ d` Tverberg partitions that cover them
(`ncard_tverbergPartitions_stretchedPts`), and an affine map in general position close to this
configuration has no other Tverberg partitions. -/
theorem minTverbergCount_le (hr : 1 ≤ r) (d : ℕ) :
    minTverbergCount r d ≤ (r - 1).factorial ^ d := by
  obtain ⟨a, ha⟩ := exists_vertexImages_eq (N := (d + 1) * (r - 1))
    (stretchedPts d ((d + 1) * (r - 1) + 1))
  obtain ⟨b, hb, hba⟩ := exists_isInGeneralPosition_ncard_le r a
  refine (ciInf_le (OrderBot.bddBelow _) b).trans ?_
  rw [tverbergCount, ← tverbergPartitions_eq_tverbergSets hb hr rfl]
  refine hba.trans_eq ?_
  rw [ncard_tverbergPartitions_vertexImages, ha, mul_comm (d + 1) (r - 1)]
  exact ncard_tverbergPartitions_stretchedPts hr (RelEmbedding.refl _)

end TopComb.TverbergCounts
