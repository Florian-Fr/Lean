module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import TopComb.Polytope.PolyhedralComplex

/-!
# Chapter 2, Section 2: geometric simplicial complexes and polyhedral complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 2.2.3 and 2.2.4, pp. 23–28:
Definition 2.34, Example 2.35, Definition 2.36, Proposition 2.37, Definitions 2.38–2.40, 2.42
and 2.43.

A geometric simplicial complex is a `Geometry.SimplicialComplex ℝ E`, given by the vertex sets of
its simplices. Its simplices as subsets of `E` form the set `simplices K`, and the space `|K|` is
`CellUnion (simplices K)`: the union of the simplices with the weak topology. The empty simplex and
the empty polytope are left out of all complexes.
-/

@[expose] public section

open Set Topology TopComb

namespace CombinatorialAlgebraicTopology

/-! ### Geometric simplicial complexes -/

/-- **Definition 2.34** (p. 23). A set `𝒮` of subsets of a real vector space is the set of simplices
of a geometric simplicial complex if and only if its members are geometric simplices, every nonempty
subsimplex of a member of `𝒮` belongs to `𝒮`, and the intersection of two members of `𝒮` is a
subsimplex, possibly empty, of each of them. -/
theorem definition_2_34 {E : Type*} [AddCommGroup E] [Module ℝ E] (𝒮 : Set (Set E)) :
    (∃ K : Geometry.SimplicialComplex ℝ E, simplices K = 𝒮) ↔
      (∀ σ ∈ 𝒮, IsGeometricSimplex σ) ∧
        (∀ σ ∈ 𝒮, ∀ τ, IsSubsimplex τ σ → τ.Nonempty → τ ∈ 𝒮) ∧
          ∀ σ ∈ 𝒮, ∀ τ ∈ 𝒮, IsSubsimplex (σ ∩ τ) σ ∧ IsSubsimplex (σ ∩ τ) τ := by
  classical
  constructor
  · rintro ⟨K, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact isGeometricSimplex_iff.2 ⟨s, K.nonempty_of_mem_faces hs, K.indep hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨A, hA, hAs, B, hB, rfl⟩ hne
      obtain rfl := eq_of_convexHull_eq hA (K.indep hs) hAs
      exact ⟨B, K.down_closed hs hB (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 hne)), rfl⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [K.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
      exact ⟨⟨s, K.indep hs, rfl, _, Finset.inter_subset_left, rfl⟩,
        ⟨t, K.indep ht, rfl, _, Finset.inter_subset_right, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    let K : Geometry.SimplicialComplex ℝ E :=
      { faces := {s | s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
          convexHull ℝ (s : Set E) ∈ 𝒮}
        isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht => ⟨ht,
          hs.2.1.mono (Finset.coe_subset.2 hts), h2 _ hs.2.2 _ ⟨s, hs.2.1, rfl, t, hts, rfl⟩
            (convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 ht))⟩⟩
        indep := fun hs => hs.2.1
        inter_subset_convexHull := fun {s t} hs ht => by
          obtain ⟨⟨A, hA, hAs, B, hB, hBe⟩, ⟨A', hA', hAt, B', hB', hBe'⟩⟩ :=
            h3 _ hs.2.2 _ ht.2.2
          obtain rfl := eq_of_convexHull_eq hA hs.2.1 hAs
          obtain rfl := eq_of_convexHull_eq hA' ht.2.1 hAt
          have hBB : B = B' := eq_of_convexHull_eq (hA.mono (Finset.coe_subset.2 hB))
            (hA'.mono (Finset.coe_subset.2 hB')) (hBe.trans hBe'.symm)
          rw [← hBe]
          exact convexHull_mono (subset_inter (Finset.coe_subset.2 hB)
            (Finset.coe_subset.2 (hBB ▸ hB'))) }
    refine ⟨K, Set.ext fun σ => ⟨?_, fun hσ => ?_⟩⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs.2.2
    · obtain ⟨A, hne, hA, rfl⟩ := isGeometricSimplex_iff.1 (h1 σ hσ)
      exact ⟨A, ⟨hne, hA, hσ⟩, rfl⟩

/-- The numbers `1, 1/2, 1/3, …` of Example 2.35. -/
private noncomputable def recip (n : ℕ) : ℝ := 1 / (n + 1)

private theorem recip_pos (n : ℕ) : 0 < recip n := Nat.one_div_pos_of_nat

private theorem recip_strictAnti : StrictAnti recip := fun _ _ h => Nat.one_div_lt_one_div h

/-- The simplices of Example 2.35. -/
private def recipFaces : Set (Finset ℝ) :=
  {s | s = {0} ∨ (∃ n, s = {recip n}) ∨ ∃ n, s = {recip (n + 1), recip n}}

private theorem mem_hull_recipFaces {s : Finset ℝ} (hs : s ∈ recipFaces) {x : ℝ}
    (hx : x ∈ convexHull ℝ (s : Set ℝ)) :
    x ∈ s ∧ (x = 0 ∨ ∃ n, x = recip n) ∨
      ∃ n, s = {recip (n + 1), recip n} ∧ recip (n + 1) ≤ x ∧ x ≤ recip n := by
  rcases hs with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
    exact Or.inl ⟨by simp [hx], Or.inl hx⟩
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
    exact Or.inl ⟨by simp [hx], Or.inr ⟨n, hx⟩⟩
  · rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc (recip_strictAnti n.lt_succ_self).le] at hx
    exact Or.inr ⟨n, rfl, hx.1, hx.2⟩

private theorem mem_of_mem_hull {t : Finset ℝ} (ht : t ∈ recipFaces) {x : ℝ}
    (hx : x ∈ convexHull ℝ (t : Set ℝ)) (hv : x = 0 ∨ ∃ n, x = recip n) : x ∈ t := by
  rcases mem_hull_recipFaces ht hx with h | ⟨n, rfl, h1, h2⟩
  · exact h.1
  · rcases hv with rfl | ⟨m, rfl⟩
    · exact ((recip_pos (n + 1)).not_ge h1).elim
    · have h1' := recip_strictAnti.le_iff_ge.1 h1
      have h2' := recip_strictAnti.le_iff_ge.1 h2
      obtain rfl | rfl : m = n ∨ m = n + 1 := by omega
      all_goals simp

/-- The complex of Example 2.35. -/
private noncomputable def recipComplex : Geometry.SimplicialComplex ℝ ℝ where
  faces := recipFaces
  isRelLowerSet_faces := by
    rintro s hs
    refine ⟨?_, fun t hts ht => ?_⟩
    · rcases hs with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp
    · rcases hs with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Or.inl ((Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty)
      · exact Or.inr (Or.inl ⟨n, (Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty⟩)
      · by_cases h1 : recip (n + 1) ∈ t <;> by_cases h2 : recip n ∈ t
        · exact Or.inr (Or.inr ⟨n, hts.antisymm (by simp [Finset.insert_subset_iff, h1, h2])⟩)
        · refine Or.inr (Or.inl ⟨n + 1, (Finset.subset_singleton_iff.1 fun x hx => ?_).resolve_left
            ht.ne_empty⟩)
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact Finset.mem_singleton.2 h
          · exact (h2 (Finset.mem_singleton.1 h ▸ hx)).elim
        · refine Or.inr (Or.inl ⟨n, (Finset.subset_singleton_iff.1 fun x hx => ?_).resolve_left
            ht.ne_empty⟩)
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact (h1 (h ▸ hx)).elim
          · exact h
        · obtain ⟨x, hx⟩ := ht
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact (h1 (h ▸ hx)).elim
          · exact (h2 (Finset.mem_singleton.1 h ▸ hx)).elim
  indep := by
    rintro s (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact affineIndependent_of_subsingleton ℝ _
    · exact affineIndependent_of_subsingleton ℝ _
    · have h := (affineIndependent_of_ne ℝ (recip_strictAnti n.lt_succ_self).ne).range
      rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
        ← Finset.coe_pair] at h
  inter_subset_convexHull := by
    rintro s t hs ht x ⟨hxs, hxt⟩
    suffices h : (x ∈ s ∧ x ∈ t) ∨ s = t by
      rcases h with h | rfl
      · exact subset_convexHull ℝ _ h
      · rwa [inter_self]
    rcases mem_hull_recipFaces hs hxs with h | ⟨n, hsn, h1, h2⟩
    · exact Or.inl ⟨h.1, mem_of_mem_hull ht hxt h.2⟩
    rcases mem_hull_recipFaces ht hxt with h | ⟨m, htm, h1', h2'⟩
    · exact Or.inl ⟨mem_of_mem_hull hs hxs h.2, h.1⟩
    rcases lt_trichotomy n m with h | rfl | h
    · have hv := h2'.antisymm ((recip_strictAnti.antitone h).trans h1)
      exact Or.inl ⟨mem_of_mem_hull hs hxs (Or.inr ⟨m, hv⟩),
        mem_of_mem_hull ht hxt (Or.inr ⟨m, hv⟩)⟩
    · exact Or.inr (hsn.trans htm.symm)
    · have hv := h2.antisymm ((recip_strictAnti.antitone h).trans h1')
      exact Or.inl ⟨mem_of_mem_hull hs hxs (Or.inr ⟨n, hv⟩),
        mem_of_mem_hull ht hxt (Or.inr ⟨n, hv⟩)⟩

private theorem mem_recipFaces_iff {s : Finset ℝ} : s ∈ recipFaces ↔
    s = {0} ∨ (∃ n : ℕ, 1 ≤ n ∧ s = {(1 / n : ℝ)}) ∨
      ∃ n : ℕ, 1 ≤ n ∧ s = {(1 / (n + 1) : ℝ), (1 / n : ℝ)} := by
  have key : ∀ p : ℕ → Prop, (∃ n, 1 ≤ n ∧ p n) ↔ ∃ n, p (n + 1) := fun p =>
    ⟨fun ⟨n, hn, h⟩ => ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩, fun ⟨n, h⟩ => ⟨n + 1, by simp, h⟩⟩
  rw [key, key]
  simp only [recipFaces, recip, mem_ofPred_eq, Nat.cast_add, Nat.cast_one]

/-- **Definition 2.36** (p. 24). In the space `|K|` of a geometric simplicial complex `K` a set is
open if and only if its intersection with every simplex is open in the simplex, and the same holds
for closed sets. The points of `|K|` are those of the union of the simplices. If `K` has finitely
many simplices, then the topology is that of a subspace. -/
theorem definition_2_36 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) :
    (∀ A : Set (CellUnion (simplices K)), IsOpen A ↔
        ∀ σ : simplices K, IsOpen (CellUnion.incl σ ⁻¹' A)) ∧
      (∀ A : Set (CellUnion (simplices K)), IsClosed A ↔
        ∀ σ : simplices K, IsClosed (CellUnion.incl σ ⁻¹' A)) ∧
      range (fun x : CellUnion (simplices K) => (x.1 : E)) = K.space ∧
      (K.faces.Finite → IsClosedEmbedding fun x : CellUnion (simplices K) => (x.1 : E)) := by
  refine ⟨fun _ => CellUnion.isOpen_iff, fun _ => CellUnion.isClosed_iff, ?_, fun h => ?_⟩
  · exact Subtype.range_coe.trans (sUnion_simplices K)
  · refine CellUnion.isClosedEmbedding_coe (h.image fun s : Finset E => convexHull ℝ (s : Set E)) ?_
    rintro _ ⟨s, -, rfl⟩
    exact s.finite_toSet.isClosed_convexHull ℝ

/-- **Example 2.35** (p. 24), with the remarks after Definition 2.36. There is a geometric
simplicial complex `K` in `ℝ` with the vertices `0` and `1 / n` and the edges
`[1 / (n + 1), 1 / n]`, where `n ≥ 1`. The union of its simplices is the unit interval, which is
connected as a subspace of `ℝ`. In the space `|K|` the set `{0}` is open, and `|K|` is not
connected. -/
theorem example_2_35 : ∃ K : Geometry.SimplicialComplex ℝ ℝ,
    (∀ s, s ∈ K.faces ↔ s = {0} ∨ (∃ n : ℕ, 1 ≤ n ∧ s = {(1 / n : ℝ)}) ∨
      ∃ n : ℕ, 1 ≤ n ∧ s = {(1 / (n + 1) : ℝ), (1 / n : ℝ)}) ∧
    K.space = Icc 0 1 ∧ IsOpen {x : CellUnion (simplices K) | x.1 = 0} ∧
      ¬ PreconnectedSpace (CellUnion (simplices K)) := by
  have h0 : ∀ σ : simplices recipComplex, ∀ A : Set (CellUnion (simplices recipComplex)),
      A = {x | x.1 = 0} ∨ A = {x | x.1 = 0}ᶜ → IsOpen (CellUnion.incl σ ⁻¹' A) := by
    rintro σ A hA
    obtain ⟨s, hs, hσ⟩ := σ.2
    have hc : (∀ x ∈ σ.1, x = 0) ∨ ∀ x ∈ σ.1, x ≠ 0 := by
      rw [← hσ]
      rcases hs with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [(recip_pos n).ne'])
      · refine Or.inr fun x hx => ?_
        rw [Finset.coe_pair, convexHull_pair,
          segment_eq_Icc (recip_strictAnti n.lt_succ_self).le] at hx
        exact ((recip_pos _).trans_le hx.1).ne'
    have : CellUnion.incl σ ⁻¹' A = univ ∨ CellUnion.incl σ ⁻¹' A = ∅ := by
      rcases hA with rfl | rfl <;> rcases hc with hc | hc
      · exact Or.inl (eq_univ_of_forall fun x => hc _ x.2)
      · exact Or.inr (eq_empty_of_forall_notMem fun x => hc _ x.2)
      · exact Or.inr (eq_empty_of_forall_notMem fun x h => h (hc _ x.2))
      · exact Or.inl (eq_univ_of_forall fun x => hc _ x.2)
    rcases this with h | h <;> rw [h]
    exacts [isOpen_univ, isOpen_empty]
  have hop : IsOpen {x : CellUnion (simplices recipComplex) | x.1 = 0} :=
    CellUnion.isOpen_iff.2 fun σ => h0 σ _ (Or.inl rfl)
  refine ⟨recipComplex, fun _ => mem_recipFaces_iff, ?_, hop, fun h => ?_⟩
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      have h1 : ∀ n, recip n ≤ 1 := fun n =>
        (recip_strictAnti.antitone n.zero_le).trans (by simp [recip])
      rcases mem_hull_recipFaces hs hx with ⟨-, rfl | ⟨n, rfl⟩⟩ | ⟨n, -, h2, h3⟩
      exacts [by simp, ⟨(recip_pos n).le, h1 n⟩, ⟨(recip_pos _).le.trans h2, h3.trans (h1 n)⟩]
    · rintro ⟨hx0, hx1⟩
      rcases hx0.eq_or_lt with rfl | hx0
      · exact ⟨{0}, Or.inl rfl, by simp⟩
      · obtain ⟨n, hn⟩ : ∃ n, ⌊1 / x⌋₊ = n + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 ((one_le_div hx0).2 hx1)).ne'
        have h1 := Nat.floor_le (one_div_pos.2 hx0).le
        have h2 := Nat.lt_floor_add_one (1 / x)
        rw [hn] at h1 h2
        refine ⟨{recip (n + 1), recip n}, Or.inr (Or.inr ⟨n, rfl⟩), ?_⟩
        rw [Finset.coe_pair, convexHull_pair,
          segment_eq_Icc (recip_strictAnti n.lt_succ_self).le]
        push_cast at h1 h2
        constructor
        · simp only [recip, Nat.cast_succ]
          exact ((one_div_lt hx0 (by positivity)).1 h2).le
        · exact (le_one_div (by positivity) hx0).1 h1
  · have hcl : IsClosed {x : CellUnion (simplices recipComplex) | x.1 = 0} :=
      isOpen_compl_iff.1 (CellUnion.isOpen_iff.2 fun σ => h0 σ _ (Or.inr rfl))
    have hm : ∀ v : ℝ, {v} ∈ recipFaces → v ∈ ⋃₀ simplices recipComplex := fun v hv =>
      ⟨_, ⟨{v}, hv, rfl⟩, by simp⟩
    have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨0, hm 0 (Or.inl rfl)⟩, rfl⟩
    have : (⟨recip 0, hm _ (Or.inr (Or.inl ⟨0, rfl⟩))⟩ : CellUnion (simplices recipComplex)) ∈
        {x : CellUnion (simplices recipComplex) | x.1 = 0} := huniv ▸ mem_univ _
    exact (recip_pos 0).ne' this

/-- **Proposition 2.37** (p. 24). If `L` is a subcomplex of a geometric simplicial complex `K`, then
`|L|` is a closed subspace of `|K|`. -/
theorem proposition_2_37 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Geometry.SimplicialComplex ℝ E} (h : L ≤ K) :
    IsClosedEmbedding (CellUnion.inclusion (simplices_mono h)) :=
  isClosedEmbedding_inclusion_simplices h

/-! ### Polyhedral complexes -/

/-- The convex polytopes of p. 25: a nonempty set in `ℝ^d` is a polytope, that is, the convex hull
of finitely many points, if and only if it is bounded and the set of solutions of finitely many
linear inequalities. -/
theorem section_2_2_polytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty) :
    Convex.IsPolytope P ↔ Bornology.IsBounded P ∧ ∃ (r : ℕ)
      (l : Fin r → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin r → ℝ),
        P = {x | ∀ i, l i x ≤ c i} := by
  have hset : ∀ (r : ℕ) (l : Fin r → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin r → ℝ),
      ⋂ i, (l i).supportingHalfspace (c i) = {x | ∀ i, l i x ≤ c i} := fun r l c => by
    ext x
    simp
  have h := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope (P := P)
  rw [Convex.isCompactPolyhedron_iff_exists_halfspace] at h
  constructor
  · intro hp
    obtain ⟨-, hc, r, l, c, hl⟩ := h.2 ⟨hP, hp⟩
    exact ⟨hc.isBounded, r, l, c, hl.trans (hset r l c)⟩
  · rintro ⟨hb, r, l, c, hl⟩
    have hl' := hl.trans (hset r l c).symm
    refine (h.1 ⟨hP, Metric.isCompact_of_isClosed_isBounded ?_ hb, r, l, c, hl'⟩).2
    rw [hl']
    exact isClosed_iInter fun i => (l i).isClosed_supportingHalfspace (c i)

/-- The faces of p. 25: a subset `F` of a nonempty polytope `P` is a face if and only if there is an
affine function `f` with `f ≥ 0` on `P` such that `F` is the set of the points of `P` with
`f = 0`. -/
theorem section_2_2_face {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    Convex.IsFace P F ↔ ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      (∀ x ∈ P, 0 ≤ f x) ∧ F = {x ∈ P | f x = 0} := by
  constructor
  · intro h
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨AffineMap.const ℝ _ 1, fun _ _ => by simp, by simp⟩
    · obtain ⟨l, hl⟩ := h hne
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀' := hl.le hx₀
      refine ⟨AffineMap.const ℝ _ (l x₀) - l.toLinearMap.toAffineMap, fun x hx => ?_, ?_⟩
      · simpa using hx₀'.2 x hx
      · rw [hl]
        ext x
        simp only [mem_ofPred_eq, FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply,
          LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, sub_eq_zero]
        exact ⟨fun h => ⟨h.1, (h.2 x₀ hx₀'.1).antisymm (hx₀'.2 x h.1)⟩,
          fun h => ⟨h.1, fun y hy => h.2 ▸ hx₀'.2 y hy⟩⟩
  · rintro ⟨f, hf, rfl⟩ ⟨x₀, hx₀, hx₀'⟩
    refine ⟨-(LinearMap.toContinuousLinearMap f.linear), Set.ext fun x => ?_⟩
    have hfl : ∀ y, f.linear y = f y - f 0 := fun y => by
      have := f.linear_apply_vsub y 0
      simpa using this
    simp only [mem_ofPred_eq, neg_apply, neg_le_neg_iff,
      LinearMap.coe_toContinuousLinearMap', hfl, sub_le_sub_iff_right]
    refine and_congr_right fun hx => ⟨fun h y hy => h ▸ hf y hy, fun h => ?_⟩
    exact (hx₀' ▸ h x₀ hx₀).antisymm (hf x hx)

/-- **Definition 2.38** (p. 25). A set `𝒞` of nonempty convex polytopes in `ℝ^N` is a geometric
polyhedral complex if and only if every nonempty face of a member of `𝒞` belongs to `𝒞` and the
intersection of two members of `𝒞` is a face, possibly empty, of each of them. -/
theorem definition_2_38 {N : ℕ} (𝒞 : Set (Set (EuclideanSpace ℝ (Fin N))))
    (h𝒞 : ∀ P ∈ 𝒞, P.Nonempty ∧ Convex.IsPolytope P) :
    (∃ Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin N)), Γ.cells = 𝒞) ↔
      (∀ P ∈ 𝒞, ∀ F, Convex.IsFace P F → F.Nonempty → F ∈ 𝒞) ∧
        ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, Convex.IsFace P (P ∩ Q) ∧ Convex.IsFace Q (P ∩ Q) := by
  constructor
  · rintro ⟨Γ, rfl⟩
    exact ⟨fun P hP F => Γ.mem_of_isFace hP, fun P hP Q hQ =>
      ⟨Γ.isFace_inter hP hQ, inter_comm Q P ▸ Γ.isFace_inter hQ hP⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨𝒞, fun hP => (h𝒞 _ hP).1, fun hP => (h𝒞 _ hP).2, fun hP => h1 _ hP _,
      fun hP hQ => (h2 _ hP _ hQ).1⟩, rfl⟩

/-- **Definition 2.39** (pp. 25–26). A `PolyhedralComplex X` presents the space `X` as the result of
the gluing procedure of p. 25. The skeleta `K.skeletonLT n`, the unions of the cells of dimension
less than `n`, start with the empty set and exhaust `X`, and a set is closed if and only if its
intersections with the skeleta are closed. The passage from `K.skeletonLT n` to
`K.skeletonLT (n + 1)` attaches the polytopes of dimension `n`: the characteristic map of a cell `c`
of dimension `n` is a homeomorphism of the polytope onto the closed cell and sends exactly the
relative boundary of the polytope to `K.skeletonLT n`, the new points are those of the open cells of
dimension `n`, a subset of the new skeleton is closed if and only if its intersection with the old
one and its preimages in the polytopes are closed, and every nonempty face of the polytope of `c` is
identified with the polytope of a cell by a homeomorphism that preserves faces. -/
theorem definition_2_39 {X : Type*} [TopologicalSpace X] (K : PolyhedralComplex X) :
    K.skeletonLT 0 = ∅ ∧ ⋃ n, K.skeletonLT n = univ ∧
      (∀ A, IsClosed A ↔ ∀ n, IsClosed (A ∩ K.skeletonLT n)) ∧
      ∀ n, (∀ c, K.dim c = n → IsClosedEmbedding (K.map c) ∧
          K.map c ⁻¹' K.skeletonLT n = {y | y.1 ∉ intrinsicInterior ℝ (K.polytope c)}) ∧
        (∀ x, x ∈ K.skeletonLT (n + 1) ↔
          x ∈ K.skeletonLT n ∨ ∃ c, K.dim c = n ∧ x ∈ K.openCell c) ∧
        (∀ A ⊆ K.skeletonLT (n + 1), IsClosed A ↔
          IsClosed (A ∩ K.skeletonLT n) ∧ ∀ c, K.dim c = n → IsClosed (K.map c ⁻¹' A)) ∧
        ∀ c, K.dim c = n → ∀ F, Convex.IsFace (K.polytope c) F → F.Nonempty →
          ∃ (d : K.Cell) (h : K.polytope d ≃ₜ F), K.dim d = Convex.affineDim F ∧
            (∀ G ⊆ K.polytope d, Convex.IsFace (K.polytope d) G ↔
              Convex.IsFace (K.polytope c) ((fun y => (h y).1) '' (Subtype.val ⁻¹' G))) ∧
            ∀ (y : K.polytope d) (hy : (h y).1 ∈ K.polytope c), K.map d y = K.map c ⟨(h y).1, hy⟩ :=
  ⟨by simp [PolyhedralComplex.skeletonLT, PolyhedralComplex.carrier], K.iUnion_skeletonLT,
    fun _ => PolyhedralComplex.isClosed_iff_skeletonLT, fun n =>
      ⟨fun c hc => ⟨PolyhedralComplex.isClosedEmbedding_map c,
        PolyhedralComplex.preimage_skeletonLT hc⟩,
        fun _ => PolyhedralComplex.mem_skeletonLT_succ_iff,
        fun _ hA => PolyhedralComplex.isClosed_iff_of_subset_skeletonLT_succ hA,
        fun c _ F hF hne => by
          obtain ⟨d, h, h1, h2, h3⟩ := K.exists_face c F hF hne
          exact ⟨d, h, h2, h1, h3⟩⟩⟩

/-- Addition to **Definition 2.39**: a geometric polyhedral complex `Γ` in `ℝ^N`, with the weak
topology on the union of its polytopes, is a polyhedral complex. Its closed cells are the polytopes
of `Γ`. -/
theorem definition_2_39_geometric {N : ℕ}
    (Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin N))) :
    ∃ (K : PolyhedralComplex.{0, 0} Γ.Space) (e : K.Cell ≃ Γ.cells),
      ∀ c, Subtype.val '' K.closedCell c = (e c).1 := by
  refine ⟨Γ.toPolyhedralComplex, Equiv.refl _, fun c => ?_⟩
  change Subtype.val '' range (CellUnion.incl c) = c.1
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact y.2
  · exact fun hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- **Definition 2.40** (p. 26). Let `X` be a polyhedral complex and let `S` be a set of vertices.
The induced subcomplex `X[S]` is a polyhedral complex on a closed subset of `X`, and its cells are
the cells of `X` whose set of vertices is a subset of `S`. -/
theorem definition_2_40 {X : Type*} [TopologicalSpace X] (K : PolyhedralComplex X) (S : Set X) :
    IsClosed (K.carrier (K.inducedCells S)) ∧
      ∃ e : (K.induced S).Cell ≃ {c : K.Cell // K.vertexSet c ⊆ S},
        ∀ c, Subtype.val '' (K.induced S).closedCell c = K.closedCell (e c).1 := by
  refine ⟨PolyhedralComplex.isClosed_carrier _, Equiv.refl _, fun c => ?_⟩
  change Subtype.val '' range _ = _
  rw [← range_comp]
  rfl

/-- **Definition 2.42** (p. 27). A polyhedral complex is cubical if its cells are cubes, that is,
images of the cubes `[0, 1]^n` under injective affine maps. -/
theorem definition_2_42 {X : Type*} [TopologicalSpace X] (K : PolyhedralComplex X) :
    K.IsCubical ↔ ∀ c, ∃ (n : ℕ) (f : (Fin n → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (K.ambientDim c))),
      Function.Injective f ∧ f '' Icc 0 1 = K.polytope c :=
  Iff.rfl

/-- **Definition 2.43** (p. 28). A polyhedral complex is prodsimplicial if its cells are direct
products of simplices. The cells of such a complex are the images of products of standard simplices
under affine maps that are injective on the product. Complexes whose cells are simplices and
cubical complexes are prodsimplicial. -/
theorem definition_2_43 {X : Type*} [TopologicalSpace X] (K : PolyhedralComplex X) :
    (K.IsProdsimplicial ↔ ∀ c, ∃ (k : ℕ) (n : Fin k → ℕ)
      (f : (∀ i, Fin (n i + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (K.ambientDim c))),
        InjOn f {x | ∀ i, (∀ j, 0 ≤ x i j) ∧ ∑ j, x i j = 1} ∧
          f '' {x | ∀ i, (∀ j, 0 ≤ x i j) ∧ ∑ j, x i j = 1} = K.polytope c) ∧
      ((∀ c, IsGeometricSimplex (K.polytope c)) → K.IsProdsimplicial) ∧
      (K.IsCubical → K.IsProdsimplicial) :=
  ⟨Iff.rfl, fun h c => (h c).isProductOfSimplices, fun h c => (h c).isProductOfSimplices⟩

end CombinatorialAlgebraicTopology
