module

public import TopComb.BierSpheres.PolytopalSpheres
public import TopComb.FaceNumbers.Cyclic
public import TopComb.Polytope.BoundaryBridge

/-!
# The boundary complex of a cyclic polytope as an abstract simplicial complex

The boundary complex of the cyclic polytope of dimension `D` with the vertices
`(t v, (t v)², …, (t v)^D)` for `v < m` is a simplicial complex on `Fin m`. It is polytopal, pure of
dimension `D - 1`, and contains all vertices. If the positions of a set of vertices have alternating
parity, and the complement has `D` elements, then the complement is a facet; this is a case of
Gale's evenness criterion.

## Main results

* `TopComb.Polytope.cyclicBoundary D t`: the complex.
* `TopComb.Polytope.isPolytopal_cyclicBoundary`, `TopComb.Polytope.isPure_cyclicBoundary`,
  `TopComb.Polytope.singleton_mem_cyclicBoundary`: the properties.
* `TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating`: complements of sets with alternating
  parity are facets; Lemma 3.1 of arXiv:2610.07631.
* `TopComb.isCombinatorialSphere_of_isPolytopal`: polytopal pure complexes are combinatorial
  spheres.

## References

* G. M. Ziegler, *Lectures on polytopes*, Theorem 0.7.
* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-- A polytopal complex of dimension `n`, all elements of the vertex type of which are vertices, is
isomorphic to the boundary complex of a simplicial polytope of dimension `n + 1`. -/
theorem exists_map_eq_boundaryComplex_of_isPolytopal {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (h : IsPolytopal K) {n : ℕ} (hK : K.IsPure n)
    (hne : ∃ σ, σ ∈ K) (hv : ∀ v, {v} ∈ K) :
    ∃ (N : ℕ) (P : Set (EuclideanSpace ℝ (Fin N))) (f : V → EuclideanSpace ℝ (Fin N)),
      Convex.IsPolytope P ∧ Polytope.IsSimplicial P ∧ Module.finrank ℝ (vectorSpan ℝ P) = n + 1 ∧
        Function.Injective f ∧ K.map f = Polytope.boundaryComplex P := by
  classical
  obtain ⟨N, P, hP, hs, f, hf, hKP⟩ := h
  have hf' : Function.Injective f := fun v w he => hf (hv v) (hv w) he
  refine ⟨N, P, f, hP, hs, ?_, hf', ?_⟩
  swap
  · convert hKP
  obtain ⟨σ, hσ⟩ := hne
  have hmem : σ.image f ∈ Polytope.boundaryComplex P := hKP ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩
  have hd : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P) := by
    by_contra hcon
    have h₀ : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨⟨x, hx⟩, -, G, hG, hGP, hsub⟩ := hmem
    refine hGP (Set.Subset.antisymm hG.subset fun y hy => ?_)
    have : y - x ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hy (hG.subset (hsub hx))
    rw [h₀, Submodule.mem_bot, sub_eq_zero] at this
    exact this ▸ hsub hx
  have hsphere := Polytope.isCombinatorialSphere_boundaryComplex hP hs hd rfl
  rw [← hKP, isCombinatorialSphere_map_iff hf'] at hsphere
  have hpure := (isClosedWeakPseudomanifold_iff.mp hsphere.isClosedWeakPseudomanifold).1.isPure
  obtain ⟨τ, hτ, -, hc⟩ := hpure.exists_coface hσ
  obtain ⟨ρ, hρ, -, hc'⟩ := hK.exists_coface hσ
  have h₁ := hK.card_le hτ
  have h₂ := hpure.card_le hρ
  omega

/-- A polytopal complex that is pure of dimension `n` is a combinatorial sphere of dimension `n`.
The complex is assumed to have all elements of the vertex type as vertices. -/
theorem isCombinatorialSphere_of_isPolytopal {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (h : IsPolytopal K) {n : ℕ} (hK : K.IsPure n)
    (hne : ∃ σ, σ ∈ K) (hv : ∀ v, {v} ∈ K) : K.IsCombinatorialSphere n := by
  classical
  obtain ⟨N, P, f, hP, hs, hd, hf, hKP⟩ :=
    exists_map_eq_boundaryComplex_of_isPolytopal h hK hne hv
  rw [← isCombinatorialSphere_map_iff hf, hKP]
  exact Polytope.isCombinatorialSphere_boundaryComplex hP hs (Nat.succ_pos n) hd

namespace Polytope

variable {N D : ℕ} {t : Fin (N + 1) → ℝ}

/-- The boundary complex of the cyclic polytope of dimension `D` with the parameters `t`, as a
simplicial complex on the set of the numbers of the vertices. -/
noncomputable def cyclicBoundary (D : ℕ) (t : Fin (N + 1) → ℝ) :
    PreAbstractSimplicialComplex (Fin (N + 1)) where
  faces := (boundaryCx (cyclicPts D t)).faces
  isRelLowerSet_faces := fun σ hσ => ⟨(boundaryCx (cyclicPts D t)).nonempty_of_mem σ hσ,
    fun τ hτ hne => (boundaryCx (cyclicPts D t)).down_closed σ hσ τ hτ hne⟩

theorem mem_cyclicBoundary {σ : Finset (Fin (N + 1))} :
    σ ∈ cyclicBoundary D t ↔ σ ∈ (boundaryCx (cyclicPts D t)).faces := Iff.rfl

/-- All parameters give vertices. -/
theorem singleton_mem_cyclicBoundary (ht : StrictMono t) (h₂ : 2 ≤ D) (hD : D ≤ N)
    (v : Fin (N + 1)) : {v} ∈ cyclicBoundary D t :=
  (FaceNumbers.isNeighborly_cyclicPts_of_two_mul_le ht hD (m := 1) h₂ {v} (singleton_nonempty v)
    (by simp)).mem_boundaryCx (singleton_nonempty v)

/-- The vertices realize the complex as the boundary complex of the cyclic polytope. -/
theorem map_cyclicBoundary (ht : StrictMono t) (h₂ : 2 ≤ D) (hD : D ≤ N) :
    (cyclicBoundary D t).map (cyclicPts D t) = boundaryComplex (hull (cyclicPts D t)) := by
  refine PreAbstractSimplicialComplex.ext ?_
  refine (faces_map _).trans ?_
  have := (bijOn_image_boundaryCx (FaceNumbers.injective_cyclicPts ht (by omega)) (fun v => by
    rw [FaceNumbers.extremePoints_hull_cyclicPts ht h₂ hD]
    exact Set.mem_range_self v) (interior_hull_cyclicPts_nonempty ht.injective hD)).image_eq
  convert this
  rfl

/-- **The boundary complex of a cyclic polytope is polytopal.** -/
theorem isPolytopal_cyclicBoundary (ht : StrictMono t) (h₂ : 2 ≤ D) (hD : D ≤ N) :
    IsPolytopal (cyclicBoundary D t) := by
  refine ⟨D, hull (cyclicPts D t), FaceNumbers.isPolytope_hull _,
    FaceNumbers.isSimplicial_hull_cyclicPts ht, cyclicPts D t,
    (FaceNumbers.injective_cyclicPts ht (by omega)).injOn, ?_⟩
  convert map_cyclicBoundary ht h₂ hD

/-- The boundary complex of a cyclic polytope of dimension `D` is pure of dimension `D - 1`. -/
theorem isPure_cyclicBoundary (ht : StrictMono t) (h₂ : 2 ≤ D) (hD : D ≤ N) :
    (cyclicBoundary D t).IsPure (D - 1) := by
  classical
  rw [← isPure_map_iff _ (FaceNumbers.injective_cyclicPts ht (by omega : 1 ≤ D)),
    map_cyclicBoundary ht h₂ hD]
  exact (isClosedWeakPseudomanifold_iff.mp (isCombinatorialSphere_boundaryComplex
    (FaceNumbers.isPolytope_hull _) (FaceNumbers.isSimplicial_hull_cyclicPts ht) (by omega)
    (FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hD)).isClosedWeakPseudomanifold).1.isPure

/-- If consecutive elements of `σ` have different parity, then between two elements of `σ` there is
an even number of elements of the complement. -/
theorem even_card_filter_compl_of_alternating {m c : ℕ} {σ : Finset (Fin m)} (hσ : σ.card = c)
    (h : ∀ (k : ℕ) (hk : k + 1 < c), (σ.orderEmbOfFin hσ ⟨k, by omega⟩).val % 2 ≠
      (σ.orderEmbOfFin hσ ⟨k + 1, hk⟩).val % 2) {i j : Fin m} (hi : i ∈ σ) (hj : j ∈ σ)
    (hij : i < j) : Even (σᶜ.filter fun k => i < k ∧ k < j).card := by
  let e := σ.orderEmbOfFin hσ
  have hrange : ∀ x ∈ σ, ∃ a, e a = x := fun x hx => by
    have : x ∈ Set.range e := by
      rw [range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨a, rfl⟩ := hrange i hi
  obtain ⟨b, rfl⟩ := hrange j hj
  have hab : a < b := e.lt_iff_lt.mp hij
  -- the parity of the element number `k` plus `k` is constant
  have hpar : ∀ (k : ℕ) (hk : k < c), ((e ⟨k, hk⟩).val + k) % 2 = ((e ⟨0, by omega⟩).val) % 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h₁ := h k hk
      have h₂ := ih (by omega)
      change (e _).val % 2 ≠ (e _).val % 2 at h₁
      omega
  have h₁ : (σᶜ.filter fun k => e a < k ∧ k < e b) =
      Ioo (e a) (e b) \ (Ioo a b).map e.toEmbedding := by
    ext x
    simp only [mem_filter, mem_compl, mem_sdiff, mem_Ioo, mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨hx', fun ⟨c, _, hc⟩ => hx (hc ▸ orderEmbOfFin_mem _ hσ c)⟩
    · rintro ⟨hx', hx⟩
      refine ⟨fun hxσ => hx ?_, hx'⟩
      obtain ⟨c, rfl⟩ := hrange x hxσ
      exact ⟨c, ⟨e.lt_iff_lt.mp hx'.1, e.lt_iff_lt.mp hx'.2⟩, rfl⟩
  have h₂ : (Ioo a b).map e.toEmbedding ⊆ Ioo (e a) (e b) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
    rw [mem_Ioo] at hc
    exact mem_Ioo.mpr ⟨e.lt_iff_lt.mpr hc.1, e.lt_iff_lt.mpr hc.2⟩
  rw [h₁, card_sdiff_of_subset h₂, card_map, Fin.card_Ioo, Fin.card_Ioo]
  have h₃ := hpar a a.isLt
  have h₄ := hpar b b.isLt
  have h₅ := card_le_card h₂
  rw [card_map, Fin.card_Ioo, Fin.card_Ioo] at h₅
  have h₆ : (e a).val < (e b).val := hij
  have h₇ : a.val < b.val := hab
  rw [Nat.even_iff]
  simp only [Fin.eta] at h₃ h₄
  omega

/-- **Complements of alternating sets are facets**, Lemma 3.1 of arXiv:2610.07631. Let `σ` be a set
of vertices of the cyclic polytope of dimension `D` whose complement has `D` elements. If
consecutive elements of `σ` have different parity, then the complement is a facet. In the article
`σ` has four elements. -/
theorem compl_mem_cyclicBoundary_of_alternating (ht : StrictMono t) (h₁ : 1 ≤ D) (hD : D ≤ N)
    {c : ℕ} {σ : Finset (Fin (N + 1))} (hσ : σ.card = c) (hσ' : σᶜ.card = D)
    (h : ∀ (k : ℕ) (hk : k + 1 < c), (σ.orderEmbOfFin hσ ⟨k, by omega⟩).val % 2 ≠
      (σ.orderEmbOfFin hσ ⟨k + 1, hk⟩).val % 2) : σᶜ ∈ cyclicBoundary D t :=
  (gale_evenness ht h₁ hD hσ').mpr fun i j hi hj hij =>
    even_card_filter_compl_of_alternating hσ h (by simpa using hi) (by simpa using hj) hij

end Polytope

end TopComb
