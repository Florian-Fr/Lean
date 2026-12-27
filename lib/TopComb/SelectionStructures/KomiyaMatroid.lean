module

public import TopComb.SelectionStructures.Komiya
public import TopComb.SelectionStructures.Matroid

/-!
# Komiya's theorem for matroids

* `exists_isBase_mem_convexHull` (D. McGinnis): let `M` be a matroid of rank `d + 1` on the finite
  set `W`, let `P` be a polytope of dimension at most `d`, and let `A w τ` be closed sets, for
  `w ∈ W` and the nonempty faces `τ` of `P`, such that for every `W'` whose complement has rank at
  most `d`, every face `σ` of `P` is covered by the sets `A w τ` with `w ∈ W'` and `τ ⊆ σ`. For
  given points `y w τ ∈ τ` and `p ∈ P` there are a basis `B` of `M` and faces `τ w` such that `p`
  lies in the convex hull of the points `y w (τ w)`, `w ∈ B`, and the sets `A w (τ w)`, `w ∈ B`,
  have a common point.

It is Komiya's theorem for the selection structure of the matroid (Theorem 11 of P. Soberón, *KKM
theorems and discrete geometry beyond matroids*, arXiv:2606.16832).
-/

@[expose] public section

open Set TopComb.Polytope

namespace TopComb.SelectionStructures

variable {W : Type*}

/-- A facet of the `d`-skeleton of the complex of independent sets of a matroid of rank `d + 1` is a
basis of the matroid. -/
theorem isBase_of_maximal_mem_skeleton [Finite W] {M : Matroid W} {d : ℕ}
    (hM : M.eRank = ((d + 1 : ℕ) : ℕ∞)) {B : Finset W}
    (hB : Maximal (· ∈ ((matroidComplex M).skeleton d).faces) B) : M.IsBase (B : Set W) := by
  classical
  have hBK := PreAbstractSimplicialComplex.mem_skeleton.1 hB.1
  have hBM := mem_matroidComplex.1 hBK.1
  obtain ⟨J, hJ, hBJ⟩ := hBM.2.exists_isBase_superset
  have hJf : (J.toFinite.toFinset : Set W) = J := by simp
  have hcard : J.toFinite.toFinset.card = d + 1 := by
    have h := hJ.encard_eq_eRank
    rw [hM, ← hJf, encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hBJ' : B ⊆ J.toFinite.toFinset := fun w hw => by simpa using hBJ hw
  have hJK : J.toFinite.toFinset ∈ (matroidComplex M).skeleton d :=
    PreAbstractSimplicialComplex.mem_skeleton.2 ⟨mem_matroidComplex.2
      ⟨hBM.1.mono hBJ', by rw [hJf]; exact hJ.indep⟩, hcard.le⟩
  have h : B = J.toFinite.toFinset := hBJ'.antisymm (hB.2 hJK hBJ')
  rw [h, hJf]
  exact hJ

variable [Fintype W] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Set E}

/-- **Komiya's theorem for matroids** (D. McGinnis; Theorem 11 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832). Let `M` be a matroid of rank `d + 1` on `W`,
let `P` be a polytope of dimension at most `d`, let `y w τ ∈ τ` and let `A w τ` be closed sets, for
`w ∈ W` and the nonempty faces `τ` of `P`, such that `σ ⊆ ⋃ A w τ`, the union over `w ∈ W'` and
`τ ⊆ σ`, for every face `σ` and every `W'` whose complement has rank at most `d`. Then for every
`p ∈ P` there are a basis `B` of `M` and faces `τ w` of `P` such that `p` lies in the convex hull of
the points `y w (τ w)`, `w ∈ B`, and the sets `A w (τ w)`, `w ∈ B`, have a common point in `P`. -/
theorem exists_isBase_mem_convexHull (M : Matroid W) {d : ℕ}
    (hM : M.eRank = ((d + 1 : ℕ) : ℕ∞)) (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P ≤ d)
    {y : W → NonemptyFace P → E} (hy : ∀ w τ, y w τ ∈ τ.1) {A : W → NonemptyFace P → Set E}
    (hA : ∀ w τ, IsClosed (A w τ))
    (hcov : ∀ W' : Set W, M.eRk W'ᶜ ≤ d → ∀ σ : NonemptyFace P,
      σ.1 ⊆ ⋃ (τ : NonemptyFace P) (_ : τ.1 ⊆ σ.1), ⋃ w ∈ W', A w τ)
    {p : E} (hp : p ∈ P) :
    ∃ B : Finset W, M.IsBase (B : Set W) ∧ ∃ τ : W → NonemptyFace P,
      p ∈ convexHull ℝ ((fun w => y w (τ w)) '' (B : Set W)) ∧
      ∃ x ∈ P, ∀ w ∈ B, x ∈ A w (τ w) := by
  classical
  obtain ⟨B, hB, τ, h⟩ := (isSelectionStructure_matroidComplex M hM.ge).exists_facet_mem_convexHull
    hP hdim hy ⟨hA, fun W' hW' σ => by
      have h1 : M.eRk (W' : Set W)ᶜ ≤ d := by
        rw [mem_ofPred_eq, not_le, Finset.coe_compl] at hW'
        exact Order.le_of_lt_add_one (by exact_mod_cast hW')
      simpa using hcov W' h1 σ⟩ hp
  exact ⟨B, isBase_of_maximal_mem_skeleton hM hB, τ, h⟩

end TopComb.SelectionStructures
