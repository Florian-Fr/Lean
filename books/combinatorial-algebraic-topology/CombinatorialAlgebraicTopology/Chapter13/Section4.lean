module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TopComb.Evasive.DecomposableExamples

/-!
# Chapter 13, Section 4: other recursively defined classes of complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.4, pp. 242–243: Items 13.28–13.30.

Complexes are given by their nonempty faces, so the empty complex is `⊥`; it has dimension `-1`. The
number `dim K + 1`, which is `0` for `⊥`, is `dimAddOne K`. A pure complex is a complex that is pure
of some dimension `d`, `∃ d, K.IsPure d`; shellable complexes of dimension `d` are given by
`K.IsShellable d`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb

namespace CombinatorialAlgebraicTopology

variable {ι : Type*} {X : PreAbstractSimplicialComplex ι} {d : ℕ}

/-! ### Vertex-decomposable complexes -/

/-- **Definition 13.28** (p. 242), the recursion: `X` is vertex-decomposable if and only if it is
pure, and it is empty or has a vertex `v` such that the link of `v` and the deletion of `v` are
vertex-decomposable. The class `IsVertexDecomposable` is the least one with this property. -/
theorem definition_13_28 [DecidableEq ι] : IsVertexDecomposable X ↔ (∃ d, X.IsPure d) ∧ (X = ⊥ ∨
    ∃ v, ({v} : Finset ι) ∈ X ∧ IsVertexDecomposable (link X {v}) ∧
      IsVertexDecomposable (deletion X {v})) := isVertexDecomposable_iff

/-- The first example after **Definition 13.28** (p. 242): a single vertex is vertex-decomposable,
since its link and its deletion are empty. -/
theorem definition_13_28_vertex [DecidableEq ι] (v : ι) : link (point v) {v} = ⊥ ∧
    deletion (point v) {v} = ⊥ ∧ IsVertexDecomposable (point v) := by
  refine ⟨eq_bot_iff.2 fun σ hσ => ?_, eq_bot_iff.2 fun σ hσ => ?_, ?_⟩
  · obtain ⟨⟨w, hw⟩, hdis, hσ⟩ := mem_link_nonempty.1 hσ
    have h : w ∈ ({v} : Finset ι) := mem_point.1 hσ ▸ Finset.mem_union_left _ hw
    exact (Finset.disjoint_left.1 hdis hw h).elim
  · obtain ⟨hσ, h⟩ := mem_deletion.1 hσ
    exact (h (mem_point.1 hσ).ge).elim
  · rw [← simplex_singleton]
    exact isVertexDecomposable_simplex _

/-- The second example after **Definition 13.28** (p. 242): every simplex is vertex-decomposable. -/
theorem definition_13_28_simplex [DecidableEq ι] (V : Finset ι) :
    IsVertexDecomposable (simplex V) := isVertexDecomposable_simplex V

/-! ### Constructible complexes -/

/-- The number `dim K + 1`, the supremum of the numbers of vertices of the simplices. It is `0` for
the empty complex, which has dimension `-1`. -/
noncomputable def dimAddOne (K : PreAbstractSimplicialComplex ι) : ℕ∞ := ⨆ σ ∈ K, (σ.card : ℕ∞)

/-- The comparison of `dimAddOne` with the dimension. -/
theorem dimAddOne_eq {n : ℕ} (h : dimension X = n) :
    dimAddOne X = n + 1 := by
  refine le_antisymm (iSup₂_le fun σ hσ => ?_) ?_
  · have hle := le_dimension hσ
    rw [h] at hle
    have hle' : σ.card - 1 ≤ n := by exact_mod_cast hle
    exact_mod_cast Nat.sub_le_iff_le_add.1 hle'
  · obtain ⟨σ, hσ, hcard⟩ :=
      exists_face_card_eq_of_dimension_eq h
    refine le_trans ?_ (le_iSup₂ (f := fun (σ : Finset ι) (_ : σ ∈ X) => (σ.card : ℕ∞)) σ hσ)
    rw [hcard]
    exact_mod_cast le_rfl

/-- In `IsConstructible X n` the number `n` is `dim X + 1`. -/
theorem dimAddOne_eq_of_isConstructible {n : ℕ} (h : IsConstructible X n) : dimAddOne X = n := by
  refine le_antisymm (iSup₂_le fun σ hσ => ?_) ?_
  · obtain ⟨τ, -, hsub, hτ⟩ := h.exists_card_eq σ hσ
    exact_mod_cast hτ ▸ Finset.card_le_card hsub
  · rcases n with _ | n
    · exact_mod_cast bot_le
    · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 h.ne_bot)
      obtain ⟨τ, hτ, -, hcard⟩ := h.exists_card_eq σ hσ
      exact hcard ▸ le_iSup₂ (f := fun (σ : Finset ι) (_ : σ ∈ X) => (σ.card : ℕ∞)) τ hτ

/-- **Definition 13.29** (p. 242). The complex `X` is constructible. -/
def Constructible (X : PreAbstractSimplicialComplex ι) : Prop := ∃ n, IsConstructible X n

/-- **Definition 13.29** (p. 242): constructible complexes are pure. -/
theorem definition_13_29_pure (h : Constructible X) : ∃ d, X.IsPure d := by
  obtain ⟨_ | n, h⟩ := h
  · exact ⟨0, h.eq_bot_of_zero ▸ isPure_bot 0⟩
  · exact ⟨n, h.isPure⟩

/-- **Definition 13.29** (p. 242), the recursion: `X` is constructible if and only if it is a
simplex, which may be the empty simplex, or if `X = Y ∪ Z` for constructible complexes `Y` and `Z`
such that `Y ∩ Z` is constructible and `dim X = dim Y = dim Z = dim (Y ∩ Z) + 1`. The class
`IsConstructible` is the least one with this property. -/
theorem definition_13_29 : Constructible X ↔ (∃ V : Finset ι, X = simplex V) ∨
    ∃ Y Z : PreAbstractSimplicialComplex ι, Constructible Y ∧ Constructible Z ∧ X = Y ⊔ Z ∧
      Constructible (Y ⊓ Z) ∧ dimAddOne X = dimAddOne Y ∧ dimAddOne Y = dimAddOne Z ∧
      dimAddOne Z = dimAddOne (Y ⊓ Z) + 1 := by
  constructor
  · rintro ⟨n, h⟩
    cases h with
    | simplex V => exact Or.inl ⟨V, rfl⟩
    | @sup Y Z n hY hZ hYZ =>
      refine Or.inr ⟨Y, Z, ⟨_, hY⟩, ⟨_, hZ⟩, rfl, ⟨_, hYZ⟩, ?_, ?_, ?_⟩
      · rw [dimAddOne_eq_of_isConstructible (hY.sup hZ hYZ), dimAddOne_eq_of_isConstructible hY]
      · rw [dimAddOne_eq_of_isConstructible hY, dimAddOne_eq_of_isConstructible hZ]
      · rw [dimAddOne_eq_of_isConstructible hZ, dimAddOne_eq_of_isConstructible hYZ,
          Nat.cast_succ]
  · rintro (⟨V, rfl⟩ | ⟨Y, Z, ⟨a, hY⟩, ⟨b, hZ⟩, rfl, ⟨c, hYZ⟩, -, h₁, h₂⟩)
    · exact ⟨_, .simplex V⟩
    · rw [dimAddOne_eq_of_isConstructible hY, dimAddOne_eq_of_isConstructible hZ] at h₁
      rw [dimAddOne_eq_of_isConstructible hZ, dimAddOne_eq_of_isConstructible hYZ] at h₂
      obtain rfl : a = b := by exact_mod_cast h₁
      obtain rfl : a = c + 1 := by exact_mod_cast h₂
      exact ⟨_, .sup hY hZ hYZ⟩

/-! ### The implications -/

/-- **Proposition 13.30** (p. 243), the implication "vertex-decomposable implies shellable". -/
theorem proposition_13_30_shellable (hd : X.IsPure d) (h : IsVertexDecomposable X) :
    X.IsShellable d := h.isShellable hd

/-- **Proposition 13.30** (p. 243), the implication "shellable implies constructible". -/
theorem proposition_13_30_constructible (h : X.IsShellable d) : Constructible X := by
  by_cases hX : X = ⊥
  · exact ⟨0, hX ▸ .bot⟩
  · exact ⟨_, IsShellable.isConstructible h hX⟩

/-- **Proposition 13.30** (p. 243), the relation of the first two classes: neither of them contains
the other. Two triangles with a common vertex form a pure nonevasive complex that is neither
vertex-decomposable nor shellable, and two points form a vertex-decomposable complex that is not
nonevasive. -/
theorem proposition_13_30_nonevasive :
    (∃ X : PreAbstractSimplicialComplex (Fin 5), X.IsPure 2 ∧ IsNonevasive X ∧
      ¬ IsVertexDecomposable X ∧ ¬ X.IsShellable 2) ∧
    ∃ X : PreAbstractSimplicialComplex (Fin 2), IsVertexDecomposable X ∧ ¬ IsNonevasive X :=
  ⟨⟨twoTriangles, isPure_twoTriangles, isNonevasive_twoTriangles,
    not_isVertexDecomposable_twoTriangles, not_isShellable_twoTriangles 2⟩,
    _, isVertexDecomposable_twoPoints, not_isNonevasive_twoPoints⟩

/-- **Proposition 13.30** (p. 243), the second implication is strict: a complex with six vertices
and ten triangles is shellable but not vertex-decomposable. -/
theorem proposition_13_30_strict_shellable :
    ∃ X : PreAbstractSimplicialComplex (Fin 6), X.IsShellable 2 ∧ ¬ IsVertexDecomposable X :=
  ⟨_, isShellable_tenTriangles, not_isVertexDecomposable_tenTriangles⟩

/-- **Proposition 13.30** (p. 243), the third implication is strict: a complex with ten vertices and
twenty-one triangles is constructible but not shellable. -/
theorem proposition_13_30_strict_constructible :
    ∃ X : PreAbstractSimplicialComplex (Fin 10), Constructible X ∧ ∀ d, ¬ X.IsShellable d :=
  ⟨_, ⟨3, isConstructible_gluedTriangles⟩, not_isShellable_gluedTriangles⟩

end CombinatorialAlgebraicTopology
