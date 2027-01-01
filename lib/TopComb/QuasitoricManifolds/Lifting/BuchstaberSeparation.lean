module

public import TopComb.QuasitoricManifolds.BuchstaberNumbers
public import TopComb.QuasitoricManifolds.Lifting.SeparatingSphere
public import TopComb.QuasitoricManifolds.SimplePolytopes

/-!
# Polytopal spheres with different Buchstaber numbers

There is a polytopal sphere whose Buchstaber number is smaller than its real Buchstaber number.
The dual simple polytope has a characteristic function over `𝔽₂`, but no integral characteristic
function, so it supports a small cover but no quasitoric manifold.

## Main results

* `TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt`: Theorem 1.1 of
  arXiv:2610.07631.
* `TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int`: the first sentence of
  Corollary 1.2 of arXiv:2610.07631, in terms of characteristic functions.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Convex TopComb.Polytopes PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- **Theorem 1.1 of arXiv:2610.07631.** There is a polytopal sphere `K`, of some dimension `n` and
with the vertex set `[m]`, that has a characteristic function over `𝔽₂`, but none over `𝔽₃`, and
none over `ℤ`. Its Buchstaber number is smaller than its real Buchstaber number, and the latter is
`m - (n + 1)`. In the definition of `buchstaberNumber` the subtori are encoded by integer
matrices. -/
theorem exists_isPolytopal_buchstaberNumber_lt :
    ∃ (m n : ℕ) (K : PreAbstractSimplicialComplex (Fin m)),
      (IsPolytopal K ∧ K.IsPure n ∧ K.IsCombinatorialSphere n ∧ ∀ v, {v} ∈ K) ∧
        (∃ Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 2), IsCharacteristic K Λ) ∧
        (¬ ∃ Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 3), IsCharacteristic K Λ) ∧
        (¬ ∃ Λ : Matrix (Fin (n + 1)) (Fin m) ℤ, IsCharacteristic K Λ) ∧
        buchstaberNumber K < realBuchstaberNumber K ∧ realBuchstaberNumber K = m - (n + 1) := by
  obtain ⟨m, n, K, hK, h₂, h₃, h₀⟩ := exists_isPolytopal_isCharacteristic_two_not_three
  obtain ⟨v⟩ : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h₀ ⟨0, fun σ hσ => (((K.isRelLowerSet_faces hσ).1.exists_mem).elim
      fun v _ => h.elim v)⟩
  have h := buchstaberNumber_lt_realBuchstaberNumber hK.2.1 ⟨_, hK.2.2.2 v⟩ h₂ h₀
  rw [Fintype.card_fin] at h
  exact ⟨m, n, K, hK, h₂, h₃, h₀, h⟩

/-- **The first sentence of Corollary 1.2 of arXiv:2610.07631.** There is a simple polytope `Q` that
has a characteristic function over `𝔽₂`, but no integral characteristic function.

By the correspondence of M. W. Davis and T. Januszkiewicz, which is not proved here, the small
covers over `Q` are the spaces `smallCover (facetComplex Q) Λ` for the characteristic functions `Λ`
over `𝔽₂`, and the quasitoric manifolds over `Q` are the spaces `quasitoricSpace (facetComplex Q) Λ`
for the integral characteristic functions `Λ`. So `Q` supports a small cover but no quasitoric
manifold. The small cover is a manifold by `nonempty_chartedSpace_smallCover_facetComplex`. -/
theorem exists_isSimple_isCharacteristic_two_not_int :
    ∃ (d : ℕ) (Q : Set (EuclideanSpace ℝ (Fin d))),
      IsPolytope Q ∧ affineDim Q = d ∧ IsSimple Q ∧
        (∃ Λ : Matrix (Fin d) {F // IsFacet Q F} (ZMod 2), IsCharacteristic (facetComplex Q) Λ) ∧
        ¬ ∃ Λ : Matrix (Fin d) {F // IsFacet Q F} ℤ, IsCharacteristic (facetComplex Q) Λ := by
  obtain ⟨m, n, K, ⟨hP, hK, -, hv⟩, h₂, -, h₀⟩ := exists_isPolytopal_isCharacteristic_two_not_three
  obtain ⟨v⟩ : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h₀ ⟨0, fun σ hσ => (((K.isRelLowerSet_faces hσ).1.exists_mem).elim
      fun v _ => h.elim v)⟩
  obtain ⟨Q, hQ, hd, hs, g, hg⟩ := exists_equiv_mem_iff_map_mem_facetComplex hP hK ⟨_, hv v⟩ hv
  exact ⟨n + 1, Q, hQ, hd, hs, (exists_isCharacteristic_iff_of_equiv g hg).mp h₂,
    fun h => h₀ ((exists_isCharacteristic_iff_of_equiv g hg).mpr h)⟩

end TopComb.QuasitoricManifolds
