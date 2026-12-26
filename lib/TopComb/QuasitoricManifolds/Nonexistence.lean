module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.QuasitoricManifolds.DavisJanuszkiewicz

/-!
# Complexes without characteristic functions

If any two vertices of `K` are joined by an edge, the vectors of a characteristic function over `𝔽₂`
are distinct and nonzero. Therefore `K` has less than `2^d` vertices. Characteristic functions over
`ℤ` have reductions modulo two, thus the same bound holds for them.

* `card_lt_two_pow_of_isCharacteristic`: the bound over `𝔽₂`, and
  `card_lt_two_pow_of_isCharacteristic_int`: the bound over `ℤ`.
* `not_isCharacteristic_cyclicPts`: **the boundary of the cyclic polytope of dimension `D ≥ 4` with
  at least `2^D` vertices has no characteristic function**, over `𝔽₂` and over `ℤ`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Set TopComb.FaceRing TopComb.Polytope PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- The columns of the vertices of a face are linearly independent. In particular they are distinct
and not zero. -/
theorem injOn_col_of_spansFace {S ι : Type*} [CommRing S] [Nontrivial S] {d : ℕ}
    {Λ : Matrix (Fin d) ι S} {σ : Finset ι} (h : SpansFace Λ σ) :
    InjOn Λ.col σ ∧ ∀ i ∈ σ, Λ.col i ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have key (i j : σ) : N i ⬝ᵥ Λ.col j = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← hN]
    rfl
  constructor
  · intro i hi j hj hij
    by_contra hne
    have h₁ := key ⟨i, hi⟩ ⟨i, hi⟩
    have h₂ := key ⟨i, hi⟩ ⟨j, hj⟩
    rw [ite_eq_right fun h => hne (congrArg Subtype.val h)] at h₂
    rw [ite_eq_left rfl] at h₁
    change N ⟨i, hi⟩ ⬝ᵥ Λ.col i = 1 at h₁
    change N ⟨i, hi⟩ ⬝ᵥ Λ.col j = 0 at h₂
    rw [hij, h₂] at h₁
    exact zero_ne_one h₁
  · intro i hi h₀
    have h₁ := key ⟨i, hi⟩ ⟨i, hi⟩
    rw [ite_eq_left rfl] at h₁
    change N ⟨i, hi⟩ ⬝ᵥ Λ.col i = 1 at h₁
    rw [h₀, dotProduct_zero] at h₁
    exact zero_ne_one h₁

variable {ι : Type*} [Fintype ι] {d : ℕ} {K : PreAbstractSimplicialComplex ι}

/-- **A bound for the number of vertices** (M. W. Davis and T. Januszkiewicz, 1991). If all nonempty
sets with at most two elements are faces of `K`, and `K` has a characteristic function with values
in `𝔽₂^d`, then `K` has less than `2^d` vertices. -/
theorem card_lt_two_pow_of_isCharacteristic
    (hK : ∀ σ : Finset ι, σ.Nonempty → σ.card ≤ 2 → σ ∈ K)
    {Λ : Matrix (Fin d) ι (ZMod 2)} (hΛ : IsCharacteristic K Λ) : Fintype.card ι < 2 ^ d := by
  classical
  have h₁ : Function.Injective Λ.col := fun i j hij =>
    (injOn_col_of_spansFace (hΛ {i, j} (hK _ (Finset.insert_nonempty _ _)
      Finset.card_le_two))).1 (by simp) (by simp) hij
  have h₂ (i : ι) : Λ.col i ≠ 0 :=
    (injOn_col_of_spansFace (hΛ {i} (hK _ (Finset.singleton_nonempty _)
      (by simp)))).2 i (Finset.mem_singleton_self i)
  have h₃ := Fintype.card_lt_of_injective_of_notMem Λ.col h₁ (b := 0)
    fun ⟨i, hi⟩ => h₂ i hi
  simpa using h₃

/-- The bound for characteristic functions with values in `ℤ^d`. -/
theorem card_lt_two_pow_of_isCharacteristic_int
    (hK : ∀ σ : Finset ι, σ.Nonempty → σ.card ≤ 2 → σ ∈ K)
    {Λ : Matrix (Fin d) ι ℤ} (hΛ : IsCharacteristic K Λ) : Fintype.card ι < 2 ^ d :=
  card_lt_two_pow_of_isCharacteristic hK (hΛ.map (Int.castRingHom (ZMod 2)))

/-- **Cyclic polytopes with many vertices** (M. W. Davis and T. Januszkiewicz, 1991). For `D ≥ 4`
the boundary complex of the cyclic polytope of dimension `D` with `N + 1 ≥ 2^D` vertices has no
characteristic function over `𝔽₂` and none over `ℤ`. By the correspondence of Davis and
Januszkiewicz, which is not a part of this library, the dual simple polytope is therefore not the
orbit space of a small cover or of a quasitoric manifold. -/
theorem not_isCharacteristic_cyclicPts {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 4 ≤ D) (hN : 2 ^ D ≤ N + 1) {K : PreAbstractSimplicialComplex (Fin (N + 1))}
    (hK : ∀ σ, σ ∈ K ↔ σ ∈ (boundaryCx (cyclicPts D t)).faces) :
    (∀ Λ : Matrix (Fin D) (Fin (N + 1)) (ZMod 2), ¬ IsCharacteristic K Λ) ∧
      ∀ Λ : Matrix (Fin D) (Fin (N + 1)) ℤ, ¬ IsCharacteristic K Λ := by
  have hDN : D ≤ N := by
    have := D.lt_two_pow_self
    omega
  have h (σ : Finset (Fin (N + 1))) (hne : σ.Nonempty) (hσ : σ.card ≤ 2) : σ ∈ K :=
    (hK σ).mpr ((FaceNumbers.isNeighborly_cyclicPts_of_two_mul_le ht hDN (m := 2) hD σ hne
      hσ).mem_boundaryCx hne)
  constructor
  · intro Λ hΛ
    have := card_lt_two_pow_of_isCharacteristic h hΛ
    rw [Fintype.card_fin] at this
    omega
  · intro Λ hΛ
    have := card_lt_two_pow_of_isCharacteristic_int h hΛ
    rw [Fintype.card_fin] at this
    omega

end TopComb.QuasitoricManifolds
