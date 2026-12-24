module

public import CombinatorialAlgebraicTopology.Chapter20.Section4
public import TopComb.HomPlus.ArcDifferential

/-!
# Chapter 20, Section 6: the signs and the second tableau with integer coefficients

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 20.6.2 and 20.6.3, pp. 370–373.

**Notation.** As in Section 20.3, the vertex `i` of `C_m` or `K_n` is the element with the value
`i - 1` of `Fin m` or `Fin n`, and `ω` is the vertex `n` of `K_n`. In particular the edge `(1, m)`
of `C_m` is `(0, 0 - 1)`, and `[w - 1]` is the set of the elements `u < w`. The simplices of
`Hom₊(C_m, K_n)` are oriented by the lexicographic order. The class `[σ_V^S]` in `E₁^{p,t(n-2)}`,
for `|S| = p + 1` and `|V| = t`, is `arcCochainClass`; two classes are equal if and only if the
cochains are cohomologous on the simplices with support `S`.

**The proof of Table 20.1** does not use the complexes `Thin_{t,m-t,3}`. An acyclic matching on the
arc pictures leaves two critical pictures with `t` arcs for `3 t < m`, and the coboundary between
them is the multiplication by `±(1 - (-1)^{(m + t + 1) (n + 1)})`. The parity of `(m + t + 1) (n +
1)` is the parity of the number `α` in the book.
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {ω : Fin n}
  {S V Q : Finset (Fin m)} {p t : ℕ}

/-! ### The change of the vertex representatives -/

/-- **Display (20.17)** (p. 371): let `V = Q ∪ {v}` and `W = Q ∪ {w}`, where `v` and `w = v - 1` are
neighbouring vertices of `S` with `v ≠ 1`, that is, `(v, w) ≠ (1, m)`. Then `[σ_V^S] = -[σ_W^S]`. -/
theorem display_20_17 (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) {v : Fin m} (hv0 : v ≠ 0)
    (hv : v ∈ S) (hw : v - 1 ∈ S) (hvQ : v ∉ Q) (hwQ : v - 1 ∉ Q)
    (hQ : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S) (x : M) :
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
      (-arcCochain (cyclePlus m (Fin n)) S ω (insert (v - 1) Q) x) := by
  have h := cohomologous_arcCochain_sub_one hm hn hω hv hw hvQ hwQ hQ x
  rwa [moveExponent, ite_eq_right hv0, pow_one, neg_smul, one_smul] at h

/-- **Display (20.18)** (p. 371): let `V = Q ∪ {v}` and `W = Q ∪ {w}` for the vertices `v = 1` and
`w = m` of `S`. Then `[σ_V^S] = (-1)^{n |A| + n b + n + 1} [σ_W^S]`, where `|A| = |V| = |Q| + 1` and
`b` is the number of the vertices of `S` between `v` and `w`. -/
theorem display_20_18 (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hv : 0 ∈ S) (hw : 0 - 1 ∈ S)
    (hvQ : 0 ∉ Q) (hwQ : 0 - 1 ∉ Q) (hQS : Q ⊆ S) (hQ : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S) (x : M) :
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert 0 Q) x)
      ((-1 : ℤ) ^ (n * (#Q + 1) + n * #{u ∈ S | 0 < u ∧ u < 0 - 1} + n + 1) •
        arcCochain (cyclePlus m (Fin n)) S ω (insert (0 - 1) Q) x) := by
  have h := cohomologous_arcCochain_sub_one hm hn hω hv hw hvQ hwQ hQ x
  rwa [neg_one_pow_moveExponent_zero hm (by omega) hQS hvQ hwQ] at h

/-! ### The first differential -/

omit [NeZero m] in
/-- **Display (20.20)** (p. 371): `sgn(w) = |S ∩ [w - 1]| + n |V ∩ [w - 1]|`. -/
theorem display_20_20 (n : ℕ) (S V : Finset (Fin m)) (w : Fin m) :
    enlargeExponent n S V w = #{u ∈ S | u < w} + n * #{u ∈ V | u < w} := rfl

omit [NeZero m] in
/-- **Display (20.19)** (p. 371) for the cochains: the restriction of the coboundary of `σ_V^S` to
the simplices with support `S ∪ {w}` is `(-1)^{sgn(w)} σ_V^{S ∪ {w}}`. -/
theorem display_20_19_cochains (hn : 2 ≤ n) {w : Fin m} (hw : w ∉ S) (hV : V ⊆ S) (x : M) :
    cut (cyclePlus m (Fin n)) (insert w S)
        (totalCob (Fin m) (Fin n) M (arcCochain (cyclePlus m (Fin n)) S ω V x)) =
      (-1 : ℤ) ^ enlargeExponent n S V w • arcCochain (cyclePlus m (Fin n)) (insert w S) ω V x :=
  cut_totalCob_arcCochain hn hw hV x

/-- Two marked arcs that are united: if `S ∪ {w} ≠ V(C_m)` and two elements of `V` belong to the
same arc of `S ∪ {w}`, then `[σ_V^{S ∪ {w}}] = 0`. -/
theorem display_20_19_united (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hS₀ : S ≠ univ)
    (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t) {N : ℕ}
    (hN : p + t * (n - 2) = N) (h : ¬ Set.InjOn (arcRoot S) V) (x : M) :
    arcCochainClass R M ω hm (by omega) hV hV' hS ht hN x = 0 :=
  arcCochainClass_eq_zero hm hn hω hS₀ hV hV' hS ht hN h x

open scoped Classical in
/-- **Display (20.19)** (p. 371): `d₁[σ_V^S] = ∑_w (-1)^{sgn(w)} [σ_V^{S ∪ {w}}]`, for a set `V` of
representatives of arcs of `S`. The sum is taken over the vertices `w ∉ S` such that the elements of
`V` belong to different arcs of `S ∪ {w}`; the vertex `w` with `S ∪ {w} = V(C_m)` belongs to the sum
as well. The set `S` may have `m - 1` elements, and the coefficients are arbitrary. -/
theorem display_20_19 (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hV : V ⊆ S)
    (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t) (x : M) :
    ((homPlusSS (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj
        M).spectralSequence.page 1).d ((p : ℤ), ((t * (n - 2) : ℕ) : ℤ))
        (((p + 1 : ℕ) : ℤ), ((t * (n - 2) : ℕ) : ℤ))
        (arcCochainClass R M ω hm (by omega) hV hV' hS ht rfl x) =
      ∑ w : {w : Fin m // w ∉ S} with
          insert w.1 S = univ ∨ Set.InjOn (arcRoot (insert w.1 S)) V,
        (-1 : ℤ) ^ enlargeExponent n S V w.1 •
          arcCochainClass (S := insert w.1 S) (p := p + 1) (N := p + t * (n - 2) + 1) R M ω hm
            (by omega) (hV.trans (subset_insert _ _))
            (fun v hv => (hV' v hv).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·))
            (by rw [card_insert_of_notMem w.2, hS]) ht (by omega) x := by
  refine (d_arcCochainClass hm (by omega) hV hV' hS ht rfl (by omega) x).trans ?_
  refine (sum_filter_of_ne fun w _ h => ?_).symm
  by_contra h'
  rw [not_or] at h'
  refine h ?_
  rw [arcCochainClass_eq_zero hm hn hω h'.1 _ _ _ _ _ h'.2, smul_zero]

/-! ### The second tableau -/

/-- **Table 20.1** for coefficients in a module `M` over a commutative ring `R`, for `m ≥ 4` and
`n ≥ 3`. Let `δ_t` be the multiplication by `1 - (-1)^{(m + t + 1) (n + 1)}` on `M`, which is `0` or
`2`. Then `E₂^{0,0} = M`, and `E₂^{m-t-2,t(n-2)} = ker δ_t` for `1 ≤ t ≤ ⌊(m - 1) / 3⌋`, and
`E₂^{m-t-1,t(n-2)} = coker δ_t` for `2 ≤ t ≤ ⌊(m - 1) / 3⌋`, and `E₂^{m-t-1,t(n-2)} = M³` for `m = 3
t`. The other entries `E₂^{a,b}` with `a ≠ m - 1` are zero, see `second_tableau_zero`. -/
theorem table_20_1_coefficients (R : Type) [CommRing R] (M : ModuleCat.{0} R) (hm : 4 ≤ m)
    (hn : 3 ≤ n) :
    Nonempty (secondTableau m n M 0 0 ≃ₗ[R] M) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ (m - 1) / 3 → Nonempty (secondTableau m n M (m - t - 2)
      (t * (n - 2) : ℕ) ≃ₗ[R] LinearMap.ker (signDefect m n R M t))) ∧
    (∀ t : ℕ, 2 ≤ t → t ≤ (m - 1) / 3 → Nonempty (secondTableau m n M (m - t - 1)
      (t * (n - 2) : ℕ) ≃ₗ[R] M ⧸ LinearMap.range (signDefect m n R M t))) ∧
    ∀ t : ℕ, 3 * t = m → Nonempty (secondTableau m n M (m - t - 1)
      (t * (n - 2) : ℕ) ≃ₗ[R] (Fin 3 → M)) := by
  refine ⟨nonempty_fullEntry_zero_zero hm hn, fun t ht ht' => ?_, fun t ht ht' => ?_,
    fun t ht => ?_⟩
  · rw [show (m : ℤ) - t - 2 = (m - t - 2 : ℕ) by omega]
    exact nonempty_fullEntry_below (by omega) hn ht (by omega) (by omega)
  · rw [show (m : ℤ) - t - 1 = (m - t - 1 : ℕ) by omega]
    exact nonempty_fullEntry_top (by omega) hn ht (by omega) (by omega)
  · rw [show (m : ℤ) - t - 1 = (m - t - 1 : ℕ) by omega]
    exact nonempty_fullEntry_residue hm hn ht (by omega)

omit [NeZero m] in
/-- The parity of `(m + t + 1) (n + 1)` in the cases of **Table 20.1** (p. 373). -/
theorem table_20_1_parity (m n t : ℕ) :
    Even ((m + t + 1) * (n + 1)) ↔ Odd n ∨ Odd (m + t) := by
  rw [Nat.even_mul, Nat.even_add_one, Nat.even_add_one, Nat.not_even_iff_odd, Nat.not_even_iff_odd,
    or_comm]

/-- **Table 20.1** (p. 373): the entries `E₂^{m-t-2,t(n-2)}` and `E₂^{m-t-1,t(n-2)}` of the spectral
sequence for `Hom₊(C_m, K_n)` with coefficients in `ℤ`, for `m ≥ 4` and `n ≥ 3`.

* For `t = 1` they are `0` and `0` if `m (n + 1)` is odd, and `ℤ` and `0` if `m (n + 1)` is even.
* For `2 ≤ t ≤ ⌊(m - 1) / 3⌋` they are `ℤ` and `ℤ` if `n` is odd or `m + t` is odd, and `0` and `ℤ₂`
  if `n` is even and `m + t` is even.
* For `m = 3 t` they are `0` and `ℤ³`. -/
theorem table_20_1 (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ((Odd (m * (n + 1)) →
        Subsingleton (secondTableau m n (ModuleCat.of ℤ ℤ) (m - 3) (n - 2 : ℕ))) ∧
      (Even (m * (n + 1)) →
        Nonempty (secondTableau m n (ModuleCat.of ℤ ℤ) (m - 3) (n - 2 : ℕ) ≃ₗ[ℤ] ℤ)) ∧
      Subsingleton (secondTableau m n (ModuleCat.of ℤ ℤ) (m - 2) (n - 2 : ℕ))) ∧
    (∀ t : ℕ, 2 ≤ t → t ≤ (m - 1) / 3 →
      (Odd n ∨ Odd (m + t) →
        Nonempty (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 2) (t * (n - 2) : ℕ) ≃ₗ[ℤ] ℤ) ∧
        Nonempty (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 1) (t * (n - 2) : ℕ) ≃ₗ[ℤ] ℤ)) ∧
      (Even n ∧ Even (m + t) →
        Subsingleton (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 2) (t * (n - 2) : ℕ)) ∧
        Nonempty (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 1) (t * (n - 2) : ℕ) ≃ₗ[ℤ]
          ZMod 2))) ∧
    ∀ t : ℕ, 3 * t = m →
      Subsingleton (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 2) (t * (n - 2) : ℕ)) ∧
      Nonempty (secondTableau m n (ModuleCat.of ℤ ℤ) (m - t - 1) (t * (n - 2) : ℕ) ≃ₗ[ℤ]
        (Fin 3 → ℤ)) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := table_20_1_coefficients ℤ (ModuleCat.of ℤ ℤ) (m := m) hm hn
  have hodd : ∀ t, ¬ Even ((m + t + 1) * (n + 1)) → Odd ((m + t + 1) * (n + 1)) := fun t h =>
    Nat.not_even_iff_odd.1 h
  have hpar : Even ((m + 1 + 1) * (n + 1)) ↔ Even (m * (n + 1)) := by
    rw [Nat.even_mul, Nat.even_mul, Nat.even_add_one, Nat.even_add_one, not_not]
  have e₁ := h₁ 1 le_rfl (by omega)
  rw [one_mul, show (m : ℤ) - (1 : ℕ) - 2 = m - 3 by push_cast; ring] at e₁
  refine ⟨⟨fun h => ?_, fun h => ?_, ?_⟩, fun t ht ht' => ⟨fun h => ?_, fun h => ?_⟩,
    fun t ht => ?_⟩
  · obtain ⟨e⟩ := e₁
    have := subsingleton_ker_signDefect_int (m := m) (n := n) (t := 1) (hodd 1 fun h' =>
      Nat.not_even_iff_odd.2 h (hpar.1 h'))
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := e₁
    obtain ⟨e'⟩ := nonempty_ker_signDefect_equiv (signDefect_of_even (m := m) (n := n) (R := ℤ)
      (M := ModuleCat.of ℤ ℤ) (t := 1) (hpar.2 h))
    exact ⟨e.trans e'⟩
  · have := proposition_20_21_last (ModuleCat.of ℤ ℤ) (m := m) hm hn
    rwa [show (n : ℤ) - 2 = (n - 2 : ℕ) by omega] at this
  · have hd := signDefect_of_even (R := ℤ) (M := ModuleCat.of ℤ ℤ) ((table_20_1_parity m n t).2 h)
    obtain ⟨e⟩ := h₁ t (by omega) ht'
    obtain ⟨e'⟩ := h₂ t ht ht'
    obtain ⟨f⟩ := nonempty_ker_signDefect_equiv hd
    obtain ⟨f'⟩ := nonempty_coker_signDefect_equiv hd
    exact ⟨⟨e.trans f⟩, ⟨e'.trans f'⟩⟩
  · have hd := hodd t fun h' => ((table_20_1_parity m n t).1 h').elim
      (Nat.not_odd_iff_even.2 h.1) (Nat.not_odd_iff_even.2 h.2)
    obtain ⟨e⟩ := h₁ t (by omega) ht'
    obtain ⟨e'⟩ := h₂ t ht ht'
    have := subsingleton_ker_signDefect_int hd
    obtain ⟨f'⟩ := nonempty_coker_signDefect_int hd
    exact ⟨e.toEquiv.subsingleton, ⟨e'.trans f'⟩⟩
  · refine ⟨second_tableau_zero _ hm hn (by omega) (by omega) (fun s hs hs' h => by omega)
      fun s hs hs' h => ?_, h₃ t ht⟩
    have h₄ : s = t := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n - 2)
      (by exact_mod_cast h.2.symm)
    omega

/-- **Table 20.1** (p. 373) for the subcomplex of the simplices of `Hom₊(C_m, K_n)` whose support is
not `V(C_m)`, for coefficients in a module `M`. This is the form that is needed for the cohomology
of `Hom(C_m, K_n)`. The entries `E₂^{m-2,0}` and `E₂^{m-2,n-2}` differ from those for `Hom₊(C_m,
K_n)`: they are `M` and `coker δ_1`, where `δ_t` is the multiplication by `1 - (-1)^{(m + t + 1) (n
+ 1)}`. -/
theorem table_20_1_proper (R : Type) [CommRing R] (M : ModuleCat.{0} R) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    Nonempty (secondEntry m n R M 0 0 ≃ₗ[R] M) ∧
    Nonempty (secondEntry m n R M (m - 2) 0 ≃ₗ[R] M) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ (m - 1) / 3 →
      Nonempty (secondEntry m n R M (m - t - 2) (t * (n - 2)) ≃ₗ[R]
        LinearMap.ker (signDefect m n R M t)) ∧
      Nonempty (secondEntry m n R M (m - t - 1) (t * (n - 2)) ≃ₗ[R]
        M ⧸ LinearMap.range (signDefect m n R M t))) ∧
    (∀ t : ℕ, 3 * t = m →
      Nonempty (secondEntry m n R M (m - t - 1) (t * (n - 2)) ≃ₗ[R] (Fin 3 → M))) ∧
    ∀ p q : ℕ, (q = 0 → p ≠ 0 ∧ p + 2 ≠ m) →
      (∀ t : ℕ, 1 ≤ t → q = t * (n - 2) →
        (3 * t ≤ m → p + t + 1 ≠ m) ∧ (3 * t < m → p + t + 2 ≠ m)) →
          Subsingleton (secondEntry m n R M p q) := by
  refine ⟨nonempty_secondEntry_zero_zero hm hn, nonempty_secondEntry_last_zero hm hn (by omega),
    fun t ht ht' => ⟨nonempty_secondEntry_below (by omega) hn ht (by omega) (by omega),
      nonempty_secondEntry_top (by omega) hn ht (by omega) (by omega)⟩,
    fun t ht => nonempty_secondEntry_residue (by omega) hn ht (by omega), fun p q h0 h => ?_⟩
  by_cases hd : n - 2 ∣ q
  swap
  · exact subsingleton_secondEntry_of_not_dvd (by omega) hn hd
  obtain ⟨t, rfl⟩ := hd
  rw [mul_comm] at h0 h ⊢
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mul] at h0 ⊢
    exact subsingleton_secondEntry_zero (by omega) hn (h0 rfl).1 (h0 rfl).2
  · exact subsingleton_secondEntry_of_row (by omega) hn ht (h t ht rfl).1 (h t ht rfl).2

end CombinatorialAlgebraicTopology
