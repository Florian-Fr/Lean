module

public import TopComb.HomPlus.ColoringsOfCycles

/-!
# Chapter 20, Section 6: the cohomology of `Hom(C_m, K_n)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.6.4, pp. 374–376.

`ColoringSpace m n` is the space of the complex `Hom(C_m, K_n)`; the cycle `C_m` is
`SimpleGraph.cycleGraph m`, and `K_n` is the complete graph on `Fin n`. The cohomology is singular
cohomology: `Postnikov.H X M i` is `Hⁱ(X; M)`, and `augCellCohomology R R` of the singular simplices
of `X` is the reduced cohomology `H̃ⁱ(X; R)`, defined for all `i ∈ ℤ`.

In the book `Γ(d)` is the graded group that consists of the copy of `Γ` in degree `d`. Here
`InDegree Γ d i` is its part of degree `i`: it is `Γ` for `i = d` and zero for `i ≠ d`. A formula
for graded groups is stated for the parts of all degrees `i`.
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.HomComplex
open scoped DirectSum

namespace CombinatorialAlgebraicTopology

/-! ### The summands -/

/-- The notation `Γ(d)` (p. 374): the part of degree `i` of the graded group `Γ(d)` is `Γ` for
`i = d` and zero for `i ≠ d`. -/
theorem group_in_degree (Γ : Type) [AddCommGroup Γ] (d i : ℕ) :
    (i = d → Nonempty (InDegree Γ d i ≃ₗ[ℤ] Γ)) ∧ (i ≠ d → Subsingleton (InDegree Γ d i)) :=
  ⟨fun h => ⟨InDegree.equiv ℤ h⟩, fun h => InDegree.subsingleton h⟩

/-- **Display (20.22)** (p. 374): the part of degree `i` of the graded group `A_{t,m,n}`. It is the
product of `ℤ(tn-3t) ⊕ ℤ(tn-3t+1)` under the condition that `n` is odd or `m + t` is odd, and of
`ℤ₂(tn-3t+1)` under the condition that `n` and `m + t` are even; the factor whose condition does not
hold is zero, see `display_20_22`. -/
abbrev groupA (t m n i : ℕ) : Type := IntegralPart t m n i

/-- **Display (20.22)** (p. 374): `A_{t,m,n} = ℤ(tn-3t) ⊕ ℤ(tn-3t+1)` if `n` is odd or `m + t` is
odd, and `A_{t,m,n} = ℤ₂(tn-3t+1)` if `n` is even and `m + t` is even. -/
theorem display_20_22 (t m n : ℕ) :
    (Odd n ∨ Odd (m + t) → ∀ i, Nonempty (groupA t m n i ≃ₗ[ℤ]
      InDegree ℤ (t * n - 3 * t) i × InDegree ℤ (t * n - 3 * t + 1) i)) ∧
    (Even n ∧ Even (m + t) → ∀ i, Nonempty (groupA t m n i ≃ₗ[ℤ]
      InDegree (ZMod 2) (t * n - 3 * t + 1) i)) := by
  have h : t * n - 3 * t = t * (n - 3) := by rw [Nat.mul_sub, mul_comm 3 t]
  rw [h]
  exact ⟨fun h i => ⟨IntegralPart.equivOfOdd h i⟩, fun h i => ⟨IntegralPart.equivOfEven h i⟩⟩

/-- **Display (20.23)** (p. 374): the part of degree `i` of the graded group `B_{m,n}`, a free group
of rank `lastRank m n` in the degree `lastDegree m n`; the values are given in `display_20_23`. -/
abbrev groupB (m n i : ℕ) : Type := JoinComplex.LastPart m n ℤ i

/-- **Display (20.23)** (p. 374): `B_{m,n} = ℤ^{2^n-3}(nk-m)` if `m = 3 k`,
`B_{m,n} = ℤ(nk-m+2)` if `m = 3 k + 1`, and `B_{m,n} = ℤ(nk-m)` if `m = 3 k - 1`. -/
theorem display_20_23 (m n k : ℕ) :
    (m = 3 * k → ∀ i, Nonempty (groupB m n i ≃ₗ[ℤ] InDegree (Fin (2 ^ n - 3) → ℤ) (n * k - m) i)) ∧
    (m = 3 * k + 1 → ∀ i, Nonempty (groupB m n i ≃ₗ[ℤ] InDegree ℤ (n * k - m + 2) i)) ∧
    (m + 1 = 3 * k → ∀ i, Nonempty (groupB m n i ≃ₗ[ℤ] InDegree ℤ (n * k - m) i)) := by
  have key : ∀ {d r : ℕ}, JoinComplex.lastDegree m n = d → JoinComplex.lastRank m n = r → ∀ i,
      Nonempty (groupB m n i ≃ₗ[ℤ] InDegree (Fin r → ℤ) d i) := by
    rintro _ _ rfl rfl i
    exact ⟨.refl ℤ _⟩
  have h₁ : ∀ d i, Nonempty (InDegree (Fin 1 → ℤ) d i ≃ₗ[ℤ] InDegree ℤ d i) := fun d i =>
    ⟨InDegree.congr ℤ (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩
  refine ⟨fun h i => ?_, fun h i => ?_, fun h i => ?_⟩
  · exact key (by rw [JoinComplex.lastDegree, ite_eq_right (by omega),
      show (m + 1) / 3 = k by omega]) (ite_eq_left ⟨k, h⟩) i
  · obtain ⟨e⟩ := key (r := 1) (by rw [JoinComplex.lastDegree, ite_eq_left (by omega),
      show (m + 1) / 3 = k by omega]) (ite_eq_right (by omega)) i
    exact (h₁ _ i).map fun e' => e ≪≫ₗ e'
  · obtain ⟨e⟩ := key (r := 1) (by rw [JoinComplex.lastDegree, ite_eq_right (by omega),
      show (m + 1) / 3 = k by omega]) (ite_eq_right (by omega)) i
    exact (h₁ _ i).map fun e' => e ≪≫ₗ e'

/-! ### The theorem -/

/-- **Theorem 20.27**, display (20.21) (p. 374):
`H̃^*(Hom(C_m, K_n); ℤ) = (⨁_{t = 1}^{⌊(m-2)/3⌋} A_{t,m,n}) ⊕ B_{m,n}`, with the graded groups of
the displays (20.22) and (20.23). The statement is the isomorphism of the parts of degree `i` for
all `i ≥ 0`, and the reduced cohomology is zero in negative degrees. This holds for `m ≥ 3` and
`n ≥ 4`; in the book `m ≥ 5`. -/
theorem theorem_20_27 {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    (∀ i : ℕ, Nonempty (augCellCohomology ℤ ℤ
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) i ≃ₗ[ℤ]
        (⨁ t : Icc 1 ((m - 2) / 3), groupA t m n i) × groupB m n i)) ∧
    ∀ i : ℤ, i < 0 → Subsingleton (augCellCohomology ℤ ℤ
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) i) :=
  ⟨nonempty_reducedCohomology_coloringSpace_int_equiv hm hn,
    fun _ hi => subsingleton_reducedCohomology_coloringSpace ℤ (by omega) hi⟩

/-- **Theorem 20.27** (p. 374) for the cohomology that is not reduced: `H⁰(Hom(C_m, K_n); ℤ) = ℤ`,
and the groups in the degrees `i ≥ 1` are those of the display (20.21), for `m ≥ 3` and `n ≥ 4`. -/
theorem theorem_20_27_unreduced {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Nonempty (Postnikov.H (ColoringSpace m n) (ModuleCat.of ℤ ℤ) 0 ≃ₗ[ℤ] ℤ) ∧
    ∀ i : ℕ, 1 ≤ i → Nonempty (Postnikov.H (ColoringSpace m n) (ModuleCat.of ℤ ℤ) i ≃ₗ[ℤ]
      (⨁ t : Icc 1 ((m - 2) / 3), groupA t m n i) × groupB m n i) :=
  ⟨nonempty_cohomology_coloringSpace_zero_equiv ℤ hm hn,
    fun _ hi => nonempty_cohomology_coloringSpace_int_equiv hm hn hi⟩

/-- **Theorem 20.27** (p. 374) for the coefficients in a principal ideal domain `R`, for `m ≥ 3` and
`n ≥ 4`. Let `δ_t` be the multiplication by `1 - (-1)^{(m+t+1)(n+1)}` on `R`; this number is `0` or
`2`. For `1 ≤ t ≤ ⌊(m-2)/3⌋` there are the summands `ker δ_t` in the degree `t n - 3 t` and
`coker δ_t` in the degree `t n - 3 t + 1`, with `t = s + 1` for `s < ⌊(m-2)/3⌋`, and there is one
free summand with the rank and the degree of the display (20.23). -/
theorem theorem_20_27_domain (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (i : ℕ) :
    Nonempty (augCellCohomology R R
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) i ≃ₗ[R]
        ((∀ s : Fin ((m - 2) / 3), InDegree (LinearMap.ker
            (JoinComplex.signDefect m n R (ModuleCat.of R R) (s + 1))) ((s + 1) * (n - 3)) i) ×
          ∀ s : Fin ((m - 2) / 3), InDegree (R ⧸ LinearMap.range
            (JoinComplex.signDefect m n R (ModuleCat.of R R) (s + 1))) ((s + 1) * (n - 3) + 1) i) ×
        InDegree (Fin (JoinComplex.lastRank m n) → R) (JoinComplex.lastDegree m n) i) :=
  nonempty_reducedCohomology_coloringSpace_equiv R hm hn i

/-! ### The examples -/

/-- The direct sum over `t = 1`. -/
theorem nonempty_directSum_one_equiv (G : ℕ → Type) [∀ t, AddCommGroup (G t)] :
    Nonempty ((⨁ t : Icc 1 1, G t) ≃ₗ[ℤ] G 1) :=
  ⟨directSumIccEquiv ℤ G 1 ≪≫ₗ LinearEquiv.piUnique ℤ fun s : Fin 1 => G (s + 1)⟩

/-- The direct sum over `t = 1, 2`. -/
theorem nonempty_directSum_two_equiv (G : ℕ → Type) [∀ t, AddCommGroup (G t)] :
    Nonempty ((⨁ t : Icc 1 2, G t) ≃ₗ[ℤ] G 1 × G 2) :=
  ⟨directSumIccEquiv ℤ G 2 ≪≫ₗ LinearEquiv.piFinTwo ℤ fun s : Fin 2 => G (s + 1)⟩

/-- **The first example** (p. 374):
`H̃^*(Hom(C_6, K_4); ℤ) = A_{1,6,4} ⊕ B_{6,4} = ℤ(1) ⊕ ℤ(2) ⊕ ℤ^{13}(2) = ℤ(1) ⊕ ℤ^{14}(2)`. -/
theorem example_hom_C6_K4 (i : ℕ) :
    Nonempty (augCellCohomology ℤ ℤ
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace 6 4))) i ≃ₗ[ℤ]
        (InDegree ℤ 1 i × InDegree ℤ 2 i) × InDegree (Fin 13 → ℤ) 2 i) ∧
    Nonempty (augCellCohomology ℤ ℤ
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace 6 4))) i ≃ₗ[ℤ]
        InDegree ℤ 1 i × InDegree (Fin 14 → ℤ) 2 i) := by
  obtain ⟨e⟩ := (theorem_20_27 (m := 6) (n := 4) (by norm_num) (by norm_num)).1 i
  obtain ⟨e₁⟩ := nonempty_directSum_one_equiv fun t => groupA t 6 4 i
  obtain ⟨e₂⟩ := (display_20_22 1 6 4).1 (Or.inr (by decide)) i
  obtain ⟨e₃⟩ := (display_20_23 6 4 2).1 rfl i
  have e₄ := e ≪≫ₗ (e₁ ≪≫ₗ e₂).prodCongr e₃
  refine ⟨⟨e₄⟩, ⟨e₄ ≪≫ₗ LinearEquiv.prodAssoc ℤ _ _ _ ≪≫ₗ (LinearEquiv.refl ℤ _).prodCongr ?_⟩⟩
  exact
    { toFun := fun f h => Fin.cons (f.1 h) (f.2 h)
      invFun := fun f => (fun h => f h 0, fun h => Fin.tail (f h))
      map_add' := fun f g => funext fun h => by
        refine funext fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j <;> rfl
      map_smul' := fun r f => funext fun h => by
        refine funext fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j <;> rfl
      left_inv := fun f => rfl
      right_inv := fun f => funext fun h => Fin.cons_self_tail (f h) }

/-- **The second example** (p. 374): `H̃^*(Hom(C_8, K_6); ℤ) = A_{1,8,6} ⊕ A_{2,8,6} ⊕ B_{8,6} =
ℤ(3) ⊕ ℤ(4) ⊕ ℤ₂(7) ⊕ ℤ(10)`. -/
theorem example_hom_C8_K6 (i : ℕ) :
    Nonempty (augCellCohomology ℤ ℤ
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace 8 6))) i ≃ₗ[ℤ]
        ((InDegree ℤ 3 i × InDegree ℤ 4 i) × InDegree (ZMod 2) 7 i) × InDegree ℤ 10 i) := by
  obtain ⟨e⟩ := (theorem_20_27 (m := 8) (n := 6) (by norm_num) (by norm_num)).1 i
  obtain ⟨e₁⟩ := nonempty_directSum_two_equiv fun t => groupA t 8 6 i
  obtain ⟨e₂⟩ := (display_20_22 1 8 6).1 (Or.inr (by decide)) i
  obtain ⟨e₃⟩ := (display_20_22 2 8 6).2 ⟨by decide, by decide⟩ i
  obtain ⟨e₄⟩ := (display_20_23 8 6 3).2.2 rfl i
  exact ⟨e ≪≫ₗ (e₁ ≪≫ₗ e₂.prodCongr e₃).prodCongr e₄⟩

/-! ### The proof -/

/-- **Display (20.24)** (p. 375). Let `m = p + 1`, `N = nk - 1` with `k = ⌊(m + 1) / 3⌋`, let
`X₊ = Hom₊(C_m, K_n)`, and let `X` be the subcomplex of the simplices `η` with `|supp η| < m`. The
sequence `0 ← H^{N+1}(X₊, X) ← H^N(X) ← H^N(X₊) ← H^N(X₊, X) ← H^{N-1}(X) ← 0` is exact. The group
`H^{j}(X₊, X)` is replaced by the isomorphic group `H^{j-p}(Hom(C_m, K_n))`, so that the degrees `i`
and `i + 1` with `i + p = N` appear. The coefficients are any module over a commutative ring. -/
theorem display_20_24 {R : Type} [CommRing R] (M : ModuleCat.{0} R) {p n i j : ℕ} (hp : 1 ≤ p)
    (hn : 1 ≤ n) (hj : j + 1 = i + p) (h0 : j ≠ 0) (hi : i + p + 1 = n * ((p + 1 + 1) / 3)) :
    Function.Injective (JoinComplex.properToFull R (JoinComplex.cyclePlus (p + 1) (Fin n)) M
      (Fintype.card_fin _) hj) ∧
    Function.Exact
      (JoinComplex.properToFull R (JoinComplex.cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _) hj)
      (JoinComplex.fullToHomology R (JoinComplex.cyclePlus (p + 1) (Fin n)) M i
        (Fintype.card_fin _)) ∧
    Function.Exact
      (JoinComplex.fullToHomology R (JoinComplex.cyclePlus (p + 1) (Fin n)) M i
        (Fintype.card_fin _))
      (JoinComplex.homologyToProper R (JoinComplex.cyclePlus (p + 1) (Fin n)) M (i + p)) ∧
    Function.Exact
      (JoinComplex.homologyToProper R (JoinComplex.cyclePlus (p + 1) (Fin n)) M (i + p))
      (JoinComplex.properToFull R (JoinComplex.cyclePlus (p + 1) (Fin n)) M (Fintype.card_fin _)
        (Nat.add_right_comm i p 1)) ∧
    Function.Surjective (JoinComplex.properToFull R (JoinComplex.cyclePlus (p + 1) (Fin n)) M
      (Fintype.card_fin _) (Nat.add_right_comm i p 1)) :=
  JoinComplex.exact_top_degree M hp hn hj h0 hi

/-- The property of the map `f` in the display (20.24) for `m = 3 k + 1` (p. 375): it is the
inclusion of a direct summand, that is, it has a left inverse. This holds in all degrees `j`, for
`k ≥ 1`, `n ≥ 1`, and for the coefficients in any module. -/
theorem display_20_24_splits {R : Type} [CommRing R] (M : ModuleCat.{0} R) {m k n : ℕ} [NeZero m]
    [NeZero n] (hm : m = 3 * k + 1) (hk : 0 < k) (j : ℕ) :
    ∃ g, g ∘ₗ JoinComplex.homologyToProper R (JoinComplex.cyclePlus m (Fin n)) M j =
      LinearMap.id :=
  JoinComplex.exists_leftInverse_homologyToProper hm hk M j

/-- The step for the inclusion `Y ⊆ X₊` in the proof of **Theorem 20.27** (p. 375): for
`m = 3 k + 1`, `k ≥ 1`, the restriction from `Hom₊(C_m, K_n)` to the subcomplex `Y` of the simplices
whose support does not contain a given vertex is an isomorphism on cohomology. The vertex is `0`. -/
theorem restriction_to_path {R : Type} [CommRing R] (M : ModuleCat.{0} R) {m k n : ℕ} [NeZero m]
    [NeZero n] (hm : m = 3 * k + 1) (hk : 0 < k) (j : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (JoinComplex.restrictMap R M
      ((JoinComplex.cyclePlus m (Fin n)).without_le 0)) j) :=
  JoinComplex.bijective_restrictMap_without hm hk M j

/-- The case `m = 3 k` in the proof of **Theorem 20.27** (p. 375): for `k ≥ 2` and `n ≥ 4` the
restriction `H^{nk-1}(X₊) → H^{nk-1}(X)` is surjective, so that the group `ℤ³` in this degree does
not contribute to the cohomology of `Hom(C_m, K_n)`. -/
theorem surjective_restriction {R : Type} [CommRing R] (M : ModuleCat.{0} R) {m k n N : ℕ}
    [NeZero m] (hn : 4 ≤ n) (hm : 3 * k = m) (hk : 2 ≤ k) (hN : N + 1 = n * k) :
    Function.Surjective
      (JoinComplex.homologyToProper R (JoinComplex.cyclePlus m (Fin n)) M N) :=
  JoinComplex.surjective_homologyToProper M hn hm hk hN

end CombinatorialAlgebraicTopology
