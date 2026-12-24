module

public import TopComb.Arrangement.ReducedSingular
public import TopComb.Cohomology.PathConnectedDegreeZero
public import TopComb.Hom.Complete
public import TopComb.HomPlus.FullCohomology
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The cohomology of `Hom(C_m, K_n)`

Let `ColoringSpace m n` be the space of the complex `Hom(C_m, K_n)` of the multihomomorphisms from
the cycle with `m` vertices to the complete graph with `n` vertices.

* `HomComplex.nonempty_homotopyEquiv_coloringSpace_three`: the space `Hom(C_3, K_n)` is a wedge of
  `2^n - 3` spheres of dimension `n - 3`.
* `HomComplex.nonempty_cohomology_coloringSpace_equiv`: the singular cohomology with coefficients in
  a principal ideal domain, in positive degrees, for `m ≥ 3` and `n ≥ 4`;
  `HomComplex.nonempty_cohomology_coloringSpace_zero_equiv`: the degree `0`.
* `HomComplex.nonempty_reducedCohomology_coloringSpace_equiv`: the reduced cohomology in all degrees
  `i ≥ 0`; `HomComplex.subsingleton_reducedCohomology_coloringSpace`: it is zero in negative
  degrees.
* `HomComplex.nonempty_reducedCohomology_coloringSpace_int_equiv`: the case of the integers. For
  `1 ≤ t ≤ (m - 2) / 3` there are the summands `ℤ` in the degrees `t (n - 3)` and `t (n - 3) + 1` if
  `n` is odd or `m + t` is odd, and `ℤ₂` in the degree `t (n - 3) + 1` otherwise
  (`HomComplex.IntegralPart`). There is one further free summand, of rank
  `JoinComplex.lastRank m n` in the degree `JoinComplex.lastDegree m n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 20.27, p. 374.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory
open scoped ContinuousMap DirectSum

namespace TopComb.HomComplex

open JoinComplex

/-- **The space of the complex `Hom(C_m, K_n)`.** -/
abbrev ColoringSpace (m n : ℕ) : Type :=
  HomSp (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj

/-- For `n ≥ 3` the space `Hom(C_m, K_n)` is not empty. -/
theorem nonempty_coloringSpace (m : ℕ) {n : ℕ} (hn : 3 ≤ n) : Nonempty (ColoringSpace m n) :=
  HomSp.nonempty_iff.2 ⟨⟨fun v => Fin.castLE hn (SimpleGraph.cycleGraph.tricoloring m v),
    fun {_ _} h h' => (SimpleGraph.cycleGraph.tricoloring m).valid h (Fin.castLE_injective hn h')⟩⟩

/-! ### Principal ideal domains -/

section Domain

variable (m n : ℕ) (R : Type) [CommRing R]

/-- The part of degree `i` of the reduced cohomology of `Hom(C_m, K_n)` with coefficients in `R`:
for `1 ≤ t ≤ (m - 2) / 3` the kernel and the cokernel of the multiplication by
`1 - (-1)^{(m+t+1)(n+1)}`, in the degrees `t (n - 3)` and `t (n - 3) + 1`, and a free module of rank
`lastRank m n` in the degree `lastDegree m n`. -/
abbrev CohomologyPart (i : ℕ) : Type :=
  (BelowPart m n R ((m - 2) / 3) i × TopPart m n R ((m - 2) / 3) i) × LastPart m n R i

variable {m n}

/-- The degree of the last part is positive. -/
theorem lastDegree_pos (hm : 3 ≤ m) (hn : 4 ≤ n) : 0 < lastDegree m n := by
  have h := Nat.mul_le_mul_right ((m + 1) / 3) hn
  rw [lastDegree]
  split_ifs <;> omega

/-- The part of degree `0` is zero. -/
theorem subsingleton_cohomologyPart_zero (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Subsingleton (CohomologyPart m n R 0) := by
  have h : ∀ t, 0 < t → 0 < t * (n - 3) := fun t ht => Nat.mul_pos ht (by omega)
  have := subsingleton_belowPart (m := m) (R := R) (K := (m - 2) / 3) fun t ht _ => (h t ht).ne
  have := subsingleton_topPart (m := m) (n := n) (R := R) (K := (m - 2) / 3) (i := 0)
    fun t _ _ => (Nat.succ_ne_zero _).symm
  have : Subsingleton (LastPart m n R 0) := InDegree.subsingleton (lastDegree_pos hm hn).ne
  infer_instance

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The number of spheres in `Hom(K_3, K_n)`. -/
theorem homCompleteCount_three_left {n : ℕ} (hn : 3 ≤ n) : homCompleteCount 3 n = 2 ^ n - 3 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    rw [homCompleteCount_succ_succ (by omega), ih, homCompleteCount_two_left (by omega), pow_succ]
    omega

/-- The space `Hom(C_3, K_n)`, `C_3 = K_3`, is a wedge of `2^n - 3` spheres of dimension `n - 3`. -/
theorem nonempty_homotopyEquiv_coloringSpace_three {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (ColoringSpace 3 n ≃ₕ TopCat.sphereBouquet (2 ^ n - 3) (n - 3)) := by
  have h := HomSp.nonempty_homotopyEquiv_sphereBouquet_complete (V := Fin 3) (W := Fin n)
    (by rwa [Fintype.card_fin, Fintype.card_fin])
  rwa [Fintype.card_fin, Fintype.card_fin, homCompleteCount_three_left hn,
    ← SimpleGraph.cycleGraph_three_eq_top] at h

/-- **The cohomology of `Hom(C_m, K_n)` in degree `0`** is `R`, for `m ≥ 3` and `n ≥ 4`. -/
theorem nonempty_cohomology_coloringSpace_zero_equiv (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Nonempty (Postnikov.H (ColoringSpace m n) (ModuleCat.of R R) 0 ≃ₗ[R] R) := by
  rcases hm.eq_or_lt with rfl | hm
  · have h := HomSp.connGE_complete (V := Fin 3) (W := Fin n)
      (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    rw [Fintype.card_fin, Fintype.card_fin, ← SimpleGraph.cycleGraph_three_eq_top] at h
    have : PathConnectedSpace (TopCat.of (ColoringSpace 3 n)) :=
      h.pathConnectedSpace (by push_cast; lia)
    exact ⟨cohomologyZeroEquiv (TopCat.of (ColoringSpace 3 n)) (ModuleCat.of R R)⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨e⟩ := nonempty_homology_fullCells_zero_equiv (R := R) hm hn
  exact ⟨(HomSp.cohomologyIso _ _ (ModuleCat.of R R) 0).toLinearEquiv ≪≫ₗ e⟩

/-- **The cohomology of `Hom(C_m, K_n)` in positive degrees**, with coefficients in a principal
ideal domain, for `m ≥ 3` and `n ≥ 4`. -/
theorem nonempty_cohomology_coloringSpace_equiv (hm : 3 ≤ m) (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) :
    Nonempty (Postnikov.H (ColoringSpace m n) (ModuleCat.of R R) i ≃ₗ[R]
      CohomologyPart m n R i) := by
  rcases hm.eq_or_lt with rfl | hm
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_coloringSpace_three (n := n) (by omega)
    have e₁ := e.symm.singularCohomologyLinearEquiv (ModuleCat.of R R) R (ModuleCat.of R R) i
    have hd : lastDegree 3 n = n - 3 := by rw [lastDegree, ite_eq_right (by norm_num)]; omega
    have hr : lastRank 3 n = 2 ^ n - 3 := ite_eq_left (by norm_num)
    have : Subsingleton (BelowPart 3 n R ((3 - 2) / 3) i) :=
      subsingleton_belowPart fun t h h' => by omega
    have : Subsingleton (TopPart 3 n R ((3 - 2) / 3) i) :=
      subsingleton_topPart fun t h h' => by omega
    by_cases h : i = n - 3
    · subst h
      obtain ⟨e₂⟩ := nonempty_cohomology_sphereBouquet_equiv R (ModuleCat.of R R) (2 ^ n - 3)
        (d := n - 3) (by omega)
      exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ LinearEquiv.funCongrLeft R R (finCongr hr) ≪≫ₗ
        (InDegree.equiv R hd.symm).symm ≪≫ₗ equivProdOfSubsingleton R _ _ ≪≫ₗ
          LinearEquiv.prodComm R _ _⟩
    · have := subsingleton_cohomology_sphereBouquet R (ModuleCat.of R R) (2 ^ n - 3)
        (d := n - 3) (q := i) (by omega) h
      have := e₁.injective.subsingleton
      have : Subsingleton (LastPart 3 n R i) := InDegree.subsingleton (by omega)
      exact nonempty_equiv_of_subsingleton R _ _
  have : NeZero m := ⟨by omega⟩
  obtain ⟨e⟩ := nonempty_homology_fullCells_equiv (R := R) hm hn hi
  exact ⟨(HomSp.cohomologyIso _ _ (ModuleCat.of R R) i).toLinearEquiv ≪≫ₗ e⟩

/-- The reduced cohomology of `Hom(C_m, K_n)` in degree `0` is zero, for `m ≥ 3`, `n ≥ 4`. -/
theorem subsingleton_reducedCohomology_coloringSpace_zero (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Subsingleton (augCellCohomology R R
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) 0) := by
  have : Nonempty (TopCat.of (ColoringSpace m n)) := nonempty_coloringSpace m (by omega)
  obtain ⟨e⟩ := nonempty_reducedCohomology_zero_equiv R R (TopCat.of (ColoringSpace m n))
  obtain ⟨e'⟩ := nonempty_cohomology_coloringSpace_zero_equiv R hm hn
  exact subsingleton_of_prod_equiv (e.symm ≪≫ₗ e')

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- **The reduced cohomology of `Hom(C_m, K_n)` in negative degrees** is zero, for `n ≥ 3`. -/
theorem subsingleton_reducedCohomology_coloringSpace (hn : 3 ≤ n) {d : ℤ} (hd : d < 0) :
    Subsingleton (augCellCohomology R R
      (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) d) := by
  rcases (show d < -1 ∨ d = -1 by lia) with h | rfl
  · exact subsingleton_augCellCohomology_of_lt R R _ h
  · have h : Nonempty (ColoringSpace m n) := nonempty_coloringSpace m hn
    have : Nonempty ((TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))).obj
        (Opposite.op (SimplexCategory.mk 0))) := h.map TopCat.toSSetObj₀Equiv.symm
    exact subsingleton_augCellCohomology_neg_one R R _

/-- **The reduced cohomology of `Hom(C_m, K_n)`** with coefficients in a principal ideal domain, in
the degrees `i ≥ 0`, for `m ≥ 3`, `n ≥ 4`. -/
theorem nonempty_reducedCohomology_coloringSpace_equiv (hm : 3 ≤ m) (hn : 4 ≤ n) (i : ℕ) :
    Nonempty (augCellCohomology R R (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) i ≃ₗ[R]
      CohomologyPart m n R i) := by
  rcases i with _ | i
  · have := subsingleton_reducedCohomology_coloringSpace_zero R hm hn
    have := subsingleton_cohomologyPart_zero R hm hn
    exact nonempty_equiv_of_subsingleton R _ _
  · obtain ⟨e⟩ := nonempty_reducedCohomology_succ_equiv R R (TopCat.of (ColoringSpace m n)) i
    obtain ⟨e'⟩ := nonempty_cohomology_coloringSpace_equiv R hm hn (Nat.le_add_left 1 i)
    exact ⟨e ≪≫ₗ e'⟩

end Domain

/-! ### The integers -/

section Integers

/-- The part of degree `i` of the graded group that belongs to the number `t`: if `n` is odd or
`m + t` is odd, it is `ℤ` in the degrees `t (n - 3)` and `t (n - 3) + 1`; if `n` and `m + t` are
even, it is `ℤ₂` in the degree `t (n - 3) + 1`. Exactly one of the two factors belongs to a true
condition, and the other one is zero (`IntegralPart.equivOfOdd`, `IntegralPart.equivOfEven`). -/
abbrev IntegralPart (t m n i : ℕ) : Type :=
  (PLift (Odd n ∨ Odd (m + t)) → InDegree ℤ (t * (n - 3)) i × InDegree ℤ (t * (n - 3) + 1) i) ×
    (PLift (Even n ∧ Even (m + t)) → InDegree (ZMod 2) (t * (n - 3) + 1) i)

variable {m n : ℕ}

/-- The part for `t` if `n` is odd or `m + t` is odd. -/
def IntegralPart.equivOfOdd {t : ℕ} (h : Odd n ∨ Odd (m + t)) (i : ℕ) :
    IntegralPart t m n i ≃ₗ[ℤ] InDegree ℤ (t * (n - 3)) i × InDegree ℤ (t * (n - 3) + 1) i :=
  have : IsEmpty (PLift (Even n ∧ Even (m + t))) := ⟨fun h' =>
    h.elim (Nat.not_odd_iff_even.2 h'.down.1) (Nat.not_odd_iff_even.2 h'.down.2)⟩
  have : Unique (PLift (Odd n ∨ Odd (m + t))) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
  (equivProdOfSubsingleton ℤ _ _).symm ≪≫ₗ LinearEquiv.funUnique _ ℤ _

/-- The part for `t` if `n` and `m + t` are even. -/
def IntegralPart.equivOfEven {t : ℕ} (h : Even n ∧ Even (m + t)) (i : ℕ) :
    IntegralPart t m n i ≃ₗ[ℤ] InDegree (ZMod 2) (t * (n - 3) + 1) i :=
  have : IsEmpty (PLift (Odd n ∨ Odd (m + t))) := ⟨fun h' =>
    h'.down.elim (Nat.not_odd_iff_even.2 h.1) (Nat.not_odd_iff_even.2 h.2)⟩
  have : Unique (PLift (Even n ∧ Even (m + t))) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
  LinearEquiv.prodComm ℤ _ _ ≪≫ₗ (equivProdOfSubsingleton ℤ _ _).symm ≪≫ₗ
    LinearEquiv.funUnique _ ℤ _

/-- The kernel and the cokernel of `δ_t` over the integers. -/
theorem nonempty_integralPart_equiv (t m n i : ℕ) :
    Nonempty ((InDegree (LinearMap.ker (signDefect m n ℤ (ModuleCat.of ℤ ℤ) t)) (t * (n - 3)) i ×
      InDegree (ModuleCat.of ℤ ℤ ⧸ LinearMap.range (signDefect m n ℤ (ModuleCat.of ℤ ℤ) t))
        (t * (n - 3) + 1) i) ≃ₗ[ℤ] IntegralPart t m n i) := by
  by_cases h : Odd n ∨ Odd (m + t)
  · have h₁ : Even ((m + t + 1) * (n + 1)) :=
      h.elim (fun h => (h.add_odd odd_one).mul_left _) fun h => (h.add_odd odd_one).mul_right _
    obtain ⟨e₁⟩ := nonempty_ker_signDefect_equiv (signDefect_of_even (R := ℤ)
      (M := ModuleCat.of ℤ ℤ) h₁)
    obtain ⟨e₂⟩ := nonempty_coker_signDefect_equiv (signDefect_of_even (R := ℤ)
      (M := ModuleCat.of ℤ ℤ) h₁)
    exact ⟨(InDegree.congr ℤ e₁).prodCongr (InDegree.congr ℤ e₂) ≪≫ₗ
      (IntegralPart.equivOfOdd h i).symm⟩
  · rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at h
    have h₁ : Odd ((m + t + 1) * (n + 1)) := (h.2.add_odd odd_one).mul (h.1.add_odd odd_one)
    have := subsingleton_ker_signDefect_int h₁
    obtain ⟨e₂⟩ := nonempty_coker_signDefect_int h₁
    exact ⟨LinearEquiv.prodComm ℤ _ _ ≪≫ₗ (equivProdOfSubsingleton ℤ _ _).symm ≪≫ₗ
      InDegree.congr ℤ e₂ ≪≫ₗ (IntegralPart.equivOfEven h i).symm⟩

/-- The direct sum over the numbers `1 ≤ t ≤ K` as a product. -/
def directSumIccEquiv (R : Type) [Ring R] (G : ℕ → Type) [∀ t, AddCommGroup (G t)]
    [∀ t, Module R (G t)] (K : ℕ) : (⨁ t : Icc 1 K, G t) ≃ₗ[R] ∀ s : Fin K, G (s + 1) :=
  DirectSum.linearEquivFunOnFintype R (Icc 1 K) (fun t => G t) ≪≫ₗ
    LinearEquiv.ofLinearMap
      (LinearMap.pi fun s : Fin K => LinearMap.proj
        (⟨s + 1, mem_Icc.2 ⟨by omega, by omega⟩⟩ : Icc 1 K))
      (LinearMap.pi fun t : Icc 1 K =>
        (LinearEquiv.cast (R := R) (M := G) (show t.1 - 1 + 1 = t.1 from
          Nat.sub_add_cancel (mem_Icc.1 t.2).1)).toLinearMap ∘ₗ LinearMap.proj
            (⟨t.1 - 1, by have := mem_Icc.1 t.2; omega⟩ : Fin K))
      (LinearMap.ext fun f => funext fun s => rfl)
      (LinearMap.ext fun f => funext fun ⟨t, ht⟩ => by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 ht).1
        rfl)

variable (m n) in
/-- The part of degree `i` over the integers. -/
theorem nonempty_cohomologyPart_int_equiv (i : ℕ) :
    Nonempty (CohomologyPart m n ℤ i ≃ₗ[ℤ]
      (⨁ t : Icc 1 ((m - 2) / 3), IntegralPart t m n i) × LastPart m n ℤ i) := by
  let e (s : Fin ((m - 2) / 3)) := (nonempty_integralPart_equiv (s + 1) m n i).some
  let e₁ : (BelowPart m n ℤ ((m - 2) / 3) i × TopPart m n ℤ ((m - 2) / 3) i) ≃ₗ[ℤ]
      ∀ s : Fin ((m - 2) / 3), InDegree (LinearMap.ker
        (signDefect m n ℤ (ModuleCat.of ℤ ℤ) (s + 1))) ((s + 1) * (n - 3)) i ×
          InDegree (ModuleCat.of ℤ ℤ ⧸ LinearMap.range
            (signDefect m n ℤ (ModuleCat.of ℤ ℤ) (s + 1))) ((s + 1) * (n - 3) + 1) i :=
    { toFun := fun f s => (f.1 s, f.2 s)
      invFun := fun f => (fun s => (f s).1, fun s => (f s).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨(e₁ ≪≫ₗ LinearEquiv.piCongrRight e ≪≫ₗ
    (directSumIccEquiv ℤ (fun t => IntegralPart t m n i) _).symm).prodCongr
      (LinearEquiv.refl ℤ _)⟩

/-- **The reduced integral cohomology of `Hom(C_m, K_n)`** in the degrees `i ≥ 0`, for `m ≥ 3` and
`n ≥ 4`. -/
theorem nonempty_reducedCohomology_coloringSpace_int_equiv (hm : 3 ≤ m) (hn : 4 ≤ n) (i : ℕ) :
    Nonempty (augCellCohomology ℤ ℤ (TopCat.toSSet.obj (TopCat.of (ColoringSpace m n))) i ≃ₗ[ℤ]
      (⨁ t : Icc 1 ((m - 2) / 3), IntegralPart t m n i) × LastPart m n ℤ i) := by
  obtain ⟨e⟩ := nonempty_reducedCohomology_coloringSpace_equiv ℤ hm hn i
  obtain ⟨e'⟩ := nonempty_cohomologyPart_int_equiv m n i
  exact ⟨e ≪≫ₗ e'⟩

/-- **The integral cohomology of `Hom(C_m, K_n)`** in the degrees `i ≥ 1`, for `m ≥ 3`, `n ≥ 4`. -/
theorem nonempty_cohomology_coloringSpace_int_equiv (hm : 3 ≤ m) (hn : 4 ≤ n) {i : ℕ}
    (hi : 1 ≤ i) : Nonempty (Postnikov.H (ColoringSpace m n) (ModuleCat.of ℤ ℤ) i ≃ₗ[ℤ]
      (⨁ t : Icc 1 ((m - 2) / 3), IntegralPart t m n i) × LastPart m n ℤ i) := by
  obtain ⟨e⟩ := nonempty_cohomology_coloringSpace_equiv ℤ hm hn hi
  obtain ⟨e'⟩ := nonempty_cohomologyPart_int_equiv m n i
  exact ⟨e ≪≫ₗ e'⟩

end Integers

end TopComb.HomComplex
