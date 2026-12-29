module

public import Mathlib.Data.Multiset.Antidiagonal
public import TopComb.GraphAsymptotics.PaddedContent
public import TopComb.GraphAsymptotics.Truncation

/-!
# Letter modules with padded bounded dimensions

This file studies the letter modules whose dimensions, as a function of the content, are padded
bounded with an exponent `d`: for every `α` the dimension for the content `paddedContent k α` lies
in `O(k ^ (card α + d - 1))`. For `d ≥ 1` this property is preserved by the functors `Tor_p`.

For the tensor product of two graded vector spaces, the dimension is the convolution of the
dimensions. The convolution of two functions with exponents `d` and `d'` has the exponent `d + d'`.

## Main definitions

* `TopComb.GraphAsymptotics.multisetConvolution a b`: the convolution of two functions on multisets.
* `TopComb.GraphAsymptotics.HasPaddedDim d M`: the dimensions of `M` are padded bounded.

## Main results

* `TopComb.GraphAsymptotics.IsPaddedBounded.multisetConvolution`: the exponent of a convolution.
* `TopComb.GraphAsymptotics.HasPaddedDim.homology_iteratedCone`,
  `TopComb.GraphAsymptotics.HasPaddedDim.coneTor`: iterated cones preserve the bound for `d ≥ 1`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module HomologicalComplex

universe u

namespace TopComb.GraphAsymptotics

/-! ### Convolutions -/

section Convolution

variable {a b : Multiset ℕ → ℕ} {d d' : ℕ}

/-- **The convolution** `c ↦ ∑ a c₁ * b c₂`, where the sum is over the different pairs of multisets
with `c₁ + c₂ = c`. -/
def multisetConvolution (a b : Multiset ℕ → ℕ) (c : Multiset ℕ) : ℕ :=
  ∑ z ∈ c.antidiagonal.toFinset, a z.1 * b z.2

/-- The number of ways to write `j` as an ordered sum of `x + y` natural numbers. -/
theorem sum_multichoose_mul_multichoose (x y j : ℕ) :
    ∑ z ∈ Finset.antidiagonal j, x.multichoose z.1 * y.multichoose z.2 =
      (x + y).multichoose j := by
  induction x generalizing j with
  | zero =>
    rw [zero_add, Finset.sum_eq_single (0, j)]
    · simp
    · rintro ⟨i, i'⟩ h h'
      cases i with
      | zero => simp_all
      | succ i => simp
    · simp
  | succ x ih =>
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Finset.Nat.sum_antidiagonal_succ, Nat.multichoose_zero_right, one_mul]
      simp only [Nat.multichoose_succ_succ, add_mul, Finset.sum_add_distrib]
      rw [show x + 1 + y = x + y + 1 by omega] at ihj ⊢
      rw [Nat.multichoose_succ_succ, ← ihj, ← ih, Finset.Nat.sum_antidiagonal_succ,
        Nat.multichoose_zero_right, one_mul, add_assoc]

/-- The convolution for a content with `j` zeros. -/
theorem multisetConvolution_padZeros (a b : Multiset ℕ → ℕ) (j : ℕ) (α : Multiset ℕ) :
    multisetConvolution a b (padZeros j α) = ∑ z ∈ α.antidiagonal.toFinset,
      ∑ i ∈ Finset.antidiagonal j, a (padZeros i.1 z.1) * b (padZeros i.2 z.2) := by
  rw [multisetConvolution, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => (padZeros x.2.1 x.1.1, padZeros x.2.2 x.1.2))
    (fun x hx => ?_) (fun x _ y _ h => ?_) (fun z hz => ?_) (fun _ _ => rfl)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    rw [Multiset.mem_toFinset, Multiset.mem_antidiagonal] at h1 ⊢
    rw [← padZeros_add, h1, Finset.mem_antidiagonal.1 h2]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := padZeros_inj.1 h1
    obtain ⟨h5, h6⟩ := padZeros_inj.1 h2
    exact Prod.ext (Prod.ext h4 h6) (Prod.ext h3 h5)
  · obtain ⟨i, β, h1⟩ := exists_padZeros_eq z.1
    obtain ⟨i', γ, h2⟩ := exists_padZeros_eq z.2
    rw [Multiset.mem_toFinset, Multiset.mem_antidiagonal, ← h1, ← h2, ← padZeros_add,
      padZeros_inj] at hz
    exact ⟨((β, γ), (i, i')), Finset.mem_product.2 ⟨by simpa using hz.2, by simpa using hz.1⟩,
      Prod.ext h1 h2⟩

/-- **The exponent of a convolution** is the sum of the exponents. -/
theorem IsPaddedBounded.multisetConvolution (ha : IsPaddedBounded d a)
    (hb : IsPaddedBounded d' b) :
    IsPaddedBounded (d + d') (GraphAsymptotics.multisetConvolution a b) := by
  intro α
  choose C hC using ha
  choose D hD using hb
  refine ⟨∑ z ∈ α.antidiagonal.toFinset, C z.1 * D z.2, fun j => ?_⟩
  rw [multisetConvolution_padZeros, Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  have h1 : Multiset.card z.1 + d + (Multiset.card z.2 + d') = Multiset.card α + (d + d') := by
    rw [← Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hz), Multiset.card_add]
    omega
  rw [← h1, ← sum_multichoose_mul_multichoose, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (Nat.mul_le_mul (hC _ _) (hD _ _)).trans_eq
    (mul_mul_mul_comm _ _ _ _)

end Convolution

/-! ### Letter modules -/

section LetterModule

variable {X : Type u} [Fintype X] {F : Type u} [Field F] {M N : LetterModule X ℕ F} {d d' : ℕ}
  {S : ShortComplex (LetterModule X ℕ F)}

/-- **Padded bounded dimensions**: for every `α` the dimension of `M(paddedContent k α)` lies in
`O(k ^ (card α + d - 1))`. -/
def HasPaddedDim (d : ℕ) (M : LetterModule X ℕ F) : Prop :=
  IsPaddedBounded d fun c => letterDim M ⟨c⟩

namespace HasPaddedDim

theorem congr (h : HasPaddedDim d M) (e : M ≅ N) : HasPaddedDim d N :=
  IsPaddedBounded.mono h fun _ => (letterDim_congr e _).ge

theorem of_isZero (h : IsZero M) : HasPaddedDim d M :=
  IsPaddedBounded.zero.mono fun _ => (letterDim_eq_zero h _).le

theorem of_exact (hS : S.Exact) [∀ c, FiniteDimensional F (S.X₁.obj c)]
    [∀ c, FiniteDimensional F (S.X₃.obj c)] (h₁ : HasPaddedDim d S.X₁)
    (h₃ : HasPaddedDim d S.X₃) : HasPaddedDim d S.X₂ :=
  (IsPaddedBounded.add h₁ h₃).mono fun _ => letterDim_le_of_exact hS _

theorem of_epi (f : M ⟶ N) [Epi f] [∀ c, FiniteDimensional F (M.obj c)] (h : HasPaddedDim d M) :
    HasPaddedDim d N := IsPaddedBounded.mono h fun _ => letterDim_le_of_epi f _

theorem vertexSource (hd : 1 ≤ d) (v : ConeDatum X) [∀ c, FiniteDimensional F (M.obj c)]
    (h : HasPaddedDim d M) : HasPaddedDim d ((vertexSource v).obj M) :=
  ((IsPaddedBounded.shift hd h).const_mul (Fintype.card v.index)).mono fun c =>
    (finrank_vertexSource v M ⟨c⟩).le

/-- **Iterated cones preserve padded bounded dimensions** with an exponent `d ≥ 1`. -/
theorem homology_iteratedCone (hd : 1 ≤ d) (l : List (ConeDatum X))
    {C : ChainComplex (LetterModule X ℕ F) ℕ} [∀ i c, FiniteDimensional F ((C.homology i).obj c)]
    (h : ∀ i, HasPaddedDim d (C.homology i)) (i : ℕ) :
    HasPaddedDim d (((iteratedCone l).obj C).homology i) := by
  induction l generalizing i with
  | nil => exact h i
  | cons v l ih =>
    cases i with
    | zero =>
      exact @HasPaddedDim.of_epi _ _ _ _ _ _ d (natConeι (vertexMap v) ((iteratedCone l).obj C) 0)
        (epi_natConeι_zero (vertexMap v) _) (fun c => finite_homology_iteratedCone l 0 c) (ih 0)
    | succ i =>
      exact .of_exact (natCone_exact₃ (vertexMap v) ((iteratedCone l).obj C) i) (ih (i + 1))
        ((ih i).vertexSource hd v)

/-- For the empty list, `Tor_p` has the dimensions of the module for `p = 0`, and is zero for
`p > 0`. -/
theorem coneTor_nil (h : HasPaddedDim d M) (p : ℕ) : HasPaddedDim d ((coneTor [] p).obj M) := by
  cases p with
  | zero => exact h.congr (coneTorNilIso M).symm
  | succ p => exact .of_isZero (isZero_coneTor [] p.succ_pos M)

/-- **The functors `Tor_p` preserve padded bounded dimensions** with an exponent `d ≥ 1`. -/
theorem coneTor (hd : 1 ≤ d) [∀ c, FiniteDimensional F (M.obj c)] (h : HasPaddedDim d M)
    (l : List (ConeDatum X)) (p : ℕ) : HasPaddedDim d ((coneTor l p).obj M) :=
  homology_iteratedCone hd l (C := (ChainComplex.single₀ _).obj M) h.coneTor_nil p

/-- More vertices preserve padded bounded dimensions of all functors `Tor_p`. -/
theorem coneTor_append (hd : 1 ≤ d) [∀ c, FiniteDimensional F (M.obj c)] {l : List (ConeDatum X)}
    (h : ∀ p, HasPaddedDim d ((GraphAsymptotics.coneTor l p).obj M)) (l' : List (ConeDatum X))
    (p : ℕ) : HasPaddedDim d ((GraphAsymptotics.coneTor (l' ++ l) p).obj M) := by
  have h1 := homology_iteratedCone hd l'
    (C := (iteratedCone l).obj ((ChainComplex.single₀ _).obj M)) h p
  rw [GraphAsymptotics.coneTor, iteratedCone_append]
  exact h1

/-- **The bound for one more vertex, formed first**: it suffices to bound `Tor_r` of the homology of
the cone for this vertex. -/
theorem coneTor_append_singleton [∀ c, FiniteDimensional F (M.obj c)] {w : ConeDatum X}
    (l : List (ConeDatum X))
    (h : ∀ q r, HasPaddedDim d
      ((GraphAsymptotics.coneTor l r).obj ((GraphAsymptotics.coneTor [w] q).obj M))) (p : ℕ) :
    HasPaddedDim d ((GraphAsymptotics.coneTor (l ++ [w]) p).obj M) := by
  let C := (iteratedCone [w]).obj ((ChainComplex.single₀ _).obj M)
  have h2 : ∀ q r, HasPaddedDim d ((GraphAsymptotics.coneTor l r).obj (C.homology q)) := h
  have h1 := (h2 p 0).add (IsPaddedBounded.sum (Finset.range p) fun q _ =>
    (h2 q (p - q)).add (h2 q (p - q + 1)))
  rw [GraphAsymptotics.coneTor, iteratedCone_append]
  exact h1.mono fun c => (letterDim_homology_iteratedCone_le l C p ⟨c⟩).1

end HasPaddedDim

end LetterModule

end TopComb.GraphAsymptotics
