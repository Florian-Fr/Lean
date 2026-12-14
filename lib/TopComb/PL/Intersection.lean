module

public import TopComb.PL.Cochain
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# General-position PL maps, intersection numbers, and `φ_f`

Let `K : Cx N` and `f : |K| → ℝ^d`. For a cell `μ = μ₁ × ⋯ × μ_r` of `Π_r^{d₁,…,d_r}(K)` of
dimension `(r-1)d`, [paper, (5.2)] defines the equivariant obstruction cocycle by the
2-intersection number
`φ_f(μ) = (f(μ₁) × ⋯ × f(μ_r)) · D_r(ℝ^d)` with the diagonal `D_r(ℝ^d) ⊆ (ℝ^d)^r`
(following [MW14, Lem. 41(b)]).

## Encoding

* `interPts f σ`: the `r`-fold coincidences `(x₁, …, x_r) ∈ σ₁ × ⋯ × σ_r`, `f x₁ = ⋯ = f x_r`.
  They are recorded by their preimages.
* `localSign f σ x`: the sign of the intersection of `f^{×r}(σ₁ × ⋯ × σ_r)` with `D_r(ℝ^d)` at
  `f^{×r}(x)`. It is the sign of the determinant of the `rd` vectors
  * `(0, …, ∂_{e_v - e_{v₀}} f(xᵢ), …, 0)` (block `i`) for `i = 1, …, r` and the vertices
    `v₀ < v` of `σᵢ` in increasing order (tangent vectors of `f^{×r}(σ)` in the product
    orientation, each simplex oriented by its edge vectors from its least vertex), followed by
  * `(e_k, …, e_k)` for `k = 1, …, d` (the diagonal),

  against the standard basis of `(ℝ^d)^r` ordered lexicographically. The columns are indexed by
  `colSet`, a finset of the linear order `Lex (WithTop (Fin r) × ℕ)` (the diagonal block is `⊤`).
  `localSign` is `0` if the column count is not `rd`.
* `IsGP K dd f` is general position in the form used by [paper, §§5–7]: `f` is PL on `|K|`;
  `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for the cells `σ` of `Π` of dimension `< (r-1)d`; and for the cells
  of dimension `(r-1)d` the coincidences are finitely many, lie in the open faces, where `f` is
  affine, and are transverse (`localSign ≠ 0`). These are the standard consequences of general
  position for PL maps that §§5–7 use; see `PLApproxStatement` for the approximation statement.
* `interNum f σ = ∑_{x} localSign f σ x` and `phi K dd f`, the cochain `φ_f`.

`localSign_tupAct` is the orientation computation behind equivariance: permuting the factors
by `π` permutes the row blocks (sign `(sign π)^d`) and the column blocks (sign
`blockSign (dims σ) π`). Hence `φ_f ∈ C^{(r-1)d}_{𝔖_r}(Π; ±ℤ)` (`isEquivariant_phi`).

Any other orientation convention for the cells or for `D_r(ℝ^d)` changes `φ_f` on the top cells
by a sign that is constant on an `𝔖_r`-orbit of dimension vectors. All top cells have dimension
vector a permutation of `(d₁, …, d_r)`, so this is a global sign and does not affect whether
`φ_f` is a coboundary. The same holds for the paper's `r`-intersection numbers
[paper, (5.3)].
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-! ### PL maps and coincidences -/

/-- The open face `relint σ ⊆ Δ_N`: points of `Δ_N` with support exactly `σ`. -/
def openFace (σ : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  {x | x ∈ Simplex N ∧ supp x = σ}

/-- `f` is PL on `|K|`: there are finitely many geometric simplices covering `|K|` on each of
which `f` is affine. -/
def IsPLOn (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∃ T : Finset (Finset (Fin (N + 1) → ℝ)),
    (∀ P ∈ T, AffineIndependent ℝ ((↑) : P → Fin (N + 1) → ℝ)) ∧
    (⋃ P ∈ T, convexHull ℝ (P : Set (Fin (N + 1) → ℝ))) = K.space ∧
    ∀ P ∈ T, ∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), Set.EqOn f g (convexHull ℝ ↑P)

/-- `f` agrees with an affine map on a neighbourhood of `x` in the closed face `σ`. -/
def IsAffineNear (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Finset (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) : Prop :=
  ∃ ε > 0, ∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), ∀ z ∈ face σ, dist z x < ε → f z = g z

/-- The `r`-fold coincidences of `f` on `σ₁, …, σ_r`: tuples `xᵢ ∈ σᵢ` with a common image. -/
def interPts (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) :
    Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | (∀ i, x i ∈ face (σ i)) ∧ ∀ i j, f (x i) = f (x j)}

theorem imagesMeet_iff_interPts_nonempty (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin r → Finset (Fin (N + 1))) : ImagesMeet f σ ↔ (interPts f σ).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    choose x hx hfx using hy
    exact ⟨x, hx, fun i j => by rw [hfx i, hfx j]⟩
  · rintro ⟨x, hx, hfx⟩
    cases r with
    | zero => exact ⟨0, fun i => i.elim0⟩
    | succ r => exact ⟨f (x 0), fun i => ⟨x i, hx i, hfx i 0⟩⟩

theorem interPts_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) :
    interPts f (tupAct π σ) = tupAct π '' interPts f σ := by
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    refine ⟨tupAct π.symm x, ⟨fun i => ?_, fun i j => ?_⟩, tupAct_tupAct_symm π x⟩
    · simpa using hx (π i)
    · simpa using hfx (π i) (π j)
  · rintro ⟨y, ⟨hy, hfy⟩, rfl⟩
    exact ⟨fun i => hy _, fun i j => hfy _ _⟩

/-! ### The local intersection sign -/

/-- The least vertex of `s` (`0` if `s` is empty). -/
def minV (s : Finset (Fin (N + 1))) : Fin (N + 1) :=
  if h : s.Nonempty then s.min' h else 0

/-- The standard basis vector `e_n` of `ℝ^{N+1}` (zero if `n > N`). -/
def vertVec (n : ℕ) : Fin (N + 1) → ℝ :=
  fun w => if (w : ℕ) = n then 1 else 0

/-- Column labels: `(i, v)` for the tangent direction `e_v - e_{v₀}` of the `i`-th factor, and
`(⊤, k)` for the `k`-th diagonal direction; ordered lexicographically. -/
abbrev ColIdx (r : ℕ) := Lex (WithTop (Fin r) × ℕ)

/-- The column labels of the intersection matrix of `σ`. -/
def colSet (d : ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Finset (ColIdx r) :=
  (univ.biUnion fun j : Fin r =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ))) ∪
    (univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))

/-- The column with label `c`, as a vector of `(ℝ^d)^r = ℝ^{Fin r × Fin d}`. -/
def colVec (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) (c : ColIdx r) : Fin r × Fin d → ℝ := fun a =>
  if (ofLex c).1 = ⊤ then (if (a.2 : ℕ) = (ofLex c).2 then 1 else 0)
  else if (ofLex c).1 = (a.1 : WithTop (Fin r)) then
    lineDeriv ℝ f (x a.1) (vertVec (ofLex c).2 - vertVec (minV (σ a.1) : ℕ)) a.2
  else 0

/-- The intersection matrix: column `b` is the `b`-th column label in increasing order, where
`Fin r × Fin d` is ordered lexicographically (`finProdFinEquiv`). -/
def interMatrix (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) (h : #(colSet d σ) = r * d) :
    Matrix (Fin r × Fin d) (Fin r × Fin d) ℝ :=
  Matrix.of fun a b => colVec f σ x ((colSet d σ).orderEmbOfFin h (finProdFinEquiv b)) a

/-- The sign of the 2-intersection of `f^{×r}(σ₁ × ⋯ × σ_r)` with the diagonal `D_r(ℝ^d)` at the
coincidence `x`. -/
def localSign (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) : ℤ :=
  if h : #(colSet d σ) = r * d then ((SignType.sign (interMatrix f σ x h).det : SignType) : ℤ)
  else 0

/-! ### Auxiliary lemmas for the local sign -/

/-- `dim σᵢ` is the number of edge directions `e_v - e_{v₀}` of `σᵢ`. -/
theorem card_erase_minV (s : Finset (Fin (N + 1))) : #(s.erase (minV s)) = #s - 1 := by
  by_cases h : s.Nonempty
  · rw [card_erase_of_mem]
    simp only [minV, h, dite_true]
    exact min'_mem s h
  · simp [not_nonempty_iff_eq_empty.1 h]

/-- The relabelling `(i, v) ↦ (π i, v)`, `(⊤, k) ↦ (⊤, k)` of the column labels. -/
theorem exists_colPerm (π : Equiv.Perm (Fin r)) : ∃ β : ColIdx r ≃ ColIdx r,
    (∀ (i : Fin r) (n : ℕ),
      β (toLex ((i : WithTop (Fin r)), n)) = toLex (((π i : Fin r) : WithTop (Fin r)), n)) ∧
      ∀ n : ℕ, β (toLex ((⊤ : WithTop (Fin r)), n)) = toLex ((⊤ : WithTop (Fin r)), n) := by
  refine ⟨{ toFun := fun c => toLex ((ofLex c).1.map π, (ofLex c).2)
            invFun := fun c => toLex ((ofLex c).1.map π.symm, (ofLex c).2)
            left_inv := fun c => ?_
            right_inv := fun c => ?_ }, fun i n => rfl, fun n => rfl⟩
  · obtain ⟨⟨p, n⟩, rfl⟩ := toLex.surjective c
    induction p using WithTop.recTopCoe <;> simp
  · obtain ⟨⟨p, n⟩, rfl⟩ := toLex.surjective c
    induction p using WithTop.recTopCoe <;> simp

theorem mem_colSet {σ : Fin r → Finset (Fin (N + 1))} {c : ColIdx r} :
    c ∈ colSet d σ ↔ (∃ j : Fin r, ∃ v ∈ (σ j).erase (minV (σ j)),
      c = toLex ((j : WithTop (Fin r)), (v : ℕ))) ∨
      ∃ k : Fin d, c = toLex ((⊤ : WithTop (Fin r)), (k : ℕ)) := by
  simp only [colSet, mem_union, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro (⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩)
    · exact Or.inl ⟨j, v, hv, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  · rintro (⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩)
    · exact Or.inl ⟨j, v, hv, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

/-- Permuting the factors relabels the columns by `β`. -/
theorem colSet_tupAct (π : Equiv.Perm (Fin r)) (σ : Fin r → Finset (Fin (N + 1)))
    {β : ColIdx r ≃ ColIdx r}
    (hβ : ∀ (i : Fin r) (n : ℕ),
      β (toLex ((i : WithTop (Fin r)), n)) = toLex (((π i : Fin r) : WithTop (Fin r)), n))
    (hβtop : ∀ n : ℕ, β (toLex ((⊤ : WithTop (Fin r)), n)) = toLex ((⊤ : WithTop (Fin r)), n)) :
    colSet d (tupAct π σ) = (colSet d σ).map β.toEmbedding := by
  ext c
  rw [mem_map_equiv, mem_colSet, mem_colSet]
  have hβs : ∀ (i : Fin r) (n : ℕ), β.symm (toLex ((i : WithTop (Fin r)), n)) =
      toLex (((π.symm i : Fin r) : WithTop (Fin r)), n) := by
    intro i n; rw [Equiv.symm_apply_eq, hβ]; simp
  have hβstop : ∀ n : ℕ, β.symm (toLex ((⊤ : WithTop (Fin r)), n)) =
      toLex ((⊤ : WithTop (Fin r)), n) := by
    intro n; rw [Equiv.symm_apply_eq, hβtop]
  constructor
  · rintro (⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩)
    · exact Or.inl ⟨π.symm j, v, hv, by rw [hβs]⟩
    · exact Or.inr ⟨k, by rw [hβstop]⟩
  · rintro (⟨j, v, hv, hc⟩ | ⟨k, hc⟩)
    · rw [Equiv.symm_apply_eq, hβ] at hc
      subst hc
      exact Or.inl ⟨π j, v, by simpa using hv, rfl⟩
    · rw [Equiv.symm_apply_eq, hβtop] at hc
      exact Or.inr ⟨k, hc⟩

/-- Permuting the factors permutes the column entries by blocks. -/
theorem colVec_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ)
    {β : ColIdx r ≃ ColIdx r}
    (hβ : ∀ (i : Fin r) (n : ℕ),
      β (toLex ((i : WithTop (Fin r)), n)) = toLex (((π i : Fin r) : WithTop (Fin r)), n))
    (hβtop : ∀ n : ℕ, β (toLex ((⊤ : WithTop (Fin r)), n)) = toLex ((⊤ : WithTop (Fin r)), n))
    (c : ColIdx r) (a : Fin r × Fin d) :
    colVec f (tupAct π σ) (tupAct π x) (β c) a = colVec f σ x c (π.symm a.1, a.2) := by
  obtain ⟨⟨p, n⟩, rfl⟩ := toLex.surjective c
  induction p using WithTop.recTopCoe with
  | top => rw [hβtop]; simp [colVec]
  | coe i => rw [hβ]; simp [colVec, Equiv.eq_symm_apply]

/-- The sign of the permutation of `Fin n` induced by a bijection `e` between finite subsets of a
linear order, counted by inversions. -/
theorem sign_orderIso_trans {α : Type*} [LinearOrder α] {n : ℕ} {s t : Finset α}
    (hs : #s = n) (ht : #t = n) (e : α ≃ α) (he : ∀ c, c ∈ s ↔ e c ∈ t) :
    ((Equiv.Perm.sign (((s.orderIsoOfFin hs).toEquiv.trans (e.subtypeEquiv he)).trans
      (t.orderIsoOfFin ht).toEquiv.symm) : ℤˣ) : ℤ) =
      ∏ c ∈ s, ∏ c' ∈ s, (if c < c' ∧ e c' < e c then -1 else 1) := by
  set τ : Equiv.Perm (Fin n) := ((s.orderIsoOfFin hs).toEquiv.trans (e.subtypeEquiv he)).trans
      (t.orderIsoOfFin ht).toEquiv.symm with hτ
  have key : ∀ k, t.orderEmbOfFin ht (τ k) = e (s.orderEmbOfFin hs k) := by
    intro k
    rw [← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply]
    simp [τ]
  have hlt : ∀ i j, τ i < τ j ↔ e (s.orderEmbOfFin hs i) < e (s.orderEmbOfFin hs j) := by
    intro i j; rw [← key, ← key]; exact (t.orderEmbOfFin ht).lt_iff_lt.symm
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.prod_map]
  simp_rw [Finset.prod_map]
  rw [Finset.prod_comm]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.filter_gt_eq_Iio, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, OrderEmbedding.lt_iff_lt]
  by_cases hij : i < j
  · have hne : e (s.orderEmbOfFin hs i) ≠ e (s.orderEmbOfFin hs j) := by
      simpa using hij.ne
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hij, hlt, h, h.not_gt]
    · simp [hij, hlt, h, h.not_gt]
  · simp [hij]

theorem colIdx_lt_iff (π : Equiv.Perm (Fin r)) (i j : Fin r) (v w : ℕ) :
    (toLex ((i : WithTop (Fin r)), v) < toLex ((j : WithTop (Fin r)), w) ∧
      toLex (((π j : Fin r) : WithTop (Fin r)), w) < toLex (((π i : Fin r) : WithTop (Fin r)), v)) ↔
      i < j ∧ π j < π i := by
  simp only [Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_coe, WithTop.coe_inj]
  by_cases hij : i = j
  · subst hij
    simp only [lt_self_iff_false, true_and, false_or, and_false, iff_false, not_and]
    intro h1 h2
    exact absurd (h1.trans h2) (lt_irrefl _)
  · have hπ : π j ≠ π i := fun h => hij (π.injective h).symm
    simp [hij, hπ]

/-- The inversion count of the column relabelling is the block sign. -/
theorem prod_colSet_eq_blockSign (π : Equiv.Perm (Fin r)) (σ : Fin r → Finset (Fin (N + 1)))
    {β : ColIdx r ≃ ColIdx r}
    (hβ : ∀ (i : Fin r) (n : ℕ),
      β (toLex ((i : WithTop (Fin r)), n)) = toLex (((π i : Fin r) : WithTop (Fin r)), n))
    (hβtop : ∀ n : ℕ, β (toLex ((⊤ : WithTop (Fin r)), n)) = toLex ((⊤ : WithTop (Fin r)), n)) :
    ∏ c ∈ colSet d σ, ∏ c' ∈ colSet d σ, (if c < c' ∧ β c' < β c then (-1 : ℤ) else 1) =
      blockSign (dims σ) π := by
  set E : Fin r → Finset (Fin (N + 1)) := fun j => (σ j).erase (minV (σ j)) with hE
  set A := univ.biUnion fun j : Fin r =>
    (E j).image fun v : Fin (N + 1) => toLex ((j : WithTop (Fin r)), (v : ℕ)) with hA
  set T := (univ : Finset (Fin d)).image
    fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ)) with hT
  have hcol : colSet d σ = A ∪ T := rfl
  have hdisj : Disjoint A T := by
    rw [disjoint_left]
    simp only [hA, hT, mem_biUnion, mem_image, mem_univ, true_and]
    rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
    simp at hk
  have hpd : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun j =>
      (E j).image fun v : Fin (N + 1) => toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    exact hij h.1.symm
  have hinj : ∀ j : Fin r,
      Function.Injective fun v : Fin (N + 1) => toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro j v w h
    simpa [Fin.val_inj] using h
  have hT1 : ∀ c ∈ T, ∏ c' ∈ A ∪ T, (if c < c' ∧ β c' < β c then (-1 : ℤ) else 1) = 1 := by
    intro c hc
    apply prod_eq_one
    intro c' hc'
    simp only [hT, mem_image, mem_univ, true_and] at hc
    obtain ⟨k, rfl⟩ := hc
    rcases mem_union.1 hc' with hc' | hc'
    · simp only [hA, mem_biUnion, mem_image, mem_univ, true_and] at hc'
      obtain ⟨j, v, _, rfl⟩ := hc'
      simp [Prod.Lex.toLex_lt_toLex]
    · simp only [hT, mem_image, mem_univ, true_and] at hc'
      obtain ⟨k', rfl⟩ := hc'
      rw [hβtop, hβtop]
      simp only [ite_eq_right_iff, and_imp]
      intro h1 h2
      exact absurd (h1.trans h2) (lt_irrefl _)
  have hAT : ∀ c ∈ A, ∏ c' ∈ T, (if c < c' ∧ β c' < β c then (-1 : ℤ) else 1) = 1 := by
    intro c hc
    apply prod_eq_one
    intro c' hc'
    simp only [hA, mem_biUnion, mem_image, mem_univ, true_and] at hc
    obtain ⟨j, v, _, rfl⟩ := hc
    simp only [hT, mem_image, mem_univ, true_and] at hc'
    obtain ⟨k', rfl⟩ := hc'
    rw [hβtop, hβ]
    simp [Prod.Lex.toLex_lt_toLex]
  rw [hcol, prod_union hdisj, prod_congr rfl hT1, prod_const_one, mul_one]
  rw [prod_congr rfl fun c hc => by rw [prod_union hdisj, hAT c hc, mul_one]]
  rw [prod_biUnion hpd]
  simp_rw [prod_image fun v _ w _ h => hinj _ h]
  rw [hA]
  simp_rw [prod_biUnion hpd, prod_image fun v _ w _ h => hinj _ h, hβ, colIdx_lt_iff, prod_const]
  rw [blockSign]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  simp only [hE, card_erase_minV, dims]
  split_ifs
  · rw [← pow_mul, mul_comm]
  · simp

theorem sign_units_cast (u : ℤˣ) : ((SignType.sign ((u : ℤ) : ℝ) : SignType) : ℤ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem card_colSet (σ : Fin r → Finset (Fin (N + 1))) : #(colSet d σ) = prodDim σ + d := by
  have hdisj : Disjoint (univ.biUnion fun j : Fin r =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)))
      ((univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
    rw [disjoint_left]
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
    simp at hk
  have hpd : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun j =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    exact hij h.1.symm
  rw [colSet, card_union_of_disjoint hdisj, card_biUnion hpd,
    card_image_of_injective _ (fun k k' h => by simpa [Fin.val_inj] using h), card_univ,
    Fintype.card_fin, prodDim]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [card_image_of_injective _ (fun v w h => by simpa [Fin.val_inj] using h), dims,
    card_erase_minV]

theorem localSign_eq_one_or {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} {x : Fin r → Fin (N + 1) → ℝ}
    (h : localSign f σ x ≠ 0) : localSign f σ x = 1 ∨ localSign f σ x = -1 := by
  unfold localSign at h ⊢
  split_ifs at h ⊢ with hc
  · generalize SignType.sign (interMatrix f σ x hc).det = s at h ⊢
    cases s <;> simp_all
  · exact absurd rfl h

/-- Orientation behaviour of the local sign under permuting the factors. -/
theorem localSign_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ) :
    localSign f (tupAct π σ) (tupAct π x) = twist d π σ * localSign f σ x := by
  obtain ⟨β, hβ, hβtop⟩ := exists_colPerm π
  have hcol := colSet_tupAct (d := d) π σ hβ hβtop
  have hmem : ∀ c, c ∈ colSet d σ ↔ β c ∈ colSet d (tupAct π σ) := by
    intro c; rw [hcol]; simp
  unfold localSign
  by_cases h : #(colSet d σ) = r * d
  swap
  · have h' : ¬ #(colSet d (tupAct π σ)) = r * d := by rwa [hcol, card_map]
    simp [h, h']
  have h' : #(colSet d (tupAct π σ)) = r * d := by rwa [hcol, card_map]
  simp only [h, h', dite_true]
  set τ₁ : Equiv.Perm (Fin (r * d)) := (((colSet d σ).orderIsoOfFin h).toEquiv.trans
    (β.subtypeEquiv hmem)).trans ((colSet d (tupAct π σ)).orderIsoOfFin h').toEquiv.symm with hτ₁
  have key : ∀ k, (colSet d (tupAct π σ)).orderEmbOfFin h' (τ₁ k) =
      β ((colSet d σ).orderEmbOfFin h k) := by
    intro k
    rw [← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply]
    simp [τ₁]
  set τ : Equiv.Perm (Fin r × Fin d) := finProdFinEquiv.symm.permCongr τ₁.symm with hτ
  set ρ : Equiv.Perm (Fin r × Fin d) := Equiv.prodCongrLeft fun _ => π.symm with hρ
  have hM : interMatrix f (tupAct π σ) (tupAct π x) h' =
      ((interMatrix f σ x h).submatrix ρ id).submatrix id τ := by
    ext a b
    simp only [interMatrix, Matrix.submatrix_apply, Matrix.of_apply, id]
    have : (colSet d (tupAct π σ)).orderEmbOfFin h' (finProdFinEquiv b) =
        β ((colSet d σ).orderEmbOfFin h (finProdFinEquiv (τ b))) := by
      rw [← key]
      simp only [τ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [this, colVec_tupAct f π σ x hβ hβtop]
    rfl
  rw [hM, Matrix.det_permute', Matrix.det_permute]
  have hsτ : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) = blockSign (dims σ) π := by
    rw [hτ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm, hτ₁, sign_orderIso_trans,
      prod_colSet_eq_blockSign π σ hβ hβtop]
  have hsρ : ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) ^ d := by
    rw [hρ, Equiv.Perm.sign_prodCongrLeft]; simp
  rw [sign_mul, sign_mul]
  push_cast [sign_units_cast]
  rw [twist, ← hsτ, ← hsρ]
  ring

/-- Sanity check: at a point of the open face where `f` is affine, the block columns are the
derivatives of the affine map along the edge directions `e_v - e_u` of the face. -/
theorem lineDeriv_eq_of_isAffineNear {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ openFace σ)
    {ε : ℝ} (hε : 0 < ε) {g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (hg : ∀ z ∈ face σ, dist z x < ε → f z = g z) {u v : Fin (N + 1)} (hu : u ∈ σ) (hv : v ∈ σ) :
    lineDeriv ℝ f x (vertVec (v : ℕ) - vertVec (u : ℕ)) =
      g.linear (vertVec (v : ℕ) - vertVec (u : ℕ)) := by
  obtain ⟨⟨hx0, hx1⟩, hxs⟩ := hx
  have hpos : ∀ u ∈ σ, 0 < x u := by
    intro u hu
    have : u ∈ supp x := hxs ▸ hu
    simp only [supp, mem_filter, mem_univ, true_and] at this
    exact lt_of_le_of_ne (hx0 u) (Ne.symm this)
  have hzero : ∀ n ∉ σ, x n = 0 := by
    intro n hn
    by_contra h
    exact hn (hxs ▸ (by simp [supp, h] : n ∈ supp x))
  set w : Fin (N + 1) → ℝ := vertVec (v : ℕ) - vertVec (u : ℕ) with hw
  have hwn : ∀ n, w n = (if n = v then 1 else 0) - (if n = u then 1 else 0) := by
    intro n; simp [hw, vertVec, Fin.val_inj]
  set δ := min (min (x u) (x v)) ε with hδ
  have hδpos : 0 < δ := lt_min (lt_min (hpos u hu) (hpos v hv)) hε
  have hfg : ∀ t : ℝ, |t| < δ → f (x + t • w) = g x + t • g.linear w := by
    intro t ht
    have htu : |t| < x u := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
    have htv : |t| < x v := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
    have htε : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
    rw [hg]
    · rw [show x + t • w = t • w +ᵥ x from (vadd_eq_add _ _).trans (add_comm _ _).symm,
        AffineMap.map_vadd, vadd_eq_add, map_smul, add_comm]
    · refine ⟨⟨fun n => ?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwn]
        have := hx0 n
        have h1 := neg_abs_le t
        have h2 := le_abs_self t
        split_ifs with h3 h4 h4
        · linarith
        · subst h3; linarith
        · subst h4; linarith
        · linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hwn, Finset.sum_sub_distrib, hx1, Finset.sum_ite_eq', mem_univ,
          ite_true]
        ring
      · intro n hn
        by_contra hnσ
        have hnu : n ≠ u := fun h => hnσ (h ▸ hu)
        have hnv : n ≠ v := fun h => hnσ (h ▸ hv)
        simp only [supp, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hn
        apply hn
        simp [hwn, hnu, hnv, hzero n hnσ]
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hw1 : ‖w‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun n => ?_
        rw [hwn, Real.norm_eq_abs]
        split_ifs <;> norm_num
      calc |t| * ‖w‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg t)
        _ < ε := by rw [mul_one]; exact htε
  apply HasLineDerivAt.lineDeriv
  have hlin : HasDerivAt (fun t : ℝ => g x + t • g.linear w) (g.linear w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g.linear w)).const_add (g x)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  exact hfg t ht

/-! ### General position, intersection numbers, and `φ_f` -/

/-- `f : |K| → ℝ^d` is a *general-position PL map* for `Π_r^{d₁,…,d_r}(K)`; see the module
docstring. -/
def IsGP (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  IsPLOn K f ∧ ContinuousOn f K.space ∧
    (∀ σ, IsPiCell K dd σ → prodDim σ < (r - 1) * d → interPts f σ = ∅) ∧
    ∀ σ, IsCell K dd ((r - 1) * d) σ → (interPts f σ).Finite ∧
      ∀ x ∈ interPts f σ,
        (∀ i, x i ∈ openFace (σ i) ∧ IsAffineNear f (σ i) (x i)) ∧ localSign f σ x ≠ 0

/-- The intersection number `∑_x localSign f σ x` over the `r`-fold coincidences. -/
def interNum (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) : ℤ :=
  ∑ᶠ x ∈ interPts f σ, localSign f σ x

open scoped Classical in
/-- The obstruction cocycle `φ_f ∈ C^{(r-1)d}_{𝔖_r}(Π_r^{d₁,…,d_r}(K); ±ℤ)` [paper, (5.2)]. -/
def phi (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Cochain r N :=
  fun μ => if IsCell K dd ((r - 1) * d) μ then interNum f μ else 0

/-- The number of coincidences of `σ` with local sign `s`. -/
def signCount (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) (s : ℤ) :
    ℕ :=
  Set.ncard {x | x ∈ interPts f σ ∧ localSign f σ x = s}

theorem interNum_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) :
    interNum f (tupAct π σ) = twist d π σ * interNum f σ := by
  unfold interNum
  rw [interPts_tupAct, finsum_mem_image (tupAct_injective π).injOn, mul_finsum_mem]
  exact finsum_mem_congr rfl fun x _ => localSign_tupAct f π σ x

theorem isCochain_phi (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    IsCochain K dd ((r - 1) * d) (phi K dd f) := by
  intro μ hμ
  simp [phi, hμ]

/-- `φ_f` is an equivariant cochain [paper, §5]. -/
theorem isEquivariant_phi (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    IsEquivariant d (phi K dd f) := by
  intro π μ
  unfold phi
  by_cases h : IsCell K dd ((r - 1) * d) μ
  · have h' : IsCell K dd ((r - 1) * d) (tupAct π μ) := (isCell_tupAct_iff π).2 h
    simp only [h, h', ite_true]
    exact interNum_tupAct f π μ
  · have h' : ¬ IsCell K dd ((r - 1) * d) (tupAct π μ) := fun h' => h ((isCell_tupAct_iff π).1 h')
    simp [h, h']

theorem IsGP.continuousOn {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) : ContinuousOn f K.space :=
  hf.2.1

theorem IsGP.interPts_eq_empty {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsPiCell K dd σ)
    (hlt : prodDim σ < (r - 1) * d) : interPts f σ = ∅ :=
  hf.2.2.1 σ hσ hlt

theorem IsGP.finite {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsCell K dd ((r - 1) * d) σ) :
    (interPts f σ).Finite :=
  (hf.2.2.2 σ hσ).1

theorem IsGP.localSign_eq_one_or {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsCell K dd ((r - 1) * d) σ) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f σ) :
    localSign f σ x = 1 ∨ localSign f σ x = -1 :=
  TopComb.localSign_eq_one_or ((hf.2.2.2 σ hσ).2 x hx).2

theorem IsGP.interPts_eq_union {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsCell K dd ((r - 1) * d) σ) :
    interPts f σ = {x | x ∈ interPts f σ ∧ localSign f σ x = 1} ∪
      {x | x ∈ interPts f σ ∧ localSign f σ x = -1} := by
  ext x
  constructor
  · intro hx
    rcases hf.localSign_eq_one_or hσ hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

theorem disjoint_signSets (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin r → Finset (Fin (N + 1))) :
    Disjoint {x | x ∈ interPts f σ ∧ localSign f σ x = 1}
      {x | x ∈ interPts f σ ∧ localSign f σ x = -1} := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h1⟩ ⟨_, h2⟩
  rw [h1] at h2
  norm_num at h2

theorem IsGP.ncard_interPts {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsCell K dd ((r - 1) * d) σ) :
    (interPts f σ).ncard = signCount f σ 1 + signCount f σ (-1) := by
  have hfin := hf.finite hσ
  rw [signCount, signCount]
  conv_lhs => rw [hf.interPts_eq_union hσ]
  exact Set.ncard_union_eq (disjoint_signSets f σ) (hfin.subset fun x hx => hx.1)
    (hfin.subset fun x hx => hx.1)

theorem IsGP.interNum_eq {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsCell K dd ((r - 1) * d) σ) :
    interNum f σ = (signCount f σ 1 : ℤ) - signCount f σ (-1) := by
  have hfin := hf.finite hσ
  have hA : {x | x ∈ interPts f σ ∧ localSign f σ x = 1}.Finite := hfin.subset fun x hx => hx.1
  have hB : {x | x ∈ interPts f σ ∧ localSign f σ x = -1}.Finite :=
    hfin.subset fun x hx => hx.1
  rw [interNum, hf.interPts_eq_union hσ, finsum_mem_union (disjoint_signSets f σ) hA hB,
    finsum_mem_congr rfl fun x (hx : x ∈ {x | x ∈ interPts f σ ∧ localSign f σ x = 1}) => hx.2,
    finsum_mem_congr rfl fun x (hx : x ∈ {x | x ∈ interPts f σ ∧ localSign f σ x = -1}) => hx.2,
    finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB, signCount,
    signCount, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB]
  simp [sub_eq_add_neg]

/-- Vanishing intersection number: the coincidences come in pairs of opposite signs, so if there
is one, there are two of opposite signs [paper, proof of Thm. 7.1]. -/
theorem IsGP.exists_opposite {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsCell K dd ((r - 1) * d) σ)
    (h0 : interNum f σ = 0) (hne : (interPts f σ).Nonempty) :
    ∃ x ∈ interPts f σ, ∃ y ∈ interPts f σ, localSign f σ x = 1 ∧ localSign f σ y = -1 := by
  have h1 := hf.interNum_eq hσ
  have h2 := hf.ncard_interPts hσ
  have hpos : 0 < (interPts f σ).ncard := (Set.ncard_pos (hf.finite hσ)).2 hne
  have hA : signCount f σ 1 ≠ 0 := by omega
  have hB : signCount f σ (-1) ≠ 0 := by omega
  obtain ⟨x, hx, hx1⟩ := Set.nonempty_of_ncard_ne_zero hA
  obtain ⟨y, hy, hy1⟩ := Set.nonempty_of_ncard_ne_zero hB
  exact ⟨x, hx, y, hy, hx1, hy1⟩

end TopComb

end
