module

public import TopComb.PLTop.Homotopy

@[expose] public section

/-!
# Crossings of a homotopy with the diagonal, and difference cochains

Let `H : f ≃ g` be a homotopy on `|K|` and `τ` a cell of `Π_r^{d₁,…,d_r}(K)` of dimension
`(r-1)d - 1`. The product homotopy `H^{×r}` maps `I × τ`, of dimension `(r-1)d`, to `(ℝ^d)^r`.
A *transverse crossing* is a pair `(t, x) ∈ homInterPts H τ` with `t ∈ (0, 1)` and every `xᵢ` in
the open face `relint τᵢ`, such that near `(t, xᵢ)` the map `(t', z) ↦ H t' z` agrees on
`ℝ × τᵢ` with an affine map. Its sign `crossSign H τ (t, x)` is that of the 2-intersection of
`H^{×r}(I × τ)` with the diagonal `D_r(ℝ^d)`. It is computed like `localSign`
(`PL/Intersection.lean`), with one more column `∂ₜ H^{×r}`, labelled `timeIdx r d = (⊤, d)`.
That label comes after the `d` diagonal columns `(⊤, k)`.

`DifferenceCochainStatement` is tom Dieck's difference cochain [tD87, Lem. II.3.14] with the
identification [MW14, Lem. 41(b)] `d(f, H, g)(τ) = H^{×r}(I × τ) · D_r(ℝ^d)`
([paper, proof of Lemma 5.1, Step 3, (eq:d(tau))]). When `H^{×r}` meets the diagonal on `I × τ` in
finitely many transverse crossings, this intersection number is the sum of their signs. The
sign `κ τ = ±1` collects three orientation conventions: the cell `τ`, the time factor `I`, and
`e = ±d(f, H, g)`. These depend on `τ` only, not on `f`, `g` or `H`. `DifferenceCochainStatement` is
proved: `exists_difference_cochain` (`DiffCochain/Final.lean`).
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- The label of the time column `∂ₜ H^{×r}`; it comes after the diagonal columns `(⊤, k)`,
`k < d`. -/
def timeIdx (r d : ℕ) : ColIdx r := toLex ((⊤ : WithTop (Fin r)), d)

theorem timeIdx_notMem_colSet (σ : Fin r → Finset (Fin (N + 1))) :
    timeIdx r d ∉ colSet d σ := by
  rw [mem_colSet]
  rintro (⟨j, v, -, h⟩ | ⟨k, h⟩)
  · simp [timeIdx] at h
  · simp only [timeIdx, toLex_inj, Prod.mk.injEq, true_and] at h
    exact absurd h (Nat.ne_of_gt k.isLt)

/-- The column labels of the crossing matrix: those of `localSign`, plus the time column. -/
def crossColSet (d : ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Finset (ColIdx r) :=
  insert (timeIdx r d) (colSet d σ)

theorem card_crossColSet (σ : Fin r → Finset (Fin (N + 1))) :
    #(crossColSet d σ) = prodDim σ + d + 1 := by
  rw [crossColSet, card_insert_of_notMem (timeIdx_notMem_colSet σ), card_colSet]

/-- The column with label `c` of the crossing matrix at `p = (t, x)`: the time derivative of
`H^{×r}` for `c = timeIdx r d`, and the column of `localSign` for `H t` otherwise. -/
def crossVec (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) (c : ColIdx r) : Fin r × Fin d → ℝ := fun a =>
  if c = timeIdx r d then deriv (fun t => H t (p.2 a.1) a.2) p.1
  else colVec (H p.1) σ p.2 c a

/-- The crossing matrix; its columns are ordered as in `interMatrix`. -/
def crossMatrix (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) (h : #(crossColSet d σ) = r * d) :
    Matrix (Fin r × Fin d) (Fin r × Fin d) ℝ :=
  Matrix.of fun a b => crossVec H σ p ((crossColSet d σ).orderEmbOfFin h (finProdFinEquiv b)) a

/-- The sign of the crossing of `H^{×r}(I × σ)` with the diagonal at `p = (t, x)`. -/
def crossSign (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1)))
    (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) : ℤ :=
  if h : #(crossColSet d σ) = r * d then
    ((SignType.sign (crossMatrix H σ p h).det : SignType) : ℤ)
  else 0

/-- `p = (t, x)` is a transverse crossing of `H` on `I × σ`: `t ∈ (0, 1)`, each `xᵢ` lies in
the open face `σᵢ`, `H` agrees with an affine map of `(t, z)` near `(t, xᵢ)` on `ℝ × σᵢ`, and the
crossing matrix is nonsingular. -/
def IsTransverseCrossing (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin r → Finset (Fin (N + 1))) (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) : Prop :=
  p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, p.2 i ∈ openFace (σ i)) ∧
    (∀ i, ∃ ε > 0, ∃ A : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      ∀ t z, |t - p.1| < ε → z ∈ face (σ i) → dist z (p.2 i) < ε → H t z = A (t, z)) ∧
    crossSign H σ p ≠ 0

theorem crossSign_eq_one_or {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} {p : ℝ × (Fin r → Fin (N + 1) → ℝ)}
    (h : crossSign H σ p ≠ 0) : crossSign H σ p = 1 ∨ crossSign H σ p = -1 := by
  unfold crossSign at h ⊢
  split_ifs at h ⊢ with hc
  · generalize SignType.sign (crossMatrix H σ p hc).det = s at h ⊢
    cases s <;> simp_all
  · exact absurd rfl h

/-- **Difference cochains, crossing form** (tom Dieck, *Transformation Groups*, Lem. II.3.14,
with [MW14, Lem. 41(b)]; [paper, proof of Lemma 5.1, Step 3]).

Let `r, d ≥ 2`, `dᵢ ≤ d`, `∑ dᵢ = (r-1)d`, and fix `K`. There are signs `κ τ = ±1` with the
following property. Let `f, g` be general-position PL maps `|K| → ℝ^d`, and let `H : f ≃ g` be a
homotopy on `|K|` whose product homotopy misses the diagonal on `I × τ` for every cell `τ` of
`Π_r^{d₁,…,d_r}(K)` of dimension `≤ (r-1)d - 2`. Then there is an equivariant
`((r-1)d - 1)`-cochain `e` with `φ_g = φ_f + δ e`. Moreover
`e(τ) = κ τ · ∑ crossSign` for every cell `τ` of dimension `(r-1)d - 1` on which `H^{×r}` meets
the diagonal in finitely many transverse crossings. Proved: `exists_difference_cochain`.

In tom Dieck's notation, `e = -d(f^{×r}, H^{×r}, g^{×r})`. The value `d(τ)` is the intersection
number `H^{×r}(I × τ) · D_r(ℝ^d)` [paper, (eq:d(tau))], which at transverse affine crossings is the
sum of the local signs. The sign `κ τ` absorbs the orientation of `I × τ` relative to the column
order of `crossMatrix`, and the sign of `e`. The case of no crossings is the vanishing of the
difference cochain on cells that the homotopy keeps off the diagonal. -/
def DifferenceCochainStatement (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 2 ≤ d → (∀ i, dd i ≤ d) → ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N), ∃ κ : (Fin r → Finset (Fin (N + 1))) → ℤ, (∀ τ, κ τ = 1 ∨ κ τ = -1) ∧
      ∀ (f g : (Fin (N + 1) → ℝ) → Fin d → ℝ) (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ),
        IsGP K dd f → IsGP K dd g → IsHomotopyOn K H f g →
        (∀ τ, IsPiCell K dd τ → prodDim τ + 2 ≤ (r - 1) * d → homInterPts H τ = ∅) →
        ∃ e : Cochain r N, IsCochain K dd ((r - 1) * d - 1) e ∧ IsEquivariant d e ∧
          (∀ τ, IsCell K dd ((r - 1) * d - 1) τ → (homInterPts H τ).Finite →
            (∀ p ∈ homInterPts H τ, IsTransverseCrossing H τ p) →
            e τ = κ τ * ∑ᶠ p ∈ homInterPts H τ, crossSign H τ p) ∧
          phi K dd g = phi K dd f + cobdry K dd e

@[deprecated (since := "2026-12-13")] alias DifferenceCochainInput := DifferenceCochainStatement

end TopComb

end
