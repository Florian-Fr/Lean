module

public import TopComb.Tverberg.HellCounting
public import TopComb.TverbergCounts.Basic

/-!
# Numbers of Tverberg partitions and labels in blocks

The definitions for the counting results of arXiv:2610.32086.

* `TopComb.TverbergCounts.tverbergCount`: the number `Tv(a)` of unordered Tverberg partitions;
* `TopComb.TverbergCounts.minTverbergCount`: the smallest number `Tv_r(d)` for affine maps in
  dimension `d`;
* `TopComb.TverbergCounts.Label`: the set `Λ = (𝔽_p^α × [k]) ⊔ {∞_1, …, ∞_s}` of labels, with the
  action of `𝔽_p^α` by translations (`labelAction`);
* `TopComb.TverbergCounts.IsOrientedMatching`: oriented matchings on the vertices of `Δ_n`;
* `TopComb.TverbergCounts.Allowed`: the relation `R_Γ` on `Λ`;
* `TopComb.TverbergCounts.Fits`: the labelings of the vertices whose differences on the pairs of an
  oriented matching lie in prescribed sets;
* `TopComb.TverbergCounts.blockPairs`: the number `X_M(J)`.

A facet of the deleted join is a labeling `J : Fin (n + 1) → Λ`. It is a Tverberg face of `f` if
`TopComb.HellCounting.IsGood f J`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.TverbergCounts

variable {n d r p α k s : ℕ}

/-! ### Numbers of partitions -/

/-- The number `Tv(f)` of unordered Tverberg partitions of `f : Δ_n → ℝ^d` into `r` faces: the sets
of `r` nonempty pairwise disjoint sets of vertices such that the images of the faces have a common
point. The faces need not cover the vertices. -/
def tverbergCount (r : ℕ) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) : ℕ :=
  (ManyTverberg.tverbergSets r n f).ncard

/-- The smallest number `Tv_r(d)` of unordered Tverberg partitions of an affine map
`Δ_{(d+1)(r-1)} → ℝ^d`. -/
def minTverbergCount (r d : ℕ) : ℕ :=
  ⨅ a : (Fin ((d + 1) * (r - 1) + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), tverbergCount r a

/-! ### Labels -/

/-- The set `Λ = (𝔽_p^α × [k]) ⊔ {∞_1, …, ∞_s}` of labels: `k` blocks that are copies of `𝔽_p^α`,
and `s` fixed labels. -/
abbrev Label (p α k s : ℕ) : Type := ((Fin α → ZMod p) × Fin k) ⊕ Fin s

theorem card_label [NeZero p] : Fintype.card (Label p α k s) = k * p ^ α + s := by
  simp [ZMod.card, mul_comm]

/-- The translation of the labels by `g ∈ 𝔽_p^α`: `(u, ι) ↦ (u + g, ι)`, and the fixed labels do not
move. -/
def translate (g : Fin α → ZMod p) : Label p α k s → Label p α k s :=
  Sum.map (fun c => (c.1 + g, c.2)) id

@[simp] theorem translate_inl (g u : Fin α → ZMod p) (i : Fin k) :
    translate (s := s) g (.inl (u, i)) = .inl (u + g, i) := rfl

@[simp] theorem translate_inr (g : Fin α → ZMod p) (l : Fin s) :
    translate (k := k) g (.inr l) = .inr l := rfl

/-- The action of `𝔽_p^α`, written multiplicatively, on the labels by translations. -/
instance labelAction : MulAction (Multiplicative (Fin α → ZMod p)) (Label p α k s) where
  smul g := translate g.toAdd
  one_smul c := by
    change translate 0 c = c
    rcases c with ⟨u, i⟩ | l <;> simp
  mul_smul g h c := by
    change translate (g.toAdd + h.toAdd) c = translate g.toAdd (translate h.toAdd c)
    rcases c with ⟨u, i⟩ | l
    · simp only [translate_inl, add_assoc, add_comm h.toAdd]
    · simp

theorem label_smul_def (g : Multiplicative (Fin α → ZMod p)) (c : Label p α k s) :
    g • c = translate g.toAdd c := rfl

/-! ### Oriented matchings and allowed differences -/

/-- An **oriented matching** on the vertices of `Δ_n`: a set of ordered pairs of distinct vertices
such that every vertex belongs to at most one pair. -/
structure IsOrientedMatching (M : Finset (Fin (n + 1) × Fin (n + 1))) : Prop where
  /-- The two vertices of a pair are distinct. -/
  ne : ∀ e ∈ M, e.1 ≠ e.2
  /-- A vertex belongs to at most one pair. -/
  eq_of_mem : ∀ e ∈ M, ∀ e' ∈ M, ∀ v, (v = e.1 ∨ v = e.2) → (v = e'.1 ∨ v = e'.2) → e = e'

/-- The relation `R_Γ` on the labels: `(c, c') ∈ R_Γ` if one of the labels is a fixed label, or if
`c = (u, ι)`, `c' = (u', ι')` and `u' - u ∈ Γ`. -/
def Allowed (Γ : Set (Fin α → ZMod p)) (c c' : Label p α k s) : Prop :=
  ∀ u i u' i', c = .inl (u, i) → c' = .inl (u', i') → u' - u ∈ Γ

/-- The labeling `J` of the vertices of `Δ_n` satisfies the constraints given by the oriented
matching `M` and the sets `Γ_e`, `e ∈ M`, of allowed differences: the labels of the vertices of the
pair `e` are related by `R_{Γ_e}`. -/
def Fits {M : Finset (Fin (n + 1) × Fin (n + 1))} (Γ : M → Set (Fin α → ZMod p))
    (J : Fin (n + 1) → Label p α k s) : Prop :=
  ∀ e : M, Allowed (Γ e) (J e.1.1) (J e.1.2)

/-- The sets `Γ + h_e`, `e ∈ M`, for a family of translations `h`. -/
def translates {M : Finset (Fin (n + 1) × Fin (n + 1))} (Γ : Set (Fin α → ZMod p))
    (h : M → Fin α → ZMod p) : M → Set (Fin α → ZMod p) :=
  fun e => h e +ᵥ Γ

/-- The number `X_M(J)` of the pairs of `M` whose vertices both have labels in blocks. -/
def blockPairs (M : Finset (Fin (n + 1) × Fin (n + 1))) (J : Fin (n + 1) → Label p α k s) : ℕ :=
  #{e ∈ M | (J e.1).isLeft ∧ (J e.2).isLeft}

variable (p α) in
/-- The set `{0, e_1, …, e_α} ⊆ 𝔽_p^α`. -/
def simplexDifferences : Finset (Fin α → ZMod p) :=
  insert 0 (univ.image fun i => Pi.single i 1)

end TopComb.TverbergCounts
