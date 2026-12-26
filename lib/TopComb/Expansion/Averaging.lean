module

public import TopComb.Expansion.Cochain

/-!
# Lower bounds for expansion by averaging over contractions

A *contraction* of a complex `S` on the faces with `n` vertices assigns to each face `τ` a set
`c τ` of faces with one vertex more such that `∂(c τ) = τ + ∑_{v ∈ τ} c (τ \ {v})` with
coefficients `ℤ/2` (`IsContraction`, stated for cochains). For a cochain `φ` on the faces with `n`
vertices and `ψ τ = ∑_{η ∈ c τ} φ η` this gives `φ + δψ = ∑_{η ∈ c τ} δφ η`, so the distance of `φ`
from the coboundaries is at most the norm of the faces `τ` for which `c τ` meets the support of
`δφ`. Averaging over a family of contractions gives a lower bound for the expansion constant,
`isExpanding_of_contractions`: this is the argument of M. Gromov (2010), and of R. Meshulam and
N. Wallach (arXiv:math/0609773) for the simplex, in the form of Proposition 2.3 of A. Lubotzky,
R. Meshulam, S. Mozes, *Expansion of building-like complexes* (arXiv:1407.6303).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α : Type*} [DecidableEq α] {S : Set (Finset α)} {n : ℕ}

/-- `c` is a contraction of `S` on the faces with `n` vertices: `∂(c τ) = τ + ∑_{v ∈ τ} c (τ \ {v})`
modulo `2` for every such face `τ`, stated as an identity for all cochains. -/
def IsContraction (S : Set (Finset α)) (n : ℕ) (c : Finset α → Finset (Finset α)) : Prop :=
  ∀ τ ∈ S, #τ = n → ∀ φ : Finset α → ZMod 2,
    φ τ + ∑ v ∈ τ, ∑ η ∈ c (τ.erase v), φ η = ∑ η ∈ c τ, cobdTwo φ η

/-- The cochain `τ ↦ ∑_{η ∈ c τ} φ η`. -/
def contract (c : Finset α → Finset (Finset α)) (φ : Finset α → ZMod 2) : Finset α → ZMod 2 :=
  fun τ => ∑ η ∈ c τ, φ η

/-- `φ + δ(cφ) = c(δφ)`. -/
theorem IsContraction.add_cobdTwo {c : Finset α → Finset (Finset α)} (hc : IsContraction S n c)
    (φ : Finset α → ZMod 2) {τ : Finset α} (hτ : τ ∈ S) (hn : #τ = n) :
    (φ + cobdTwo (contract c φ)) τ = contract c (cobdTwo φ) τ := hc τ hτ hn φ

/-- **Vanishing of cohomology from a contraction.** -/
theorem IsContraction.cohomologyVanishes {c : Finset α → Finset (Finset α)}
    (hc : IsContraction S n c) (hcS : ∀ τ ∈ S, #τ = n → ∀ η ∈ c τ, η ∈ S ∧ #η = n + 1) :
    CohomologyVanishes S n := fun φ hφ => ⟨contract c φ, fun s hs hn => by
  have h := hc.add_cobdTwo φ hs hn
  rw [contract, Finset.sum_eq_zero fun η hη => hφ η (hcS s hs hn η hη).1 (hcS s hs hn η hη).2,
    Pi.add_apply, CharTwo.add_eq_zero] at h
  exact h⟩

variable [Fintype α]

open scoped Classical in
/-- **Expansion by averaging over contractions** (Proposition 2.3 of arXiv:1407.6303). Let `c i`,
`i ∈ ι`, be contractions of `S` on the faces with `n` vertices, and let `w` be weights on the faces.
If for every face `η` with `n + 1` vertices the weights of the pairs `(i, τ)` with `η ∈ c i τ` add
up to at most `Λ · w η`, then `S` is `#ι / Λ`-expanding for the norm of the weights. -/
theorem isExpanding_of_contractions {ι : Type*} [Fintype ι] (w : Finset α → ℝ) (hw : ∀ s, 0 ≤ w s)
    (c : ι → Finset α → Finset (Finset α)) (hc : ∀ i, IsContraction S n (c i))
    (hcS : ∀ i, ∀ τ ∈ S, #τ = n → ∀ η ∈ c i τ, η ∈ S ∧ #η = n + 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ η ∈ S, #η = n + 1 →
      ∑ i, ∑ τ ∈ (SetChain.facesFin S n).filter (η ∈ c i ·), w τ ≤ Λ * w η) :
    IsExpanding (FaceNorm.ofWeight w hw) S n (Fintype.card ι / Λ) := by
  intro φ
  set F := SetChain.facesFin S n with hF
  set D := (SetChain.facesFin S (n + 1)).filter fun η => cobdTwo φ η ≠ 0 with hD
  -- the bound for a single contraction
  have h1 : ∀ i, classNorm (FaceNorm.ofWeight w hw) S n φ ≤
      ∑ η ∈ D, ∑ τ ∈ F.filter (η ∈ c i ·), w τ := by
    intro i
    refine (classNorm_le φ (contract (c i) φ)).trans ?_
    rw [FaceNorm.norm, FaceNorm.ofWeight_apply]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨hτS, hτn⟩ := SetChain.mem_facesFin.1 hτ
    have h0 : ∀ η ∈ D, 0 ≤ if η ∈ c i τ then w τ else 0 := fun η _ => by
      split_ifs <;> simp [hw]
    split_ifs with hne
    · rw [(hc i).add_cobdTwo φ hτS hτn, contract] at hne
      obtain ⟨η, hη, hη'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hηD : η ∈ D := Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 (hcS i τ hτS hτn η hη), hη'⟩
      refine le_trans ?_ (Finset.single_le_sum h0 hηD)
      rw [ite_eq_left hη]
    · exact Finset.sum_nonneg h0
  rw [div_mul_eq_mul_div, div_le_iff₀ hΛ]
  calc (Fintype.card ι : ℝ) * classNorm (FaceNorm.ofWeight w hw) S n φ
      = ∑ _i : ι, classNorm (FaceNorm.ofWeight w hw) S n φ := by simp
    _ ≤ ∑ i, ∑ η ∈ D, ∑ τ ∈ F.filter (η ∈ c i ·), w τ := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ η ∈ D, ∑ i, ∑ τ ∈ F.filter (η ∈ c i ·), w τ := Finset.sum_comm
    _ ≤ ∑ η ∈ D, Λ * w η := Finset.sum_le_sum fun η hη => by
        obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 (Finset.mem_filter.1 hη).1
        exact h η h2 h3
    _ = (FaceNorm.ofWeight w hw).norm S (n + 1) (cobdTwo φ) * Λ := by
        rw [← Finset.mul_sum, mul_comm]
        rfl

end TopComb.Expansion
