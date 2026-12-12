module

public import TopComb.Index.Products.Regular
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

/-!
# The dihedral group `D₄` on two spheres and on `U₂^{⊕m} ⊕ (ℝ^e)²`

The dihedral group `D₄ = (ℤ/2)² ⋊ 𝔖₂` acts on `(S^n)²` by the antipodal map in either factor and
by the swap of the factors, and on `U₂^{⊕m} ⊕ (ℝ^e)²`: a vector of `U₂^{⊕m}` is a function
`Fin m → (Fin 2 → ZMod 2) → ℝ` with coordinate sums zero, the antipodal map of factor `i`
translates `(ℤ/2)²` by `eᵢ`, the swap permutes `(ℤ/2)²`, and on `(ℝ^e)²` the antipodal map of
factor `i` negates the `i`-th copy and the swap exchanges the copies. This is the encoding of
`TopComb.Products.exists_zero_regular`, and the setting of P. V. M. Blagojević, F. Frick,
A. Haase, G. M. Ziegler, *Hyperplane mass partitions via relative equivariant obstruction theory*
(arXiv:1509.02959), for two hyperplanes.

* `IsD4Map F G`: continuity, coordinate sums zero, and `D₄`-equivariance of the pair `(F, G)`;
* `IsShielded F`: the sign condition `0 ≤ walsh11 (F x l)` on the diagonal `x 1 = x 0`;
* `Admissible m c`: the parameters `m = 2^s`, `c = 3·2^{s−1}` and `m = 2^s + 1`,
  `c = 3·2^{s−1} + 2`;
* `region₀`, `region₁`: the regions `{0 < x₀ < y₀}` and `{x₀ = 0, x₁ > 0, y₀ > 0}` of `(S^n)²`
  over the cells `θ₀` and `θ₁` of the join;
* `coordMap F G`: the pair `(F, G)` read in Walsh coordinates, a map to
  `(Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)`.
-/

noncomputable section

open Finset

namespace TopComb.Dihedral

open Products

/-- Points of `(S^n)²`. -/
abbrev Pt (n : ℕ) := Fin 2 → Examples.Sphere n

/-- The Walsh coordinate of the character `(1,1)`: `y(0,0) + y(1,1) − y(0,1) − y(1,0)`. -/
abbrev walsh11 (y : (Fin 2 → ZMod 2) → ℝ) : ℝ := walsh y Finset.univ

/-- The two-hyperplane parameters of BFHZ: `m = 2^s`, `c = 3·2^{s−1}` (`s ≥ 1`), or
`m = 2^s + 1`, `c = 3·2^{s−1} + 2` (`s ≥ 2`). -/
def Admissible (m c : ℕ) : Prop :=
  ∃ s, (1 ≤ s ∧ m = 2 ^ s ∧ c = 3 * 2 ^ (s - 1)) ∨
    (2 ≤ s ∧ m = 2 ^ s + 1 ∧ c = 3 * 2 ^ (s - 1) + 2)

/-- The antipodal map of factor `i`. -/
def negAt {n : ℕ} (i : Fin 2) (x : Pt n) : Pt n := Function.update x i (-x i)

/-- The swap of the two factors. -/
def swapPt {n : ℕ} (x : Pt n) : Pt n := x ∘ Equiv.swap 0 1

/-- **`D₄`-maps** `(S^n)² → U₂^{⊕m} ⊕ (ℝ^e)²`: continuity, coordinate sums zero, and
equivariance for the antipodal maps and the swap, in the encoding of
`TopComb.Products.exists_zero_regular`. -/
structure IsD4Map {n m e : ℕ} (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) : Prop where
  continuous_F : Continuous F
  continuous_G : Continuous G
  sum_eq_zero : ∀ x l, ∑ β, F x l β = 0
  F_negAt : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1)
  G_negAt : ∀ x i i' k,
    G (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * G x i' k
  F_swap : ∀ x l β, F (x ∘ Equiv.swap 0 1) l β = F x l (β ∘ Equiv.swap 0 1)
  G_swap : ∀ x i k, G (x ∘ Equiv.swap 0 1) i k = G x (Equiv.swap 0 1 i) k

/-- The **sign shield**: on the diagonal `x 1 = x 0`, every `walsh11`-coordinate of `F` is
nonnegative. -/
def IsShielded {n m : ℕ} (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) : Prop :=
  ∀ x : Pt n, x 1 = x 0 → ∀ l, 0 ≤ walsh11 (F x l)

/-- The common zeros of `F` and `G`. -/
def zeroSet {n m e : ℕ} (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) : Set (Pt n) :=
  {x | F x = 0 ∧ G x = 0}

/-- The region `{0 < x₀ < y₀}` of `(S^n)²`, over the top cell `θ₀` of the join. -/
def region₀ (n : ℕ) : Set (Pt n) :=
  {p | 0 < (p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 ∧
    (p 0 : EuclideanSpace ℝ (Fin (n + 1))) 0 < (p 1 : EuclideanSpace ℝ (Fin (n + 1))) 0}

/-- The region `{x₀ = 0, x₁ > 0, y₀ > 0}` of `(S^{n+1})²`, over the cell `θ₁` of the join. -/
def region₁ (n : ℕ) : Set (Pt (n + 1)) :=
  {p | (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 0 = 0 ∧
    0 < (p 0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ∧ 0 < (p 1 : EuclideanSpace ℝ (Fin (n + 2))) 0}

/-- The three nonempty subsets of `Fin 2`, indexing the Walsh coordinates of `U₂`. -/
def walshSet : Fin 3 → Finset (Fin 2) := ![{0}, {1}, Finset.univ]

/-- The pair `(F, G)` in Walsh coordinates: a vector of `U₂` is determined by its Walsh
coordinates at `{0}`, `{1}` and `{0, 1}` (`TopComb.Products.eq_zero_of_walsh`), so this is a
linear identification of `U₂^{⊕m} ⊕ (ℝ^e)²` with `(Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)`. -/
def coordMap {n m e : ℕ} (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) (x : Pt n) : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) :=
  (fun l k => walsh (F x l) (walshSet k), G x)

theorem negAt_apply {n : ℕ} (i : Fin 2) (x : Pt n) :
    negAt i x = Function.update x i (-x i) := rfl

theorem swapPt_apply {n : ℕ} (x : Pt n) : swapPt x = x ∘ Equiv.swap 0 1 := rfl

/-- Zeros of `(F, G)` are the zeros of `coordMap F G`, given coordinate sums zero. -/
theorem coordMap_eq_zero_iff {n m e : ℕ} {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, F x l β = 0) (x : Pt n) :
    coordMap F G x = 0 ↔ x ∈ zeroSet F G := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine ⟨funext fun l => eq_zero_of_walsh (hsum x l) fun S hS => ?_, h2⟩
    have hS' : S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      revert hS; revert S; decide
    rcases hS' with rfl | rfl | rfl
    · exact congrFun (congrFun h1 l) 0
    · exact congrFun (congrFun h1 l) 1
    · exact congrFun (congrFun h1 l) 2
  · rintro ⟨h1, h2⟩
    ext l k
    · simp [coordMap, h1, walsh]
    · simp [coordMap, h2]

end TopComb.Dihedral
