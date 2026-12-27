module

public import TopComb.OrientedMatroid.VectorConfigurations
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Twelve vectors whose dependences determine a golden ratio

Let twelve vectors `v 0, …, v 11` span a space of dimension at least three over a field `K`.

* `TopComb.Polytopes.perlesTriples`: thirteen sets of indices with two or three elements.
* `TopComb.Polytopes.exists_sq_add_eq_one_of_dependences`: **if each of these sets is the support of
  a linear dependence of the vectors, then `K` contains an element `s` with `s ^ 2 + s = 1`.** So
  `K` contains a square root of five, and `K` is not the field of the rational numbers.
* `TopComb.Polytopes.exists_values_of_algebra`: a linear functional over a field extension gives a
  functional over the small field that is zero on the same vectors with coordinates in it.

For the proof the first three vectors are a basis, and the coordinates of the others are determined
one after the other up to factors, with one parameter `s`. The last condition is the quadratic
equation for `s`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 6.21.
-/

@[expose] public section

open Module TopComb.VectorConfiguration

namespace TopComb.Polytopes

/-- Thirteen sets of indices: three pairs and ten triples. -/
def perlesTriples : Fin 13 → Finset (Fin 12) :=
  ![{5, 8}, {6, 9}, {7, 10}, {0, 1, 8}, {0, 3, 9}, {0, 7, 11}, {1, 2, 10}, {1, 4, 8}, {1, 6, 11},
    {2, 4, 9}, {2, 5, 11}, {3, 4, 11}, {3, 5, 10}]

section Field

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

private theorem exists_eq_smul {a b : W} {s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s • a + t • b = 0) : ∃ r : K, r ≠ 0 ∧ a = r • b := by
  refine ⟨-(s⁻¹ * t), neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hs) ht), ?_⟩
  have h1 : s⁻¹ • (s • a + t • b) = 0 := by rw [h, smul_zero]
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at h1
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h1

private theorem exists_eq_smul_add {a b c : W} {r s t : K} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : r • a + s • b + t • c = 0) : ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ a = p • b + q • c := by
  refine ⟨-(r⁻¹ * s), -(r⁻¹ * t), neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hr) hs),
    neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hr) ht), ?_⟩
  have h1 : r⁻¹ • (r • a + s • b + t • c) = 0 := by rw [h, smul_zero]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
    add_assoc] at h1
  rw [neg_smul, neg_smul, ← neg_add]
  exact eq_neg_of_add_eq_zero_left h1

/-- The same with a vector `c` that is a multiple of `c'`. -/
private theorem exists_eq_smul_add' {a b c c' : W} (hc : ∃ l : K, l ≠ 0 ∧ c = l • c')
    (h : ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ a = p • b + q • c) :
    ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ a = p • b + q • c' := by
  obtain ⟨l, hl, rfl⟩ := hc
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  exact ⟨p, q * l, hp, mul_ne_zero hq hl, by rw [smul_smul]⟩

private theorem exists_of_support {v : Fin 12 → W} {S : Finset (Fin 12)}
    (h : ∃ c : Fin 12 → K, (∀ i, c i ≠ 0 ↔ i ∈ S) ∧ ∑ i, c i • v i = 0) :
    ∃ c : Fin 12 → K, (∀ i ∈ S, c i ≠ 0) ∧ ∑ i ∈ S, c i • v i = 0 := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨c, fun i hi => (h1 i).2 hi, ?_⟩
  rw [← h2]
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
  rw [not_not.1 (mt (h1 i).1 hi), zero_smul]

private theorem exists_of_pair {v : Fin 12 → W} {i j : Fin 12} (hij : i ≠ j)
    (h : ∃ c : Fin 12 → K, (∀ l, c l ≠ 0 ↔ l ∈ ({i, j} : Finset (Fin 12))) ∧
      ∑ l, c l • v l = 0) : ∃ r : K, r ≠ 0 ∧ v j = r • v i := by
  obtain ⟨c, h1, h2⟩ := exists_of_support h
  rw [Finset.sum_pair hij, add_comm] at h2
  exact exists_eq_smul (h1 j (by simp)) (h1 i (by simp)) h2

private theorem exists_of_triple {v : Fin 12 → W} {S : Finset (Fin 12)} (i j k : Fin 12)
    (hS : S = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∃ c : Fin 12 → K, (∀ l, c l ≠ 0 ↔ l ∈ S) ∧ ∑ l, c l • v l = 0) :
    ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ v i = p • v j + q • v k := by
  subst hS
  obtain ⟨c, h1, h2⟩ := exists_of_support h
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc] at h2
  exact exists_eq_smul_add (h1 i (by simp)) (h1 j (by simp)) (h1 k (by simp)) h2

/-- **The golden ratio from the dependences.** Twelve vectors that span a space of dimension at
least three have thirteen linear dependences with the supports `perlesTriples`. Then the field
contains a solution of `s ^ 2 + s = 1`. -/
theorem exists_sq_add_eq_one_of_dependences {v : Fin 12 → W}
    (hrank : 3 ≤ finrank K (Submodule.span K (Set.range v)))
    (h : ∀ k, ∃ c : Fin 12 → K, (∀ i, c i ≠ 0 ↔ i ∈ perlesTriples k) ∧ ∑ i, c i • v i = 0) :
    ∃ s : K, s ^ 2 + s = 1 := by
  obtain ⟨l₅, hl₅, h8⟩ := exists_of_pair (by decide) (h 0)
  obtain ⟨l₆, hl₆, h9⟩ := exists_of_pair (by decide) (h 1)
  obtain ⟨l₇, hl₇, h10⟩ := exists_of_pair (by decide) (h 2)
  -- the first, second and third vector and their combinations
  obtain ⟨a₀', a₁', ha₀', ha₁', e5'⟩ := exists_of_triple 8 0 1 (by decide) (by decide) (by decide)
    (by decide) (h 3)
  obtain ⟨a₀, a₁, ha₀, ha₁, e5⟩ : ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ v 5 = p • v 0 + q • v 1 := by
    refine ⟨l₅⁻¹ * a₀', l₅⁻¹ * a₁', mul_ne_zero (inv_ne_zero hl₅) ha₀',
      mul_ne_zero (inv_ne_zero hl₅) ha₁', ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← e5', h8, smul_smul, inv_mul_cancel₀ hl₅, one_smul]
  obtain ⟨b₁, b₅, hb₁, hb₅, e4⟩ := exists_eq_smul_add' ⟨l₅, hl₅, h8⟩
    (exists_of_triple 4 1 8 (by decide) (by decide) (by decide) (by decide) (h 7))
  obtain ⟨c₁', c₂', hc₁', hc₂', e7'⟩ := exists_of_triple 10 1 2 (by decide) (by decide) (by decide)
    (by decide) (h 6)
  obtain ⟨c₁, c₂, hc₁, hc₂, e7⟩ : ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ v 7 = p • v 1 + q • v 2 := by
    refine ⟨l₇⁻¹ * c₁', l₇⁻¹ * c₂', mul_ne_zero (inv_ne_zero hl₇) hc₁',
      mul_ne_zero (inv_ne_zero hl₇) hc₂', ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← e7', h10, smul_smul, inv_mul_cancel₀ hl₇, one_smul]
  obtain ⟨d₅, d₇, hd₅, hd₇, e3⟩ := exists_eq_smul_add' ⟨l₇, hl₇, h10⟩
    (exists_of_triple 3 5 10 (by decide) (by decide) (by decide) (by decide) (h 12))
  obtain ⟨e₀, e₃, he₀, he₃, e6'⟩ := exists_of_triple 9 0 3 (by decide) (by decide) (by decide)
    (by decide) (h 4)
  obtain ⟨f₂, f₄, hf₂, hf₄, e6''⟩ := exists_of_triple 9 2 4 (by decide) (by decide) (by decide)
    (by decide) (h 9)
  obtain ⟨p₀, p₇, hp₀, hp₇, e11₁⟩ := exists_of_triple 11 0 7 (by decide) (by decide) (by decide)
    (by decide) (h 5)
  obtain ⟨q₁, q₆', hq₁, hq₆', e11₂'⟩ := exists_of_triple 11 1 6 (by decide) (by decide) (by decide)
    (by decide) (h 8)
  obtain ⟨r₂, r₅, hr₂, hr₅, e11₃⟩ := exists_of_triple 11 2 5 (by decide) (by decide) (by decide)
    (by decide) (h 10)
  obtain ⟨s₃, s₄, hs₃, hs₄, e11₄⟩ := exists_of_triple 11 3 4 (by decide) (by decide) (by decide)
    (by decide) (h 11)
  obtain ⟨q₆, hq₆, e11₂⟩ : ∃ q : K, q ≠ 0 ∧ v 11 = q₁ • v 1 + q • v 9 :=
    ⟨q₆' * l₆⁻¹, mul_ne_zero hq₆' (inv_ne_zero hl₆), by
      rw [h9, smul_smul, inv_mul_cancel_right₀ hl₆, e11₂']⟩
  have e6 : v 6 = l₆⁻¹ • v 9 := by rw [h9, smul_smul, inv_mul_cancel₀ hl₆, one_smul]
  -- the first three vectors are a basis
  let u : Fin 3 → W := ![v 0, v 1, v 2]
  let S := Submodule.span K (Set.range u)
  have hS : ∀ i, v i ∈ S := by
    have m0 : v 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have m1 : v 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have m2 : v 2 ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have add : ∀ {a b c : W} {p q : K}, b ∈ S → c ∈ S → a = p • b + q • c → a ∈ S :=
      fun hb hc h' => h' ▸ S.add_mem (S.smul_mem _ hb) (S.smul_mem _ hc)
    have m5 := add m0 m1 e5
    have m4 := add m1 m5 e4
    have m7 := add m1 m2 e7
    have m3 := add m5 m7 e3
    have m9 := add m0 m3 e6'
    have m6 : v 6 ∈ S := e6 ▸ S.smul_mem _ m9
    have m11 := add m0 m7 e11₁
    have m8 : v 8 ∈ S := h8 ▸ S.smul_mem _ m5
    have m10 : v 10 ∈ S := h10 ▸ S.smul_mem _ m7
    intro i
    fin_cases i <;> assumption
  have hu : LinearIndependent K u := by
    refine linearIndependent_iff_card_eq_finrank_span.2 (le_antisymm ?_ (finrank_range_le_card u))
    refine (Fintype.card_fin 3).le.trans (hrank.trans ?_)
    have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hS))
  have hcoord : ∀ {x y z x' y' z' : K}, x • v 0 + y • v 1 + z • v 2 =
      x' • v 0 + y' • v 1 + z' • v 2 → x = x' ∧ y = y' ∧ z = z' := by
    intro x y z x' y' z' h'
    have h1 := Fintype.linearIndependent_iff.1 hu ![x - x', y - y', z - z'] (by
      simp only [Fin.sum_univ_three, u, Matrix.cons_val]
      rw [← sub_eq_zero.2 h']
      module)
    exact ⟨sub_eq_zero.1 (h1 0), sub_eq_zero.1 (h1 1), sub_eq_zero.1 (h1 2)⟩
  -- the coordinates
  rw [e5] at e4 e3 e11₃
  rw [e7] at e3 e11₁
  rw [e4] at e6'' e11₄
  rw [e3] at e6' e11₄
  obtain ⟨-, x6y, x6z⟩ := hcoord (x := e₀ + e₃ * d₅ * a₀) (y := e₃ * (d₅ * a₁ + d₇ * c₁))
    (z := e₃ * d₇ * c₂) (x' := f₄ * b₅ * a₀) (y' := f₄ * (b₁ + b₅ * a₁)) (z' := f₂) (by
      rw [show (f₄ * b₅ * a₀) • v 0 + (f₄ * (b₁ + b₅ * a₁)) • v 1 + f₂ • v 2 = v 9 by
        rw [e6'']; module]
      rw [e6']
      module)
  rw [e6''] at e11₂
  obtain ⟨x1, y1, z1⟩ := hcoord (x := p₀) (y := p₇ * c₁) (z := p₇ * c₂) (x' := r₅ * a₀)
    (y' := r₅ * a₁) (z' := r₂) (by
      rw [show (r₅ * a₀) • v 0 + (r₅ * a₁) • v 1 + r₂ • v 2 = v 11 by rw [e11₃]; module]
      rw [e11₁]
      module)
  obtain ⟨x2, -, z2⟩ := hcoord (x := p₀) (y := p₇ * c₁) (z := p₇ * c₂) (x' := q₆ * f₄ * b₅ * a₀)
    (y' := q₁ + q₆ * f₄ * (b₁ + b₅ * a₁)) (z' := q₆ * f₂) (by
      rw [show (q₆ * f₄ * b₅ * a₀) • v 0 + (q₁ + q₆ * f₄ * (b₁ + b₅ * a₁)) • v 1 +
        (q₆ * f₂) • v 2 = v 11 by rw [e11₂]; module]
      rw [e11₁]
      module)
  obtain ⟨x3, y3, z3⟩ := hcoord (x := p₀) (y := p₇ * c₁) (z := p₇ * c₂)
    (x' := s₃ * d₅ * a₀ + s₄ * b₅ * a₀)
    (y' := s₃ * (d₅ * a₁ + d₇ * c₁) + s₄ * (b₁ + b₅ * a₁)) (z' := s₃ * d₇ * c₂) (by
      rw [show (s₃ * d₅ * a₀ + s₄ * b₅ * a₀) • v 0 +
        (s₃ * (d₅ * a₁ + d₇ * c₁) + s₄ * (b₁ + b₅ * a₁)) • v 1 + (s₃ * d₇ * c₂) • v 2 = v 11 by
          rw [e11₄]; module]
      rw [e11₁]
      module)
  -- elimination
  have k1 : r₅ = q₆ * f₄ * b₅ := mul_right_cancel₀ ha₀ (x1.symm.trans x2)
  have k2 : p₇ = s₃ * d₇ := mul_right_cancel₀ hc₂ z3
  have k3 : r₅ = s₃ * d₅ + s₄ * b₅ := mul_right_cancel₀ ha₀ (by rw [← x1, x3]; ring)
  have k4 : f₂ * c₁ = f₄ * b₅ * a₁ * c₂ := by
    refine mul_left_cancel₀ hq₆ ?_
    calc q₆ * (f₂ * c₁) = p₇ * c₂ * c₁ := by rw [z2]; ring
      _ = r₅ * a₁ * c₂ := by rw [← y1]; ring
      _ = _ := by rw [k1]; ring
  have k5 : (d₅ * a₁ + d₇ * c₁) * (b₅ * a₁) = (b₁ + b₅ * a₁) * (d₇ * c₁) := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he₃ hf₄) hc₂) ?_
    calc e₃ * f₄ * c₂ * ((d₅ * a₁ + d₇ * c₁) * (b₅ * a₁)) =
          e₃ * (d₅ * a₁ + d₇ * c₁) * (f₄ * b₅ * a₁ * c₂) := by ring
      _ = f₄ * (b₁ + b₅ * a₁) * (e₃ * d₇ * c₂) * c₁ := by rw [x6y, ← k4, x6z]; ring
      _ = _ := by ring
  have k6 : s₃ * (d₇ * c₁) = r₅ * a₁ := by rw [← y1, k2]; ring
  have k7 : s₃ * (d₅ * a₁ + d₇ * c₁) + s₄ * (b₁ + b₅ * a₁) = r₅ * a₁ := by rw [← y3, y1]
  have hD : d₇ * c₁ ≠ 0 := mul_ne_zero hd₇ hc₁
  have k8 : (d₅ * a₁ + d₇ * c₁) * (2 * (d₇ * c₁) - d₅ * a₁) = (d₇ * c₁) ^ 2 := by
    refine mul_left_cancel₀ hs₃ ?_
    have h1 : s₄ * (b₅ * a₁) = s₃ * (d₇ * c₁) - s₃ * (d₅ * a₁) := by
      linear_combination -k6 - a₁ * k3
    linear_combination (d₇ * c₁) * k7 - (d₇ * c₁) * k6 + s₄ * k5 -
      (d₅ * a₁ + d₇ * c₁) * h1
  refine ⟨-(d₅ * a₁) / (d₇ * c₁), ?_⟩
  field_simp
  linear_combination -k8

/-- A field that contains a solution of `s ^ 2 + s = 1` contains a square root of five. -/
theorem exists_sq_eq_five_of_sq_add_eq_one (h : ∃ s : K, s ^ 2 + s = 1) : ∃ r : K, r ^ 2 = 5 := by
  obtain ⟨s, hs⟩ := h
  exact ⟨2 * s + 1, by linear_combination 4 * hs⟩

end Field

section Extension

variable {K L ι κ : Type*} [Field K] [Infinite K] [Field L] [Algebra K L]

/-- **Descent of values.** The vectors `q i` have coordinates in the small field `K`. If the values
of a linear functional over the extension `L` are zero exactly at the indices in `J`, then there is
a linear functional over `K` with this property. -/
theorem exists_values_of_algebra [Finite ι] [Fintype κ] (q : ι → κ → K) {a : κ → L} {J : Set ι}
    (ha : ∀ i, ∑ j, a j * algebraMap K L (q i j) = 0 ↔ i ∈ J) :
    ∃ b : κ → K, ∀ i, ∑ j, b j * q i j = 0 ↔ i ∈ J := by
  classical
  let w : ι → L := fun i => ∑ j, a j * algebraMap K L (q i j)
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun i : {i // w i ≠ 0} => w i) fun i => i.2
  have h1 : ∀ i, ∑ j, φ (a j) * q i j = φ (w i) := fun i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (a j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun j => φ (a j), fun i => ?_⟩
  rw [h1, ← ha i]
  change φ (w i) = 0 ↔ w i = 0
  exact ⟨fun h => by_contra fun h' => hφ ⟨i, h'⟩ h, fun h => by rw [h, map_zero]⟩

/-- Vectors over `K` that are linearly independent stay independent over the extension `L`. -/
theorem linearIndependent_algebraMap [Fintype ι] {u : ι → κ → K}
    (hu : LinearIndependent K u) :
    LinearIndependent L fun i j => algebraMap K L (u i j) := by
  classical
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc i
  by_contra hi
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) (fun _ : Unit => c i)
    fun _ => hi
  refine hφ () (hu (fun i => φ (c i)) ?_ i)
  funext j
  have h1 := congrArg φ (congrFun hc j)
  rw [Finset.sum_apply, map_sum] at h1
  rw [Finset.sum_apply, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1.trans (map_zero φ))
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (c i), ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm]

end Extension

end TopComb.Polytopes
