module

public import Mathlib.Data.Matrix.Mul
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.PicardGroup

/-!
# An infinite sum which changes a degree

Let `v = (v₀, v₁)` and `w = (w₀, w₁)` be pairs of integers with `v₀ w₀ + v₁ w₁ = 1`. The matrix
`e = v wᵗ` is idempotent, with image `ℤ v`. On the direct sum `M` of the groups `Aᵢ ⊕ Aᵢ`, `i ≥ 0`,
with all `Aᵢ = A`, the endomorphism `R(m)ᵢ = (1 - e) mᵢ + e mᵢ₊₁` is surjective, and its kernel is
the group of the elements `v ⊗ a` in the summand with index `0`
(`TopComb.SumSystem.surjective`, `TopComb.SumSystem.exists_of_map_eq_zero`).

If `u` is a function on the conjugacy classes of subgroups of `G` with values prime to `o(G)`, then
there are `w` and `v = (u, o(G))` for which all coefficients of `e` and `1 - e` lie in the Burnside
ring (`TopComb.HomotopyRep.exists_burnside_matrix`).
-/

@[expose] public section

noncomputable section

open Function

namespace TopComb

/-- The coefficient `v_b w_{b'}` of the idempotent matrix. -/
def idemCoeff (v w : Fin 2 → ℤ) (b b' : Fin 2) : ℤ := v b * w b'

/-- The coefficient of `1 - v wᵗ`. -/
def coidemCoeff (v w : Fin 2 → ℤ) (b b' : Fin 2) : ℤ := (if b = b' then 1 else 0) - v b * w b'

/-- A group `M` with homomorphisms `A → M` and `M → A` for the indices `(i, b)`, `i ≥ 0`,
`b = 0, 1`, which make it the direct sum of copies of `A`. -/
structure SumSystem (A M : Type*) [AddCommGroup A] [AddCommGroup M] where
  /-- The inclusions of the summands. -/
  incl : ℕ × Fin 2 → A →+ M
  /-- The projections. -/
  proj : ℕ × Fin 2 → M →+ A
  proj_incl_self : ∀ j x, proj j (incl j x) = x
  proj_incl_of_ne : ∀ {j k}, j ≠ k → ∀ x, proj k (incl j x) = 0
  exists_sum : ∀ z, ∃ F : Finset (ℕ × Fin 2), z = ∑ j ∈ F, incl j (proj j z)

namespace SumSystem

variable {A M B : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B] (S : SumSystem A M)

include S

/-- Homomorphisms on the sum which agree on the summands are equal. -/
theorem hom_ext {f g : M →+ B} (h : ∀ j x, f (S.incl j x) = g (S.incl j x)) (z : M) :
    f z = g z := by
  obtain ⟨F, hF⟩ := S.exists_sum z
  rw [hF, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ h j _

/-- An element with vanishing components vanishes. -/
theorem eq_zero_of_proj {z : M} (h : ∀ j, S.proj j z = 0) : z = 0 := by
  obtain ⟨F, hF⟩ := S.exists_sum z
  rw [hF]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [h, map_zero]

/-- The property of the endomorphism `R(m)ᵢ = (1 - e) mᵢ + e mᵢ₊₁`, on the summands. -/
structure IsShift (v w : Fin 2 → ℤ) (R : M →+ M) : Prop where
  zero : ∀ b x, R (S.incl (0, b) x) = coidemCoeff v w 0 b • S.incl (0, 0) x +
    coidemCoeff v w 1 b • S.incl (0, 1) x
  succ : ∀ i b x, R (S.incl (i + 1, b) x) = (coidemCoeff v w 0 b • S.incl (i + 1, 0) x +
    coidemCoeff v w 1 b • S.incl (i + 1, 1) x) + (idemCoeff v w 0 b • S.incl (i, 0) x +
      idemCoeff v w 1 b • S.incl (i, 1) x)

variable {S} {v w : Fin 2 → ℤ} {R : M →+ M}

theorem IsShift.surjective (hR : S.IsShift v w R) (h : v 0 * w 0 + v 1 * w 1 = 1) :
    Surjective R := by
  have h1 (i : ℕ) (b : Fin 2) (x : A) : ∃ z, R z = S.incl (i, b) x := by
    refine ⟨(coidemCoeff v w 0 b • S.incl (i, 0) x + coidemCoeff v w 1 b • S.incl (i, 1) x) +
      (idemCoeff v w 0 b • S.incl (i + 1, 0) x + idemCoeff v w 1 b • S.incl (i + 1, 1) x), ?_⟩
    rcases i with _ | i
    · simp only [map_add, map_zsmul, hR.zero, hR.succ]
      fin_cases b <;>
      · simp only [coidemCoeff, idemCoeff, Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true,
          one_ne_zero, zero_ne_one, ite_false]
        match_scalars <;> first |
          linear_combination (2 * v 0 * w 0) * h |
          linear_combination (2 * v 0 * w 1) * h |
          linear_combination (2 * v 1 * w 0) * h |
          linear_combination (2 * v 1 * w 1) * h |
          linear_combination (-v 0 * w 0) * h |
          linear_combination (-v 0 * w 1) * h |
          linear_combination (-v 1 * w 0) * h |
          linear_combination (-v 1 * w 1) * h
    · simp only [map_add, map_zsmul, hR.succ]
      fin_cases b <;>
      · simp only [coidemCoeff, idemCoeff, Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true,
          one_ne_zero, zero_ne_one, ite_false]
        match_scalars <;> first |
          linear_combination (2 * v 0 * w 0) * h |
          linear_combination (2 * v 0 * w 1) * h |
          linear_combination (2 * v 1 * w 0) * h |
          linear_combination (2 * v 1 * w 1) * h |
          linear_combination (-v 0 * w 0) * h |
          linear_combination (-v 0 * w 1) * h |
          linear_combination (-v 1 * w 0) * h |
          linear_combination (-v 1 * w 1) * h
  intro z
  obtain ⟨F, hF⟩ := S.exists_sum z
  choose s hs using h1
  refine ⟨∑ j ∈ F, s j.1 j.2 (S.proj j z), ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun j _ ↦ hs j.1 j.2 _).trans hF.symm

/-- The components of `R(z)`. -/
theorem IsShift.proj_map (hR : S.IsShift v w R) (i : ℕ) (b : Fin 2) (z : M) :
    S.proj (i, b) (R z) =
      (coidemCoeff v w b 0 • S.proj (i, 0) z + coidemCoeff v w b 1 • S.proj (i, 1) z) +
        (idemCoeff v w b 0 • S.proj (i + 1, 0) z + idemCoeff v w b 1 • S.proj (i + 1, 1) z) := by
  classical
  have hp (j k : ℕ × Fin 2) (x : A) : S.proj k (S.incl j x) = if j = k then x else 0 := by
    split_ifs with hjk
    · rw [hjk, S.proj_incl_self]
    · exact S.proj_incl_of_ne hjk x
  let f : M →+ A := (S.proj (i, b)).comp R
  let g : M →+ A :=
    (coidemCoeff v w b 0 • S.proj (i, 0) + coidemCoeff v w b 1 • S.proj (i, 1)) +
      (idemCoeff v w b 0 • S.proj (i + 1, 0) + idemCoeff v w b 1 • S.proj (i + 1, 1))
  refine S.hom_ext (f := f) (g := g) (fun j x ↦ ?_) z
  obtain ⟨k, c⟩ := j
  change S.proj (i, b) (R (S.incl (k, c) x)) =
    (coidemCoeff v w b 0 • S.proj (i, 0) (S.incl (k, c) x) +
      coidemCoeff v w b 1 • S.proj (i, 1) (S.incl (k, c) x)) +
    (idemCoeff v w b 0 • S.proj (i + 1, 0) (S.incl (k, c) x) +
      idemCoeff v w b 1 • S.proj (i + 1, 1) (S.incl (k, c) x))
  rcases k with _ | k
  · rw [hR.zero]
    simp only [map_add, map_zsmul, hp, Prod.mk.injEq]
    by_cases h0 : 0 = i
    · subst h0
      fin_cases b <;> fin_cases c <;> simp
    · simp [h0]
  · rw [hR.succ]
    simp only [map_add, map_zsmul, hp, Prod.mk.injEq, Nat.add_right_cancel_iff]
    by_cases h0 : k = i
    · subst h0
      fin_cases b <;> fin_cases c <;> simp
    · by_cases h1 : k + 1 = i
      · subst h1
        fin_cases b <;> fin_cases c <;> simp
      · simp [h0, h1]

/-- The elements `v ⊗ x` in the summand with index `0` lie in the kernel. -/
theorem IsShift.map_kernel (hR : S.IsShift v w R) (h : v 0 * w 0 + v 1 * w 1 = 1) (x : A) :
    R (v 0 • S.incl (0, 0) x + v 1 • S.incl (0, 1) x) = 0 := by
  simp only [map_add, map_zsmul, hR.zero]
  simp only [coidemCoeff, Fin.isValue, ite_true, one_ne_zero, zero_ne_one, ite_false]
  match_scalars
  · linear_combination (-v 0) * h
  · linear_combination (-v 1) * h

/-- **The kernel of `R`** consists of the elements `v ⊗ x` in the summand with index `0`. -/
theorem IsShift.exists_of_map_eq_zero (hR : S.IsShift v w R) (h : v 0 * w 0 + v 1 * w 1 = 1)
    {z : M} (hz : R z = 0) : ∃ x, z = v 0 • S.incl (0, 0) x + v 1 • S.incl (0, 1) x := by
  let m (i : ℕ) (b : Fin 2) : A := S.proj (i, b) z
  -- the value `wᵗ mᵢ`
  let s (i : ℕ) : A := w 0 • m i 0 + w 1 • m i 1
  have h1 (i : ℕ) (b : Fin 2) : m i b - v b • s i + v b • s (i + 1) = 0 := by
    have h2 := hR.proj_map i b z
    rw [hz, map_zero] at h2
    rw [h2]
    change m i b - v b • (w 0 • m i 0 + w 1 • m i 1) + v b • (w 0 • m (i + 1) 0 + w 1 • m (i + 1) 1)
      = (coidemCoeff v w b 0 • m i 0 + coidemCoeff v w b 1 • m i 1) +
        (idemCoeff v w b 0 • m (i + 1) 0 + idemCoeff v w b 1 • m (i + 1) 1)
    simp only [coidemCoeff, idemCoeff]
    fin_cases b <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, one_ne_zero, zero_ne_one,
        ite_false]
      module
  have hs (i : ℕ) : s (i + 1) = 0 := by
    have h2 : w 0 • (m i 0 - v 0 • s i + v 0 • s (i + 1)) +
        w 1 • (m i 1 - v 1 • s i + v 1 • s (i + 1)) = 0 := by
      rw [h1, h1, smul_zero, smul_zero, add_zero]
    have h3 : w 0 • (m i 0 - v 0 • s i + v 0 • s (i + 1)) +
        w 1 • (m i 1 - v 1 • s i + v 1 • s (i + 1)) =
          s i + (v 0 * w 0 + v 1 * w 1) • (s (i + 1) - s i) := by
      change _ = (w 0 • m i 0 + w 1 • m i 1) + _
      module
    rw [h3, h, one_smul, add_sub_cancel] at h2
    exact h2
  have hm (i : ℕ) (b : Fin 2) : m (i + 1) b = 0 := by
    have h2 := h1 (i + 1) b
    rwa [hs, hs, smul_zero, sub_zero, add_zero] at h2
  have hm0 (b : Fin 2) : m 0 b = v b • s 0 := by
    have h2 := h1 0 b
    rw [hs, smul_zero, add_zero] at h2
    exact sub_eq_zero.1 h2
  refine ⟨s 0, sub_eq_zero.1 (S.eq_zero_of_proj ?_)⟩
  rintro ⟨i, b⟩
  rw [map_sub, map_add, map_zsmul, map_zsmul, sub_eq_zero]
  change m i b = _
  rcases i with _ | i
  · rw [hm0]
    fin_cases b
    · change v 0 • s 0 = v 0 • S.proj (0, 0) (S.incl (0, 0) (s 0)) +
        v 1 • S.proj (0, 0) (S.incl (0, 1) (s 0))
      rw [S.proj_incl_self, S.proj_incl_of_ne (by simp), smul_zero, add_zero]
    · change v 1 • s 0 = v 0 • S.proj (0, 1) (S.incl (0, 0) (s 0)) +
        v 1 • S.proj (0, 1) (S.incl (0, 1) (s 0))
      rw [S.proj_incl_self, S.proj_incl_of_ne (by simp), smul_zero, zero_add]
  · rw [hm, S.proj_incl_of_ne (by simp), S.proj_incl_of_ne (by simp), smul_zero, smul_zero,
      add_zero]

end SumSystem

namespace HomotopyRep

/-- **The idempotent matrix over the Burnside ring** for a function `u` with values prime to
`o(G)`. -/
theorem exists_burnside_matrix {G : Type*} [Group G] [Finite G] {u : OrbitType G → ℤ}
    (hu : ∀ o, IsCoprime (u o) (weylLcm G : ℤ)) :
    ∃ w : OrbitType G → Fin 2 → ℤ, ∃ E D : Fin 2 → Fin 2 → BurnsideRing G,
      (∀ o, u o * w o 0 + (weylLcm G : ℤ) * w o 1 = 1) ∧
      (∀ b b' o, BurnsideRing.ghostHom (E b b') o =
        idemCoeff ![u o, weylLcm G] (w o) b b') ∧
      ∀ b b' o, BurnsideRing.ghostHom (D b b') o =
        coidemCoeff ![u o, weylLcm G] (w o) b b' := by
  have h1 (o : OrbitType G) : ∃ a t : ℤ, a * u o + t * (weylLcm G * weylLcm G) = 1 := by
    obtain ⟨a, t, h⟩ := (hu o).mul_right (hu o)
    exact ⟨a, t, h⟩
  choose a t hat using h1
  have hm (f : OrbitType G → ℤ) : ∃ x : BurnsideRing G, ∀ o,
      BurnsideRing.ghostHom x o = weylLcm G * f o := by
    obtain ⟨x, hx⟩ := weylLcm_mul_mem_range f
    exact ⟨x, fun o ↦ by rw [hx]; simp⟩
  obtain ⟨x01, h01⟩ := hm fun o ↦ u o * t o
  obtain ⟨x10, h10⟩ := hm a
  obtain ⟨x11, h11⟩ := hm fun o ↦ weylLcm G * t o
  let w (o : OrbitType G) : Fin 2 → ℤ := ![a o, weylLcm G * t o]
  let E : Fin 2 → Fin 2 → BurnsideRing G := ![![1 - x11, x01], ![x10, x11]]
  have hE : ∀ b b' o, BurnsideRing.ghostHom (E b b') o =
      idemCoeff ![u o, weylLcm G] (w o) b b' := by
    intro b b' o
    fin_cases b <;> fin_cases b'
    · change BurnsideRing.ghostHom (1 - x11) o = u o * a o
      rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply, h11]
      linear_combination -hat o
    · change BurnsideRing.ghostHom x01 o = u o * (weylLcm G * t o)
      rw [h01]
      ring
    · exact h10 o
    · exact h11 o
  refine ⟨w, E, fun b b' ↦ (if b = b' then 1 else 0) - E b b', fun o ↦ ?_, hE, fun b b' o ↦ ?_⟩
  · change u o * a o + weylLcm G * (weylLcm G * t o) = 1
    linear_combination hat o
  · rw [map_sub, Pi.sub_apply, hE]
    split_ifs with h
    · rw [map_one, Pi.one_apply, coidemCoeff, ite_eq_left h, idemCoeff]
    · rw [map_zero, Pi.zero_apply, coidemCoeff, ite_eq_right h, idemCoeff]

end HomotopyRep

end TopComb
