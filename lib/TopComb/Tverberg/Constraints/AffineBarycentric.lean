module

public import TopComb.Tverberg.Constraints.Affine
public import TopComb.Tverberg.Constraints.ColorMass

@[expose] public section

/-!
# Affine Tverberg with equal barycentric coordinates

The support reduction is independent of a Tverberg theorem. Applied to affine
color constraints, it gives Soberón's theorem for every positive number of parts.
-/

noncomputable section

open Finset Set

namespace TopComb

/-- The support reduction shared by the topological and affine theorems. -/
theorem rainbow_supports_of_constraints {r N c : ℕ}
    (col : Fin (N + 1) → Fin c)
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card ≤ r)
    (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hx : ∀ i, x i ∈ face (σ i))
    (heq : ∀ i j k, colorMass col (x i) k = colorMass col (x j) k) :
    (∀ i, (supp (x i)).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧
      (∀ i, Set.InjOn col (supp (x i) : Set _)) ∧
      (∀ i, x i ∈ face (supp (x i))) := by
  have hxd : ∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j)) :=
    fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2
  exact ⟨fun i => supp_nonempty_of_mem_Simplex (hx i).1, hxd,
    supports_rainbow_of_equal_colorMass col hcol x (fun i => (hx i).1) hxd heq,
    fun i => mem_face_supp (hx i).1⟩

/-- Soberón's affine equal-barycentric theorem, in the general
constraint-dimension form and for every positive number of parts. -/
theorem exists_affine_equal_barycentric {r d c N : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (col : Fin (N + 1) → Fin (c + 1))
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card ≤ r)
    (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, affMap p (x i) = affMap p (x j)) ∧
      (∀ i j k, colorMass col (x i) k = colorMass col (x j) k) := by
  let q : Fin (N + 1) → Fin c → ℝ :=
    fun v k => if col v = k.succ then (1 : ℝ) else 0
  obtain ⟨σ, x, _, hd, hx, hfval, hqval⟩ := affine_equal_constraints hr hN p q
  have heq := equal_colorMass_of_tail col x (fun i => (hx i).1) (by
    intro i j k
    have hi := congrFun (colorMass_eq_affMap col (x i)) k
    have hj := congrFun (colorMass_eq_affMap col (x j)) k
    exact hi.trans ((congrFun (hqval i j) k).trans hj.symm))
  obtain ⟨hne, hdisj, hrainbow, hxface⟩ :=
    rainbow_supports_of_constraints col hcol σ x hd hx heq
  exact ⟨fun i => supp (x i), x, hne, hdisj, hrainbow, hxface, hfval, heq⟩

/-- The vertex count in §8 is exactly the dimension needed for its affine
color constraints. Written with a subtraction, it remains valid at `d = 0`. -/
theorem barycentric_dimension_bound {r d : ℕ} (hr : 1 ≤ r) :
    (r - 1) * (d + 1 + (r - 1) * d) ≤ r * ((r - 1) * d + 1) - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have heq : (s + 1) * (s * d + 1) = s * (d + 1 + s * d) + 1 := by ring
  omega

end TopComb
