module

public import TopComb.SimonProductTverberg.Blocks
public import TopComb.TolerantTverberg.Sharp.Defs

/-!
# Simon's coincidence and pushforwards of points of a simplex

`exists_coincidence_shared_coordinates` is the case of Simon's product Tverberg theorem that is
called *Simon's coincidence* in Section 5.1 of the paper: for a continuous map
`F : Δ_{d+1} × Δ_{(2d+1)(q-1)} → ℝ^d`, `q = 2 ^ s`, there are two points `p₊, p₋` with disjoint
supports and `q` points `z_j` with pairwise disjoint supports such that all `F (p_±, z_j)` coincide.
It is derived from `TopComb.SimonProductTverberg.exists_points_grouped_binary`.

`pushPoint σ w` is the image of the weights `w : ι → ℝ` under a map `σ : ι → V` of the vertices,
which need not be injective.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1; S. Simon, arXiv:2608.02979, Theorem 1.3.
-/

@[expose] public section

open Finset TopComb.SimonProductTverberg

namespace TopComb.TolerantTverberg

/-- **Simon's coincidence** (Section 5.1 of arXiv:2612.30206) for `q = 2 ^ s`: two points of the
simplex with `d + 2` vertices with disjoint supports and `q` points of the simplex with
`(2 d + 1) (q - 1) + 1` vertices with pairwise disjoint supports, such that `F` has the same value
at all pairs. The coordinates of the pairs are shared. -/
theorem exists_coincidence_shared_coordinates (d s : ℕ)
    (F : (Fin (d + 2) → ℝ) → (Fin ((2 * d + 1) * (2 ^ s - 1) + 1) → ℝ) → Fin d → ℝ)
    (hF : ContinuousOn (fun p : (Fin (d + 2) → ℝ) × (Fin ((2 * d + 1) * (2 ^ s - 1) + 1) → ℝ) =>
      F p.1 p.2) (Simplex (d + 1) ×ˢ Simplex ((2 * d + 1) * (2 ^ s - 1)))) :
    ∃ (p : Bool → Fin (d + 2) → ℝ)
      (z : (Fin s → Bool) → Fin ((2 * d + 1) * (2 ^ s - 1) + 1) → ℝ),
      (∀ b, p b ∈ Simplex (d + 1)) ∧ (∀ j, z j ∈ Simplex ((2 * d + 1) * (2 ^ s - 1))) ∧
      Disjoint (supp (p true)) (supp (p false)) ∧
      (∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j))) ∧
      ∃ y, ∀ b j, F (p b) (z j) = y := by
  let r : Fin 2 → ℕ := ![1, s]
  let n : Fin 2 → ℕ := ![d + 1, (2 * d + 1) * (2 ^ s - 1)]
  let e : (Σ j : Fin 2, Fin (r j)) ≃ Fin (1 + s) :=
    { toFun := fun x => match x with
        | ⟨0, t⟩ => Fin.castAdd s t
        | ⟨1, t⟩ => Fin.natAdd 1 t
      invFun := Fin.addCases (fun t => ⟨0, t⟩) (fun t => ⟨1, t⟩)
      left_inv := by
        rintro ⟨j, t⟩
        fin_cases j
        · exact Fin.addCases_left (motive := fun _ => Σ j : Fin 2, Fin (r j)) (t : Fin 1)
        · exact Fin.addCases_right (motive := fun _ => Σ j : Fin 2, Fin (r j)) (t : Fin s)
      right_inv := by
        intro x
        refine Fin.addCases (fun t => ?_) (fun t => ?_) x <;> simp }
  have hn : ∀ j, n j + 1 =
      (∑ t : Fin (r j), (fun i : Fin (1 + s) => d * 2 ^ ((Equiv.refl _ i : Fin (1 + s)) : ℕ))
        (e ⟨j, t⟩)) + 2 ^ r j := by
    intro j
    fin_cases j
    · change d + 1 + 1 = (∑ t : Fin 1, d * 2 ^ ((Fin.castAdd s t : Fin (1 + s)) : ℕ)) + 2 ^ 1
      simp
    · change (2 * d + 1) * (2 ^ s - 1) + 1 =
        (∑ t : Fin s, d * 2 ^ ((Fin.natAdd 1 t : Fin (1 + s)) : ℕ)) + 2 ^ s
      have h : ∑ t : Fin s, 2 ^ (t : ℕ) = 2 ^ s - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i), Nat.geomSum_eq le_rfl]; simp
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      simp only [Fin.val_natAdd, pow_add, pow_one, ← Finset.mul_sum, h]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      rw [hm]; simp; ring
  let f : Ambient n → Fin d → ℝ := fun x => F (x 0) (x 1)
  have hf : ContinuousOn f (simplexProduct n) :=
    hF.comp (f := fun x : Ambient n => (x 0, x 1))
      (((continuous_apply 0).prodMk (continuous_apply 1)).continuousOn) fun x hx => ⟨hx 0, hx 1⟩
  obtain ⟨x, hx, hd, y, hy⟩ := exists_points_grouped_binary e
    (criterion_geometric d (Equiv.refl _)) hn f hf
  let β : Bool → FadellHusseini.E2 (r 0) := fun b _ => Multiplicative.ofAdd (if b then 1 else 0)
  let γ : (Fin s → Bool) → FadellHusseini.E2 (r 1) :=
    fun c t => Multiplicative.ofAdd (if c t then 1 else 0)
  have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2) := by decide
  refine ⟨fun b => x 0 (β b), fun c => x 1 (γ c), fun b => hx 0 _, fun c => hx 1 _,
    hd 0 _ _ fun h => h01 (by simpa [β] using congrFun h (0 : Fin 1)),
    fun i j hij => hd 1 _ _ fun h => hij (funext fun t => ?_), y, fun b c => ?_⟩
  · have h2 : Multiplicative.ofAdd (if i t then (1 : ZMod 2) else 0) =
        Multiplicative.ofAdd (if j t then (1 : ZMod 2) else 0) := congrFun h t
    cases hi : i t <;> cases hj : j t <;> simp only [hi, hj] at h2
    · rfl
    · exact (h01 h2.symm).elim
    · exact (h01 h2).elim
    · rfl
  · exact hy (Fin.cons (β b) (Fin.cons (γ c) (fun i => i.elim0)))

/-! ### Pushforwards -/

section Push

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

/-- The image of the weights `w` on `ι` under the map `σ : ι → V`: the weight of `v` is the sum of
the weights of the elements that are mapped to `v`. -/
def pushPoint (σ : ι → V) (w : ι → ℝ) : V → ℝ := fun v => ∑ i with σ i = v, w i

omit [Fintype V] in
theorem continuous_pushPoint (σ : ι → V) : Continuous (pushPoint σ) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => continuous_apply i

theorem pushPoint_mem_simplex (σ : ι → V) {w : ι → ℝ} (hw : w ∈ simplex ι) :
    pushPoint σ w ∈ simplex V :=
  ⟨fun _ => sum_nonneg fun i _ => hw.1 i, by
    rw [← hw.2]
    exact sum_fiberwise univ σ w⟩

/-- The pushforward of a point lies in the face spanned by the image of a set that contains the
support. -/
theorem pushPoint_mem_face (σ : ι → V) {w : ι → ℝ} (hw : w ∈ simplex ι) {A : Set V}
    (hA : ∀ i, w i ≠ 0 → σ i ∈ A) : pushPoint σ w ∈ face A := by
  refine ⟨pushPoint_mem_simplex σ hw, fun v hv => sum_eq_zero fun i hi => ?_⟩
  by_contra h
  exact hv ((mem_filter.1 hi).2 ▸ hA i h)

/-- The product of two points of simplices is a point of the simplex on the pairs. -/
theorem mul_mem_simplex {κ : Type*} [Fintype κ] {w : ι → ℝ} {z : κ → ℝ} (hw : w ∈ simplex ι)
    (hz : z ∈ simplex κ) : (fun x : ι × κ => w x.1 * z x.2) ∈ simplex (ι × κ) :=
  ⟨fun x => mul_nonneg (hw.1 x.1) (hz.1 x.2), by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hz.2, mul_one, hw.2]⟩

end Push

end TopComb.TolerantTverberg
