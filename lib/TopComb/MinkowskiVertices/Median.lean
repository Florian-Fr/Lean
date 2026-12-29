module

public import TopComb.BorsukUlam

@[expose] public section

/-!
# A sign pattern in the kernel of a projection

In each block set all but three entries to zero. Borsuk–Ulam makes the medians
of the remaining triples equal. Choosing the sign of the vector then leaves
at most one positive entry in each block.
-/

noncomputable section

namespace TopComb.MinkowskiVertices

open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Borsuk–Ulam with one extra scalar variable. -/
lemma odd_zero (g : E × ℝ → F) (hg : Continuous g) (ho : ∀ x, g (-x) = -g x)
    (hd : finrank ℝ F ≤ finrank ℝ E) :
    ∃ z, z ≠ 0 ∧ g z = 0 := by
  let L : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) ≃L[ℝ] E × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod])
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_finrank hd
    (f := fun x => g (L x.val)) (by fun_prop) (fun x => by simp [ho])
  refine ⟨L x.val, ?_, hx⟩
  have hn := mem_sphere_zero_iff_norm.mp x.property
  intro e
  rw [L.map_eq_zero_iff.mp e, norm_zero] at hn
  exact zero_ne_one hn

/-- Middle value of three real numbers. -/
def middle (x y z : ℝ) : ℝ := x + y + z - max x (max y z) - min x (min y z)

lemma middle_neg (x y z : ℝ) : middle (-x) (-y) (-z) = -middle x y z := by
  simp only [middle, max_neg_neg, min_neg_neg]
  ring

lemma middle_nonpos (f : Fin 3 → ℝ) (h : middle (f 0) (f 1) (f 2) ≤ 0) :
    ∃ j, ∀ k, k ≠ j → f k ≤ 0 := by
  have le : (f 0 ≤ 0 ∧ f 1 ≤ 0) ∨ (f 0 ≤ 0 ∧ f 2 ≤ 0) ∨ (f 1 ≤ 0 ∧ f 2 ≤ 0) := by
    simp only [middle, max_def, min_def] at h
    split_ifs at h <;> grind
  rcases le with h | h | h
  · exact ⟨2, fun k hk => by fin_cases k <;> simp_all⟩
  · exact ⟨1, fun k hk => by fin_cases k <;> simp_all⟩
  · exact ⟨0, fun k hk => by fin_cases k <;> simp_all⟩

/-- At most one positive evaluation in each row, on a common nonzero kernel vector.
Here each row has `m + 3` entries. -/
theorem sparse_kernel {r m : ℕ} {J : Type*} [Fintype J] (hr : 0 < r)
    (hj : Fintype.card J = m + 3) (A : Fin r → J → E →ₗ[ℝ] ℝ) (π : E →ₗ[ℝ] F)
    (hd : finrank ℝ F + (r * m + r) ≤ finrank ℝ E) :
    ∃ u : E, u ≠ 0 ∧ π u = 0 ∧ ∃ p : Fin r → J, ∀ i j, j ≠ p i → A i j u ≤ 0 := by
  let e : Fin m ⊕ Fin 3 ≃ J := Fintype.equivOfCardEq (by simp [hj])
  let B := fun (i : Fin r) (j : Fin 3) => A i (e (.inr j))
  let med (i : Fin r) (x : E) := middle (B i 0 x) (B i 1 x) (B i 2 x)
  let g (z : E × ℝ) : F × ((Fin r × Fin m → ℝ) × (Fin r → ℝ)) :=
    (π z.1, fun t => A t.1 (e (.inl t.2)) z.1, fun i => med i z.1 - z.2)
  have hg : Continuous g := by
    have ca := fun i j => (A i j).continuous_of_finiteDimensional
    have cp := π.continuous_of_finiteDimensional
    unfold g med B middle
    fun_prop
  have odd : ∀ z, g (-z) = -g z := by
    intro z
    ext <;> simp [g, med, middle_neg, B, sub_eq_add_neg, add_comm]
  obtain ⟨⟨x, t⟩, ne, hz⟩ := odd_zero g hg odd (by simpa [finrank_prod, finrank_pi] using hd)
  have hp : π x = 0 := congrArg Prod.fst hz
  have ha (i : Fin r) (j : Fin m) : A i (e (.inl j)) x = 0 :=
    congrFun (congrArg (fun w => w.2.1) hz) (i, j)
  have hm (i : Fin r) : med i x = t :=
    sub_eq_zero.mp (congrFun (congrArg (fun w => w.2.2) hz) i)
  have nx : x ≠ 0 := by
    intro he
    have ht := hm ⟨0, hr⟩
    simp [he, med, middle] at ht
    exact ne (Prod.ext he ht.symm)
  have sign : ∃ u : E, u ≠ 0 ∧ π u = 0 ∧
      (∀ i j, A i (e (.inl j)) u = 0) ∧ ∀ i, med i u ≤ 0 := by
    rcases le_total t 0 with ht | ht
    · exact ⟨x, nx, hp, ha, fun i => (hm i).trans_le ht⟩
    · refine ⟨-x, neg_ne_zero.mpr nx, by simp [hp], fun i j => by simp [ha], fun i => ?_⟩
      simp only [med, map_neg, middle_neg, neg_nonpos]
      exact ht.trans_eq (hm i).symm
  obtain ⟨u, nu, pu, au, mu⟩ := sign
  choose j hj' using fun i => middle_nonpos (fun k => B i k u) (mu i)
  refine ⟨u, nu, pu, fun i => e (.inr (j i)), ?_⟩
  intro i y hy
  obtain ⟨k, rfl⟩ := e.surjective y
  cases k with
  | inl k => exact (au i k).le
  | inr k => exact hj' i k (fun h => hy (by rw [h]))

end TopComb.MinkowskiVertices
