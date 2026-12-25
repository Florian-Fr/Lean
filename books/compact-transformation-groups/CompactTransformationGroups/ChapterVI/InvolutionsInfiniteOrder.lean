module

public import TopComb.TransformationGroups.InvolutionOrder.BrieskornOrder

/-!
# Chapter VI, Section 8: involutions of infinite order in `Θ_kⁿ`

Bredon, *Introduction to Compact Transformation Groups*, Theorems VI.8.3, VI.8.4 and VI.8.6 (pp.
340-347), on the involutions of Brieskorn spheres that change the signs of some of the coordinates.

Encodings.

* The groups `Θ_kⁿ` are those of `remark_VI_8_homotopy_spheres`
  (`CompactTransformationGroups/ChapterVI/HomotopySphereInvolutions.lean`): the set
  `TopComb.HomotopySphereInvolution.Theta n k` of `L`-equivalence classes. The statements hold for
  each group structure on this set in which the class of each connected sum is the sum of the
  classes; that theorem gives one, and it is determined by this condition.
* `W_{3,5}^{2k+1}` is the Brieskorn variety `TopComb.Brieskorn (exponentsThreeFive k)`, with the
  exponents `3, 5, 2, …, 2` of the coordinates `u, v, z_1, …, z_k`, and `W_3^{4n+1}` is
  `TopComb.Brieskorn (exponentsThree n)`, with the exponents `3, 2, …, 2` of `z_0, …, z_{2n+1}`.
  They are smooth manifolds as regular level sets, and homeomorphic to spheres.
* `TopComb.Brieskorn.signChange` changes the sign of one coordinate, here the last one, and
  `TopComb.Brieskorn.sphereInvolution` is this involution with an orientation of the manifold and
  one of the fixed set. The book does not fix the orientations; the statements hold for all of them.
* An element `x` of a group has infinite order if `addOrderOf x = 0`, that is, `m x ≠ 0` for all
  `m ≥ 1`.

Results:

* Theorem VI.8.4: `theorem_VI_8_4`;
* Theorem VI.8.3 for `n = k`, where the order is infinite (p. 341): `theorem_VI_8_3_infinite`;
* Theorem VI.8.6 for `k = 2n - 1`, `n ≥ 2`: `theorem_VI_8_6_codimension_two`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

open TopComb TopComb.HomotopySphereInvolution TopComb.Brieskorn

namespace CompactTransformationGroups

/-- The exponents `3, 5, 2, …, 2` of the coordinates `u, v, z_1, …, z_k`. -/
def exponentsThreeFive (k : ℕ) : Fin (k + 2) → ℕ := Fin.cons 3 (Fin.cons 5 fun _ => 2)

/-- The exponents `3, 2, …, 2` of the coordinates `z_0, …, z_{2n+1}`. -/
def exponentsThree (n : ℕ) : Fin (2 * n + 2) → ℕ := Fin.cons 3 fun _ => 2

theorem exponentsThreeFive_of_ne {k : ℕ} (j : Fin (k + 2)) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    exponentsThreeFive k j = 2 := by
  induction j using Fin.cases with
  | zero => exact absurd rfl h0
  | succ j =>
    induction j using Fin.cases with
    | zero => exact absurd rfl h1
    | succ j => rfl

theorem exponentsThree_of_ne {n : ℕ} (j : Fin (2 * n + 2)) (h0 : j ≠ 0) :
    exponentsThree n j = 2 := by
  induction j using Fin.cases with
  | zero => exact absurd rfl h0
  | succ j => rfl

theorem exponentsThreeFive_last {k : ℕ} (hk : k ≠ 0) : exponentsThreeFive k (Fin.last _) = 2 :=
  exponentsThreeFive_of_ne _ (by simp) (by simp [Fin.ext_iff, hk])

theorem exponentsThree_last (n : ℕ) : exponentsThree n (Fin.last _) = 2 :=
  exponentsThree_of_ne _ (by simp)

instance (k : ℕ) (j : Fin (k + 2)) : NeZero (exponentsThreeFive k j) := ⟨by
  by_cases h0 : j = 0
  · subst h0; exact three_ne_zero
  by_cases h1 : j = 1
  · subst h1; exact (by norm_num : (5 : ℕ) ≠ 0)
  rw [exponentsThreeFive_of_ne j h0 h1]
  exact two_ne_zero⟩

instance (n : ℕ) (j : Fin (2 * n + 2)) : NeZero (exponentsThree n j) := ⟨by
  by_cases h0 : j = 0
  · subst h0; exact three_ne_zero
  rw [exponentsThree_of_ne j h0]
  exact two_ne_zero⟩

/-- The dimension of `W_{3,5}^{2k+1}`. -/
instance (k : ℕ) : Fact (2 * Fintype.card (Fin (k + 2)) = 2 * k + 1 + 3) :=
  ⟨by rw [Fintype.card_fin]; ring⟩

/-- The dimension of `W_3^{4n+1}`. -/
instance (n : ℕ) : Fact (2 * Fintype.card (Fin (2 * n + 2)) = 4 * n + 1 + 3) :=
  ⟨by rw [Fintype.card_fin]; ring⟩

/-- **Theorem VI.8.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.4 (p.
341)). For `k ≥ 2`, the involution `T : (u, v, z_1, …, z_k) ↦ (u, v, z_1, …, z_{k-1}, -z_k)` on the
Brieskorn sphere `W_{3,5}^{2k+1}` represents an element of infinite order in `Θ_{2k-1}^{2k+1}`.

The manifold `W_{3,5}^{2k+1}` is homeomorphic to `S^{2k+1}`, the involution has fixed points, and
the manifold and the fixed set, of dimension `2k - 1`, have orientations. For all orientations, the
class of `T` has infinite order. -/
theorem theorem_VI_8_4 {k : ℕ} (hk : 2 ≤ k) :
    haveI ha : exponentsThreeFive k (Fin.last (k + 1)) = 2 := exponentsThreeFive_last (by omega)
    (∀ (z : Brieskorn (exponentsThreeFive k)) (i : Fin (k + 2)),
      (signChange ha z).1 i = if i = Fin.last (k + 1) then -z.1 i else z.1 i) ∧
    Nonempty (FixedOrientation (𝓡 (2 * k + 1))
      (id : Brieskorn (exponentsThreeFive k) → Brieskorn (exponentsThreeFive k)) (2 * k + 1)) ∧
    Nonempty (FixedOrientation (𝓡 (2 * k + 1)) (signChange ha) (2 * k - 1)) ∧
    ∃ (hS : Nonempty (Brieskorn (exponentsThreeFive k) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1))
      (hF : ∃ z : Brieskorn (exponentsThreeFive k), signChange ha z = z),
      ∀ (o : FixedOrientation (𝓡 (2 * k + 1))
          (id : Brieskorn (exponentsThreeFive k) → Brieskorn (exponentsThreeFive k)) (2 * k + 1))
        (oF : FixedOrientation (𝓡 (2 * k + 1)) (signChange ha) (2 * k - 1))
        [AddCommGroup (Theta (2 * k + 1) (2 * k - 1))],
        (∀ A B C : HomotopySphereInvolution (2 * k + 1) (2 * k - 1), IsConnectedSum A B C →
          Theta.mk C = Theta.mk A + Theta.mk B) →
        addOrderOf (Theta.mk (sphereInvolution ha hS hF o oF)) = 0 := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have ha : exponentsThreeFive k (Fin.last (k + 1)) = 2 := exponentsThreeFive_last (by omega)
  have hS : Nonempty (Brieskorn (exponentsThreeFive k) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :=
    nonempty_homeomorph_sphere (n := 2 * k + 1) h01 (by decide : Odd 3) (by decide : Odd 5)
      (by decide : Nat.Coprime 3 5) exponentsThreeFive_of_ne (by omega)
  have hF : ∃ z : Brieskorn (exponentsThreeFive k), signChange ha z = z :=
    (isConnected_fixed (u := 0) (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) ha
      (by simp [Fin.ext_iff]) (fun j hj _ => coprime_of_eq_two (a := exponentsThreeFive k) (p := 3)
        (u := 0) (w := 1) (by norm_num) (by norm_num) rfl rfl exponentsThreeFive_of_ne j hj)
      (by rw [Fintype.card_fin]; omega)).nonempty
  have : NeZero (2 * k + 1 - 2) := ⟨by omega⟩
  refine ⟨signChange_apply ha, nonempty_orientation, ?_, hS, hF, fun o oF _ hadd =>
    addOrderOf_three_five hk rfl rfl h01 ha rfl rfl exponentsThreeFive_of_ne hS hF o oF hadd⟩
  exact (show 2 * k + 1 - 2 = 2 * k - 1 by omega) ▸ nonempty_fixedOrientation ha

/-- **Theorem VI.8.3 for `n = k`, with infinite order** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.3 (p. 340) and the remark on p. 341). For `n ≥ 1`, the
involution `T : (z_0, …, z_{2n+1}) ↦ (z_0, …, z_{2n}, -z_{2n+1})` on the Brieskorn manifold
`W_3^{4n+1}` represents an element of infinite order in `Θ_{4n-1}^{4n+1}`.

The manifold `W_3^{4n+1}` is homeomorphic to `S^{4n+1}`, the involution has fixed points, and the
manifold and the fixed set, of dimension `4n - 1`, have orientations. For all orientations, the
class of `T` has infinite order. -/
theorem theorem_VI_8_3_infinite {n : ℕ} (hn : 1 ≤ n) :
    haveI ha : exponentsThree n (Fin.last (2 * n + 1)) = 2 := exponentsThree_last n
    (∀ (z : Brieskorn (exponentsThree n)) (i : Fin (2 * n + 2)),
      (signChange ha z).1 i = if i = Fin.last (2 * n + 1) then -z.1 i else z.1 i) ∧
    Nonempty (FixedOrientation (𝓡 (4 * n + 1))
      (id : Brieskorn (exponentsThree n) → Brieskorn (exponentsThree n)) (4 * n + 1)) ∧
    Nonempty (FixedOrientation (𝓡 (4 * n + 1)) (signChange ha) (4 * n - 1)) ∧
    ∃ (hS : Nonempty (Brieskorn (exponentsThree n) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1))
      (hF : ∃ z : Brieskorn (exponentsThree n), signChange ha z = z),
      ∀ (o : FixedOrientation (𝓡 (4 * n + 1))
          (id : Brieskorn (exponentsThree n) → Brieskorn (exponentsThree n)) (4 * n + 1))
        (oF : FixedOrientation (𝓡 (4 * n + 1)) (signChange ha) (4 * n - 1))
        [AddCommGroup (Theta (4 * n + 1) (4 * n - 1))],
        (∀ A B C : HomotopySphereInvolution (4 * n + 1) (4 * n - 1), IsConnectedSum A B C →
          Theta.mk C = Theta.mk A + Theta.mk B) →
        addOrderOf (Theta.mk (sphereInvolution ha hS hF o oF)) = 0 := by
  have ha : exponentsThree n (Fin.last (2 * n + 1)) = 2 := exponentsThree_last n
  have hS : Nonempty (Brieskorn (exponentsThree n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1) :=
    nonempty_homeomorph_sphere_of_odd (n := 4 * n + 1) (u := 0) (by decide : Odd 3)
      exponentsThree_of_ne (l := 2 * n + 1) (Fintype.card_fin _) ⟨n, rfl⟩ (by omega)
  have hF : ∃ z : Brieskorn (exponentsThree n), signChange ha z = z :=
    (isConnected_fixed (u := 0) (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) ha
      (by simp [Fin.ext_iff]) (fun j hj _ => by
        rw [exponentsThree_of_ne j hj]; exact (by decide : Nat.Coprime 3 2))
      (by rw [Fintype.card_fin]; omega)).nonempty
  have : NeZero (4 * n + 1 - 2) := ⟨by omega⟩
  refine ⟨signChange_apply ha, nonempty_orientation, ?_, hS, hF, fun o oF _ hadd =>
    addOrderOf_three (m := 2 * n) (by omega) (by ring) (by omega) (u := 0) ha rfl
      exponentsThree_of_ne hS hF o oF hadd⟩
  exact (show 4 * n + 1 - 2 = 4 * n - 1 by omega) ▸ nonempty_fixedOrientation ha

/-- **Theorem VI.8.6 for `k = 2n - 1`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.8.6 (p. 346)). For `n ≥ 2`, the involution
`(u, v, z_1, …, z_{2n-1}) ↦ (u, v, z_1, …, z_{2n-2}, -z_{2n-1})` on the Brieskorn sphere
`W_{3,5}^{4n-1}`, `4n - 1 = 2(2n - 1) + 1`, represents an element of infinite order in
`Θ_{4n-3}^{4n-1}`. This is Theorem VI.8.4 with `2n - 1` in place of `k`. -/
theorem theorem_VI_8_6_codimension_two {n : ℕ} (hn : 2 ≤ n) :
    haveI ha : exponentsThreeFive (2 * n - 1) (Fin.last (2 * n - 1 + 1)) = 2 :=
      exponentsThreeFive_last (by omega)
    ∃ (hS : Nonempty (Brieskorn (exponentsThreeFive (2 * n - 1)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (2 * n - 1) + 1 + 1))) 1))
      (hF : ∃ z : Brieskorn (exponentsThreeFive (2 * n - 1)), signChange ha z = z),
      ∀ (o : FixedOrientation (𝓡 (2 * (2 * n - 1) + 1))
          (id : Brieskorn (exponentsThreeFive (2 * n - 1)) →
            Brieskorn (exponentsThreeFive (2 * n - 1))) (2 * (2 * n - 1) + 1))
        (oF : FixedOrientation (𝓡 (2 * (2 * n - 1) + 1)) (signChange ha) (2 * (2 * n - 1) - 1))
        [AddCommGroup (Theta (2 * (2 * n - 1) + 1) (2 * (2 * n - 1) - 1))],
        (∀ A B C : HomotopySphereInvolution (2 * (2 * n - 1) + 1) (2 * (2 * n - 1) - 1),
          IsConnectedSum A B C → Theta.mk C = Theta.mk A + Theta.mk B) →
        addOrderOf (Theta.mk (sphereInvolution ha hS hF o oF)) = 0 :=
  (theorem_VI_8_4 (k := 2 * n - 1) (by omega)).2.2.2

end CompactTransformationGroups
