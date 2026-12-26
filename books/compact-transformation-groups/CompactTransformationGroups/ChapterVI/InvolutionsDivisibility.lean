module

public import CompactTransformationGroups.ChapterVI.InvolutionsInfiniteOrder
public import TopComb.GenusIntegrality.InvolutionOrder

/-!
# Chapter VI, Section 8: the order of involutions on the Brieskorn manifolds `W_3^{4n+1}`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.3 (p. 340): the involutions of
`W_3^{4n+1}` that change the signs of the last `2(n - k) + 1` coordinates, `1 ≤ k ≤ n`.

The encodings are those of `CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean`:
the groups `Θ_kⁿ`, the exponents `CompactTransformationGroups.exponentsThree`, all orientations of
the manifold and of the fixed set, and `addOrderOf x = 0` for the elements `x` of infinite order. In
addition:

* `TopComb.Brieskorn.signsChange` changes the signs of the coordinates in a finite set, here
  `CompactTransformationGroups.lastCoordinatesThree`, the coordinates `z_{2k+1}, …, z_{2n+1}` of
  `(z_0, …, z_{2n+1})`.
* `TopComb.Brieskorn.signsInvolution` is this involution with an orientation of the manifold and one
  of the fixed set.
* The number `a_k` is `if Even k then 1 else 2`.

Result:

* Theorem VI.8.3 for `1 ≤ k ≤ n`: `theorem_VI_8_3`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

open TopComb TopComb.HomotopySphereInvolution TopComb.Brieskorn

namespace CompactTransformationGroups

/-- The coordinates `z_{2k+1}, …, z_{2n+1}` of `(z_0, …, z_{2n+1})`. -/
def lastCoordinatesThree (n k : ℕ) : Finset (Fin (2 * n + 2)) :=
  Finset.univ.filter fun i => 2 * k + 1 ≤ (i : ℕ)

theorem mem_lastCoordinatesThree {n k : ℕ} {i : Fin (2 * n + 2)} :
    i ∈ lastCoordinatesThree n k ↔ 2 * k + 1 ≤ (i : ℕ) := by
  simp [lastCoordinatesThree]

theorem card_lastCoordinatesThree {n k : ℕ} (hk : k ≤ n) :
    (lastCoordinatesThree n k).card = 2 * (n - k) + 1 := by
  have h : lastCoordinatesThree n k = Finset.Ici (⟨2 * k + 1, by omega⟩ : Fin (2 * n + 2)) := by
    ext i
    rw [mem_lastCoordinatesThree, Finset.mem_Ici, Fin.le_def]
  rw [h, Fin.card_Ici]
  change 2 * n + 2 - (2 * k + 1) = _
  omega

theorem exponentsThree_lastCoordinatesThree {n k : ℕ} :
    ∀ i ∈ lastCoordinatesThree n k, exponentsThree n i = 2 := fun i hi => by
  rw [mem_lastCoordinatesThree] at hi
  refine exponentsThree_of_ne i fun h => ?_
  rw [h, Fin.val_zero] at hi
  omega

/-- **Theorem VI.8.3** (Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.3 (p.
340)). For `1 ≤ k ≤ n`, the involution
`T : (z_0, …, z_{2n+1}) ↦ (z_0, …, z_{2k}, -z_{2k+1}, …, -z_{2n+1})` on the Brieskorn manifold
`W_3^{4n+1}` represents an element in `Θ_{4k-1}^{4n+1}` whose order is either infinite or is
divisible by `2^{2k} (2^{2k-1} - 1) a_k`, where `a_k = 1` or `a_k = 2` according as `k` is even or
odd.

The manifold `W_3^{4n+1}` is homeomorphic to `S^{4n+1}`, the involution has fixed points, and the
manifold and the fixed set, of dimension `4k - 1`, have orientations. The statement on the order
holds for all orientations. -/
theorem theorem_VI_8_3 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    haveI hs := exponentsThree_lastCoordinatesThree (n := n) (k := k)
    (∀ (z : Brieskorn (exponentsThree n)) (i : Fin (2 * n + 2)),
      (signsChange hs z).1 i = if 2 * k + 1 ≤ (i : ℕ) then -z.1 i else z.1 i) ∧
    Nonempty (FixedOrientation (𝓡 (4 * n + 1))
      (id : Brieskorn (exponentsThree n) → Brieskorn (exponentsThree n)) (4 * n + 1)) ∧
    Nonempty (FixedOrientation (𝓡 (4 * n + 1)) (signsChange hs) (4 * k - 1)) ∧
    ∃ (hS : Nonempty (Brieskorn (exponentsThree n) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1))
      (hF : ∃ z : Brieskorn (exponentsThree n), signsChange hs z = z),
      ∀ (o : FixedOrientation (𝓡 (4 * n + 1))
          (id : Brieskorn (exponentsThree n) → Brieskorn (exponentsThree n)) (4 * n + 1))
        (oF : FixedOrientation (𝓡 (4 * n + 1)) (signsChange hs) (4 * k - 1))
        [AddCommGroup (Theta (4 * n + 1) (4 * k - 1))],
        (∀ A B C : HomotopySphereInvolution (4 * n + 1) (4 * k - 1), IsConnectedSum A B C →
          Theta.mk C = Theta.mk A + Theta.mk B) →
        addOrderOf (Theta.mk (signsInvolution hs hS hF o oF)) = 0 ∨
          2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * (if Even k then 1 else 2) ∣
            addOrderOf (Theta.mk (signsInvolution hs hS hF o oF)) := by
  have hs := exponentsThree_lastCoordinatesThree (n := n) (k := k)
  have h0 : (0 : Fin (2 * n + 2)) ∉ lastCoordinatesThree n k := by
    rw [mem_lastCoordinatesThree, Fin.val_zero]
    omega
  have h1 : (1 : Fin (2 * n + 2)) ∉ lastCoordinatesThree n k := by
    rw [mem_lastCoordinatesThree, Fin.val_one]
    omega
  have hS : Nonempty (Brieskorn (exponentsThree n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1) :=
    nonempty_homeomorph_sphere_of_odd (n := 4 * n + 1) (u := 0) (by decide : Odd 3)
      exponentsThree_of_ne (l := 2 * n + 1) (Fintype.card_fin _) ⟨n, rfl⟩ (by omega)
  have hF := exists_signsChange_eq hs (fun i => Nat.pos_of_ne_zero (NeZero.ne _))
    (by simp : (0 : Fin (2 * n + 2)) ≠ 1) h0 h1 (by decide : Odd 3)
  have hd : 4 * k - 1 + 2 * (lastCoordinatesThree n k).card = 4 * n + 1 := by
    rw [card_lastCoordinatesThree hkn]
    omega
  have : NeZero (4 * k - 1) := ⟨by omega⟩
  refine ⟨fun z i => ?_, nonempty_orientation, nonempty_fixedOrientation_signs hs hd, hS, hF,
    fun o oF _ hadd => .inr (FixedSetClosing.dvd_addOrderOf_signsInvolution hk hkn (u := 0) rfl
      exponentsThree_of_ne hs (card_lastCoordinatesThree hkn) hS hF o oF hadd)⟩
  rw [signsChange_apply]
  exact if_congr mem_lastCoordinatesThree rfl rfl

end CompactTransformationGroups
