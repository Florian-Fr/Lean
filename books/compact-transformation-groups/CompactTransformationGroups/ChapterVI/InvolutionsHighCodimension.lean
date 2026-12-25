module

public import CompactTransformationGroups.ChapterVI.InvolutionsInfiniteOrder
public import TopComb.TransformationGroups.InvolutionOrder.OddTheorem

/-!
# Chapter VI, Section 8: involutions of infinite order with fixed sets of high codimension

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.6 (p. 346), for `k < n`: the
involutions of the Brieskorn spheres `W_{3,5}^{4n-1}` that change the signs of the last `2n - k`
coordinates.

The encodings are those of `CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean`:
the groups `Θ_kⁿ`, the exponents `CompactTransformationGroups.exponentsThreeFive`, all
orientations of the manifold and of the fixed set, and `addOrderOf x = 0` for the elements `x` of
infinite order. In addition:

* `TopComb.Brieskorn.signsChange` changes the signs of the coordinates in a finite set, here
  `CompactTransformationGroups.lastCoordinates`, the coordinates `z_k, …, z_{2n-1}` of
  `(u, v, z_1, …, z_{2n-1})`. The coordinate `z_j` has the index `j + 1`.
* `TopComb.Brieskorn.signsInvolution` is this involution with an orientation of the manifold and one
  of the fixed set.

Result:

* Theorem VI.8.6 for `1 ≤ k < n`: `theorem_VI_8_6_high_codimension`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

open TopComb TopComb.HomotopySphereInvolution TopComb.Brieskorn

namespace CompactTransformationGroups

/-- The coordinates `z_k, …, z_{2n-1}` of `(u, v, z_1, …, z_{2n-1})`: the indices from `k + 1`
on. -/
def lastCoordinates (n k : ℕ) : Finset (Fin (2 * n - 1 + 2)) :=
  Finset.univ.filter fun i => k + 1 ≤ (i : ℕ)

theorem mem_lastCoordinates {n k : ℕ} {i : Fin (2 * n - 1 + 2)} :
    i ∈ lastCoordinates n k ↔ k + 1 ≤ (i : ℕ) := by
  simp [lastCoordinates]

theorem card_lastCoordinates {n k : ℕ} (hk : k < n) : (lastCoordinates n k).card = 2 * n - k := by
  have h : lastCoordinates n k = Finset.Ici (⟨k + 1, by omega⟩ : Fin (2 * n - 1 + 2)) := by
    ext i
    rw [mem_lastCoordinates, Finset.mem_Ici, Fin.le_def]
  rw [h, Fin.card_Ici]
  change 2 * n - 1 + 2 - (k + 1) = _
  omega

theorem exponentsThreeFive_lastCoordinates {n k : ℕ} (hk : 1 ≤ k) :
    ∀ i ∈ lastCoordinates n k, exponentsThreeFive (2 * n - 1) i = 2 := fun i hi => by
  rw [mem_lastCoordinates] at hi
  refine exponentsThreeFive_of_ne i (fun h => ?_) fun h => ?_
  · rw [h, Fin.val_zero] at hi
    omega
  · rw [h, Fin.val_one] at hi
    omega

/-- **Theorem VI.8.6 for `k < n`** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.8.6 (p. 346)). For `1 ≤ k < n`, the involution
`T : (u, v, z_1, …, z_{2n-1}) ↦ (u, v, z_1, …, z_{k-1}, -z_k, …, -z_{2n-1})` on the Brieskorn sphere
`W_{3,5}^{4n-1}`, `4n - 1 = 2(2n - 1) + 1`, represents an element of infinite order in
`Θ_{2k-1}^{4n-1}`.

The manifold `W_{3,5}^{4n-1}` is homeomorphic to `S^{4n-1}`, the involution has fixed points, and
the manifold and the fixed set, of dimension `2k - 1`, have orientations. For all orientations, the
class of `T` has infinite order. -/
theorem theorem_VI_8_6_high_codimension {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    haveI hs := exponentsThreeFive_lastCoordinates (n := n) hk
    (∀ (z : Brieskorn (exponentsThreeFive (2 * n - 1))) (i : Fin (2 * n - 1 + 2)),
      (signsChange hs z).1 i = if k + 1 ≤ (i : ℕ) then -z.1 i else z.1 i) ∧
    Nonempty (FixedOrientation (𝓡 (2 * (2 * n - 1) + 1))
      (id : Brieskorn (exponentsThreeFive (2 * n - 1)) →
        Brieskorn (exponentsThreeFive (2 * n - 1))) (2 * (2 * n - 1) + 1)) ∧
    Nonempty (FixedOrientation (𝓡 (2 * (2 * n - 1) + 1)) (signsChange hs) (2 * k - 1)) ∧
    ∃ (hS : Nonempty (Brieskorn (exponentsThreeFive (2 * n - 1)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (2 * n - 1) + 1 + 1))) 1))
      (hF : ∃ z : Brieskorn (exponentsThreeFive (2 * n - 1)), signsChange hs z = z),
      ∀ (o : FixedOrientation (𝓡 (2 * (2 * n - 1) + 1))
          (id : Brieskorn (exponentsThreeFive (2 * n - 1)) →
            Brieskorn (exponentsThreeFive (2 * n - 1))) (2 * (2 * n - 1) + 1))
        (oF : FixedOrientation (𝓡 (2 * (2 * n - 1) + 1)) (signsChange hs) (2 * k - 1))
        [AddCommGroup (Theta (2 * (2 * n - 1) + 1) (2 * k - 1))],
        (∀ A B C : HomotopySphereInvolution (2 * (2 * n - 1) + 1) (2 * k - 1),
          IsConnectedSum A B C → Theta.mk C = Theta.mk A + Theta.mk B) →
        addOrderOf (Theta.mk (signsInvolution hs hS hF o oF)) = 0 := by
  have hs := exponentsThreeFive_lastCoordinates (n := n) hk
  have h01 : (0 : Fin (2 * n - 1 + 2)) ≠ 1 := by simp
  have h0 : (0 : Fin (2 * n - 1 + 2)) ∉ lastCoordinates n k := by
    rw [mem_lastCoordinates, Fin.val_zero]
    omega
  have h1 : (1 : Fin (2 * n - 1 + 2)) ∉ lastCoordinates n k := by
    rw [mem_lastCoordinates, Fin.val_one]
    omega
  have hS : Nonempty (Brieskorn (exponentsThreeFive (2 * n - 1)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (2 * n - 1) + 1 + 1))) 1) :=
    nonempty_homeomorph_sphere (n := 2 * (2 * n - 1) + 1) h01 (by decide : Odd 3)
      (by decide : Odd 5) (by decide : Nat.Coprime 3 5) exponentsThreeFive_of_ne (by omega)
  have hF := exists_signsChange_eq hs (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) h01 h0 h1
    (by decide : Odd 3)
  have hd : 2 * k - 1 + 2 * (lastCoordinates n k).card = 2 * (2 * n - 1) + 1 := by
    rw [card_lastCoordinates hkn]
    omega
  have : NeZero (2 * k - 1) := ⟨by omega⟩
  refine ⟨fun z i => ?_, nonempty_orientation, nonempty_fixedOrientation_signs hs hd, hS, hF,
    fun o oF _ hadd => addOrderOf_signsInvolution (m := 2 * n - 1) (by omega) ⟨n - 1, by omega⟩ rfl
      (by omega) (by omega) h01 rfl rfl exponentsThreeFive_of_ne hs hd hS hF o oF hadd⟩
  rw [signsChange_apply]
  exact if_congr mem_lastCoordinates rfl rfl

end CompactTransformationGroups
