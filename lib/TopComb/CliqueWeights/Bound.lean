module

public import TopComb.CliqueWeights.Balance
public import TopComb.CliqueWeights.Compression

/-!
# The flag diameter estimate in Corollary 6.2

The inequality for q-cliques obtained from Zykov's theorem in
arXiv:2611.08071 follows here by pooling and balancing integer weights.
Only the arithmetic mean of the part sizes enters the estimate.
-/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.LayerBounds TopComb.BannerComplexes

namespace TopComb.CliqueWeights

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {W A B : Finset ι} {q d : ℕ}

/-- The Zykov bound for a flag family, multiplied by the denominator `d^q`. -/
theorem level_bound (h : Pure S d W) (hf : FlagDiameter.Flag (faces S))
    (hw : ∀ x ∈ W, ∃ D ∈ S, x ∈ D) (hd : 0 < d) (hq : 2 ≤ q) :
    (level S W q).card * d ^ q ≤ d.choose q * W.card ^ q := by
  let w : ι → ℕ := fun v => if v ∈ W then d else 0
  have hv (v) (hv : v ∈ W) : {v} ∈ faces S := by
    obtain ⟨D, hD, hvD⟩ := hw v hv
    exact ⟨D, hD, singleton_subset_iff.mpr hvD⟩
  have hs : Supported W w := by
    intro v
    by_cases hv : v ∈ W <;> simp [w, hv, hd]
  obtain ⟨A, ha, g, hg, hz, hl⟩ := concentrate hf hv hs (level S W q)
    (fun _ ht => (level_spec.mp ht).2)
  have he : ∑ v ∈ A, g v = A.card * W.card := by
    rw [hg, (h _ ha).2, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => ite_eq_left hv
  rw [← scale]
  have hb := balanced A g W.card q hq he
  rw [(h _ ha).2] at hb
  exact hl.trans ((restrict_score h ha hz).le.trans hb)

theorem flag_links (hf : FlagDiameter.Flag (faces S)) : Deficiency S 0 := by
  intro T ht _ U hU
  refine ⟨disjoint_left.mpr (fun x hx => disjoint_left.mp (hU x hx x hx).1
    (mem_insert_self _ _)), hf _ ?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact faces_down (hU x hx y hy).2 subset_union_left
  · exact faces_down (hU x hx x hx).2 (insert_subset
      (mem_union_left _ (mem_insert_self _ _)) (singleton_subset_iff.mpr (mem_union_right _ hy)))
  · exact faces_down (hU y hy y hy).2 (insert_subset (mem_union_right _ hx)
      (singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _))))
  · exact faces_down ht (insert_subset hx (singleton_subset_iff.mpr hy))

theorem degree_factor (hq : 2 ≤ q) (hd : q < d) :
    d * (d-1).choose (q-1) = d.choose q * q := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega), Nat.sub_add_cancel (show 1 ≤ d by omega)]
    using Nat.add_one_mul_choose_eq (d-1) (q-1)

/-- Corollary 6.2. The diameter is at most `3d/q ((n/d)^q − 1)`.
Both sides are multiplied by the positive denominator `q d^q`. -/
theorem corollary_6_2 (h : Pure S d W) (hf : FlagDiameter.Flag (faces S))
    (hw : ∀ x ∈ W, ∃ D ∈ S, x ∈ D) (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 2 ≤ q) (hd : q < d) :
    q * d ^ q * (facetPathGraph S d).dist A B ≤ 3 * d * (W.card ^ q - d ^ q) := by
  let b := (d-1).choose (q-1)
  let c := d.choose q
  let N := (level S W q).card
  let L := (facetPathGraph S d).dist A B
  have hl : b * L ≤ 3 * (N - c) := by
    simpa [b, N, L, c] using cover_linear h hn hc ha hb (by omega : 1 ≤ q) hd (flag_links hf)
  have hz : N * d ^ q ≤ c * W.card ^ q := level_bound h hf hw (by omega) hq
  have hcz : (N - c) * d ^ q ≤ c * (W.card ^ q - d ^ q) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    exact Nat.sub_le_sub_right hz _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c from Nat.choose_pos hd.le)
  calc
    c * (q * d ^ q * L) = c * q * (d ^ q * L) := by ring
    _ = d * ((b * L) * d ^ q) := by rw [show c * q = d * b from (degree_factor hq hd).symm]; ring
    _ ≤ d * ((3 * (N - c)) * d ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = 3 * d * ((N - c) * d ^ q) := by ring
    _ ≤ 3 * d * (c * (W.card ^ q - d ^ q)) := Nat.mul_le_mul_left _ hcz
    _ = c * (3 * d * (W.card ^ q - d ^ q)) := by ring

end TopComb.CliqueWeights
