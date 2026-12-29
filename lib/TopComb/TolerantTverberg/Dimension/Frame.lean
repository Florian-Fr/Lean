module

public import TopComb.TolerantTverberg.Dimension.Interfaces

/-!
# The frame of the proof of Theorem B.1

The proof of Theorem B.1 is divided into steps whose statements are the definitions
`TopComb.TolerantTverberg.Dimension.BaseMapStmt`, …, `CancelStmt`. `Statements r s e n₁` collects
them, and the theorems of this file have it as a hypothesis: they are the assembly of the proof, not
Theorem B.1 itself.

* `isHalfSpaceMap_coneMap`: a cone map in general position is a half-space map.
* `Statements.exists_map`: for `r s = (r - 1) (e + 1)` and at least `n₁` and `r (s + 1)` vertices
  there is a continuous map to `ℝ^{e+1}` without universal center with `(r - 1) (d + 1)` vertices,
  `d = e + 1`.
* `exists_forall_not_centerConjectureAt`: for `r ≥ 2`, `k ≥ 3` the conjecture of Kim and Lew fails
  in dimension `r k` for all large numbers of vertices.
* `exists_not_centerConjectureAt_of_isPrimePow`: it fails for every prime power `r` in infinitely
  many dimensions.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s n₁ : ℕ}

/-- The statements of the steps of the proof of Theorem B.1 in dimension `d = e + 1`. A step that
uses the result of another one has that result as a hypothesis. -/
structure Statements (r s e n₁ : ℕ) : Prop where
  /-- The base map. -/
  baseMap : BaseMapStmt r s e
  /-- One finger move. -/
  finger : FingerStmt r s e
  /-- Homotopies with prescribed numbers of crossings. -/
  homotopy : FingerStmt r s e → HomotopyStmt r s e
  /-- Disjunction in a convex open set, from the statement on disks. -/
  disjunctionIn : DisksInStmt (e + 1) → DisjunctionInStmt r s (e + 1)
  /-- Proposition B.5. -/
  signs : SignsStmt r s n₁
  /-- The estimate (B.4). -/
  bound : BoundStmt r s e
  /-- Piecewise linear maps with the same intersection numbers. -/
  pl : PLStmt r s e
  /-- The insertion of a homotopy, formula (B.5). -/
  collar : CollarStmt r s e
  /-- Lemma B.7. -/
  cancel : DisjunctionInStmt r s (e + 1) → CancelStmt r s e

/-! ### The base map -/

theorem coneMap_of_card_le {g : Fin (N + 1) → Fin e → ℝ}
    {a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ} {x : Fin (N + 1) → ℝ} (hx : #(supp x) ≤ s) :
    coneMap s g a x = lift (affMap g x) 0 := dite_eq_right fun h => by omega

/-- A cone map in general position is a half-space map. -/
theorem isHalfSpaceMap_coneMap (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1))
    {g : Fin (N + 1) → Fin e → ℝ} {a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ}
    (h : IsConeData r s g a) : IsHalfSpaceMap r s (skelCard N (s + 1)) (coneMap s g a) where
  continuousOn := h.isGPCont.continuousOn
  height_eq_zero p _ hp := by rw [coneMap_of_card_le hp, lift_last]
  height_pos p hp hps := by
    obtain ⟨hpS, hpc⟩ := mem_space_skelCard.1 hp
    have hc : #(supp p) = s + 1 := by omega
    have hne := supp_nonempty_of_mem_Simplex hpS
    have hm : 0 < (supp p).inf' hne p := (Finset.lt_inf'_iff _).2 fun v hv =>
      lt_of_le_of_ne (hpS.1 v) (Ne.symm (mem_supp.1 hv))
    rw [coneMap, dite_eq_left ⟨hne, hc⟩]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, lift_last, smul_eq_mul, mul_zero,
      sum_const_zero, add_zero]
    exact mul_pos (mul_pos (by positivity) hm) (h.height_pos _ hc)
  interPts_eq_empty τ hτ hd := by
    rw [← interPts_eq_empty_of_isGP hr hs hrs h.isGP_base hτ hd]
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    have hle : ∀ i, #(supp (x i)) ≤ s := fun i => (card_le_card (hx i).2).trans (hτ i)
    rw [coneMap_of_card_le (hle i), coneMap_of_card_le (hle j)]
    exact ⟨lift_left_injective, fun h => by rw [h]⟩

/-! ### Assembly -/

/-- Assembly of the steps: a half-space map on the simplex such that every candidate center of type
(B.3) has an outside vertex whose balanced extension has no common image point. -/
theorem Statements.exists_isHalfSpaceMap (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hrs : r * s = (r - 1) * (e + 1)) (H : Statements r s e n₁) (hN : n₁ ≤ N + 1) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ, IsHalfSpaceMap r s (Cx.full N) f ∧
      ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r),
        (Pairwise fun i j => Disjoint (C i) (C j)) → #(C i₀) = s → (∀ i ≠ i₀, #(C i) = s + 1) →
        ∃ v, (∀ i, v ∉ C i) ∧ interPts f (Function.update C i₀ (insert v (C i₀))) = ∅ := by
  obtain ⟨p, a, hpa⟩ := H.baseMap N
  have hf₀ := isHalfSpaceMap_coneMap (by omega) hs hrs hpa
  obtain ⟨κ, hκ, hcollar⟩ := H.collar
  obtain ⟨ε, hε, hhom⟩ := H.homotopy H.finger N
  -- the choice of the numbers of crossings
  obtain ⟨z, hz⟩ := H.signs N hN (interNum (coneMap s p a)) (H.bound N p a hpa)
    (fun U => κ * ε U) fun U => by
      rcases hκ with h | h <;> rcases hε U with h' | h' <;> simp [h, h']
  obtain ⟨g, G, hg, hG, hGz⟩ := hhom _ hpa.isGP_base z
  -- the map with these intersection numbers
  obtain ⟨f₁, hf₁, hf₁gp, hf₁c⟩ := hcollar N _ _ g G hf₀ hpa.isGPCont
    (fun q hq => coneMap_of_card_le (mem_space_skelCard.1 hq).2) hpa.isGP_base hg hG
  obtain ⟨f₂, hf₂, hf₂gp, hf₂c⟩ := H.pl N f₁ hf₁ hf₁gp
  obtain ⟨f₃, hf₃, hf₃c⟩ := H.cancel (H.disjunctionIn (disksInStmt _)) N f₂ hf₂ hf₂gp
  obtain ⟨f, hf, hff₃⟩ := hf₃.exists_extension (Nat.le_succ s) (Nat.succ_pos s)
  refine ⟨f, hf, fun C i₀ hd h₀ hC => ?_⟩
  obtain ⟨v, hv, hv0⟩ := hz C i₀ hd h₀ hC
  refine ⟨v, hv, ?_⟩
  set A := Function.update C i₀ (insert v (C i₀)) with hA
  have hAt : IsTuple (s + 1) A := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        rw [hA, Function.update_self, card_insert_of_notMem (hv i), h₀]
      · rw [hA, Function.update_of_ne hi, hC i hi]
    · change Disjoint _ _
      by_cases hi : i = i₀
      · subst hi
        rw [hA, Function.update_self, Function.update_of_ne hij.symm, disjoint_insert_left]
        exact ⟨hv j, hd hij⟩
      · by_cases hj : j = i₀
        · subst hj
          rw [hA, Function.update_self, Function.update_of_ne hij, disjoint_insert_right]
          exact ⟨hv i, hd hij⟩
        · rw [hA, Function.update_of_ne hi, Function.update_of_ne hj]
          exact hd hij
  have h0 : interNum f₂ A = 0 := by
    rw [hf₂c A hAt, hf₁c A hAt, ← hv0 A rfl, mul_sum]
    congr 1
    refine sum_congr rfl fun w hw => ?_
    have hU : IsTuple s (facets A w) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [facets, card_erase_of_mem (Fintype.mem_piFinset.1 hw i), hAt.1 i, Nat.add_sub_cancel]
      · exact (hAt.2 hij).mono (erase_subset _ _) (erase_subset _ _)
    rw [hGz _ hU]
    ring
  rw [← hf₃c A hAt h0]
  have hfA : ∀ i, ∀ q ∈ TopComb.face (A i), f q = f₃ q := fun i q hq =>
    hff₃ (mem_space_skelCard.2 ⟨hq.1, (card_le_card hq.2).trans (hAt.1 i).le⟩)
  ext x
  refine and_congr_right fun hx => forall₂_congr fun i j => ?_
  rw [hfA i _ (hx i), hfA j _ (hx j)]

/-- Assembly of the steps: with `d = e + 1`, a continuous map from the simplex to `ℝ^d` without
universal center with `(r - 1) (d + 1)` vertices. -/
theorem Statements.exists_map (hr : 2 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1))
    (H : Statements r s e n₁) (hN : n₁ ≤ N + 1) (hN' : r * (s + 1) ≤ N + 1) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ, ContinuousOn f (simplex (Fin (N + 1))) ∧
      ∀ C : Fin r → Finset (Fin (N + 1)), ∑ i, #(C i) = (r - 1) * (e + 1 + 1) →
        ¬ IsUniversalCenter f C := by
  obtain ⟨f, hf, h⟩ := H.exists_isHalfSpaceMap hr hs hrs hN
  refine ⟨f, ?_, fun C hC => hf.not_isUniversalCenter (by omega) hN' h ?_⟩
  · have := hf.continuousOn
    rwa [Cx.full_space, ← simplex_fin] at this
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hC hrs
    rw [hC]
    linarith

/-- Assembly of the steps: Conjecture A.1 fails in dimension `e + 1` for `n` vertices if `n` is at
least `n₁` and `r (s + 1)`. -/
theorem Statements.not_centerConjectureAt {n : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hrs : r * s = (r - 1) * (e + 1)) (H : Statements r s e n₁) (hn : n₁ ≤ n)
    (hn' : r * (s + 1) ≤ n) : ¬ CenterConjectureAt r (e + 1) n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel
    ((Nat.mul_pos (by omega : 0 < r) s.succ_pos).trans_le hn')).symm⟩
  intro hcon
  obtain ⟨f, hf, h⟩ := H.exists_map hr hs hrs hn hn'
  obtain ⟨C, hC, hcen⟩ := hcon f hf
  exact h C hC hcen

/-- The statements of the steps for all `r ≥ 2`, `k ≥ 3` and `d = r k = e + 1`, with some bound for
the number of vertices. -/
def AllStatements : Prop :=
  ∀ r k e : ℕ, 2 ≤ r → 3 ≤ k → r * k = e + 1 → ∃ n₁, Statements r ((r - 1) * k) e n₁

/-- Assembly of the steps: for `r ≥ 2` and `k ≥ 3` Conjecture A.1 fails in dimension `r k` for all
sufficiently large numbers of vertices. -/
theorem exists_forall_not_centerConjectureAt (H : AllStatements) {r k : ℕ} (hr : 2 ≤ r)
    (hk : 3 ≤ k) : ∃ N₁, ∀ n ≥ N₁, ¬ CenterConjectureAt r (r * k) n := by
  obtain ⟨e, he⟩ : ∃ e, r * k = e + 1 :=
    ⟨r * k - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
  obtain ⟨n₁, h⟩ := H r k e hr hk he
  refine ⟨max n₁ (r * ((r - 1) * k + 1)), fun n hn => ?_⟩
  rw [he]
  exact h.not_centerConjectureAt hr (Nat.mul_pos (by omega) (by omega)) (by rw [← he]; ring)
    ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)

/-- Assembly of the steps: for every prime power `r` Conjecture A.1 fails in infinitely many
dimensions, for numbers of vertices allowed in the conjecture. -/
theorem exists_not_centerConjectureAt_of_isPrimePow (H : AllStatements) {r : ℕ}
    (hr : IsPrimePow r) (D : ℕ) : ∃ d ≥ D, 1 ≤ d ∧ ∃ n, (r - 1) * (d + 1) + 2 ≤ n ∧
      ¬ CenterConjectureAt r d n := by
  have hr2 : 2 ≤ r := hr.two_le
  obtain ⟨N₁, h⟩ := exists_forall_not_centerConjectureAt H hr2 (k := D + 3) (by omega)
  refine ⟨r * (D + 3), by nlinarith, by nlinarith, max N₁ ((r - 1) * (r * (D + 3) + 1) + 2),
    le_max_right _ _, h _ (le_max_left _ _)⟩

end TopComb.TolerantTverberg.Dimension
