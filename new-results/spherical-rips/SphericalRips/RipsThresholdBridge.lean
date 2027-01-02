import SphericalRips.RipsThresholdMain
import SphericalRips.RipsGap
import SphericalRips.RipsUniqueBridge

/-!
# Pentagon threshold: proving the propositions `PentagonBound`, `PentagonEquality`

The stationary-gap modules (`RipsGap`) state Theorem `thm:pent` of the manuscript
(`SphericalRips.tex`) as two named propositions: `PentagonBound n` (inequality part: "`n + 4`
distinct unit vectors of `ℝ^{n+1}` with all pairwise inner products greater than `-α*_n`
contain at most four positive bases") and `PentagonEquality k` (equality clause: at the closed
bound `-α*_{k+1}` five positive bases force the critical configuration `X^*_{k+2}`).

* `pentagonBound`: `PentagonBound n` for every `n ≥ 2`, from `pent_threshold_five`;
* `pentagonEquality`: `PentagonEquality k` for every `k ≥ 1`, from the minimization step
  `posStress_of_le_rStar` and the uniqueness part of Proposition `prop:pentstress`
  (`pentstress_uniqueness`, module `RipsUniqueBridge`).

The headline theorems with both propositions discharged are in `RipsFinal`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- Five positive bases in a set of `m + 3` points give five distinct vertices of its balancing
polytope. -/
theorem fiveVertices_of_posBases {m : ℕ} (T : Finset (Eu m)) (hT : T.card = m + 3)
    (h5 : 5 ≤ (posBases T).card) : FiveVertices (Subtype.val : T → Eu m) := by
  classical
  obtain ⟨B, hBinj, hBmem⟩ := exists_fin_of_le_ncard
    (s := ((posBases T : Finset (Finset (Eu m))) : Set (Finset (Eu m))))
    (k := 5) (by omega) (by rw [Set.ncard_coe_finset]; omega)
  have hB : ∀ k, B k ⊆ T ∧ IsPosBasisPts (B k) := fun k => mem_posBases.mp (hBmem k)
  choose pw hpos hsum hbal using fun k => (hB k).2.2
  set y : T → Eu m := Subtype.val
  set p : Fin 5 → T → ℝ := fun k v => if (v : Eu m) ∈ B k then pw k v else 0 with hp
  have hsub : ∀ k, T ∩ B k = B k := fun k => inter_eq_right.mpr (hB k).1
  have hvert : ∀ k, IsVertex y (p k) := by
    intro k
    refine ⟨⟨fun v => ?_, ?_, ?_⟩, ?_⟩
    · simp only [hp]; split_ifs with h
      · exact (hpos k v h).le
      · exact le_rfl
    · rw [show (∑ v : T, p k v) = ∑ v ∈ T, (if v ∈ B k then pw k v else 0) from
        sum_coe_sort T (fun v => if v ∈ B k then pw k v else 0), sum_ite_mem, hsub, hsum]
    · have : (∑ v : T, p k v • y v) = ∑ v ∈ T, (if v ∈ B k then pw k v • v else 0) := by
        rw [← sum_coe_sort T (fun v => if v ∈ B k then pw k v • v else 0)]
        refine sum_congr rfl fun v _ => ?_
        simp only [hp, y]; split_ifs <;> simp
      rw [this, sum_ite_mem, hsub, hbal]
    · have hcard : (T \ B k).card = 2 := by
        rw [card_sdiff_of_subset (hB k).1, hT, (hB k).2.1]; omega
      obtain ⟨a, b, hab, hTB⟩ := card_eq_two.mp hcard
      have ha : a ∈ T \ B k := by rw [hTB]; simp
      have hb : b ∈ T \ B k := by rw [hTB]; simp
      rw [mem_sdiff] at ha hb
      refine ⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, fun e => hab (congrArg Subtype.val e), ?_, ?_⟩
      · simp [hp, ha.2]
      · simp [hp, hb.2]
  have hpinj : Function.Injective p := by
    intro k l hkl
    apply hBinj
    have key : ∀ k l, p k = p l → B k ⊆ B l := by
      intro k l hkl v hv
      have hvT : v ∈ T := (hB k).1 hv
      have := congrFun hkl ⟨v, hvT⟩
      simp only [hp, hv, ite_true] at this
      by_contra hvl
      rw [ifNeg hvl] at this
      exact (hpos k v hv).ne' this
    exact Subset.antisymm (key k l hkl) (key l k hkl.symm)
  exact ⟨p, hpinj, hvert⟩

/-- **`PentagonBound n` holds for every `n ≥ 2`** (Theorem `thm:pent`, inequality part). -/
theorem pentagonBound {n : ℕ} (hn : 2 ≤ n) : PentagonBound n := by
  classical
  intro T hT hunit hpair
  by_contra h5; push Not at h5
  have hV := fiveVertices_of_posBases T hT h5
  have hcardT : Fintype.card T = n + 4 := by rw [Fintype.card_coe, hT]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hαlt : -1 / (n : ℝ) < -alphaStar n := by
    unfold alphaStar
    have h5' := two_lt_sqrt5
    rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hband : ∀ i j : T, i ≠ j → -1 / (n : ℝ) < ⟪(i : Eu (n + 1)), j⟫ := fun i j hij =>
    hαlt.trans (hpair i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e)))
  obtain ⟨-, i, j, hij, hle⟩ := pent_threshold_five hn hcardT Subtype.val
    (fun v => hunit v.1 v.2) hband hV
  exact absurd hle (not_le.mpr (hpair i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e))))

/-- **`PentagonEquality k` holds for every `k ≥ 1`** (Theorem `thm:pent`, equality clause:
`d + 3` points of diameter at most `r*_n` with a balancing polytope with at least five vertices
are congruent to `X^*_d`), from `posStress_of_le_rStar` and `pentstress_uniqueness`. -/
theorem pentagonEquality {k : ℕ} (hk : 1 ≤ k) : PentagonEquality k := by
  classical
  intro T hT hunit hpair h5
  have hV := fiveVertices_of_posBases T hT h5
  have hcardT : Fintype.card T = (k + 1) + 4 := by rw [Fintype.card_coe, hT]
  obtain ⟨w, hS⟩ := posStress_of_le_rStar (n := k + 1) (by omega) hcardT Subtype.val
    (fun v => hunit v.1 v.2) (fun i j hij => hpair i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e)))
    hV
  obtain ⟨-, σ, L, hL⟩ := pentstress_uniqueness hS hV
  exact ⟨σ, L, hL⟩

end SphericalRips
