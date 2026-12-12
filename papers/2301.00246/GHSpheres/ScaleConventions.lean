module

public import TopComb.Rips.Critical.CriticalScale
public import GHSpheres.Equator

@[expose] public section

/-! # Basic properties of the critical scale (§5)

The opening paragraphs of §5: `c_{n,k} ≤ c_{n',k'}` for `n ≥ n'` and `k ≤ k'`, from the
equatorial inclusion `S^{n'} ↪ Sⁿ` (`cnk_mono`), and the critical scale does not change if
Vietoris–Rips simplices are required to have diameter `< r` instead of `≤ r`
(`cnkStrict_eq_cnk`).
-/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb TopComb.Examples

/-- One more dimension in the target sphere can only lower the critical scale. -/
theorem cnk_succ_le (n k : ℕ) : cnk (n + 1) k ≤ cnk n k :=
  criticalScale_mono_model (Rips.whole n) (Rips.whole (n + 1)) (Equator.point n)
    (fun x => Subtype.ext ((Equator.inclusion n).map_neg x.val))
    (fun x y => (Equator.angle_eq n x y).le) k

/-- §5: `c_{n,k} ≤ c_{n',k'}` for `n ≥ n'` and `k ≤ k'`. -/
theorem cnk_mono {n n' k k' : ℕ} (hn : n' ≤ n) (hk : k ≤ k') : cnk n k ≤ cnk n' k' := by
  refine le_trans ?_ (cnk_mono_degree n' hk)
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (cnk_succ_le m k).trans ih

/-- The Vietoris–Rips graph of `Sⁿ` with the strict convention: an edge when the angle is less
than `r`. For `r ≤ π` it contains no antipodal pair. -/
def strictGraph (n : ℕ) {r : ℝ} (hr : r ≤ Real.pi) : FlagComplex.Data (Rips.S n) where
  R x y := Rips.θ x y < r
  s := Equiv.neg _
  ss := neg_neg
  symm x y h := by rw [Rips.comm]; exact h
  swap x y := by
    change Rips.θ (-x) y < r ↔ Rips.θ x (-y) < r
    rw [Rips.neg_left, Rips.neg_right]
  noPair x := by
    change ¬ Rips.θ x (-x) < r
    rw [Rips.neg_right, Rips.self, sub_zero]
    exact hr.not_gt

theorem strictGraph_refl (n : ℕ) {r : ℝ} (h0 : 0 < r) (hr : r ≤ Real.pi) :
    FlagComplex.Refl (strictGraph n hr) := fun x => by
  change Rips.θ x x < r
  rw [Rips.self]
  exact h0

/-- The radii `0 < r ≤ π` at which the strict Vietoris–Rips complex of `Sⁿ` has coindex at
least `k`, together with `π`. -/
def strictScales (n k : ℕ) : Set ℝ :=
  {r | ∃ (h0 : 0 < r) (hr : r ≤ Real.pi),
    CoindexGE (FlagComplex.action (strictGraph_refl n h0 hr)) k} ∪ {Real.pi}

/-- The critical scale with the strict convention `diam σ < r` for Vietoris–Rips simplices. -/
def cnkStrict (n k : ℕ) : ℝ := sInf (strictScales n k)

/-- §5: the critical scale is the same with the convention `diam σ < r`, since
`VR_≤(Sⁿ; r) ⊆ VR_<(Sⁿ; r') ⊆ VR_≤(Sⁿ; r')` for `r < r'`. -/
theorem cnkStrict_eq_cnk (n k : ℕ) : cnkStrict n k = cnk n k := by
  have bdd : BddBelow (strictScales n k) := ⟨0, by
    rintro r (⟨h0, -, -⟩ | rfl)
    · exact h0.le
    · exact Real.pi_pos.le⟩
  have hpi : cnkStrict n k ≤ Real.pi := csInf_le bdd (Or.inr rfl)
  refine le_antisymm ?_ ?_
  · refine le_cnk hpi fun r h0 hr hc => ?_
    refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
    rcases le_or_gt r' Real.pi with hπ | hπ
    · have h0' : 0 < r' := h0.trans_lt hr'
      have X : CoindexGE (FlagComplex.action (strictGraph_refl n h0' hπ)) k :=
        flag_coindex_map (Rips.refl (Rips.whole n) hr h0) (strictGraph_refl n h0' hπ) id
          (fun _ _ h => lt_of_le_of_lt h hr') (fun _ => rfl) hc
      have hmem : r' ∈ strictScales n k := Or.inl ⟨h0', hπ, X⟩
      exact csInf_le bdd hmem
    · exact hpi.trans hπ.le
  · refine le_csInf ⟨Real.pi, Or.inr rfl⟩ ?_
    rintro r (⟨h0, hr, hc⟩ | rfl)
    · rcases hr.lt_or_eq with hr | rfl
      · have X : CoindexGE (Rips.action (Rips.whole n) hr h0.le) k :=
          flag_coindex_map (strictGraph_refl n h0 hr.le) (Rips.refl (Rips.whole n) hr h0.le) id
            (fun _ _ h => le_of_lt h) (fun _ => rfl) hc
        exact cnk_le_of_coindex h0.le hr X
      · exact cnk_le_pi n k
    · exact cnk_le_pi n k

end GHSpheres
