module

public import TopComb.ColoredTverberg.CyclicNonCoboundary
public import TopComb.ColoredTverberg.Statement
public import TopComb.Obstruction.SubgroupHomotopy
public import TopComb.Prime.Ozaydin

@[expose] public section

/-!
# The cyclic BMZ obstruction on the rainbow deleted product

For a prime multiplicity, a cyclic equivariant map into the representation sphere would
make the reference obstruction a cyclic equivariant coboundary. Its prime-square evaluation
rules this out. The join form gives Lemma 4.3 of arXiv:1806.02484.
-/

noncomputable section

namespace TopComb

/-- No map from the BMZ deleted product to the representation sphere is equivariant for the
cyclic subgroup, as used for Lemma 4.3 of arXiv:1806.02484. -/
theorem not_exists_subgroupMap_bmz_cyclic {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSubgroupMap (Subgroup.zpowers (finRotate r)) tupAct tupAct
        (PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1))) (SW r d) g := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := hr.two_le; omega⟩
  rintro ⟨g, hg⟩
  have hmd : 1 ≤ m * d := Nat.mul_pos (by have := hr.two_le; omega) hd
  exact not_isEqCoboundary_bmz_cyclic hr hd
    (Obstruction.isEqCoboundarySubgroup_phi_of_map
      (G := Subgroup.zpowers (finRotate (m + 1))) hmd (isGP_bmzMap hr.two_le hd) hg)

/-- Generator-equivariant form of the cyclic deleted-product obstruction underlying
Lemma 4.3 of arXiv:1806.02484. -/
theorem not_exists_cyclicMap_bmz {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1))) ∧
      Set.MapsTo g (PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1))) (SW r d) ∧
      ∀ z ∈ PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1)),
        g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  classical
  rintro ⟨g, hgc, hgm, hge⟩
  apply not_exists_subgroupMap_bmz_cyclic hr hd
  refine ⟨g, hgc, hgm, ?_⟩
  intro π hπ z hz
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hπ
  obtain ⟨k, rfl⟩ := hπ
  exact tupAct_finRotate_pow_eq (fun z hz => tupAct_mem_PiK _ hz) hge k z hz

end TopComb
