module

public import TransversalEquipartitions.DiagonalPath
public import TransversalEquipartitions.CircleLoop
public import TransversalEquipartitions.LoopParity

/-!
# The obstruction in the critical dimension

If the endpoints of the path on the diagonal admitted a nonvanishing equivariant
homotopy, the two paths would give a map on `Sᴺ × S¹` with one locally injective zero
in the product of the upper hemispheres. The trivial last character forces even parity.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Examples TopComb.Dihedral Set Topology

namespace TransversalEquipartitions
namespace DiagonalPath

private theorem quadrant_inj {y z : Sphere 1} (ha : 0 < y.val 0) (hb : 0 < y.val 1)
    (hc : 0 < z.val 0) (hd : 0 < z.val 1) (he : y.val 0 ^ 2 = z.val 0 ^ 2) : y = z := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change y.val 0 = z.val 0
    nlinarith
  · change y.val 1 = z.val 1
    nlinarith [circle_sq_sum y, circle_sq_sum z]

private theorem quadrant_point :
    ∃ y : Sphere 1, 0 < y.val 0 ∧ 0 < y.val 1 ∧ y.val 0 ^ 2 = 1/2 := by
  let r := Real.sqrt (1/2)
  have hr : r ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := by unfold r; positivity
  refine ⟨⟨WithLp.toLp 2 ![r, r], ?_⟩, hp, hp, hr⟩
  rw [mem_sphere_zero_iff_norm]
  have hh : ‖(WithLp.toLp 2 ![r, r] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hr]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![r, r] : EuclideanSpace ℝ (Fin 2))]

variable {N : ℕ}

private theorem no_path (χ : Fin (N + 1) → Finset (Fin 2)) (hχ : χ (Fin.last N) = ∅)
    (H : unitInterval × Sphere N → Fin (N + 1) → ℝ) (hc : Continuous H)
    (he : ∀ t x j, H (t, -x) j = (if 0 ∈ χ j then -1 else 1) * H (t, x) j)
    (h0 : ∀ x, H (0, x) = path χ (0, x)) (h1 : ∀ x, H (1, x) = path χ (1, x))
    (hn : ∀ t x, H (t, x) ≠ 0) : False := by
  obtain ⟨F, hF, hx, hy, hz, hp⟩ :=
    circle_loop (path χ) H (continuous_path χ) hc (path_neg χ hχ) he h0 h1 hn
  obtain ⟨y, ha, hb, hsq⟩ := quadrant_point
  refine loopParity χ hχ F hF hx hy (pole N) y (by simp) hb ?_ ?_ ?_
  · obtain ⟨t, ht, h⟩ := hp (pole N) y (mul_pos ha hb)
    exact h.trans (path_pole χ (ht.trans hsq))
  · intro x z hX hZ hzero
    have hpos := hz x z hzero
    have hza : 0 < z.val 0 := pos_of_mul_pos_left hpos hZ
    have hzb : 0 < z.val 1 := pos_of_mul_pos_right hpos hza.le
    obtain ⟨t, ht, h⟩ := hp x z hpos
    have hP := h.symm.trans hzero
    exact ⟨pole_eq χ hX hP, quadrant_inj hza hzb ha hb
      (ht.symm.trans ((path_zero χ hP).2.2.trans hsq.symm))⟩
  · let U : Set (Sphere N × Sphere 1) :=
      {p | 1/2 < p.1.val (Fin.last N) ∧ 0 < p.2.val 0 ∧ 0 < p.2.val 1}
    have ho : IsOpen U := by
      have hA : IsOpen {p : Sphere N × Sphere 1 | 1/2 < p.1.val (Fin.last N)} :=
        isOpen_lt continuous_const (by fun_prop)
      have hB (i : Fin 2) : IsOpen {p : Sphere N × Sphere 1 | 0 < p.2.val i} :=
        isOpen_lt continuous_const (by fun_prop)
      exact hA.inter ((hB 0).inter (hB 1))
    refine ⟨U, ho.mem_nhds ⟨by norm_num, ha, hb⟩, ?_⟩
    rintro ⟨x,z⟩ ⟨hX, hza, hzb⟩ ⟨w,v⟩ ⟨hW, hva, hvb⟩ heq
    obtain ⟨t, ht, h⟩ := hp x z (mul_pos hza hzb)
    obtain ⟨u, hu, h'⟩ := hp w v (mul_pos hva hvb)
    obtain ⟨rfl, rfl⟩ := path_inj χ hX hW (h.symm.trans (heq.trans h'))
    exact Prod.ext rfl (quadrant_inj hza hzb hva hvb (ht.symm.trans hu))

/-- Two equivariant nonvanishing maps to the swap-fixed target in distinct
equivariant homotopy classes when the source and target spheres have equal dimension. -/
theorem distinct_classes {m e : ℕ} (hm : 0 < m) (hdim : N + 1 = 2 * m + e) :
    ∃ a b : Sphere N → DiagCrd m e,
      (Continuous a ∧ (∀ x, a (-x) = diagCrdNeg m e (a x)) ∧ ∀ x, a x ≠ 0) ∧
      (Continuous b ∧ (∀ x, b (-x) = diagCrdNeg m e (b x)) ∧ ∀ x, b x ≠ 0) ∧
      ¬ DiagHomotopic a b := by
  obtain ⟨χ, L, hχ, hL⟩ := diagonal_coordinates hm hdim
  let a := fun (t : unitInterval) (x : Sphere N) => L.symm (path χ (t, x))
  have ha (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      Continuous (a t) ∧ (∀ x, a t (-x) = diagCrdNeg m e (a t x)) ∧ ∀ x, a t x ≠ 0 := by
    refine ⟨L.symm.continuous.comp ((continuous_path χ).comp
      (continuous_const.prodMk continuous_id)), fun x => ?_, fun x => ?_⟩
    · apply L.injective
      funext j
      simp [a, hL, path_neg χ hχ]
    · simpa [a] using path_end χ ht x
  refine ⟨a 0, a 1, ha 0 (.inl rfl), ha 1 (.inr rfl), ?_⟩
  rintro ⟨H, hc, h0, h1, he, hn⟩
  exact no_path χ hχ (fun p => L (H p)) (L.continuous.comp hc)
    (fun t x j => by rw [he, hL]) (fun x => by simp [h0, a]) (fun x => by simp [h1, a])
    (fun t x => by simpa using hn t x)

end DiagonalPath
end TransversalEquipartitions
