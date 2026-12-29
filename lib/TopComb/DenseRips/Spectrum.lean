module

public import TopComb.DenseRips.Lattice

/-!
# Switching open and closed thresholds at gaps of the distance spectrum

Proposition 23 of Wang and Zhou, arXiv:2406.08664. The general metric
statement also gives the closed endpoint of Theorem 2 from Theorem 1.
-/

@[expose] public section

open Set Module TopComb.Nerve

namespace TopComb.DenseRips

/-- Finitely many distinct distances occur below every bound. -/
def FiniteSpectrum (M : Type*) [MetricSpace M] : Prop :=
  ∀ b : ℝ, {t | t ∈ Icc 0 b ∧ ∃ x y : M, dist x y = t}.Finite

variable {M : Type*} [MetricSpace M] {a b : ℝ}

theorem rips_gap (h : a < b) (hd : ∀ x y : M, dist x y < b → dist x y ≤ a) :
    vietorisRipsLe M a = vietorisRipsLt M b := by
  refine SetLike.ext fun s => ?_
  rw [mem_vietorisRipsLe, mem_vietorisRipsLt]
  exact and_congr_right fun _ =>
    ⟨fun hs x hx y hy => (hs x hx y hy).trans_lt h,
     fun hs x hx y hy => hd x y (hs x hx y hy)⟩

/-- **Proposition 23.** The comparison works also at zero. -/
theorem FiniteSpectrum.scales (hf : FiniteSpectrum M) (h : a < b) :
    ∃ r ∈ Ioc a b, ∃ s ∈ Ico a b,
      vietorisRipsLe M a = vietorisRipsLt M r ∧
      vietorisRipsLt M b = vietorisRipsLe M s := by
  obtain ⟨r,hr,hl⟩ := (((hf b).inter_of_left (Ioc a b)).insert b).isCompact.exists_isLeast
    (insert_nonempty ..)
  obtain ⟨s,hs,hu⟩ := (((hf b).inter_of_left (Ico a b)).insert a).isCompact.exists_isGreatest
    (insert_nonempty ..)
  have hr' : r ∈ Ioc a b := hr.elim (fun e => e.symm ▸ right_mem_Ioc.mpr h) (fun e => e.2)
  have hs' : s ∈ Ico a b := hs.elim (fun e => e.symm ▸ left_mem_Ico.mpr h) (fun e => e.2)
  refine ⟨r,hr',s,hs',rips_gap hr'.1 ?_,(rips_gap hs'.2 ?_).symm⟩
  · intro x y hd
    have hb := hd.le.trans hr'.2
    exact le_of_not_gt fun ha => hd.not_ge
      (hl (.inr ⟨⟨⟨dist_nonneg,hb⟩,x,y,rfl⟩,ha,hb⟩))
  · intro x y hd
    rcases le_total (dist x y) a with ha|ha
    · exact ha.trans hs'.1
    · exact hu (.inr ⟨⟨⟨dist_nonneg,hd.le⟩,x,y,rfl⟩,ha,hd⟩)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]

/-- Differences of lattice points lie in the untranslated lattice. -/
theorem affine_spectrum (B : Basis ι ℝ E) (o : E) : FiniteSpectrum (affineLattice B o) := by
  intro b
  refine ((ZSpan.setFinite_inter B (show Bornology.IsBounded (Metric.closedBall (0 : E) b) from
    Metric.isBounded_closedBall)).image
    (fun x => ‖x‖)).subset ?_
  rintro _ ⟨⟨_,hb⟩,x,y,rfl⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hb ⊢
  refine ⟨x.val - y.val,⟨by simpa [Metric.mem_closedBall] using hb,?_⟩,rfl⟩
  have hx : x.val - o ∈ Submodule.span ℤ (range B) := x.property
  have hy : y.val - o ∈ Submodule.span ℤ (range B) := y.property
  simpa using (Submodule.span ℤ (range B)).sub_mem hx hy

/-- The lattice endpoint via the spectrum argument in the proof of Theorem 2. -/
theorem closed_lattice_via_spectrum (B : Basis ι ℝ E) (o : E) {δ r : ℝ}
    (h : Covers (affineLattice B o) δ) (hr : δ / (1 - jung E) ≤ r) :
    ContractibleSpace (Poly (vietorisRipsLe (affineLattice B o) r)) := by
  obtain ⟨s,hs,_,_,he,_⟩ := (affine_spectrum B o).scales (lt_add_one r)
  rw [he]
  exact open_contractible h (hr.trans_lt hs.1)

end TopComb.DenseRips
