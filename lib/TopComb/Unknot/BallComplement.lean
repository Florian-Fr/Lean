module

public import TopComb.Unknot.BallChart
public import TopComb.Unknot.Base
public import TopComb.Unknot.ConeTrick
public import TopComb.PLMfd.NbhdCompare
public import TopComb.Unknot.SphereForms

@[expose] public section

/-!
# The complement of a ball in a sphere is a ball

`TopComb.UKCollar.ballComplementStmt : BallComplementStmt` (RS Cor. 3.13), by induction on the
dimension, together with the outside collar of a ball in a manifold
(`TopComb.UKCollar.ballCollarStmt : BallCollarStmt`) and the star form
(`TopComb.UKCollar.starComplement_of_mem`, `TopComb.UKCollar.starComplementStmt`).
`StarComplementStmt` assumes `p ∈ S`; without it the statement is false (`L = ∅`, `p ∉ S`).

## Route

* **Shrinking** (`TopComb.UKCollar.exists_plEquiv_shrink`): for a PL ball `B = e(crossBall)` in a
  PL manifold `M`, off `∂M`, and `0 < ε < 1`, `cl(M − B) ≅ cl(M − B) ∪ e(shell_ε)`. The shell
  `e({ε ≤ ‖x‖₁ ≤ 1})` is an external collar of `∂B` (`TopComb.UKCollar.shellMap`), and the local
  collars of `TopComb.Unknot.BallChart` absorb it (`TopComb.UKCollar.exists_plEquiv_union_collar`).
  This uses `BallComplementStmt` one dimension down.
* **Comparison** (`TopComb.UKCollar.ballComplementIn_succ`): in a PL sphere `S ≅ crossSphere`,
  choose `p ∈ int B` and the coordinate hemisphere `H` with `p ∈ int H`, and charts `e`, `e'`
  of `B`, `H` centred at `p`. The sublevel comparison (`eventually_exists_sublevel_equiv_rel`)
  compares `ψ₁ = ‖e⁻¹ ·‖₁` (`1` off `B`) with `ψ₂ = ‖e'⁻¹ ·‖₁` (`1` off `H`) at a small level `ε`:
  `cl(S − e(ε·crossBall)) ≅ cl(S − e'(ε·crossBall))`. By shrinking, these are `cl(S − B)` and
  `cl(S − H)`, and the latter is the other hemisphere.
* The base case is the `0`-sphere.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), 2.26, 3.13.
* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III.
-/

noncomputable section

open Set Topology TauCeti Geometry TopComb

namespace TopComb

namespace UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Shrinking a ball -/

/-- **The shell of `B` is an external collar of `∂B`, and it is absorbed.** For a PL
`(m+1)`-ball `B = e(crossBall)` in a PL manifold `M`, off `∂M`, and `0 < ε < 1`, the shell
`e({ε ≤ ‖x‖₁ ≤ 1})` is the image of an external collar `αf` of `∂B` on `cl(M − B)`, and
`cl(M − B) ≅ cl(M − B) ∪ shell` by a PL homeomorphism that is `y ↦ αf (y, 1)` on `∂B`. -/
theorem exists_shell_absorb {m : ℕ} (hBC : BallComplementIn m) {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (e : PLEquiv (crossBall (m + 1)) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ αf : E × ℝ → E, ExtCollar (closure (M \ B)) (plBoundary (m + 1) B) αf ∧
      αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1) =
        {z | ∃ x, ∃ hx : x ∈ crossBall (m + 1), x ∈ crossShell (m + 1) ε ∧
          z = (e.toHomeomorph ⟨x, hx⟩ : E)} ∧
      (∃ G : PLEquiv (closure (M \ B)) (closure (M \ B) ∪ αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1)),
        ∀ y (hy : y ∈ plBoundary (m + 1) B),
          (G.toHomeomorph ⟨y, (inter_closure_sdiff_eq hM ((isPLBall_crossBall (m + 1)).of_plEquiv e)
            hBM hint ▸ hy : y ∈ B ∩ closure (M \ B)).2⟩ : E) = αf (y, 1)) ∧
      ∀ x (hx : x ∈ crossSphere (m + 1)),
        (e.toHomeomorph ⟨x, crossSphere_subset_crossBall hx⟩ : E) ∈ plBoundary (m + 1) B ∧
        ∃ h : ε • x ∈ crossBall (m + 1),
          αf ((e.toHomeomorph ⟨x, crossSphere_subset_crossBall hx⟩ : E), 1) =
            (e.toHomeomorph ⟨ε • x, h⟩ : E) := by
  classical
  have hB : IsPLBallE (m + 1) B := (isPLBall_crossBall (m + 1)).of_plEquiv e
  obtain ⟨ef, eg, hef, heg, hefM, hegM, hgf, hfg, hefe, hege⟩ := exists_maps' e
  set L := plBoundary (m + 1) B
  set C := closure (M \ B)
  have hBC' : B ∩ C = L := inter_closure_sdiff_eq hM hB hBM hint
  have hmaps := PLEquiv.mapsPair_crossSphere_plBoundary e
  have heL : ∀ x ∈ crossBall (m + 1), (ef x ∈ L ↔ x ∈ crossSphere (m + 1)) := fun x hx => by
    rw [hefe x hx]; exact hmaps ⟨x, hx⟩
  have hegL : ∀ y ∈ L, eg y ∈ crossSphere (m + 1) := fun y hy => by
    have hyB : y ∈ B := plBoundary_subset _ _ hy
    have := hegM hyB
    rw [← heL _ this, hfg y hyB]; exact hy
  have hshB : ∀ p ∈ crossSphere (m + 1) ×ˢ Icc (0 : ℝ) 1, shellMap ε p ∈ crossBall (m + 1) :=
    fun p hp => mem_crossBall.2 (shellMap_mem hε0.le hε1.le hp).2
  set αf : E × ℝ → E := fun p => ef (shellMap ε (eg p.1, p.2)) with hαdef
  have hinner : MapsTo (fun p : E × ℝ => (eg p.1, p.2)) (L ×ˢ Icc 0 1)
      (crossSphere (m + 1) ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨hegL p.1 hp.1, hp.2⟩
  have hLB : L ⊆ B := plBoundary_subset _ _
  have hext : ExtCollar C L αf := by
    refine ⟨isCompactPolyhedron_closure_sdiff hM.1 hB.isPLManifold.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨eL⟩ := hB.isPLSphere_plBoundary
      exact eL.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (m + 1))
    · rw [← hBC']; exact inter_subset_right
    · have h1 : TauCeti.IsPLOn (fun p : E × ℝ => (eg p.1, p.2)) (L ×ˢ Icc 0 1) :=
        TauCeti.IsPLOn.prodMk ((heg.mono hLB).comp (isPLOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp => hp.1)
          (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _)
      exact hef.comp (isPLOn_shellMap.comp h1 fun _ _ => mem_univ _)
        fun p hp => hshB _ (hinner hp)
    · intro p hp p' hp' he
      have h1 := congrArg eg he
      simp only [hαdef, hgf _ (hshB _ (hinner hp)), hgf _ (hshB _ (hinner hp'))] at h1
      have h2 := congrArg (shellInv ε) h1
      rw [shellInv_shellMap hε0 hε1 (hinner hp), shellInv_shellMap hε0 hε1 (hinner hp')] at h2
      simp only [Prod.mk.injEq] at h2
      refine Prod.ext ?_ h2.2
      rw [← hfg _ (hLB hp.1), ← hfg _ (hLB hp'.1), h2.1]
    · intro y hy
      simp only [hαdef, shellMap_zero, hfg y (hLB hy)]
    · intro p hp hpC
      have hpB : αf p ∈ B := hefM (hshB _ (hinner hp))
      have hpL : αf p ∈ L := hBC' ▸ ⟨hpB, hpC⟩
      have hS := (heL _ (hshB _ (hinner hp))).1 hpL
      have := l1Norm_shellMap hε0.le (hinner hp).1 hp.2
      rw [mem_crossSphere.1 hS] at this
      have h1 : (1 - ε) * p.2 = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
  obtain ⟨V, St, Ψf, φ, hloc, hpl, hφ0, hsum, hsupp⟩ := hasLocalCollars_of_ball hBC hM hB hBM hint
  obtain ⟨G, hG⟩ := exists_plEquiv_union_collar hext V St Ψf φ hloc hpl hφ0 hsum hsupp
  refine ⟨αf, hext, ?_, ⟨G, fun y hy => hG y hy⟩, fun x hx => ?_⟩
  swap
  · have hxB := crossSphere_subset_crossBall hx
    have h1 : shellMap ε (x, 1) ∈ crossBall (m + 1) := hshB _ ⟨hx, zero_le_one, le_rfl⟩
    rw [shellMap_one hx] at h1
    refine ⟨by rw [← hefe x hxB]; exact (heL x hxB).2 hx, h1, ?_⟩
    rw [← hefe x hxB, ← hefe _ h1]
    simp only [hαdef, hgf x hxB, shellMap_one hx]
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hshB _ (hinner hp), shellMap_mem hε0.le hε1.le (hinner hp),
      hefe _ (hshB _ (hinner hp))⟩
  · rintro ⟨x, hxB, hxs, rfl⟩
    obtain ⟨hy, hs⟩ := shellInv_mem hε0 hε1 hxs
    refine ⟨(ef (shellInv ε x).1, (shellInv ε x).2), ⟨?_, hs⟩, ?_⟩
    · exact (heL _ (crossSphere_subset_crossBall hy)).2 hy
    · simp only [hαdef, hgf _ (crossSphere_subset_crossBall hy)]
      rw [show ((shellInv ε x).1, (shellInv ε x).2) = shellInv ε x from rfl,
        shellMap_shellInv hε0 hε1 hxs, hefe x hxB]

/-- **Shrinking.** For a PL `(m+1)`-ball `B = e(crossBall)` in a PL manifold `M`, off `∂M`, and
`0 < ε < 1`, the closure of `M − B` is PL homeomorphic to itself with the shell
`e({ε ≤ ‖x‖₁ ≤ 1})` added. -/
theorem exists_plEquiv_shrink {m : ℕ} (hBC : BallComplementIn m) {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (e : PLEquiv (crossBall (m + 1)) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Nonempty (PLEquiv (closure (M \ B)) (closure (M \ B) ∪
      {z | ∃ x, ∃ hx : x ∈ crossBall (m + 1), x ∈ crossShell (m + 1) ε ∧
        z = (e.toHomeomorph ⟨x, hx⟩ : E)})) := by
  obtain ⟨αf, -, himg, ⟨G, -⟩, -⟩ := exists_shell_absorb hBC hM e hBM hint hε0 hε1
  exact ⟨G.cast rfl (by rw [himg])⟩

/-! ### The model sphere: hemispheres and coordinate swaps -/

section Model

variable {q : ℕ}

/-- The closure of the complement of a hemisphere is the opposite hemisphere. -/
theorem closure_crossSphere_sdiff_hemisphere {s : ℝ} (hs : |s| = 1) :
    closure (crossSphere (q + 1) \ hemisphere q s) = hemisphere q (-s) := by
  have hs2 : s * s = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with h | h <;> rw [h] <;> norm_num
  have hcl : IsClosed (hemisphere q (-s)) := by
    refine (isClosed_eq continuous_l1Norm continuous_const).inter
      (isClosed_le continuous_const ((continuous_apply 0).const_smul (-s)))
  apply Subset.antisymm
  · refine closure_minimal (fun x ⟨hx, hxs⟩ => ⟨hx, ?_⟩) hcl
    simp only [hemisphere, mem_inter_iff, mem_ofPred_eq, not_and, not_le] at hxs ⊢
    have := hxs hx
    linarith
  · rintro x ⟨hx, hx0⟩
    simp only [mem_ofPred_eq] at hx0
    rcases (show -s * x 0 = 0 ∨ 0 < -s * x 0 from hx0.eq_or_lt.imp Eq.symm id) with h | h
    · -- `x` is on the equator: approach it along the segment to `-s e₀`
      have hx00 : x 0 = 0 := by
        rcases mul_eq_zero.1 h with h' | h'
        · exfalso; have := congrArg (· * (-s)) h'; simp at this; nlinarith
        · exact h'
      have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • x + t • (-s • Pi.single 0 1 : Fin (q + 1) → ℝ))
          (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ => (1 - t) • x + t • (-s • Pi.single 0 1 : Fin (q + 1) → ℝ)) := by
          fun_prop
        have := hc.tendsto 0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hxl := mem_crossSphere.1 hx
      rw [l1Norm_succ, hx00, abs_zero, zero_add] at hxl
      refine ⟨mem_crossSphere.2 ?_, fun hmem => ?_⟩
      · rw [l1Norm_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx00, mul_zero, zero_add,
          Pi.single_eq_same, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
          mul_zero, add_zero, abs_mul, abs_neg, hs, abs_of_pos ht.1, abs_of_pos (sub_pos.2 ht.2)]
        rw [← Finset.mul_sum, hxl]
        ring
      · have := hmem.2
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx00, mul_zero,
          zero_add, Pi.single_eq_same, mul_one] at this
        nlinarith [ht.1]
    · refine subset_closure ⟨hx, fun hmem => ?_⟩
      have := hmem.2
      simp only [mem_ofPred_eq] at this
      linarith

/-- The coordinate swap `x ↦ x ∘ swap 0 i`. -/
def swapCoord (i : Fin (q + 1)) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Equiv.swap 0 i j)

theorem swapCoord_apply (i : Fin (q + 1)) (x : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    swapCoord i x j = x (Equiv.swap 0 i j) := rfl

theorem swapCoord_swapCoord (i : Fin (q + 1)) (x : Fin (q + 1) → ℝ) :
    swapCoord i (swapCoord i x) = x := by
  funext j
  simp [swapCoord_apply]

theorem l1Norm_swapCoord (i : Fin (q + 1)) (x : Fin (q + 1) → ℝ) :
    l1Norm (swapCoord i x) = l1Norm x := by
  unfold l1Norm
  exact Equiv.sum_comp (Equiv.swap 0 i) (fun j => |x j|)

/-- The coordinate swap as a PL homeomorphism of the model sphere. -/
def swapEquiv (i : Fin (q + 1)) : PLEquiv (crossSphere (q + 1)) (crossSphere (q + 1)) :=
  PLEquiv.ofInverse (swapCoord i) (swapCoord i)
    (isPLOn_continuousAffineMap (swapCoord i).toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (swapCoord i).toContinuousAffineMap _)
    (fun x hx => mem_crossSphere.2 (by rw [l1Norm_swapCoord]; exact mem_crossSphere.1 hx))
    (fun x hx => mem_crossSphere.2 (by rw [l1Norm_swapCoord]; exact mem_crossSphere.1 hx))
    (fun x _ => swapCoord_swapCoord i x) (fun x _ => swapCoord_swapCoord i x)

end Model

omit [FiniteDimensional ℝ E] in
/-- **A hemisphere chart through a given point.** In a PL `(m+1)`-sphere `S`, every point `p`
lies in the interior of a PL ball `H ⊆ S` (a coordinate hemisphere of a model chart) whose
complement closure is a PL ball, with a chart `crossBall ≅ H` sending `0` to `p`. -/
theorem exists_hemisphere_chart {m : ℕ} {S : Set E} (hS : IsPLSphere (m + 1) S) {p : E}
    (hp : p ∈ S) :
    ∃ H : Set E, ∃ e' : PLEquiv (crossBall (m + 1)) H, H ⊆ S ∧
      (e'.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : E) = p ∧
      IsPLBallE (m + 1) (closure (S \ H)) := by
  classical
  obtain ⟨c⟩ := isPLSphere_crossSphere (m + 1)
  obtain ⟨eS⟩ := hS
  set F₀ : PLEquiv (crossSphere (m + 2)) S := c.symm.trans eS
  -- a nonzero coordinate of the model point
  set z := (F₀.toHomeomorph.symm ⟨p, hp⟩ : Fin (m + 2) → ℝ)
  have hz : z ∈ crossSphere (m + 2) := (F₀.toHomeomorph.symm ⟨p, hp⟩).2
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have : z = 0 := funext h
    rw [this, mem_crossSphere, l1Norm_zero] at hz
    norm_num at hz
  set F : PLEquiv (crossSphere (m + 2)) S := (swapEquiv i).trans F₀
  obtain ⟨Ff, Fg, hFf, hFg, hFfM, hFgM, hgf, hfg, hFfe, hFge⟩ := exists_maps' F
  set z' := Fg p
  have hz' : z' ∈ crossSphere (m + 2) := hFgM hp
  have hz'0 : z' 0 ≠ 0 := by
    have : z' = swapCoord i z := by
      rw [show z' = _ from hFge p hp]
      rfl
    rw [this, swapCoord_apply, Equiv.swap_apply_left]
    exact hi
  set s : ℝ := if 0 < z' 0 then 1 else -1 with hsdef
  have hs : |s| = 1 := by simp only [hsdef]; split_ifs <;> norm_num
  have hsz : 0 < s * z' 0 := by
    simp only [hsdef]
    split_ifs with h
    · linarith
    · have : z' 0 < 0 := lt_of_le_of_ne (not_lt.1 h) hz'0
      linarith
  have hns : |-s| = 1 := by rw [abs_neg, hs]
  obtain ⟨Ψ, -, hΨeq, -⟩ := exists_plEquiv_hemisphere (m := m) (n := 0) (Nat.zero_le _) hs
  obtain ⟨Ψ', -, -, -⟩ := exists_plEquiv_hemisphere (m := m) (n := 0) (Nat.zero_le _) hns
  have hhemi : ∀ t : ℝ, hemisphere (m + 1) t ⊆ crossSphere (m + 2) := fun t => inter_subset_left
  -- the two hemispheres in `S`
  set H := Ff '' hemisphere (m + 1) s
  set Hc := Ff '' hemisphere (m + 1) (-s)
  have hmapsF : ∀ t : ℝ, F.MapsPair (hemisphere (m + 1) t) (Ff '' hemisphere (m + 1) t) := by
    intro t x
    rw [← hFfe x x.2]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have := hgf y (hhemi t hy)
      rw [hyx, hgf x x.2] at this
      exact this ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hHS : ∀ t : ℝ, Ff '' hemisphere (m + 1) t ⊆ S := fun t =>
    (image_mono (hhemi t)).trans (image_subset_iff.2 hFfM)
  set FH := F.restrictPair (hhemi s) (hHS s) (hmapsF s)
  set FHc := F.restrictPair (hhemi (-s)) (hHS (-s)) (hmapsF (-s))
  set e₁ : PLEquiv (crossBall (m + 1)) H := Ψ.trans FH
  -- the chart point of `p` is interior
  have hpH : p ∈ H := ⟨z', ⟨hz', by simp only [mem_ofPred_eq]; exact hsz.le⟩, hfg p hp⟩
  set c₁ := (e₁.toHomeomorph.symm ⟨p, hpH⟩ : Fin (m + 1) → ℝ)
  have hc₁ : l1Norm c₁ < 1 := by
    have hc₁B : c₁ ∈ crossBall (m + 1) := (e₁.toHomeomorph.symm ⟨p, hpH⟩).2
    refine lt_of_le_of_ne (mem_crossBall.1 hc₁B) fun h1 => ?_
    have hcS : c₁ ∈ crossSphere (m + 1) := mem_crossSphere.2 h1
    have heq := (hΨeq ⟨c₁, hc₁B⟩).2 hcS
    -- `Ψ c₁ = z'` lies on the equator, but `z' 0 ≠ 0`
    have hΨc : (Ψ.toHomeomorph ⟨c₁, hc₁B⟩ : Fin (m + 2) → ℝ) = z' := by
      have h1 : (e₁.toHomeomorph ⟨c₁, hc₁B⟩ : E) = p := by
        show (e₁.toHomeomorph (e₁.toHomeomorph.symm ⟨p, hpH⟩) : E) = p
        rw [Homeomorph.apply_symm_apply]
      have h2 : (e₁.toHomeomorph ⟨c₁, hc₁B⟩ : E) =
          Ff (Ψ.toHomeomorph ⟨c₁, hc₁B⟩ : Fin (m + 2) → ℝ) := by
        show (FH.toHomeomorph (Ψ.toHomeomorph ⟨c₁, hc₁B⟩) : E) = _
        rw [PLEquiv.restrictPair_apply, hFfe]
      rw [h2] at h1
      show _ = Fg p
      rw [← h1, hgf _ (hhemi s (Ψ.toHomeomorph ⟨c₁, hc₁B⟩).2)]
    rw [hΨc] at heq
    exact hz'0 heq.2
  obtain ⟨h₁, hh₁⟩ := exists_plEquiv_crossBall_apex (Nat.succ_pos m) hc₁
  refine ⟨H, h₁.trans e₁, hHS s, ?_, ?_⟩
  · show (e₁.toHomeomorph (h₁.toHomeomorph _) : E) = p
    have : h₁.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ =
        e₁.toHomeomorph.symm ⟨p, hpH⟩ := Subtype.ext hh₁
    rw [this, Homeomorph.apply_symm_apply]
  · -- `cl(S − H) = Hc`
    have hcl : closure (S \ H) = Hc := by
      have hSH : S \ H = Ff '' (crossSphere (m + 2) \ hemisphere (m + 1) s) := by
        ext y
        constructor
        · rintro ⟨hyS, hyH⟩
          exact ⟨Fg y, ⟨hFgM hyS, fun h => hyH ⟨Fg y, h, hfg y hyS⟩⟩, hfg y hyS⟩
        · rintro ⟨x, ⟨hx, hxH⟩, rfl⟩
          exact ⟨hFfM hx, fun ⟨x', hx', he⟩ => hxH (by
            have := congrArg Fg he
            rw [hgf x' (hhemi s hx'), hgf x hx] at this
            exact this ▸ hx')⟩
      rw [hSH]
      have hcomp : IsCompact (crossSphere (m + 2)) := (isPLSphere_crossSphere (m + 1)).isCompact
      have hclS : closure (crossSphere (m + 2) \ hemisphere (m + 1) s) ⊆ crossSphere (m + 2) :=
        closure_minimal sdiff_subset hcomp.isClosed
      apply Subset.antisymm
      · show _ ⊆ Ff '' hemisphere (m + 1) (-s)
        rw [← closure_crossSphere_sdiff_hemisphere hs]
        refine closure_minimal (image_mono subset_closure) ?_
        exact ((hcomp.of_isClosed_subset isClosed_closure hclS).image_of_continuousOn
          (hFf.continuousOn.mono hclS)).isClosed
      · show Ff '' hemisphere (m + 1) (-s) ⊆ _
        rw [← closure_crossSphere_sdiff_hemisphere hs]
        exact (hFf.continuousOn.mono hclS).image_closure
    rw [hcl]
    exact ⟨((isPLBall_crossBall (m + 1)).some).trans (Ψ'.trans FHc)⟩

/-! ### Gauges of balls -/

/-- **The gauge of a ball in a polyhedron.** For a PL ball `B = e(crossBall)` in a compact
polyhedron `S`, with `B ∩ cl(S − B) = ∂B`, the function `‖e⁻¹ x‖₁` on `B`, `1` off `B`, is PL on
`S`, vanishes only at `e 0`, and its superlevel sets are `cl(S − B)` plus a shell. -/
theorem exists_gauge {q : ℕ} {S B : Set E} (hSpoly : IsCompactPolyhedron S)
    (e : PLEquiv (crossBall q) B) (hBS : B ⊆ S)
    (hBC : B ∩ closure (S \ B) = plBoundary q B) :
    ∃ ψ : E → ℝ, TauCeti.IsPLOn ψ S ∧ (∀ x ∈ S, 0 ≤ ψ x) ∧
      (∀ x ∈ S, ψ x = 0 ↔ x = e.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → {x | x ∈ S ∧ ε ≤ ψ x} = closure (S \ B) ∪
        {z | ∃ x, ∃ hx : x ∈ crossBall q, x ∈ crossShell q ε ∧ z = (e.toHomeomorph ⟨x, hx⟩ : E)}) ∧
      (∀ x (hx : x ∈ crossBall q), ψ (e.toHomeomorph ⟨x, hx⟩ : E) = l1Norm x) ∧
      ∀ z, z ∉ B → ψ z = 1 := by
  classical
  obtain ⟨ef, eg, hef, heg, hefM, hegM, hgf, hfg, hefe, hege⟩ := exists_maps' e
  have hB : IsPLBallE q B := (isPLBall_crossBall q).of_plEquiv e
  have hBpoly : IsCompactPolyhedron B := e.isCompactPolyhedron (isCompactPolyhedron_crossBall q)
  set C := closure (S \ B)
  have hCpoly : IsCompactPolyhedron C := isCompactPolyhedron_closure_sdiff hSpoly hBpoly
  have hSBC : S = B ∪ C := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset hBS
      (closure_minimal sdiff_subset hSpoly.isClosed))
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (subset_closure ⟨hx, hxB⟩)
  have hmaps := PLEquiv.mapsPair_crossSphere_plBoundary e
  have hbd : ∀ x ∈ plBoundary q B, l1Norm (eg x) = 1 := fun x hx => by
    have hxB := plBoundary_subset _ _ hx
    have : eg x ∈ crossSphere q := by
      have h := (hmaps ⟨eg x, hegM hxB⟩).1
      rw [← hefe _ (hegM hxB), hfg x hxB] at h
      exact h hx
    exact mem_crossSphere.1 this
  set ψ : E → ℝ := fun x => if x ∈ B then l1Norm (eg x) else 1 with hψdef
  have h0B : (0 : Fin q → ℝ) ∈ crossBall q := by simp [mem_crossBall, l1Norm_zero]
  refine ⟨ψ, ?_, fun x _ => ?_, fun x hx => ?_, fun ε hε0 hε1 => ?_, fun x hx => ?_,
    fun z hz => by simp only [hψdef, hz, ↓reduceIte]⟩
  rotate_left 4
  · have hxB : (e.toHomeomorph ⟨x, hx⟩ : E) ∈ B := Subtype.coe_prop _
    simp only [hψdef, hxB, ↓reduceIte]
    rw [← hefe x hx, hgf x hx]
  · rw [hSBC]
    refine isPLOn_union hBpoly hCpoly (((isPLOn_l1Norm univ).comp heg fun _ _ => mem_univ _).congr
      fun x hx => by simp [hψdef, hx]) ((isPLOn_const' 1 C).congr fun x hx => ?_)
    by_cases hxB : x ∈ B
    · simp only [hψdef, hxB, ↓reduceIte]; exact hbd x (hBC ▸ ⟨hxB, hx⟩)
    · simp only [hψdef, hxB, ↓reduceIte]
  · simp only [hψdef]; split_ifs
    · exact l1Norm_nonneg _
    · norm_num
  · simp only [hψdef]
    constructor
    · intro h
      split_ifs at h with hxB
      · rw [l1Norm_eq_zero_iff] at h
        rw [← hefe 0 h0B, ← h, hfg x hxB]
      · norm_num at h
    · rintro rfl
      have hpB : (e.toHomeomorph ⟨0, h0B⟩ : E) ∈ B := Subtype.coe_prop _
      simp only [hpB, ↓reduceIte]
      rw [← hefe 0 h0B, hgf 0 h0B, l1Norm_zero]
  · ext z
    constructor
    · rintro ⟨hzS, hz⟩
      by_cases hzB : z ∈ B
      · simp only [hψdef, hzB, ↓reduceIte] at hz
        refine Or.inr ⟨eg z, hegM hzB, ⟨hz, mem_crossBall.1 (hegM hzB)⟩, ?_⟩
        rw [← hefe _ (hegM hzB), hfg z hzB]
      · exact Or.inl (subset_closure ⟨hzS, hzB⟩)
    · rintro (hzC | ⟨x, hxB, hxs, rfl⟩)
      · refine ⟨closure_minimal sdiff_subset hSpoly.isClosed hzC, ?_⟩
        by_cases hzB : z ∈ B
        · simp only [hψdef, hzB, ↓reduceIte]; rw [hbd z (hBC ▸ ⟨hzB, hzC⟩)]; exact hε1
        · simp only [hψdef, hzB, ↓reduceIte]; exact hε1
      · have hzB : (e.toHomeomorph ⟨x, hxB⟩ : E) ∈ B := Subtype.coe_prop _
        refine ⟨hBS hzB, ?_⟩
        simp only [hψdef, hzB, ↓reduceIte]
        rw [← hefe x hxB, hgf x hxB]
        exact hxs.1

/-! ### The induction -/

/-- **The induction step**: `BallComplementStmt` in dimension `m` gives it in dimension `m + 1`. -/
theorem ballComplementIn_succ {m : ℕ} (hBC : BallComplementIn m) : BallComplementIn (m + 1) := by
  intro E _ _ _ S B hS hB hBS
  classical
  have hSM : IsPLManifold (m + 1) S := hS.isPLManifold
  have hSe : plManifoldBoundary m S = ∅ := hS.plManifoldBoundary_eq_empty
  have hint : ∀ X : Set E, X ∩ plManifoldBoundary m S = ∅ := fun X => by rw [hSe, inter_empty]
  obtain ⟨cB⟩ := isPLBall_crossBall (m + 1)
  obtain ⟨eB⟩ := hB
  set e : PLEquiv (crossBall (m + 1)) B := cB.symm.trans eB
  have h0B : (0 : Fin (m + 1) → ℝ) ∈ crossBall (m + 1) := by simp [mem_crossBall, l1Norm_zero]
  set p : E := (e.toHomeomorph ⟨0, h0B⟩ : E)
  have hp : p ∈ S := hBS (Subtype.coe_prop _)
  obtain ⟨H, e', hHS, he'0, hHc⟩ := exists_hemisphere_chart hS hp
  have hBball : IsPLBallE (m + 1) B := (isPLBall_crossBall (m + 1)).of_plEquiv e
  have hHball : IsPLBallE (m + 1) H := (isPLBall_crossBall (m + 1)).of_plEquiv e'
  have hBCB := inter_closure_sdiff_eq hSM hBball hBS (hint B)
  have hBCH := inter_closure_sdiff_eq hSM hHball hHS (hint H)
  -- the gauges and C1
  obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁z, hψ₁s, -⟩ := exists_gauge hSM.1 e hBS hBCB
  obtain ⟨ψ₂, hψ₂, hψ₂0, hψ₂z, hψ₂s, -⟩ := exists_gauge hSM.1 e' hHS hBCH
  have hZ : ∀ x ∈ S, ψ₁ x = 0 ↔ ψ₂ x = 0 := fun x hx => by
    rw [hψ₁z x hx, hψ₂z x hx, he'0]
  have hev := eventually_exists_sublevel_equiv_rel hSM.1 hψ₁ hψ₂ hψ₁0 hψ₂0 hZ (ι := Empty)
    (V := Empty.elim) (fun i => i.elim) (fun i => i.elim)
  obtain ⟨ε, ⟨Φ, Ψ, hΦ, hΨ, hΦS, hΨS, hΨΦ, hΦΨ, hlev, -⟩, hε⟩ :=
    (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  -- `Φ` maps the superlevel set of `ψ₁` onto that of `ψ₂`
  set U₁ := {x | x ∈ S ∧ ε ≤ ψ₁ x}
  set U₂ := {x | x ∈ S ∧ ε ≤ ψ₂ x}
  have hΦU : PLEquiv U₁ U₂ := by
    refine PLEquiv.ofInverse Φ Ψ (hΦ.mono fun x hx => hx.1) (hΨ.mono fun x hx => hx.1)
      (fun x hx => ⟨hΦS hx.1, not_lt.1 fun h => (not_lt.2 hx.2) ((hlev x hx.1).2.2 h)⟩)
      (fun y hy => ⟨hΨS hy.1, not_lt.1 fun h => (not_lt.2 hy.2) (by
        have := (hlev (Ψ y) (hΨS hy.1)).2.1 h
        rwa [hΦΨ hy.1] at this)⟩)
      (fun x hx => hΨΦ hx.1) (fun y hy => hΦΨ hy.1)
  have hU₁ := hψ₁s ε hε0 hε1.le
  have hU₂ := hψ₂s ε hε0 hε1.le
  obtain ⟨G₁⟩ := exists_plEquiv_shrink hBC hSM e hBS (hint B) hε0 hε1
  obtain ⟨G₂⟩ := exists_plEquiv_shrink hBC hSM e' hHS (hint H) hε0 hε1
  -- `cl(S − B)` is a ball
  have hCball : IsPLBallE (m + 1) (closure (S \ B)) := by
    have hG : PLEquiv (closure (S \ H)) (closure (S \ B)) :=
      G₂.trans ((hΦU.cast hU₁ hU₂).symm.trans G₁.symm)
    exact hHc.of_plEquiv hG
  refine ⟨hCball, ?_, by rw [inter_comm]; exact hBCB⟩
  -- the boundary
  rw [← hCball.plManifoldBoundary_eq]
  have hBc : IsClosed B := hBball.isPLManifold.1.isClosed
  have hCS : closure (S \ B) ⊆ S := closure_minimal sdiff_subset hSM.1.isClosed
  ext x
  constructor
  · intro hx
    have hxC : x ∈ closure (S \ B) := hx.1
    by_contra hxB
    have hxB' : x ∉ B := fun h => hxB (hBCB ▸ ⟨h, hxC⟩)
    have hN : closure (S \ B) ∈ 𝓝[S] x := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin S (hBc.isOpen_compl.mem_nhds hxB'))
        fun y ⟨hyS, hyB⟩ => subset_closure ⟨hyS, hyB⟩
    have := (mem_plManifoldBoundary_iff_of_mem_nhdsWithin hCS hxC hN).1 hx
    rw [hSe] at this
    exact this
  · intro hx
    have hxB : x ∈ B := plBoundary_subset _ _ hx
    have hxC : x ∈ closure (S \ B) := (hBCB ▸ hx : x ∈ B ∩ closure (S \ B)).2
    have hLpoly : IsCompactPolyhedron (plBoundary (m + 1) B) := by
      obtain ⟨eL⟩ := hBball.isPLSphere_plBoundary
      exact eL.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (m + 1))
    have hxpoly : IsCompactPolyhedron ({x} : Set E) := by
      simpa using isCompactPolyhedron_convexHull_finset ({x} : Finset E)
    obtain ⟨K, hK, hJ⟩ := exists_triangulation_full_family hSM.1
      (D := ![B, plBoundary (m + 1) B, {x}]) (fun i => by
        fin_cases i
        · exact hBball.isPLManifold.1
        · exact hLpoly
        · exact hxpoly) (fun i => by
        fin_cases i
        · exact hBS
        · exact (plBoundary_subset _ _).trans hBS
        · exact singleton_subset_iff.2 (hBS hxB))
    obtain ⟨JB, hJB, hfB⟩ := hJ 0
    obtain ⟨JL, hJL, hfL⟩ := hJ 1
    obtain ⟨JX, hJX, hfX⟩ := hJ 2
    change Triangulates JB B at hJB
    change Triangulates JL (plBoundary (m + 1) B) at hJL
    change Triangulates JX {x} at hJX
    -- `x` is a vertex
    have hxK : x ∈ K.vertices := by
      have hxJX : x ∈ JX.space := hJX.2 ▸ mem_singleton x
      obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hxJX
      have hσx : σ = {x} := by
        have hsub : (σ : Set E) ⊆ {x} := fun v hv =>
          hJX.2 ▸ JX.convexHull_subset_space hσ (subset_convexHull ℝ _ hv)
        obtain ⟨v, hv⟩ := JX.nonempty_of_mem_faces hσ
        have hvx : v = x := hsub hv
        exact Finset.eq_singleton_iff_unique_mem.2 ⟨hvx ▸ hv, fun w hw => hsub hw⟩
      exact SimplicialComplex.mem_vertices.2 (hfX.1 (hσx ▸ hσ))
    have hxJL : x ∈ JL.vertices := hfL.mem_vertices hxK (hJL.2 ▸ hx)
    obtain ⟨hBL, -, -⟩ := ballLink_structure hBC hSM hBball hBS (hint B) hK hJB hJL hfB hfL hxJL
    refine ⟨hxC, closure ((faceLink K {x}).space \ B), ⟨hBL.ball.isPLManifold.1,
      fun h => hBL.notMem (hBL.DΛ h), fun y hy y' hy' t ht t' ht' he =>
        hBL.inj y (hBL.DΛ hy) y' (hBL.DΛ hy') t ht t' ht' he, ?_, ?_⟩, hBL.ball⟩
    · rw [← hBL.compl]; exact inter_subset_left
    · rw [← hBL.compl]
      obtain ⟨y, hy⟩ := hBL.sphere.nonempty
      have hN := hBL.nhds y hy 0 ⟨le_rfl, zero_lt_one⟩
      simp only [zero_smul, sub_zero, one_smul, zero_add] at hN
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hCS hN)

/-! ### Dimension zero -/

section Zero

omit [FiniteDimensional ℝ E] in
theorem unitCube_zero : unitCube 0 = univ :=
  eq_univ_of_forall fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩

omit [FiniteDimensional ℝ E] in
/-- A PL `0`-ball has empty boundary. -/
theorem plBoundary_zero (X : Set E) : plBoundary 0 X = ∅ := by
  have hfr : frontier (unitCube 0) = ∅ := by rw [unitCube_zero, frontier_univ]
  refine eq_empty_of_forall_notMem fun _ ⟨_, z, hz, _⟩ => ?_
  rw [hfr] at hz
  exact hz

omit [FiniteDimensional ℝ E] in
/-- A point is a PL `0`-ball. -/
theorem isPLBall_singleton (a : E) : IsPLBallE 0 ({a} : Set E) := by
  refine ⟨PLEquiv.ofInverse (fun _ => a) (fun _ => 0)
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ a) _)
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (0 : Fin 0 → ℝ)) _)
    (fun _ _ => mem_singleton a) (fun _ _ => by rw [unitCube_zero]; exact mem_univ _)
    (fun x _ => Subsingleton.elim _ _) (fun y hy => (mem_singleton_iff.1 hy).symm)⟩

omit [FiniteDimensional ℝ E] in
/-- A PL `0`-ball is a point. -/
theorem IsPLBallE.eq_singleton_zero {B : Set E} (hB : IsPLBallE 0 B) : ∃ b, B = {b} := by
  obtain ⟨e⟩ := hB
  have h0 : (0 : Fin 0 → ℝ) ∈ unitCube 0 := by rw [unitCube_zero]; exact mem_univ _
  refine ⟨e.toHomeomorph ⟨0, h0⟩, Subset.antisymm (fun y hy => ?_) ?_⟩
  · have : e.toHomeomorph.symm ⟨y, hy⟩ = ⟨0, h0⟩ := Subtype.ext (Subsingleton.elim _ _)
    rw [mem_singleton_iff, ← this, Homeomorph.apply_symm_apply]
  · rw [singleton_subset_iff]; exact Subtype.coe_prop _

omit [FiniteDimensional ℝ E] in
/-- A PL `0`-sphere is a pair of points. -/
theorem IsPLSphere.eq_pair_zero {S : Set E} (hS : IsPLSphere 0 S) :
    ∃ a c, a ≠ c ∧ S = {a, c} := by
  obtain ⟨F⟩ := hS
  have hfr : ∀ x : Fin 1 → ℝ, x ∈ frontier (unitCube 1) ↔ x = 0 ∨ x = 1 := by
    intro x
    rw [frontier_unitCube]
    constructor
    · rintro ⟨-, i, hi⟩
      have hx : x = fun _ => x i := funext fun j => by rw [Subsingleton.elim j i]
      rcases hi with h | h
      · left; rw [hx, h]; rfl
      · right; rw [hx, h]; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, 0, Or.inl rfl⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, 0, Or.inr rfl⟩
  have h0 : (0 : Fin 1 → ℝ) ∈ frontier (unitCube 1) := (hfr 0).2 (Or.inl rfl)
  have h1 : (1 : Fin 1 → ℝ) ∈ frontier (unitCube 1) := (hfr 1).2 (Or.inr rfl)
  have h01 : (0 : Fin 1 → ℝ) ≠ 1 := fun h => by
    have := congrFun h 0; simp at this
  refine ⟨F.toHomeomorph ⟨0, h0⟩, F.toHomeomorph ⟨1, h1⟩, fun h => h01 ?_, ?_⟩
  · have := congrArg Subtype.val (F.toHomeomorph.injective (Subtype.ext h))
    exact this
  · refine Subset.antisymm (fun y hy => ?_) ?_
    · set x := F.toHomeomorph.symm ⟨y, hy⟩
      rcases (hfr x).1 x.2 with h | h
      · left
        have : x = ⟨0, h0⟩ := Subtype.ext h
        rw [← this, Homeomorph.apply_symm_apply]
      · right
        rw [mem_singleton_iff]
        have : x = ⟨1, h1⟩ := Subtype.ext h
        rw [← this, Homeomorph.apply_symm_apply]
    · rintro y (rfl | rfl) <;> exact Subtype.coe_prop _

/-- **`BallComplementStmt` in dimension `0`**: the complement of a point in a pair of points. -/
theorem ballComplementIn_zero : BallComplementIn 0 := by
  intro E _ _ _ S B hS hB hBS
  obtain ⟨a, c, hac, rfl⟩ := IsPLSphere.eq_pair_zero hS
  obtain ⟨b, rfl⟩ := IsPLBallE.eq_singleton_zero hB
  have hb : b = a ∨ b = c := by simpa using hBS
  have hC : ∃ d, closure ({a, c} \ {b}) = {d} := by
    rcases hb with rfl | rfl
    · refine ⟨c, ?_⟩
      rw [show ({b, c} : Set E) \ {b} = {c} by
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2⟩ <;> [exact absurd h1 h2; exact h1]
        · rintro rfl; exact ⟨Or.inr rfl, fun h => hac h.symm⟩, closure_singleton]
    · refine ⟨a, ?_⟩
      rw [show ({a, b} : Set E) \ {b} = {a} by
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2⟩ <;> [exact h1; exact absurd h1 h2]
        · rintro rfl; exact ⟨Or.inl rfl, hac⟩, closure_singleton]
  obtain ⟨d, hd⟩ := hC
  refine ⟨hd ▸ isPLBall_singleton d, by rw [plBoundary_zero, plBoundary_zero], ?_⟩
  rw [plBoundary_zero, hd]
  ext y
  simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl rfl
  have : y ∈ closure ({a, c} \ {y}) := by rw [hd]; exact mem_singleton y
  rw [closure_eq_iff_isClosed.2 ((Set.toFinite _).isClosed)] at this
  exact this.2 rfl

end Zero

/-- **`BallComplementStmt`** (RS Cor. 3.13): the closure of the complement of a PL `q`-ball in a
PL `q`-sphere is a PL `q`-ball with the same boundary, meeting the ball in that boundary. -/
theorem ballComplementStmt : BallComplementStmt :=
  ballComplementStmt_iff.2 fun q => Nat.rec ballComplementIn_zero
    (fun _ h => ballComplementIn_succ h) q

end UKCollar

/-- **Collar of a ball in a manifold** (RS 2.26 for `∂B` in `cl(M − B)`): for a PL `(m+1)`-ball `B`
in a PL `(m+1)`-manifold `M`, off `∂M`, the boundary `∂B` has a collar in `cl(M − B)`: a PL
embedding `c` of `∂B × [0,1]`, with `c (y, 0) = y`, whose image is a neighbourhood of every point of
`∂B` in `cl(M − B)`. Proved: `TopComb.UKCollar.ballCollarStmt`. -/
def BallCollarStmt : Prop :=
  ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M B : Set E), IsPLManifold (m + 1) M → IsPLBallE (m + 1) B → B ⊆ M →
    B ∩ plManifoldBoundary m M = ∅ →
    ∃ (Cl : Set E) (c : PLEquiv (plBoundary (m + 1) B ×ˢ Icc (0 : ℝ) 1) Cl),
      Cl ⊆ closure (M \ B) ∧ (∀ y ∈ plBoundary (m + 1) B, Cl ∈ 𝓝[closure (M \ B)] y) ∧
      ∀ y (hy : y ∈ plBoundary (m + 1) B),
        (c.toHomeomorph ⟨(y, 0), hy, ⟨le_rfl, zero_le_one⟩⟩ : E) = y

namespace UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`BallCollarStmt` holds.** -/
theorem ballCollarStmt : BallCollarStmt := by
  intro m E _ _ _ M B hM hB hBM hint
  classical
  obtain ⟨cB⟩ := isPLBall_crossBall (m + 1)
  obtain ⟨eB⟩ := hB
  have hBC : BallComplementIn m := ballComplementStmt_iff.1 ballComplementStmt m
  obtain ⟨αf, hext, -, ⟨G, hG⟩, -⟩ := exists_shell_absorb hBC hM (cB.symm.trans eB) hBM hint
    (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Gf, Gg, -, hGg, -, hGgM, hgf, hfg, hGfe, hGge⟩ := exists_maps' G
  have hLX : plBoundary (m + 1) B ⊆ closure (M \ B) := hext.subset
  have hGL : ∀ y ∈ plBoundary (m + 1) B, Gf y = αf (y, 1) := fun y hy => by
    rw [hGfe y (hLX hy)]; exact hG y hy
  have hflipM : MapsTo (fun p : E × ℝ => (p.1, 1 - p.2)) (plBoundary (m + 1) B ×ˢ Icc 0 1)
      (plBoundary (m + 1) B ×ˢ Icc 0 1) := fun p hp =>
    ⟨hp.1, by simp only [mem_Icc]; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hflipPL : TauCeti.IsPLOn (fun p : E × ℝ => (p.1, 1 - p.2)) (plBoundary (m + 1) B ×ˢ Icc 0 1) :=
    TauCeti.IsPLOn.prodMk (isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
      ((isPLOn_add (isPLOn_const' 1 _) (isPLOn_neg (isPLOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _))).congr fun p _ => by
          simp only [ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_snd']
          ring)
  have hAC : MapsTo αf (plBoundary (m + 1) B ×ˢ Icc 0 1)
      (closure (M \ B) ∪ αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1)) := fun p hp =>
    Or.inr (mem_image_of_mem _ hp)
  have hLI : IsCompactPolyhedron (plBoundary (m + 1) B ×ˢ Icc (0 : ℝ) 1) :=
    isCompactPolyhedron_prod hext.polyL (isCompactPolyhedron_Icc 0 1)
  have hcpl : TauCeti.IsPLOn (fun p : E × ℝ => Gg (αf (p.1, 1 - p.2))) (plBoundary (m + 1) B ×ˢ Icc 0 1) :=
    hGg.comp (hext.pl.comp hflipPL hflipM) fun p hp => hAC (hflipM hp)
  have hcinj : InjOn (fun p : E × ℝ => Gg (αf (p.1, 1 - p.2))) (plBoundary (m + 1) B ×ˢ Icc 0 1) := by
    intro p hp p' hp' he
    have h1 := congrArg Gf he
    simp only [hfg _ (hAC (hflipM hp)), hfg _ (hAC (hflipM hp'))] at h1
    have h2 := hext.inj (hflipM hp) (hflipM hp') h1
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext h2.1 (by linarith [h2.2])
  refine ⟨_, PLEquiv.ofInjOn hLI hcpl hcinj, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hGgM (hAC (hflipM hp))
  · -- the image is a neighbourhood of `y` in `closure (M \ B)`
    have hy1 : (y, (1 : ℝ)) ∈ plBoundary (m + 1) B ×ˢ Icc (0 : ℝ) 1 := ⟨hy, zero_le_one, le_rfl⟩
    have hnotC : αf (y, 1) ∉ closure (M \ B) := fun h => by
      have := hext.disj _ hy1 h; norm_num at this
    have hAN : αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1) ∈
        𝓝[closure (M \ B) ∪ αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1)] (αf (y, 1)) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        (hext.polyX.isClosed.isOpen_compl.mem_nhds hnotC)) fun z ⟨hz, hzC⟩ => ?_
      exact hz.resolve_left hzC
    have := G.symm.image_mem_nhdsWithin (f := Gg) (fun z => hGge z z.2) subset_union_right
      (hAC hy1) hAN
    rw [← hGL y hy, hgf y (hLX hy)] at this
    refine Filter.mem_of_superset this ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(p.1, 1 - p.2), hflipM hp, ?_⟩
    simp only [sub_sub_cancel]
  · show Gg (αf (y, 1 - 0)) = y
    rw [sub_zero, ← hGL y hy, hgf y (hLX hy)]

/-- **Complement of a star** (`StarComplementStmt` with the missing hypothesis `p ∈ S`): for a cone
neighbourhood `coneSet p L` of a point `p` of a PL `(q+1)`-sphere `S`, the closure of the
complement is a PL `(q+1)`-ball with boundary `L`, meeting the cone exactly in `L`. -/
theorem starComplement_of_mem {q : ℕ} {S : Set E} {p : E} {L : Set E} (hS : IsPLSphere (q + 1) S)
    (hpS : p ∈ S) (hN : IsConeNbhd S p L) :
    IsPLBallE (q + 1) (closure (S \ coneSet p L)) ∧
      plBoundary (q + 1) (closure (S \ coneSet p L)) = L ∧
      closure (S \ coneSet p L) ∩ coneSet p L = L := by
  classical
  have hSM : IsPLManifold (q + 1) S := hS.isPLManifold
  have hppoly : IsCompactPolyhedron ({p} : Set E) := by
    simpa using isCompactPolyhedron_convexHull_finset ({p} : Finset E)
  obtain ⟨K, hK, hJ⟩ := exists_triangulation_full_family hSM.1 (D := fun _ : Unit => {p})
    (fun _ => hppoly) (fun _ => singleton_subset_iff.2 hpS)
  obtain ⟨JX, hJX, hfX⟩ := hJ ()
  have hpK : p ∈ K.vertices := by
    have hpJX : p ∈ JX.space := hJX.2 ▸ mem_singleton p
    obtain ⟨σ, hσ, -⟩ := SimplicialComplex.mem_space_iff.1 hpJX
    have hσp : σ = {p} := by
      have hsub : (σ : Set E) ⊆ {p} := fun v hv =>
        hJX.2 ▸ JX.convexHull_subset_space hσ (subset_convexHull ℝ _ hv)
      obtain ⟨v, hv⟩ := JX.nonempty_of_mem_faces hσ
      have hvp : v = p := hsub hv
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hvp ▸ hv, fun w hw => hsub hw⟩
    exact SimplicialComplex.mem_vertices.2 (hfX.1 (hσp ▸ hσ))
  have hpb : p ∉ plManifoldBoundary q S := by
    rw [hS.plManifoldBoundary_eq_empty]; exact notMem_empty p
  have hΛ := hSM.isPLSphere_vertexLink_of_notMem hK hpK hpb
  obtain ⟨e⟩ := hN.nonempty_plEquiv (hSM.isConeNbhd_vertexLink hK hpK)
  have hL : IsPLSphere q L := hΛ.of_plEquiv e
  have hC : IsPLBallE (q + 1) (coneSet p L) := hL.isPLBall_coneSet hN.2.2.1
  have hCb : plBoundary (q + 1) (coneSet p L) = L := plBoundary_coneSet hL hN.2.2.1
  obtain ⟨h1, h2, h3⟩ := ballComplementStmt_iff.1 ballComplementStmt (q + 1) E S _ hS hC hN.2.2.2.1
  exact ⟨h1, h2.trans hCb, h3.trans hCb⟩

/-- **`StarComplementStmt`** (with `p ∈ S`; the form without it is false, see its
docstring). -/
theorem starComplementStmt : StarComplementStmt := by
  intro q E _ _ _ S p L hS hN hp
  exact starComplement_of_mem hS hp hN

end UKCollar

end TopComb
