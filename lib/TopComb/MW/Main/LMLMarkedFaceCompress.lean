module

public import TopComb.MW.Main.LMLMarkedFaceDouble

@[expose] public section

/-! # Ambient compression and comparison of full marked faces -/

noncomputable section

open Set Metric TauCeti Topology Filter

namespace TopComb.MW.LML.MarkedFace

open UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compress a whole face into a concentric subball by an ambient PL homeomorphism
fixing every point of the specified compact set. -/
theorem compress_face {m : ℕ} {S F K : Set E} (hS : IsPLSphere (m+1) S)
    (e : PLEquiv (crossBall (m+1)) F) (hFS : F ⊆ S) (hK : IsCompact K) (dis : Disjoint K F)
    {c : ℝ} (hc : 0<c) (hc' : c≤1/2) :
    ∃ g : PLEquiv S S, g.MapsPair F (centralBall e c) ∧
      ∀ x : S, x.val ∈ K → g.toHomeomorph x = x := by
  classical
  obtain ⟨Φ,hΦ⟩ := exists_doubleChart hS e hFS
  let D := suspendedCross (m+1)
  have hD := suspendedCross_compact (m+1)
  let : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  let P : Set D := {z | (Φ.toHomeomorph z : E) ∈ K}
  have hP : IsClosed P := hK.isClosed.preimage (continuous_subtype_val.comp Φ.toHomeomorph.continuous)
  have hneg (z : D) (hz : z∈P) : z.val.2 < 0 := by
    by_contra! ht
    have h := z.2
    change l1Norm z.val.1 + |z.val.2| = 1 at h
    rw [abs_of_nonneg ht] at h
    have hx : z.val.1∈crossBall (m+1) := mem_crossBall.2 (by linarith)
    let x : crossBall (m+1) := ⟨_,hx⟩
    have he : z = ⟨dome 1 x.val,dome_mem_suspended (Or.inl rfl) x.2⟩ := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      · change z.val.2 = 1*(1-l1Norm z.val.1); linarith
    exact (disjoint_left.1 dis hz) (by rw [he,hΦ]; exact (e.toHomeomorph x).2)
  obtain ⟨δ,hδ,hδ',hbelow⟩ : ∃ δ : ℝ, 0<δ ∧ δ ≤ 1/2 ∧ ∀ z ∈ P, z.val.2 ≤ -δ := by
    rcases P.eq_empty_or_nonempty with he|hne
    · exact ⟨1/2,by norm_num,le_rfl,fun z hz => (he ▸ hz : z∈(∅:Set D)).elim⟩
    obtain ⟨z,hz,hmax⟩ := hP.isCompact.exists_isMaxOn hne (continuous_snd.comp continuous_subtype_val).continuousOn
    exact ⟨min (1/2) (-z.val.2),lt_min (by norm_num) (neg_pos.2 (hneg z hz)),min_le_left _ _,
      fun w hw => by
        have hm : w.val.2 ≤ z.val.2 := hmax hw
        linarith [min_le_right (1/2:ℝ) (-z.val.2)]⟩
  have hBij := slide_bijOn (n := m+1) hc hc' hδ hδ'
  let A := PLEquiv.ofInjOn' hD ((isPLOn_slide c δ).mono (subset_univ _)) hBij.2.1 hBij.image_eq
  let g := Φ.symm.trans (A.trans Φ)
  have hc1 : c≤1 := by linarith
  have scaled (x : crossBall (m+1)) : l1Norm (c • x.val) ≤ c := by
    rw [l1Norm_smul,abs_of_pos hc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_crossBall.1 x.2) hc.le
  let sx (x : crossBall (m+1)) : crossBall (m+1) := ⟨c • x.val,mem_crossBall.2 ((scaled x).trans hc1)⟩
  let z (x : crossBall (m+1)) : D := ⟨dome 1 x.val,dome_mem_suspended (Or.inl rfl) x.2⟩
  have move (x : crossBall (m+1)) : A.toHomeomorph (z x) = z (sx x) := by
    apply Subtype.ext
    change (A.toHomeomorph (z x) : (Fin (m+1) → ℝ) × ℝ) = dome 1 (c • x.val)
    rw [show (A.toHomeomorph (z x) : (Fin (m+1) → ℝ) × ℝ) = slide c δ (z x).val from PLEquiv.ofInjOn'_apply ..,
      slide_upper hc hc' hδ (z x).2 (by change 0≤1*(1-l1Norm x.val); linarith [mem_crossBall.1 x.2])]
    refine Prod.ext ?_ ?_
    · rfl
    · change 1-c+c*(1*(1-l1Norm x.val)) = 1*(1-l1Norm (c • x.val))
      rw [l1Norm_smul,abs_of_pos hc]; ring
  have action (x : crossBall (m+1)) :
      (g.toHomeomorph ⟨e.toHomeomorph x,hFS (e.toHomeomorph x).2⟩ : E) = e.toHomeomorph (sx x) := by
    have hx : (⟨e.toHomeomorph x,hFS (e.toHomeomorph x).2⟩ : S) = Φ.toHomeomorph (z x) := Subtype.ext (hΦ x).symm
    change (Φ.toHomeomorph (A.toHomeomorph (Φ.toHomeomorph.symm _)) : E) = _
    rw [hx,Homeomorph.symm_apply_apply,move]
    exact hΦ _
  refine ⟨g,fun y => ⟨?_,?_⟩,?_⟩
  · rintro ⟨v,hv,hEq⟩
    let w : crossBall (m+1) := ⟨c⁻¹ • v.val,mem_crossBall.2 (by
      rw [l1Norm_smul,abs_inv,abs_of_pos hc,← div_eq_inv_mul]; exact (div_le_one hc).2 hv)⟩
    have e1 : sx w = v := Subtype.ext (by change c • c⁻¹ • v.val = v.val; simp [smul_smul,hc.ne'])
    have m1 := action w
    rw [e1,hEq] at m1
    have e2 := g.toHomeomorph.injective (Subtype.ext m1)
    exact e2 ▸ (e.toHomeomorph w).2
  · intro hy
    let x := e.toHomeomorph.symm ⟨y,hy⟩
    have hx : e.toHomeomorph x = ⟨y,hy⟩ := e.toHomeomorph.apply_symm_apply _
    refine ⟨sx x,scaled x,?_⟩
    have hh : y = ⟨e.toHomeomorph x,hFS (e.toHomeomorph x).2⟩ := Subtype.ext (congrArg Subtype.val hx).symm
    rw [hh,action]
  · intro x hx
    let w := Φ.toHomeomorph.symm x
    have ew : Φ.toHomeomorph w = x := Φ.toHomeomorph.apply_symm_apply x
    have hw : w∈P := by change (Φ.toHomeomorph w : E)∈K; rwa [ew]
    have hA : A.toHomeomorph w = w := Subtype.ext (by
      rw [show (A.toHomeomorph w : (Fin (m+1) → ℝ) × ℝ) = slide c δ w.val from PLEquiv.ofInjOn'_apply ..]
      exact slide_fixed hc hc1 hδ (hbelow w hw))
    change Φ.toHomeomorph (A.toHomeomorph w) = x
    rw [hA,ew]

/-- Two full-dimensional faces sharing an interior point are ambiently PL equivalent relative
to any disjoint compact subpolyhedron. -/
theorem compare_faces_at_point {m : ℕ} {S F F' K : Set E}
    (hS : IsPLSphere (m+1) S) (hF : IsPLBallE (m+1) F) (hF' : IsPLBallE (m+1) F')
    (hFS : F ⊆ S) (hF'S : F' ⊆ S) (hK : IsCompactPolyhedron K) (hKS : K ⊆ S)
    (hdis : Disjoint K (F ∪ F')) {p : E} (hp : p ∈ F \ plBoundary (m+1) F)
    (hp' : p ∈ F' \ plBoundary (m+1) F') :
    ∃ g : PLEquiv S S, g.MapsPair F F' ∧ ∀ x : S, x.val ∈ K → g.toHomeomorph x = x := by
  obtain ⟨e,f,_,_,cmp⟩ := compare_centered_balls hS hF hF' hFS hF'S hK hKS hdis hp hp'
  obtain ⟨r,⟨g,hg,hg0⟩,hr⟩ := (cmp.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).exists
  obtain ⟨a,ha,ha0⟩ := compress_face hS e hFS hK.isCompact (hdis.mono_right subset_union_left) hr.1 hr.2.le
  obtain ⟨b,hb,hb0⟩ := compress_face hS f hF'S hK.isCompact (hdis.mono_right subset_union_right) hr.1 hr.2.le
  refine ⟨a.trans (g.trans b.symm),ha.trans (hg.trans hb.symm),fun x hx => ?_⟩
  change b.toHomeomorph.symm (g.toHomeomorph (a.toHomeomorph x)) = x
  rw [ha0 x hx,hg0 x hx,← hb0 x hx,Homeomorph.symm_apply_apply]
  exact (hb0 x hx).symm

end TopComb.MW.LML.MarkedFace
