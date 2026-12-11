module

public import TopComb.MW.LML.AssemblyData
public import TopComb.MW.LML.TubeCube
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# The terminal tube of a thickened annulus

Restrict a normal product of the doubled annulus to an arc containing the original
half and a continuation across its terminal seam. Compactness allows one uniform
shrink around the terminal sphere. Injectivity on the full arc identifies the
intersection with the original annulus, including the initial endpoint of the strip.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}

/-- Coordinates on an arc of the doubled annulus and its transverse block. -/
abbrev AnnulusPoint (k n : ℕ) := (Fin (k + 1) → ℝ) × ℝ × (Fin n → ℝ)

/-- Time 1 is the seam, the interval from 0 to 1 is the prescribed original half. -/
def annulusBlock (k n : ℕ) : Set (AnnulusPoint k n) :=
  CubeBd (k + 1) ×ˢ (Icc 0 2 ×ˢ closedBall 0 1)

/-- A PL normal product on the original annulus and an extension past its end.
The chart is allowed to meet the obstacle away from the terminal sphere. -/
structure AnnulusNormalChart (D : SurgeryData d ni nr k)
    (A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ) where
  map : AnnulusPoint k (D.q' - 1) → Fin nr → ℝ
  pl : IsPiecewiseAffineOn map (annulusBlock k (D.q' - 1))
  inj : InjOn map (annulusBlock k (D.q' - 1))
  mapsTo : MapsTo map (annulusBlock k (D.q' - 1)) (D.M ∩ ball 0 1)
  center : ∀ x ∈ CubeBd (k + 1), ∀ t ∈ Icc 0 1, map (x,t,0) = A (x,t)

private def terminalSection (k n : ℕ) : Set (AnnulusPoint k n) :=
  CubeBd (k + 1) ×ˢ ({(1,0)} : Set (ℝ × (Fin n → ℝ)))

private theorem exists_cleanRadius (N : AnnulusNormalChart D A)
    {K : Set ((Fin nr → ℝ) × (Fin (d-nr) → ℝ))} (hK : IsClosed K)
    (hu : ∀ x ∈ CubeBd (k+1), (A (x,1),0) ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ annulusBlock k (D.q'-1),
      p ∈ cthickening δ (terminalSection k (D.q'-1)) →
      (N.map p, (0 : Fin (d - nr) → ℝ)) ∉ K := by
  let B := annulusBlock k (D.q'-1)
  let bad := B ∩ (fun p => (N.map p, (0 : Fin (d-nr) → ℝ))) ⁻¹' K
  have hB : IsClosed B := isClosed_sphere.prod (isClosed_Icc.prod isClosed_closedBall)
  have hb : IsClosed bad :=
    (N.pl.continuousOn.prodMk continuousOn_const).preimage_isClosed_of_isClosed hB hK
  have hS : IsCompact (terminalSection k (D.q'-1)) :=
    (isCompact_sphere _ _).prod isCompact_singleton
  have hsub : terminalSection k (D.q'-1) ⊆ badᶜ := by
    rintro ⟨x,z⟩ ⟨hx, hz⟩ hq
    have hz' : z = (1,0) := hz
    subst z
    have h := hq.2
    change (N.map (x,1,0), (0 : Fin (d-nr) → ℝ)) ∈ K at h
    rw [N.center x hx 1 ⟨by norm_num, le_rfl⟩] at h
    exact hu x hx h
  obtain ⟨δ,hδ,hn⟩ := hS.exists_cthickening_subset_open hb.isOpen_compl hsub
  exact ⟨δ,hδ, fun p hp hnear h => hn hnear ⟨hp,h⟩⟩

private def stripMap {q : ℕ} (e : (Fin q → ℝ) ≃ ℝ × (Fin (q-1) → ℝ)) (ε : ℝ)
    (p : (Fin (k+1) → ℝ) × (Fin q → ℝ)) : AnnulusPoint k (q-1) :=
  (p.1, 1 - ε * (e p.2).1, ε • (e p.2).2)

private theorem stripMap_pl {q : ℕ} (e : (Fin q → ℝ) ≃ ℝ × (Fin (q-1) → ℝ))
    (he : IsPiecewiseAffineOn (⇑e) univ) (ε : ℝ) :
    IsPiecewiseAffineOn (stripMap (k:=k) e ε) univ := by
  let F := Fin (k+1) → ℝ
  let Y := Fin q → ℝ
  let W := Fin (q-1) → ℝ
  have hx := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F Y).toContinuousAffineMap univ
  have hy := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ F Y).toContinuousAffineMap univ
  have h := he.comp hy (mapsTo_univ _ _)
  have ht := (h.clm_comp (ContinuousLinearMap.fst ℝ ℝ W)).clm_comp (ε • ContinuousLinearMap.id ℝ ℝ)
  have hw := (h.clm_comp (ContinuousLinearMap.snd ℝ ℝ W)).clm_comp (ε • ContinuousLinearMap.id ℝ W)
  exact hx.prodMk (((isPiecewiseAffineOn_const 1 univ).sub ht).prodMk hw)

private theorem stripMap_inj {q : ℕ} (e : (Fin q → ℝ) ≃ ℝ × (Fin (q-1) → ℝ))
    {ε : ℝ} (hε : 0 < ε) : Function.Injective (stripMap (k:=k) e ε) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  obtain ⟨hx, ht, hw⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  have h1 : (e y).1 = (e y').1 := by
    apply mul_left_cancel₀ hε.ne'
    exact sub_right_inj.mp ht
  have h2 : (e y).2 = (e y').2 := smul_right_injective _ hε.ne' hw
  exact Prod.ext hx (e.injective (Prod.ext h1 h2))

private theorem split_bounds {q : ℕ} {e : (Fin q → ℝ) ≃ ℝ × (Fin (q-1) → ℝ)}
    (hn : ∀ z, ‖e z‖ = ‖z‖) {r : ℝ} {y : Fin q → ℝ} (hy : y ∈ closedBall 0 r) :
    |(e y).1| ≤ r ∧ ‖(e y).2‖ ≤ r := by
  have h : ‖e y‖ ≤ r := by simpa only [hn, mem_closedBall_zero_iff] using hy
  exact norm_prod_le_iff.mp h

/-- The parametrization of the terminal tube extends over the larger cube of
radius three, leaving room for a collar of its radius-two boundary in the slice. -/
structure ExtendedTube (D : SurgeryData d ni nr k)
    (A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ) extends ParametrizedTube D A where
  pl_three : IsPiecewiseAffineOn tube (CubeBd (k+1) ×ˢ closedBall 0 3)
  inj_three : InjOn tube (CubeBd (k+1) ×ˢ closedBall 0 3)
  mapsTo_three : MapsTo tube (CubeBd (k+1) ×ˢ closedBall 0 3) (D.M ∩ ball 0 1)
  off_three : ∀ p ∈ CubeBd (k+1) ×ˢ closedBall 0 3, (tube p, (0 : Fin (d-nr) → ℝ)) ∉ D.Ξ

/-- A normal product across the seam yields the tube on the exact prescribed ray.
Only its center values on the original half and avoidance at its final sphere
enter the argument. -/
theorem AnnulusNormalChart.exists_extendedTube_avoiding (N : AnnulusNormalChart D A) (hq : 0 < D.q')
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) {Z : Set (Fin nr → ℝ)} (hZ : IsClosed Z)
    (huz : ∀ x ∈ CubeBd (k+1), A (x,1) ∉ Z) :
    ∃ T : ExtendedTube D A, ∀ p ∈ CubeBd (k+1) ×ˢ closedBall 0 3, T.tube p ∉ Z := by
  classical
  let e := Classical.choose (exists_rayCoordinates D.q' hq)
  obtain ⟨he, _, hn, hr⟩ := Classical.choose_spec (exists_rayCoordinates D.q' hq)
  let K := D.Ξ ∪ Prod.fst ⁻¹' Z
  have hK : IsClosed K := D.Ξ_cpt.isClosed.union (hZ.preimage continuous_fst)
  have hk (x) (hx : x ∈ CubeBd (k+1)) : (A (x,1),0) ∉ K := by
    rintro (h | h)
    · rw [hu x hx] at h
      exact Set.disjoint_left.1 D.u_Ξ ⟨x,hx,rfl⟩ h
    · exact huz x hx h
  obtain ⟨δ,hδ,hclean⟩ := exists_cleanRadius N hK hk
  let ε : ℝ := min (δ/4) (1/4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hquarter : ε ≤ 1/4 := min_le_right _ _
  have hδ' : 3*ε ≤ δ := by
    have h : ε ≤ δ/4 := min_le_left _ _
    linarith
  let f := stripMap (k:=k) e ε
  let wide := CubeBd (k+1) ×ˢ (closedBall 0 3 : Set (Fin D.q' → ℝ))
  have hsub : tubeDomain k D.q' ⊆ wide := Set.prod_mono_right (closedBall_subset_closedBall (by norm_num))
  have hwide : MapsTo f wide (annulusBlock k (D.q'-1)) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨ht,hw⟩ := split_bounds hn hy
    obtain ⟨hl,hu'⟩ := abs_le.mp ht
    refine ⟨hx, ⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ 1 - ε * (e y).1
      nlinarith [mul_le_mul_of_nonneg_left hu' hε.le]
    · change 1 - ε * (e y).1 ≤ 2
      nlinarith [mul_le_mul_of_nonneg_left hl hε.le]
    · change ε • (e y).2 ∈ closedBall 0 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith [mul_le_mul_of_nonneg_left hw hε.le]
  have havoid : ∀ p ∈ wide, (N.map (f p), (0 : Fin (d-nr) → ℝ)) ∉ K := by
    rintro ⟨x,y⟩ hp
    apply hclean _ (hwide hp)
    apply mem_cthickening_of_dist_le (f (x,y)) (x,1,0) δ (terminalSection k (D.q'-1)) ⟨hp.1,rfl⟩
    obtain ⟨ht,hw⟩ := split_bounds hn hp.2
    change dist (x,1-ε*(e y).1,ε • (e y).2) (x,1,0) ≤ δ
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_pos hε, dist_zero_right, norm_smul, Real.norm_eq_abs, max_le_iff]
    exact ⟨hδ.le, (by constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht hε.le,
      mul_le_mul_of_nonneg_left hw hε.le])⟩
  have hoff : ∀ p ∈ wide, (N.map (f p), (0 : Fin (d-nr) → ℝ)) ∉ D.Ξ :=
    fun p hp h => havoid p hp (Or.inl h)
  have hmaps := hwide.mono_left hsub
  have hray (x : CubeBd (k+1)) (t : ℝ) (ht : t ∈ Icc 0 2) :
      N.map (f (x, t • (fun _ => (1 : ℝ)))) = A (x,1-ε*t) := by
    have hdiag : t • (fun _ : Fin D.q' => (1 : ℝ)) = fun _ => t := by ext i; simp
    change N.map ((x : Fin (k+1) → ℝ), 1-ε*(e _).1, ε • (e _).2) = _
    rw [hdiag, hr t, smul_zero]
    apply N.center x x.property
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ht.2 hε.le],
      by nlinarith [mul_nonneg hε.le ht.1]⟩
  refine ⟨{
    tube := N.map ∘ f
    ε := ε
    ε_pos := hε
    ε_le := hquarter
    pl := N.pl.comp ((stripMap_pl e he ε).mono (subset_univ _)) hmaps
    inj := N.inj.comp (stripMap_inj e hε).injOn hmaps
    mapsTo := N.mapsTo.comp hmaps
    off := fun p hp => hoff p (hsub hp)
    pl_three := N.pl.comp ((stripMap_pl e he ε).mono (subset_univ _)) hwide
    inj_three := N.inj.comp (stripMap_inj e hε).injOn hwide
    mapsTo_three := N.mapsTo.comp hwide
    off_three := hoff
    ray := hray
    terminal := ?_ },fun p hp h => havoid p hp (Or.inr h)⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨x,y⟩, hp, hv⟩, ⟨⟨x',s⟩, ⟨hx',hs⟩, rfl⟩⟩
    have h0 : ((x',s,0) : AnnulusPoint k (D.q'-1)) ∈ annulusBlock k (D.q'-1) :=
      ⟨hx', ⟨hs.1, hs.2.trans (by norm_num)⟩, by simp⟩
    have heq : f (x,y) = (x',s,0) := N.inj (hmaps hp) h0 (hv.trans (N.center x' hx' s hs).symm)
    have ht : 1-ε*(e y).1 = s := congrArg (fun p : AnnulusPoint k (D.q'-1) => p.2.1) heq
    have h := (abs_le.mp (split_bounds hn hp.2).1).2
    refine ⟨(x',s), ⟨hx', ?_, hs.2⟩, rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left h hε.le]
  · rintro _ ⟨⟨x,s⟩, ⟨hx, hs, hs'⟩, rfl⟩
    let t : ℝ := (1-s)/ε
    have ht : t ∈ Icc 0 2 := ⟨div_nonneg (sub_nonneg.mpr hs') hε.le,
      (div_le_iff₀ hε).2 (by linarith)⟩
    have heq : 1-ε*t = s := by
      have h : t * ε = 1-s := div_mul_cancel₀ _ hε.ne'
      linarith [mul_comm t ε]
    have hy : t • (fun _ : Fin D.q' => (1 : ℝ)) ∈ closedBall 0 2 := by
      apply mem_closedBall_zero_iff.mpr
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2
      intro i
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    refine ⟨⟨(x,t • (fun _ => (1 : ℝ))), ⟨hx,hy⟩, ?_⟩,
      ⟨(x,s), ⟨hx, ⟨by linarith, hs'⟩⟩, rfl⟩⟩
    exact (hray ⟨x,hx⟩ t ht).trans (congrArg (fun t => A (x,t)) heq)

/-- A normal product across the seam yields the marked tube with an open margin. -/
theorem AnnulusNormalChart.nonempty_extendedTube (N : AnnulusNormalChart D A) (hq : 0 < D.q')
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : Nonempty (ExtendedTube D A) := by
  obtain ⟨T,-⟩ := N.exists_extendedTube_avoiding hq hu isClosed_empty (fun _ _ => notMem_empty _)
  exact ⟨T⟩

/-- Choose a tube with a surrounding collar in the same normal chart. -/
def AnnulusNormalChart.toExtendedTube (N : AnnulusNormalChart D A) (hq : 0 < D.q')
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : ExtendedTube D A :=
  (N.nonempty_extendedTube hq hu).some

/-- Choose a parametrized tube obtained by restricting the given normal chart. -/
def AnnulusNormalChart.toParametrizedTube (N : AnnulusNormalChart D A) (hq : 0 < D.q')
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : ParametrizedTube D A :=
  (N.toExtendedTube hq hu).toParametrizedTube

end TopComb.MW.LinearFrame.LML
