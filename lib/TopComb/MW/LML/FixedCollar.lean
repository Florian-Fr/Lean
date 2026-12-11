module

public import TopComb.MW.LML.FixedNeighborhood
public import TopComb.MW.LML.TubeInterior

@[expose] public section

/-!
# The outer collar on the fixed-sheet neighborhood

Use the margin of the initial normal product to compare two neighborhood functions
on a compact ribbon. The first measures radius beyond two. The second defines the
chosen fixed-sheet ball. The comparison fixes the whole radius-two ribbon, including
its end. It parametrizes the trace out to radius two plus the selected positive level.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML
open Set Metric TauCeti Filter Topology

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

private def ParametrizesLevel (T : ExtendedTube D A) (f : (Fin nr → ℝ) → ℝ) (s : ℝ) : Prop :=
  ∃ g : (Fin (k+1) → ℝ) × (Fin D.q' → ℝ) → Fin nr → ℝ,
    IsPiecewiseAffineOn g (ribbonDomain k D.q' (2+s)) ∧ InjOn g (ribbonDomain k D.q' (2+s)) ∧
    EqOn g T.tube (tubeDomain k D.q') ∧
    g '' ribbonDomain k D.q' (2+s) = {x ∈ D.M | f x ≤ s} ∧
    ∀ z ∈ ribbonDomain k D.q' (2+s), f (g z) = s ↔ ‖z.2‖ = 2+s

private theorem eventually_parametrizesLevel (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    {f : (Fin nr → ℝ) → ℝ} (hf : IsNbhdFn D.M (T.tube '' tubeDomain k D.q') f) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ParametrizesLevel T f s := by
  let X := ribbonDomain k D.q' 3
  let K := tubeDomain k D.q'
  let φ : (Fin (k+1) → ℝ) × (Fin D.q' → ℝ) → ℝ := fun z => max 0 (‖z.2‖-2)
  have hX : IsCompactPolyhedron X := UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 3).isCompactPolyhedron
  have hK : IsCompactPolyhedron K := UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 2).isCompactPolyhedron
  have hKX : K ⊆ X := prod_mono_right (closedBall_subset_closedBall (by norm_num))
  have hφ : TauCeti.IsPLOn φ X := by
    have hy := (isPLOn_norm univ).comp
      (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin (k+1) → ℝ) (Fin D.q' → ℝ)).toContinuousAffineMap X)
      (mapsTo_univ _ _)
    exact (isPLOn_max ((isPiecewiseAffineOn_const 0 X).isPLOn) (isPLOn_add hy ((isPiecewiseAffineOn_const (-2) X).isPLOn))).congr
      (fun z _ => by simp [φ,sub_eq_add_neg])
  have hXM : MapsTo T.tube X D.M := fun _ hp => (T.mapsTo_three hp).1
  have hφzero (p) (hp : p ∈ X) : φ p = 0 ↔ p ∈ K := by
    change max 0 (‖p.2‖-2) = 0 ↔ p.1 ∈ CubeBd (k+1) ∧ p.2 ∈ closedBall 0 2
    rw [max_eq_left_iff, mem_closedBall_zero_iff]
    exact ⟨fun h => ⟨hp.1,by linarith⟩,fun h => sub_nonpos.2 h.2⟩
  have hfzero (p) (hp : p ∈ X) : (f ∘ T.tube) p = 0 ↔ p ∈ K := by
    rw [Function.comp_apply, hf.2.2 _ (hXM hp)]
    exact ⟨fun ⟨q,hq,he⟩ => T.inj_three (hKX hq) hp he ▸ hq, fun h => mem_image_of_mem _ h⟩
  have hc := eventually_exists_sublevel_equiv_fix_agree hX hφ (hf.1.comp T.pl_three.isPLOn hXM)
    (fun _ _ => le_max_left _ _) (fun p hp => hf.2.1 _ (hXM hp))
    (fun p hp => (hφzero p hp).trans (hfzero p hp).symm)
    (V := fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim) hK hKX
    (fun p hp => ((hφzero p (hKX hp)).2 hp).trans ((hfzero p (hKX hp)).2 hp).symm)
  let O := (closure (D.M \ (T.tube '' X)))ᶜ
  have ho : IsOpen O := isClosed_closure.isOpen_compl
  have hzeroO : ∀ p ∈ D.M, f p = 0 → p ∈ O := by
    intro p hp hzero hcl
    obtain ⟨⟨x,v⟩, ⟨hx,hv⟩, rfl⟩ := (hf.2.2 _ hp).1 hzero
    have hv' : v ∈ ball 0 3 := mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hv) (by norm_num))
    obtain ⟨V,hV,hpV,hwithin⟩ := mem_nhdsWithin.1 (T.mem_nhdsWithin hm hx hv')
    obtain ⟨z,hzV,hz⟩ := mem_closure_iff.1 hcl V hV hpV
    exact hz.2 (hwithin ⟨hzV,hz.1⟩)
  have hsmall := eventually_sublevel_subset D.M_mfd.1.isCompact hf.1.continuousOn hf.2.1 ho hzeroO
  filter_upwards [hc,hsmall,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hcs hsO hs
  obtain ⟨G,I,hG,-,hGX,hIX,hIG,hGI,hlev,-,hfix⟩ := hcs
  let Xs := ribbonDomain k D.q' (2+s)
  have hsX : Xs ⊆ X := prod_mono_right (closedBall_subset_closedBall (by linarith [hs.2]))
  have hxs (p) (hp : p ∈ X) : p ∈ Xs ↔ φ p ≤ s := by
    change p.1 ∈ CubeBd (k+1) ∧ p.2 ∈ closedBall 0 (2+s) ↔ max 0 (‖p.2‖-2) ≤ s
    rw [mem_closedBall_zero_iff,max_le_iff]
    simp only [show p.1 ∈ CubeBd (k+1) from hp.1,hs.1.le,true_and]
    constructor <;> intro h <;> linarith
  refine ⟨T.tube ∘ G, (T.pl_three.isPLOn.comp hG hGX |>.mono hsX).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)), ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    exact hIG.injOn (hsX hx) (hsX hy) (T.inj_three (hGX (hsX hx)) (hGX (hsX hy)) he)
  · intro p hp
    rw [Function.comp_apply,(hfix p hp).1]
  · ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hXM (hGX (hsX hp)), (hlev p (hsX hp)).1.mp ((hxs p (hsX hp)).mp hp)⟩
    · intro hz
      have hzW : z ∈ T.tube '' X := by
        by_contra h
        exact hsO hz (subset_closure ⟨hz.1,h⟩)
      obtain ⟨p,hp,rfl⟩ := hzW
      have h' := hGI hp
      refine ⟨I p,(hxs _ (hIX hp)).2 ((hlev _ (hIX hp)).1.mpr ?_), by simp [h']⟩
      simpa only [Function.comp_apply, h'] using hz.2
  · intro z hz
    have hle := (hxs z (hsX hz)).1 hz
    have hlev' := hlev z (hsX hz)
    change f (T.tube (G z)) = s ↔ ‖z.2‖ = 2+s
    have ht : f (T.tube (G z)) ≤ s := hlev'.1.mp hle
    rw [show f (T.tube (G z)) = s ↔ ¬ f (T.tube (G z)) < s from ⟨fun h => h.not_lt, fun h => le_antisymm ht (not_lt.1 h)⟩]
    change (¬ (f ∘ T.tube) (G z) < s) ↔ _
    rw [← hlev'.2]
    change (¬ max 0 (‖z.2‖-2) < s) ↔ _
    rw [max_lt_iff]
    simp only [hs.1,true_and,not_lt]
    have hn := mem_closedBall_zero_iff.1 hz.2
    constructor <;> intro h <;> linarith

/-- Collaring the tube on a specified spine can retain any condition satisfied by
all its small ambient sublevels. -/
theorem FixedSpine.exists_collaredTube_with (T : ExtendedTube D A) (S : FixedSpine T.toParametrizedTube)
    (hm : 2*k+3 ≤ ni+nr-d) (P : Set (Fin nr → ℝ) → Prop)
    (hP : ∀ f, IsNbhdFn (Cube nr) S.carrier f →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), P {x ∈ Cube nr | f x ≤ ε}) :
    ∃ C : CollaredTube T.toParametrizedTube, P C.ballSet := by
  obtain ⟨N,⟨g,hpl,hi,ha,himg,hrim⟩,hextra⟩ := S.exists_sublevel_with _
    (fun f e => ParametrizesLevel T f e ∧ P {x ∈ Cube nr | f x ≤ e})
    (fun f hf hfM => (eventually_parametrizesLevel T hm hfM).and (hP f hf))
  have htr : N.ballSet ∩ D.M = {x ∈ D.M | N.fn x ≤ N.level} := by
    ext x
    rw [N.eq_sublevel]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨D.M_sub h.1,h.2⟩,h.1⟩⟩
  have hm' : MapsTo g (ribbonDomain k D.q' (2+N.level)) N.ballSet := by
    intro p hp
    have hg := himg ▸ mem_image_of_mem g hp
    exact (htr.symm ▸ hg).1
  exact ⟨⟨2+N.level, by linarith [N.level_pos], N.ballSet, N.isBall, N.inside, N.off, g,
    ⟨hpl,hi,hm', fun p hp => (N.boundary _ (hm' hp)).trans (hrim p hp)⟩, ha, htr.trans himg.symm⟩,N.eq_sublevel.symm ▸ hextra⟩

/-- The fixed-sheet regular neighborhood with its proper enlarged ribbon and
the original parametrization. -/
theorem ExtendedTube.exists_collaredTube (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : Nonempty (CollaredTube T.toParametrizedTube) := by
  obtain ⟨S⟩ := exists_fixedSpine T.toParametrizedTube hm hend
  obtain ⟨C,_⟩ := S.exists_collaredTube_with T hm (fun _ => True) (fun _ _ => Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨C⟩

end TopComb.MW.LinearFrame.LML
