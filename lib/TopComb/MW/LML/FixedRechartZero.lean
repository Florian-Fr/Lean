module

public import TopComb.MW.LML.BlockZeroCenters
public import TopComb.MW.LML.FixedRechartModel
public import TopComb.MW.LML.FixedSheet
public import TopComb.MW.Main.LMLAssembly

@[expose] public section

/-!
# Recharting the fixed-sheet ball for a zero-dimensional core

Any new parametrization of the same two meridians fixes both centers because
its marked rays end at the prescribed annulus. Compare the old and new
parametrizations on the normalized fibers and extend the resulting two
disk automorphisms over the fixed model box with a spare normal coordinate.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}
variable {A : V 1 × ℝ → V nr}

private theorem normalized_tube (T : ParametrizedTube D A) :
    ∃ e : PLEquiv (diskRim 0 D.q') (T.tube '' tubeDomain 0 D.q'), ∀ u : diskRim 0 D.q',
      (e.toHomeomorph u : V nr) = T.tube (u.val.1,(2:ℝ) • u.val.2) := by
  have hP : IsCompactPolyhedron (tubeDomain 0 D.q') :=
    UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere 1) (isCell_closedBall_zero 2).isCompactPolyhedron
  exact ⟨(rimDilation 0 D.q').trans (PLEquiv.ofInjOn hP T.pl.isPLOn T.inj),fun _ => rfl⟩

/-- Comparing the two marked fibers gives independent unit-disk maps at the
two poles, with the exact values at radius two. -/
theorem exists_tube_endMaps (T T' : ParametrizedTube D A)
    (hi : T'.tube '' tubeDomain 0 D.q' = T.tube '' tubeDomain 0 D.q') :
    ∃ f : Bool → PLEquiv (Cube D.q') (Cube D.q'), ∀ b (y : Cube D.q'),
      T.tube (ZeroSphere.pole b,(2:ℝ) • ((f b).toHomeomorph y).val) =
        T'.tube (ZeroSphere.pole b,(2:ℝ) • y.val) := by
  obtain ⟨r,hr⟩ := normalized_tube T
  obtain ⟨s',hs'⟩ := normalized_tube T'
  let s := s'.cast rfl hi
  have hs (u : diskRim 0 D.q') : (s.toHomeomorph u : V nr) = T'.tube (u.val.1,(2:ℝ) • u.val.2) :=
    (PLEquiv.cast_apply _ _ _ _).trans (hs' u)
  let e := s.trans r.symm
  have hcomp (u) : r.toHomeomorph (e.toHomeomorph u) = s.toHomeomorph u := r.toHomeomorph.apply_symm_apply _
  have h0 (U : ParametrizedTube D A) (x : CubeBd 1) : U.tube (x.val,0) = A (x.val,1) := by
    simpa using U.ray x 0 (by norm_num)
  have hz (x : CubeBd 1) : e.toHomeomorph (zeroOfRim x D.q') = zeroOfRim x D.q' := by
    apply r.toHomeomorph.injective
    apply Subtype.ext
    rw [hcomp,hs,hr]
    change T'.tube (x.val,(2:ℝ) • (0:V D.q')) = T.tube (x.val,(2:ℝ) • (0:V D.q'))
    rw [smul_zero,h0 T' x,h0 T x]
  let δ : BlockRim 0 D.q' := ⟨e,isBlockRim_of_zero e hz⟩
  let f (b : Bool) := δ.endMap ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
  refine ⟨f,fun b y => ?_⟩
  let x : CubeBd 1 := ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
  let u : diskRim 0 D.q' := ⟨(x,y),x.2,y.2⟩
  let w := (f b).toHomeomorph y
  let t : diskRim 0 D.q' := ⟨(x,w),x.2,w.2⟩
  have he : e.toHomeomorph u = t := Subtype.ext (δ.endMap_apply x y)
  exact (hr t).symm.trans (((congrArg (fun v => (r.toHomeomorph v : V nr)) he).symm.trans
    (congrArg Subtype.val (hcomp u))).trans (hs u))

/-- Every fixed-sheet chart of the two marked disks admits all prescribed
reparametrizations onto its original image. -/
theorem FixedChart.canRechart_zero {T : ParametrizedTube D A} (Q : FixedChart T) : Q.CanRechart := by
  intro T' himage _
  obtain ⟨f,hf⟩ := exists_tube_endMaps T T' himage
  have hβ : 0 < D.β := by
    have := D.whitney_i
    change 0 < d-ni-1
    omega
  obtain ⟨E,hE⟩ := exists_fixedBox_endMaps hβ f
  obtain ⟨g,hg,hge⟩ := E.exists_isPLOn_toFun
  let B := qBox 0 D.q' D.β
  have hB : IsCompactPolyhedron B := by
    have hbox : B = ribbonBox 0 D.q' D.β 2 := by
      ext p
      simp [B,qBox,ribbonBox]
    rw [hbox]
    exact (isCell_ribbonBox 0 D.q' D.β 2).isCompactPolyhedron
  have hmap : MapsTo g B B := fun v hv => (hge ⟨v,hv⟩).symm ▸ (E.toHomeomorph ⟨v,hv⟩).2
  have hinj : InjOn g B := by
    intro v hv w hw heq
    rw [hge ⟨v,hv⟩,hge ⟨w,hw⟩] at heq
    exact congrArg Subtype.val (E.toHomeomorph.injective (Subtype.ext heq))
  have heq : g '' B = B := by
    refine Subset.antisymm (image_subset_iff.2 hmap) ?_
    intro v hv
    let x := E.toHomeomorph.symm ⟨v,hv⟩
    exact ⟨x,x.2,(hge x).trans (congrArg Subtype.val (E.toHomeomorph.apply_symm_apply ⟨v,hv⟩))⟩
  have him : (Q.map ∘ g) '' B = Q.map '' B := by rw [Set.image_comp,heq]
  refine ⟨{ map := Q.map ∘ g
            pl := (Q.pl.isPLOn.comp hg hmap).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hB.isCompact
            inj := Q.inj.comp hinj hmap
            mapsTo := Q.mapsTo.comp hmap
            off := fun _ hx => Q.off _ (hmap hx)
            ribbon := ?_
            trace_eq := him ▸ himage.symm ▸ Q.trace_eq },him⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨b,rfl⟩ : ∃ b, ZeroSphere.pole b = x := ⟨_,ZeroSphere.pole_side hx⟩
  have hy1 : (1/2:ℝ) • y ∈ Cube D.q' := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [mem_closedBall_zero_iff.1 hy]
  let w : Cube D.q' := ⟨_,hy1⟩
  have hwy : (2:ℝ) • w.val = y := by change (2:ℝ) • (1/2:ℝ) • y = y; rw [smul_smul]; norm_num
  have hwy' : (ZeroSphere.pole b,(2:ℝ) • w.val,(0:V D.β)) ∈ B := by
    rw [hwy]
    exact ⟨(mem_sphere_zero_iff_norm.1 hx).le.trans (by norm_num),mem_closedBall_zero_iff.1 hy,by simp⟩
  have hfib : (ZeroSphere.pole b,(2:ℝ) • ((f b).toHomeomorph w).val) ∈ tubeDomain 0 D.q' := by
    refine ⟨hx,mem_closedBall_zero_iff.2 ?_⟩
    rw [norm_smul,Real.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 ((f b).toHomeomorph w).2]
  change Q.map (g (ZeroSphere.pole b,y,0)) = T'.tube (ZeroSphere.pole b,y)
  rw [← hwy,hge ⟨_,hwy'⟩]
  change Q.map (E.toHomeomorph ⟨_,hwy'⟩).val = _
  rw [hE b w hwy']
  exact (Q.ribbon _ hfib).trans (hf b w)

end TopComb.MW.LinearFrame.LML
