module

public import TopComb.MW.Main.LMLTubeAngularOverlap
public import TopComb.MW.LML.TubeWallCoordinates

@[expose] public section

/-! # The compact two-sided germ induced on the actual angular wall -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeWall

open Set Metric Filter Topology TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k p : ℕ => V k × V (p+1)
local notation "P" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p : ℕ} {t : ℝ} {S T : Set (P k p)}

/-- The common wall has standard angular, transverse and longitudinal coordinates.
Both sides of the wall equivalence contain a single positive uniform disk. -/
structure Germ (t : ℝ) (g : PLEquiv S T) where
  source : Set (W k p)
  target : Set (W k p)
  source_poly : IsCompactPolyhedron source
  target_poly : IsCompactPolyhedron target
  source_sub : source ⊆ window k p
  target_sub : target ⊆ window k p
  margin : ∃ σ : ℝ, 0<σ ∧ CubeBd k ×ˢ closedBall (0 : V (p+1)) σ ⊆ source ∩ target
  map : PLEquiv source target
  in_source : MapsTo (embed t) source S
  realizes : ∀ z : source, embed t (map.toHomeomorph z).val = (g.toHomeomorph ⟨embed t z.val,in_source z.2⟩).val
  source_axis : ∀ z : source, Fin.init z.val.2=0 → (map.toHomeomorph z).val = z.val
  target_axis : ∀ z : target, Fin.init z.val.2=0 → (map.toHomeomorph.symm z).val = z.val

private def domain (t : ℝ) (S : Set (P k p)) (u : P k p → P k p) : Set (W k p) :=
  window k p ∩ embed t ⁻¹' (S ∩ u ⁻¹' level k p t)

private theorem domain_poly (ht : t ∈ Ioo (-1) 1) (hs : IsCompactPolyhedron S)
    {u : P k p → P k p} (up : TauCeti.IsPLOn u S) : IsCompactPolyhedron (domain t S u) :=
  (window_poly k p).inter_preimage (embed_pl t _) (hs.inter_preimage up (level_poly ht))

private theorem domain_maps (ht : t ∈ Ioo (-1) 1) {u v : P k p → P k p}
    (um : MapsTo u S T) (vu : ∀ z ∈ S,v (u z)=z) :
    MapsTo (project ∘ u ∘ embed t) (domain t S u) (domain t T v) := by
  intro z hz
  obtain ⟨hw,hs,hl⟩ := hz
  change project (u (embed t z)) ∈ window k p ∧ embed t (project (u (embed t z))) ∈ T ∩ v ⁻¹' level k p t
  rw [embed_project hl.2]
  refine ⟨project_mem ht hl,um hs,?_⟩
  change v (u (embed t z)) ∈ level k p t
  rw [vu _ hs]
  exact (embed_mem ht).2 hw

private theorem domain_near (ht : t ∈ Ioo (-1) 1) {x : V k}
    {u : P k p → P k p} (um : MapsTo u S (continuedBase k ×ˢ Cube p))
    (sn : S ∈ 𝓝[continuedBase k ×ˢ Cube p] (embed t (x,0)))
    (angular : ∀ᶠ y in 𝓝[S] (embed t (x,0)), angularHeight k y.1.1 = t → angularHeight k (u y).1.1 = t) :
    domain t S u ∈ 𝓝[window k p] (x,0) := by
  have incl : MapsTo (embed (k:=k) (p:=p) t) (window k p) (continuedBase k ×ˢ Cube p) :=
    fun _ hz => ((embed_mem ht).2 hz).1
  have em : Tendsto (embed (k:=k) (p:=p) t) (𝓝[window k p] (x,0)) (𝓝[continuedBase k ×ˢ Cube p] (embed t (x,0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(embed_continuous t).continuousWithinAt,mem_of_superset self_mem_nhdsWithin incl⟩
  have ems := em.mono_right (nhdsWithin_le_of_mem sn)
  filter_upwards [self_mem_nhdsWithin,em sn,ems angular] with z hw hs ha
  exact ⟨hw,hs,um hs,ha ((embed_mem ht).2 hw).2⟩

/-- Restrict a signed physical transition without changing it. Its compact domains
are cut simultaneously by the wall in source and target. Local wall agreement in
both directions supplies a uniform neighborhood of the entire equator. -/
theorem exists_germ (ht : t ∈ Ioo (-1) 1) (hs : IsCompactPolyhedron S) (hT : IsCompactPolyhedron T)
    (src : S ⊆ continuedBase k ×ˢ Cube p) (dst : T ⊆ continuedBase k ×ˢ Cube p)
    (g : PLEquiv S T) (fix : ∀ z : S, z.val.2=0 → (g.toHomeomorph z).val=z.val)
    (zeros : ∀ y : T, y.val.2=0 → y.val∈S)
    (around : ∀ x ∈ CubeBd k, S ∩ T ∈ 𝓝[continuedBase k ×ˢ Cube p] ((Fin.snoc x t,1),0))
    (sign : ∀ z : S, z.val.2=0 → ∀ᶠ y : S in 𝓝 z,
      (angularHeight k y.val.1.1 ≤ t ↔ angularHeight k (g.toHomeomorph y).val.1.1 ≤ t) ∧
      (angularHeight k y.val.1.1 < t ↔ angularHeight k (g.toHomeomorph y).val.1.1 < t)) : Nonempty (Germ t g) := by
  obtain ⟨u,v,up,vp,um,vm,vu,uv,ue,ve⟩ := UKCollar.exists_maps' g
  let D := domain t S u
  let E := domain t T v
  let F := project ∘ u ∘ embed t
  let I := project ∘ v ∘ embed t
  have dm : MapsTo (embed t) D S := fun _ hz => hz.2.1
  have em : MapsTo (embed t) E T := fun _ hz => hz.2.1
  have fp : TauCeti.IsPLOn F D := (project_pl univ).comp (up.comp (embed_pl t _) dm) (mapsTo_univ _ _)
  have ip : TauCeti.IsPLOn I E := (project_pl univ).comp (vp.comp (embed_pl t _) em) (mapsTo_univ _ _)
  have left (z : W k p) (hz : z∈D) : I (F z)=z := by
    change project (v (embed t (project (u (embed t z)))))=z
    rw [embed_project hz.2.2.2,vu _ (dm hz),project_embed]
  have right (z : W k p) (hz : z∈E) : F (I z)=z := by
    change project (u (embed t (project (v (embed t z)))))=z
    rw [embed_project hz.2.2.2,uv _ (em hz),project_embed]
  let f : PLEquiv D E := PLEquiv.ofInverse F I fp ip (domain_maps ht um vu) (domain_maps ht vm uv) left right
  have invfix (z : T) (h : z.val.2=0) : (g.toHomeomorph.symm z).val=z.val := by
    let w : S := ⟨z.val,zeros z h⟩
    have eq : g.toHomeomorph w=z := Subtype.ext (fix w h)
    exact congrArg Subtype.val (g.toHomeomorph.symm_apply_eq.2 eq.symm)
  have eqWall (z : S) (hz : z.val.2=0) : ∀ᶠ y : S in 𝓝 z,
      angularHeight k y.val.1.1=t ↔ angularHeight k (g.toHomeomorph y).val.1.1=t := by
    filter_upwards [sign z hz] with y h
    grind
  have near (x : V k) (hx : x∈CubeBd k) : D ∩ E ∈ 𝓝[window k p] (x,0) := by
    let c : P k p := embed t (x,0)
    have ca : S ∩ T ∈ 𝓝[continuedBase k ×ˢ Cube p] c := by
      change S ∩ T ∈ 𝓝[continuedBase k ×ˢ Cube p] (embed t (x,0))
      rw [embed_zero]
      exact around x hx
    have wc : (x,(0:V (p+1))) ∈ window k p := ⟨hx,mem_closedBall_self zero_le_one⟩
    have hc := mem_of_mem_nhdsWithin ((embed_mem ht).2 wc).1 ca
    let a : S := ⟨c,hc.1⟩
    let b : T := ⟨c,hc.2⟩
    have cz : c.2=0 := rfl
    have ab : g.toHomeomorph a=b := Subtype.ext (fix a cz)
    have fw : ∀ᶠ z in 𝓝[S] c, angularHeight k z.1.1=t → angularHeight k (u z).1.1=t := by
      apply (eventually_nhds_subtype_iff S a _).1
      filter_upwards [eqWall a cz] with z h
      rw [ue _ z.2]
      exact h.1
    have bw : ∀ᶠ z in 𝓝[T] c, angularHeight k z.1.1=t → angularHeight k (v z).1.1=t := by
      apply (eventually_nhds_subtype_iff T b _).1
      have h := g.toHomeomorph.symm.continuous.continuousAt (x:=b)
      have z := eqWall a cz
      rw [← (show g.toHomeomorph.symm b = a from g.toHomeomorph.symm_apply_eq.2 ab.symm)] at z
      filter_upwards [h.eventually z] with y hy
      rw [ve _ y.2]
      rw [Homeomorph.apply_symm_apply] at hy
      exact hy.2
    exact inter_mem (domain_near ht (fun _ hz => dst (um hz)) (mem_of_superset ca inter_subset_left) fw)
      (domain_near ht (fun _ hz => src (vm hz)) (mem_of_superset ca inter_subset_right) bw)
  obtain ⟨δ,hδ,hnear⟩ := exists_relative_margin (S:=window k p) (H:=CubeBd k ×ˢ ({0}:Set (V (p+1))))
    ((isCompact_sphere _ _).prod isCompact_singleton) (fun ⟨x,y⟩ ⟨hx,hy⟩ => (mem_singleton_iff.1 hy).symm ▸ near x hx)
  let σ := min δ 1
  refine ⟨⟨D,E,domain_poly ht hs up,domain_poly ht hT vp,inter_subset_left,inter_subset_left,
    ⟨σ,lt_min hδ zero_lt_one,?_⟩,f,dm,fun z => ?_,fun z hz => ?_,fun z hz => ?_⟩⟩
  · intro z hz
    apply hnear
    refine ⟨mem_cthickening_of_dist_le _ (z.1,0) _ _ ⟨hz.1,rfl⟩ ?_,hz.1,closedBall_subset_closedBall (min_le_right δ 1) hz.2⟩
    rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)]
    exact (mem_closedBall_zero_iff.1 hz.2).trans (min_le_left _ _)
  · change embed t (project (u (embed t z.val))) = _
    exact (embed_project z.2.2.2.2).trans (ue _ (dm z.2))
  · change project (u (embed t z.val)) = z.val
    exact (congrArg project ((ue _ (dm z.2)).trans (fix ⟨_,dm z.2⟩ hz))).trans (project_embed _ _)
  · change project (v (embed t z.val)) = z.val
    exact (congrArg project ((ve _ (em z.2)).trans (invfix ⟨_,em z.2⟩ hz))).trans (project_embed _ _)

end TopComb.MW.LinearFrame.LML.TubeWall
