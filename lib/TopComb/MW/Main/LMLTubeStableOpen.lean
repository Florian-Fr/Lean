module

public import TopComb.MW.Main.LMLTubeOverlap
public import TopComb.MW.LML.TubeStableSlice

@[expose] public section

/-!
# The global stabilized product is an open chart at the annulus

In moving-sheet coordinates the target has dimension `ni+k+2`. An open
sphere patch, the two interior interval coordinates, and the open transverse
cube have the same total dimension. Invariance of domain gives an actual
chart image around every prescribed, interior-time point.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti Module
local notation "V" => fun n : ℕ => Fin n → ℝ

section Local

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem image_nhds_of_chart_dim {U : Set E} (hU : IsOpen U) {a : E → G} {T : Set F} {N : Set G}
    (b : PLEquiv T N) (ha : ContinuousOn a U) (hi : InjOn a U) (hm : MapsTo a U N)
    (hd : finrank ℝ E = finrank ℝ F) {u : E} (hu : u ∈ U) : a '' U ∈ 𝓝[N] (a u) := by
  obtain ⟨f,g,_,hg,_,hgm,_,hr,hf,_⟩ := UKCollar.exists_maps' b
  let Z := (g ∘ a) '' U
  have openZ : IsOpen Z := hU.image_of_continuousOn_of_injOn (E := E) (F := F)
    (hg.continuousOn.comp ha hm) ((show LeftInvOn f g N from hr).injOn.comp hi hm) hd
  have sub : Z ⊆ T := image_subset_iff.2 (hgm.comp hm)
  have nb := b.image_mem_nhdsWithin (f:=f) (fun x => hf _ x.2) sub (hgm (hm hu))
    (mem_nhdsWithin_of_mem_nhds (openZ.mem_nhds (mem_image_of_mem (g ∘ a) hu)))
  rw [hr _ (hm hu)] at nb
  refine mem_of_superset nb ?_
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨v,hv,(hr _ (hm hv)).symm⟩

end Local

/-- The parameter set of the realized global stable chart. -/
def stableParameter (k ni : ℕ) (r : ℝ) := (continuedBase k ×ˢ normalInterval) ×ˢ (closedBall (0 : V ni) r)

/-- The physical open slice with all stabilizing coordinates. -/
def stableSlice {d ni nr k : ℕ} (D : SurgeryData d ni nr k) (ε : ℝ) :
    Set (((V nr) × (V (d-nr))) × ((V (k+1)) × ℝ)) :=
  ((D.M ∩ ball 0 1) ×ˢ ball 0 ε) ×ˢ univ

theorem stableParameter_poly (k ni : ℕ) (r : ℝ) : IsCompactPolyhedron (stableParameter k ni r) :=
  UKCollar.isCompactPolyhedron_prod (UKCollar.isCompactPolyhedron_prod (continuedBase_poly k)
    (UKCollar.isCompactPolyhedron_Icc _ _)) (isCell_closedBall_zero r).isCompactPolyhedron

/-- Every compact product supplied by stable graph straightening contains an
open physical neighborhood around its center at each interior time. -/
theorem stableProduct_around {d ni nr k : ℕ} (D : SurgeryData d ni nr k) {r ε : ℝ} (hr : 0 < r)
    (hU : ball 0 ε ⊆ D.U) {B : (((V (k+1)) × ℝ) × ℝ) × (V ni) → ((V nr) × (V (d-nr))) × ((V (k+1)) × ℝ)}
    (hB : IsPiecewiseAffineOn B (stableParameter k ni r)) (hi : InjOn B (stableParameter k ni r))
    (hm : MapsTo B (stableParameter k ni r) (stableSlice D ε))
    {x : V (k+1)} (hx : x ∈ CubeBd (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    B '' stableParameter k ni r ∈ 𝓝[stableSlice D ε] (B (((x,t),1/2),0)) := by
  let Y := (D.fi '' Cube ni) ×ˢ (univ : Set ((V (k+1)) × ℝ))
  have sub : stableSlice D ε ⊆ Y := fun z hz => ⟨(D.vert z.1.1 (D.M_sub hz.1.1.1) z.1.2 (hU hz.1.2)).2 hz.1.1.1,mem_univ _⟩
  let e := PLEquiv.ofInjOn (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
  obtain ⟨c,_⟩ := exists_product_map e (PLEquiv.refl (univ : Set ((V (k+1)) × ℝ)))
  obtain ⟨a,ha,hai,ham,ha0⟩ := exists_sphere_patch k x hx
  let Ω := ((interior (crossBall k) ×ˢ Ioo (0:ℝ) 2) ×ˢ Ioo (1/4:ℝ) (3/4)) ×ˢ ball (0:V ni) r
  let v := Prod.map (Prod.map (Prod.map a (id : ℝ → ℝ)) (id : ℝ → ℝ)) (id : V ni → V ni)
  have hv : ContinuousOn v Ω := (((ha.continuousOn.mono interior_subset).prodMap continuousOn_id).prodMap continuousOn_id).prodMap continuousOn_id
  have hvm : MapsTo v Ω (stableParameter k ni r) := fun _ h =>
    ⟨⟨⟨ham (interior_subset h.1.1.1),h.1.1.2.1.le,h.1.1.2.2.le⟩,h.1.2.1.le,h.1.2.2.le⟩,ball_subset_closedBall h.2⟩
  have hvi : InjOn v Ω := by
    rintro ⟨⟨⟨z,s⟩,w⟩,u⟩ hz ⟨⟨⟨z',s'⟩,w'⟩,u'⟩ hz' he
    change (((a z,s),w),u) = (((a z',s'),w'),u') at he
    obtain ⟨h₁,rfl⟩ := Prod.mk.inj he
    obtain ⟨h₂,rfl⟩ := Prod.mk.inj h₁
    obtain ⟨h₃,rfl⟩ := Prod.mk.inj h₂
    obtain rfl := (show z = z' from hai (interior_subset hz.1.1.1) (interior_subset hz'.1.1.1) h₃)
    rfl
  let o := ((((0 : V k),t),(1:ℝ)/2),(0 : V ni))
  have ho : o ∈ Ω := ⟨⟨⟨zero_mem_interior_crossBall _,ht⟩,by norm_num,by norm_num⟩,mem_ball_self hr⟩
  have heq : v o = (((x,t),1/2),0) := by
    change (((a 0,t),1/2),0) = _
    rw [ha0]
  have hn := image_nhds_of_chart_dim (((isOpen_interior.prod isOpen_Ioo).prod isOpen_Ioo).prod isOpen_ball)
    (a := B ∘ v) c (hB.continuousOn.comp hv hvm) (hi.comp hvi hvm) ((hm.mono_right sub).comp hvm)
    (by simp [finrank_prod]; omega) ho
  change (B ∘ v) '' Ω ∈ 𝓝[Y] (B (v o)) at hn
  rw [heq] at hn
  exact nhdsWithin_mono _ sub (mem_of_superset hn (fun _ ⟨z,hz,he⟩ => ⟨v z,hvm hz,he⟩))

/-- A global stabilized annulus chart onto its entire compact image, including
relative openness at every interior-time center of the prescribed annulus. -/
structure ContinuedStableChart {d ni nr k : ℕ} (D : SurgeryData d ni nr k) (J : (V (k+1)) × ℝ → V nr) where
  r : ℝ
  ε : ℝ
  r_pos : 0 < r
  ε_pos : 0 < ε
  window : ball 0 ε ⊆ D.U
  carrier : Set (((V nr) × (V (d-nr))) × ((V (k+1)) × ℝ))
  chart : PLEquiv (stableParameter k ni r) carrier
  maps : carrier ⊆ stableSlice D ε
  center : ∀ z (hz : z ∈ continuedBase k), (chart.toHomeomorph
    ⟨((z,1/2),0),⟨hz,show (1:ℝ)/2 ∈ normalInterval by constructor <;> norm_num⟩,mem_closedBall_self r_pos.le⟩).val = ((J z,0),0)
  around : ∀ x ∈ CubeBd (k+1), ∀ t ∈ Ioo (0:ℝ) 2, carrier ∈ 𝓝[stableSlice D ε] ((J (x,t),0),0)

theorem nonempty_continuedStableChart {d ni nr k : ℕ} (D : SurgeryData d ni nr k) {J : (V (k+1)) × ℝ → V nr}
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1)) : Nonempty (ContinuedStableChart D J) := by
  obtain ⟨r,ε,hr,hε,hU,B,hB,hBi,hBm,sec⟩ := exists_stabilizedContinuationProduct D J hJ hi hm
  let e := PLEquiv.ofInjOn (stableParameter_poly k ni r) hB.isPLOn hBi
  refine ⟨⟨r,ε,hr,hε,hU,_,e,image_subset_iff.2 hBm,sec,fun x hx t ht => ?_⟩⟩
  rw [← sec (x,t) ⟨hx,ht.1.le,ht.2.le⟩]
  exact stableProduct_around D hr hU hB hBi hBm hx ht

end TopComb.MW.LinearFrame.LML
