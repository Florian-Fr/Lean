module

public import TopComb.MW.Main.LMLSphereGermExtension

@[expose] public section

/-!
# Extending a hemisphere gauge on the actual cubical parameter belt

Near the central equator the boundary of a product cube is exactly the
sphere of angular parameters, times the open time interval and normal cube.
Thus a pair germ defined across a whole angular disk extends to a single
ambient sphere map fixing all time values on the central sphere.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology Filter TauCeti Module
local notation "V" => fun n : ℕ => Fin n → ℝ

abbrev BeltParam (k s : ℕ) := ((V (k+1)) × ℝ) × V s

def beltSphere (k s : ℕ) : Set (BeltParam k s) := sphere 0 1

def beltCenter (k s : ℕ) : Set (BeltParam k s) := (sphere (0 : (V (k+1)) × ℝ) 1) ×ˢ {0}

def beltAngles (k s : ℕ) : Set (BeltParam k s) := (CubeBd (k+1) ×ˢ univ) ×ˢ univ

def beltFootprint {k : ℕ} (H : Set (V (k+1))) (s : ℕ) : Set (BeltParam k s) :=
  (H ×ˢ ({0}:Set ℝ)) ×ˢ {0}

def beltWindow (k s : ℕ) : Set (BeltParam k s) := {u | |u.1.2| < 1 ∧ ‖u.2‖ < 1}

private theorem ball_prod_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] :
    closedBall (0 : E × F) 1 = closedBall 0 1 ×ˢ closedBall 0 1 := by
  ext p
  simp only [mem_closedBall_zero_iff,Prod.norm_def,mem_prod,max_le_iff]

private theorem ball_cell_dimension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsConvexCell (closedBall (0:E) 1)) : IsPLBallE (finrank ℝ E) (closedBall (0:E) 1) := by
  have hint : (0:E) ∈ interior (closedBall 0 1) := by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos
  have span := h.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hint⟩
  have hb := isPLBall_of_isCell h ⟨_,interior_subset hint⟩
  rwa [← direction_affineSpan,span,AffineSubspace.direction_top,finrank_top] at hb

private theorem angleBallCell (k : ℕ) : IsConvexCell (closedBall (0 : V (k+1) × ℝ) 1) := by
  rw [ball_prod_eq,Real.closedBall_eq_Icc]
  exact UKCollar.isCell_prod (isCell_closedBall _) ⟨isConvexPolyhedron_Icc_real _ _,isCompact_Icc⟩

private theorem sphere_of_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (h : IsConvexCell (closedBall (0:E) 1)) (hd : finrank ℝ E = n+1) : IsPLSphere n (sphere (0:E) 1) := by
  have hb : IsPLBallE (n+1) (closedBall (0:E) 1) := hd ▸ ball_cell_dimension h
  have hs := hb.isPLSphere_plBoundary
  rwa [plBoundary_eq_frontier_of_finrank hd hb isClosed_closedBall,frontier_closedBall _ one_ne_zero] at hs

theorem beltSphere_isPLSphere (k s : ℕ) : IsPLSphere (k+1+s) (beltSphere k s) := by
  apply sphere_of_cell
  · rw [ball_prod_eq]
    exact UKCollar.isCell_prod (angleBallCell k) (isCell_closedBall _)
  · simp [BeltParam,finrank_prod]
    omega

theorem beltCenter_isPLSphere (k s : ℕ) : IsPLSphere (k+1) (beltCenter k s) := by
  have h := sphere_of_cell (n:=k+1) (angleBallCell k) (by simp [finrank_prod])
  let f (v : V (k+1) × ℝ) := (v,(0 : V s))
  have hf : TauCeti.IsPLOn f (sphere 0 1) := (isPLOn_id _).prodMk (isPiecewiseAffineOn_vconst 0 _).isPLOn
  have him : f '' sphere 0 1 = beltCenter k s := by ext ⟨x,y⟩; exact ⟨fun ⟨u,hu,e⟩ => e ▸ ⟨hu,rfl⟩,fun ⟨a,b⟩ => ⟨x,a,Prod.ext rfl b.symm⟩⟩
  exact h.of_plEquiv (PLEquiv.ofInjOn' h.isPLManifold.1 hf (fun _ _ _ _ e => congrArg Prod.fst e) him)

theorem beltCenter_subset (k s : ℕ) : beltCenter k s ⊆ beltSphere k s := by
  rintro ⟨z,w⟩ ⟨hz,rfl : w=0⟩
  simpa [beltSphere,mem_sphere_zero_iff_norm,Prod.norm_def] using hz

private theorem max_unit {a b : ℝ} (h : b < 1) : max a b = 1 ↔ a = 1 := by
  constructor
  · intro e
    have h' : a ≤ 1 := (le_max_left _ _).trans e.le
    exact h'.eq_of_not_lt (fun ha => e.not_lt (max_lt ha h))
  · rintro rfl
    exact max_eq_left h.le

theorem beltSphere_iff {k s : ℕ} {u : BeltParam k s} (hu : u ∈ beltWindow k s) :
    u ∈ beltSphere k s ↔ u ∈ beltAngles k s := by
  simp only [beltSphere,beltAngles,mem_prod,CubeBd,mem_sphere_zero_iff_norm,Prod.norm_def,Real.norm_eq_abs,mem_univ,and_true]
  exact (max_unit hu.2).trans (max_unit hu.1)

private theorem beltCenter_iff {k s : ℕ} {u : BeltParam k s} (ha : u ∈ beltAngles k s) (hw : u ∈ beltWindow k s) :
    u ∈ beltCenter k s ↔ u.2 = 0 := by
  have h : ‖u.1.1‖=1 := mem_sphere_zero_iff_norm.1 ha.1.1
  exact ⟨fun x => x.2,fun e => ⟨mem_sphere_zero_iff_norm.2 (by rw [Prod.norm_def,Real.norm_eq_abs]; exact (max_unit hw.1).2 h),e⟩⟩

private theorem beltFootprint_ball {k s b : ℕ} {H : Set (V (k+1))} (hH : IsPLBallE b H) :
    IsPLBallE b (beltFootprint H s) := by
  let f (x : V (k+1)) := ((x,(0:ℝ)),(0 : V s))
  have hp : TauCeti.IsPLOn f H := ((isPLOn_id _).prodMk (isPiecewiseAffineOn_vconst 0 _).isPLOn).prodMk (isPiecewiseAffineOn_vconst 0 _).isPLOn
  have him : f '' H = beltFootprint H s := by
    ext ⟨⟨x,t⟩,w⟩
    exact ⟨fun ⟨u,hu,e⟩ => e ▸ ⟨⟨hu,rfl⟩,rfl⟩,fun ⟨⟨hx,ht⟩,hw⟩ => ⟨x,hx,Prod.ext (Prod.ext rfl ht.symm) hw.symm⟩⟩
  exact hH.of_plEquiv (PLEquiv.ofInjOn' hH.isCompactPolyhedron' hp (fun _ _ _ _ e => congrArg (fun z : BeltParam k s => z.1.1) e) him)

theorem beltWindow_open (k s : ℕ) : IsOpen (beltWindow k s) :=
  (isOpen_lt (continuous_snd.comp continuous_fst).abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- A transition over a whole angular ball can be realized by a single sphere
homeomorphism. The two maps agree on an entire angular, time and normal
neighborhood of the ball, and all central time parameters stay fixed. -/
theorem exists_global_belt_gauge {k s : ℕ} (hs : 3 ≤ s) {H : Set (V (k+1))}
    (hh : IsPLBallE k H) (angles : H ⊆ CubeBd (k+1)) {U W : Set (BeltParam k s)}
    (e : PLEquiv U W) (ua : U ⊆ beltAngles k s) (wa : W ⊆ beltAngles k s)
    (hn : ∀ x ∈ H, U ∈ 𝓝[beltAngles k s] ((x,0),0))
    (zmap : ∀ u : U, (e.toHomeomorph u).val.2 = 0 ↔ u.val.2 = 0)
    (fix : ∀ u : U, u.val.2 = 0 → (e.toHomeomorph u).val = u.val) :
    ∃ F : PLEquiv (beltSphere k s) (beltSphere k s),
      (∀ x : beltCenter k s, (F.toHomeomorph ⟨x.val,beltCenter_subset k s x.2⟩).val = x.val) ∧
      ∃ K ⊆ U, ∃ ks : K ⊆ beltSphere k s, (∀ x ∈ H, K ∈ 𝓝[beltAngles k s] ((x,0),0)) ∧
        ∀ u : U, ∀ hu : u.val ∈ K, (F.toHomeomorph ⟨u.val,ks hu⟩).val = (e.toHomeomorph u).val := by
  let O := beltWindow k s
  obtain ⟨a,_,ha,_,ae,_⟩ := e.exists_maps
  let U' := (U ∩ O) ∩ a ⁻¹' O
  let W' := {y | ∃ u : U, u.val ∈ U' ∧ y = (e.toHomeomorph u).val}
  have sub : U' ⊆ U := inter_subset_left.trans inter_subset_left
  let f := e.restrictPair sub (e.image_subset U') (e.mapsPair_image U')
  have us : U' ⊆ beltSphere k s := fun _ h => (beltSphere_iff h.1.2).2 (ua h.1.1)
  have ws : W' ⊆ beltSphere k s := by
    rintro _ ⟨u,hu,rfl⟩
    exact (beltSphere_iff (ae u ▸ hu.2)).2 (wa (e.toHomeomorph u).2)
  have centers (x : V (k+1)) (hx : x ∈ H) : ((x,(0:ℝ)),(0:V s)) ∈ beltCenter k s :=
    (beltCenter_iff ⟨⟨angles hx,mem_univ _⟩,mem_univ _⟩ (by simp [beltWindow])).2 rfl
  have near (x) (hx : x ∈ H) : U' ∈ 𝓝[beltSphere k s] ((x,0),0) := by
    let z : BeltParam k s := ((x,0),0)
    have oz : z ∈ O := by simp [z,O,beltWindow]
    have angle : beltAngles k s ∈ 𝓝[beltSphere k s] z := mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((beltWindow_open k s).mem_nhds oz)))
      (fun _ h => (beltSphere_iff h.2).1 h.1)
    have uds : U ∈ 𝓝[beltSphere k s] z := nhdsWithin_le_of_mem angle (hn x hx)
    have zu := mem_of_mem_nhdsWithin (beltCenter_subset k s (centers x hx)) uds
    have eq : a z = z := (ae ⟨z,zu⟩).trans (fix _ rfl)
    exact inter_mem (inter_mem uds (mem_nhdsWithin_of_mem_nhds ((beltWindow_open k s).mem_nhds oz)))
      (nhdsWithin_le_of_mem uds (ha.continuousOn _ zu ((beltWindow_open k s).mem_nhds (eq ▸ oz))))
  have ev (u : U') : (f.toHomeomorph u).val = (e.toHomeomorph ⟨u.val,sub u.2⟩).val := e.restrictPair_apply _ _ _ _
  have zpair : f.MapsPair (beltCenter k s) (beltCenter k s) := by
    intro u
    rw [ev,beltCenter_iff (wa (e.toHomeomorph _).2) (ae ⟨u.val,sub u.2⟩ ▸ u.2.2),
      beltCenter_iff (ua (sub u.2)) u.2.1.2,zmap]
  obtain ⟨F,hF,K,ku,kn,agreement⟩ := exists_globalize_disk_germ hs (beltSphere_isPLSphere k s)
    (beltCenter_isPLSphere k s) (beltCenter_subset k s) (beltFootprint_ball hh)
    (by rintro ⟨⟨x,t⟩,w⟩ ⟨⟨hx,rfl : t=0⟩,rfl : w=0⟩; exact centers x hx) f us ws
    (by rintro ⟨⟨x,t⟩,w⟩ ⟨⟨hx,rfl : t=0⟩,rfl : w=0⟩; exact near x hx) zpair (fun u hz => (ev u).trans (fix _ hz.2))
  refine ⟨F,hF,K,ku.trans sub,ku.trans us,fun x hx => ?_,fun u hu => (agreement ⟨u.val,ku hu⟩ hu).trans (ev _)⟩
  have oz : ((x,(0:ℝ)),(0:V s)) ∈ O := by simp [O,beltWindow]
  have sph : beltSphere k s ∈ 𝓝[beltAngles k s] ((x,0),0) := mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((beltWindow_open k s).mem_nhds oz)))
    (fun _ h => (beltSphere_iff h.2).2 h.1)
  exact nhdsWithin_le_of_mem sph (kn _ ⟨⟨hx,rfl⟩,rfl⟩)

end TopComb.MW.LinearFrame.LML
