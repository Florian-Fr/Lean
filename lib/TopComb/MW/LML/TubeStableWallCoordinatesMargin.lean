module

public import TopComb.MW.LML.TubeStableWallCoordinates
public import TopComb.MW.LML.TubeHemisphereGlueShift
public import TopComb.MW.Main.LMLTubeBelt

@[expose] public section

/-!
# Uniform control of the stabilized angular wall

The centered time and every auxiliary coordinate have exactly the norm of
their packed normal vector. A neighborhood of a compact zero wall therefore
contains one normal disk uniformly, also for all sufficiently close angular
levels. The same calculation applies in the cubical belt sphere.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeStableWall

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p r v : ℕ}

theorem auxiliary_norm (a : V v × (V (k+1) × ℝ)) : ‖auxiliary v k a‖=‖a‖ := by
  change ‖Fin.append a.1 (Fin.append a.2.1 (fun _ : Fin 1 => a.2.2))‖ = _
  simp only [norm_finAppend,pi_norm_const,Prod.norm_def]

theorem source_norm (z : (V p × V v) × (V (k+1) × ℝ)) : ‖source p v k z‖=‖z‖ := by
  rw [show source p v k z = Fin.append z.1.1 (auxiliary v k (z.1.2,z.2)) from rfl,norm_finAppend,auxiliary_norm]
  simp only [Prod.norm_def,max_assoc]

/-- The radius of a stable wall point in the physical belt is exactly its
normal radius, together with the independent shift of the angular cut. -/
theorem dist_embed_zero (s t : ℝ) (x : V k) (w : V ((p+1)+r)) :
    dist (embed p r s (x,w)) (((Fin.snoc x t : V (k+1)),0),0)=max |s-t| ‖w‖ := by
  change max (max (dist (Fin.snoc x s : V (k+1)) (Fin.snoc x t))
    (dist (normal p r w).1 0)) (dist (normal p r w).2 0)=_
  rw [dist_snoc_levels,dist_zero_right,dist_zero_right,max_assoc,←Prod.norm_def,normal_norm]

theorem embed_window {s : ℝ} (x : V k) {w : V ((p+1)+r)} :
    embed p r s (x,w) ∈ beltWindow k (p+r) ↔ ‖w‖<1 := by
  change |(normal p r w).1|<1 ∧ ‖(normal p r w).2‖<1 ↔ _
  rw [←normal_norm (p:=p) (r:=r) w,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]

theorem embed_angles {s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) (x : V k) (w : V ((p+1)+r)) :
    embed p r s (x,w) ∈ beltAngles k (p+r) ↔ x ∈ CubeBd k := by
  change ((Fin.snoc x s : V (k+1)) ∈ CubeBd (k+1) ∧ _ ∈ univ) ∧ _ ∈ univ ↔ _
  simp only [mem_univ,and_true,snoc_angular_rim hs]

/-- Convert relative neighborhoods of all zero points on the actual angular
wall into one positive normal radius and one positive angular margin. -/
theorem exists_uniform_wall {t : ℝ} {U : Set (BeltParam k (p+r))}
    (near : ∀ x ∈ CubeBd k, U ∈ 𝓝[beltAngles k (p+r)] (((Fin.snoc x t : V (k+1)),0),0)) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∀ s ∈ Ioo (-1:ℝ) 1, |s-t|≤δ →
      ∀ x ∈ CubeBd k, ∀ w : V ((p+1)+r), ‖w‖≤δ → embed p r s (x,w) ∈ U := by
  let z (x : V k) : BeltParam k (p+r) := ((Fin.snoc x t,0),0)
  have cz : Continuous z := by
    have cs := (snocL k).continuous.comp (continuous_id.prodMk (continuous_const (y:=t)))
    exact (cs.prodMk continuous_const).prodMk continuous_const
  obtain ⟨a,ha,hm⟩ := exists_relative_margin (S:=beltAngles k (p+r)) (T:=U)
    ((isCompact_sphere (0:V k) 1).image cz) (by rintro _ ⟨x,hx,rfl⟩;exact near x hx)
  let δ := min a (1/2)
  refine ⟨δ,lt_min ha (by norm_num),(min_le_right _ _).trans_lt (by norm_num),fun s hs hst x hx w hw => ?_⟩
  refine hm ⟨mem_cthickening_of_dist_le _ (z x) _ _ (mem_image_of_mem z hx) ?_,
    (embed_angles hs x w).2 hx⟩
  exact (dist_embed_zero s t x w).le.trans ((max_le hst hw).trans (min_le_left _ _))

/-- The same uniform estimate for germs taken in the whole ambient sphere. -/
theorem exists_uniform_sphereWall {t : ℝ} {U : Set (BeltParam k (p+r))}
    (near : ∀ x ∈ CubeBd k, U ∈ 𝓝[beltSphere k (p+r)] (((Fin.snoc x t : V (k+1)),0),0)) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∀ s ∈ Ioo (-1:ℝ) 1, |s-t|≤δ →
      ∀ x ∈ CubeBd k, ∀ w : V ((p+1)+r), ‖w‖≤δ → embed p r s (x,w) ∈ U := by
  apply exists_uniform_wall
  intro x hx
  let z : BeltParam k (p+r) := (((Fin.snoc x t : V (k+1)),0),0)
  have win : z ∈ beltWindow k (p+r) := by simp [z,beltWindow]
  have sh : beltSphere k (p+r) ∈ 𝓝[beltAngles k (p+r)] z := mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((beltWindow_open _ _).mem_nhds win)))
    (fun _ h => (beltSphere_iff h.2).2 h.1)
  exact nhdsWithin_le_of_mem sh (near x hx)

end TopComb.MW.LinearFrame.LML.TubeStableWall
