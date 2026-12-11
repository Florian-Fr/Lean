module

public import TopComb.MW.LML.FixedRegularHeight
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-!
# Interior charts on a regular fixed-sheet level

Near a point where the height has unit slope in direction `v`, its level is
the PL graph over a complementary hyperplane. Orthogonal projection is
unnecessary; a single nonzero coordinate of `v` specifies a linear retraction.
-/

noncomputable section
open Set Metric Topology Filter Module TauCeti

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- A unit-slope direction gives a full codimension-one PL ball chart in the
level and puts the given point in the interior of that chart. -/
theorem interiorPoint_of_regular_direction {n : ℕ} {P : Set (V n)} {f : V n → ℝ} (hf : TauCeti.IsPLOn f P)
    {x v : V n} {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ P)
    (grow : ∀ z ∈ ball x r, ∀ t : ℝ, z+t • v ∈ ball x r → f (z+t • v) = f z + t) :
    IsPLInteriorPoint (n-1) {z ∈ P | f z = f x} x := by
  classical
  have hv : v ≠ 0 := by
    rintro rfl
    have := grow x (mem_ball_self hr) 1 (by simpa using (mem_ball_self hr : x ∈ ball x r))
    simp at this
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using hv
  let L := (v j)⁻¹ • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) j
  have Lv : L v = 1 := inv_mul_cancel₀ hj
  let K := LinearMap.ker L.toLinearMap
  have dimK : finrank ℝ K = n-1 := by
    have hl : L.toLinearMap ≠ 0 := fun h => by
      have e : L.toLinearMap v = 1 := Lv
      simp [h] at e
    have e := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [Module.Dual.range_eq_top_of_ne_zero hl,finrank_top,finrank_self,finrank_fin_fun] at e
    dsimp [K]; omega
  let a := ContinuousAffineMap.const ℝ K x + K.subtypeL.toContinuousAffineMap
  have a0 : a 0 = x := by change x+(0:V n)=x; simp
  let g (u : K) := a u + (f x-f (a u)) • v
  have g0 : g 0 = x := by simp [g,a0]
  have fc := hf.continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) hb)
  have ac : ContinuousAt a (0:K) := a.continuous.continuousAt
  have gc : ContinuousAt g (0:K) := ac.add ((continuousAt_const.sub ((a0.symm ▸ fc).comp ac)).smul continuousAt_const)
  have na : a ⁻¹' ball x r ∈ 𝓝 (0:K) := ac (isOpen_ball.mem_nhds (a0.symm ▸ mem_ball_self hr))
  have ng : g ⁻¹' ball x r ∈ 𝓝 (0:K) := gc (isOpen_ball.mem_nhds (g0.symm ▸ mem_ball_self hr))
  obtain ⟨s,hs,hboth⟩ := Metric.mem_nhds_iff.1 (inter_mem na ng)
  let Z := closedBall (0:K) (s/2)
  have bz : Z ⊆ ball 0 s := closedBall_subset_ball (by linarith)
  have hc : IsConvexCell Z := ⟨(isCell_closedBall_zero (q:=n) (s/2)).1.preimage K.subtypeL.toContinuousAffineMap,isCompact_closedBall _ _⟩
  have hin : (0:K) ∈ interior Z := by
    rw [show Z = _ from rfl,interior_closedBall _ (by linarith : s/2 ≠ 0)]
    exact mem_ball_self (by linarith)
  have hball := isPLBall_of_isCell hc ⟨_,interior_subset hin⟩
  rw [← direction_affineSpan,hc.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hin⟩,
    AffineSubspace.direction_top,finrank_top,dimK] at hball
  have ap := isPLOn_continuousAffineMap a Z
  have gp : TauCeti.IsPLOn g Z := Cap.isPLOn_add ap (Cap.isPLOn_smul_const (Cap.isPLOn_sub (Cap.isPLOn_const (f x) Z)
    (hf.comp ap (fun _ h => hb (hboth (bz h)).1))) v)
  let p (w : V n) := (w-x)-L (w-x) • v
  have hp (w : V n) : L (p w) = 0 := by simp [p,Lv]
  have inv (u : K) : p (g u) = u := by
    have sub : g u - x = (u:V n) + (f x-f (a u)) • v := by
      change x+(u:V n)+(f x-f (a u)) • v-x=_
      abel
    have hu : L (u:V n)=0 := u.2
    change g u-x-L (g u-x) • v = (u:V n)
    rw [sub,map_add,map_smul,hu,Lv,smul_eq_mul,mul_one,zero_add,add_sub_cancel_right]
  have inj : Function.Injective g := fun u u' h => Subtype.ext (by rw [← inv u,← inv u',h])
  let e := PLEquiv.ofInjOn hc.isCompactPolyhedron gp inj.injOn
  have ee (u : Z) : (e.toHomeomorph u : V n) = g u := rfl
  let M := {z ∈ P | f z=f x}
  have gm : g '' Z ⊆ M := by
    rintro _ ⟨u,hu,rfl⟩
    have b := hboth (bz hu)
    exact ⟨hb b.2,(grow (a u) b.1 _ b.2).trans (by ring)⟩
  refine ⟨g '' Z,gm,hball.of_plEquiv e,?_,?_⟩
  · have pc : Continuous p := (continuous_id.sub continuous_const).sub ((L.continuous.comp
      (continuous_id.sub continuous_const)).smul continuous_const)
    have p0 : p x = 0 := by simp [p]
    have near : p ⁻¹' ball (0:V n) (s/2) ∈ 𝓝 x := pc.continuousAt
      (isOpen_ball.mem_nhds (p0.symm ▸ mem_ball_self (by linarith)))
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_,inter_mem near (isOpen_ball.mem_nhds (mem_ball_self hr)),?_⟩
    rintro w ⟨⟨hpr,hwb⟩,hwm⟩
    let u : K := ⟨p w,hp w⟩
    have hu : u ∈ Z := mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hpr).le
    have ew : a u+L (w-x) • v = w := by change x+((w-x)-_)+_=w; abel
    have h := grow (a u) (hboth (bz hu)).1 (L (w-x)) (ew.symm ▸ hwb)
    rw [ew,hwm.2] at h
    have t : f x-f (a u) = L (w-x) := by linarith
    exact ⟨u,hu,by change a u+(f x-f (a u)) • v=w; rw [t,ew]⟩
  · let o : Z := ⟨0,interior_subset hin⟩
    rw [← g0,← ee o,e.image_plBoundary hball,plBoundary_eq_frontier_of_finrank dimK hball hc.2.isClosed,
      hc.2.isClosed.frontier_eq]
    exact fun h => h.2 hin

/-- Regular levels in the interior of the domain consist entirely of PL
interior points, with a finite exceptional set independent of the point. -/
theorem exists_regular_level_charts {n : ℕ} {P : Set (V n)} {f : V n → ℝ} (hf : IsPiecewiseAffineOn f P) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad, ∀ x ∈ interior P, f x = t →
      IsPLInteriorPoint (n-1) {z ∈ P | f z=t} x := by
  obtain ⟨bad,hbad,localDir⟩ := exists_regular_directions hf
  refine ⟨bad,hbad,fun t ht x hx he => ?_⟩
  obtain ⟨v,r,hr,hb,grow⟩ := localDir x hx (he ▸ ht)
  rw [← he]
  exact interiorPoint_of_regular_direction hf.isPLOn hr hb grow

end TopComb.MW.LinearFrame.LML
