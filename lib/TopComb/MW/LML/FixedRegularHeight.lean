module

public import TopComb.MW.LML.FixedHandlePieces
public import Mathlib.Topology.Separation.Connected

@[expose] public section

/-!
# Local directions at regular levels of a real PL function

For each intersection of affine pieces, exclude the value at one chosen point.
At all remaining levels the active affine pieces share a direction of unit
slope. On each parallel line their corrected values form a finite connected
set, so the function grows at unit speed throughout a small ball.
-/

noncomputable section
open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex set, a continuous function given by finitely many affine pieces
with a common slope is affine along every line in that direction. -/
private theorem parallel_on_ball {x v : E} {r : ℝ} {f : E → ℝ} {ι : Type*} [Finite ι]
    (hf : ContinuousOn f (ball x r)) (A : ι → E →ᴬ[ℝ] ℝ)
    (active : ∀ z ∈ ball x r, ∃ i, f z = A i z ∧ (A i).contLinear v = 1)
    (z : E) (hz : z ∈ ball x r) (t : ℝ) (ht : z+t • v ∈ ball x r) :
    f (z+t • v) = f z+t := by
  let line (s : ℝ) := z+s • (t • v)
  have hm : MapsTo line (Icc 0 1) (ball x r) := by
    intro s hs
    have h := (convex_ball x r) hz ht (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    rw [smul_add,sub_smul,one_smul] at h
    change z+s • t • v ∈ ball x r
    convert h using 1
    abel
  let h (s : ℝ) := f (line s)-s*t
  have hc : ContinuousOn h (Icc 0 1) := (hf.comp ((continuous_const.add
    (continuous_id.smul continuous_const)).continuousOn) hm).sub (continuousOn_id.mul continuousOn_const)
  have fin : (h '' Icc 0 1).Finite := by
    refine (finite_range (fun i => A i z)).subset ?_
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,hi,hv⟩ := active _ (hm hs)
    refine ⟨i,?_⟩
    change A i z = f (line s)-s*t
    rw [hi]
    change A i z = A i (z+s • (t • v))-s*t
    rw [add_comm z,← vadd_eq_add,(A i).map_vadd, vadd_eq_add]
    rw [map_smul,map_smul,hv,smul_eq_mul,smul_eq_mul,mul_one]
    ring
  have sub : (h '' Icc 0 1).Subsingleton := by
    by_contra! hne
    exact ((isPreconnected_Icc.image h hc).infinite_of_nontrivial hne) fin
  have h0 := sub (mem_image_of_mem h (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
    (mem_image_of_mem h (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
  simpa [h,line,sub_eq_iff_eq_add,add_comm] using h0

/-- At generic coincidence levels, both functions have the same local direction
of unit slope. The exceptional set depends only on the finite affine pieces. -/
theorem exists_regular_pair_directions {P : Set E} {f g : E → ℝ} (hf : IsPiecewiseAffineOn f P)
    (hg : IsPiecewiseAffineOn g P) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ x ∈ interior P, f x = g x → f x ∉ bad → ∃ v : E, ∃ r > 0,
      ball x r ⊆ P ∧ ∀ z ∈ ball x r, ∀ t : ℝ, z+t • v ∈ ball x r →
        f (z+t • v) = f z+t ∧ g (z+t • v) = g z+t := by
  classical
  obtain ⟨N,C,B,hC,cov,agree⟩ := isPiecewiseAffineOn_iff.1 (hf.prodMk hg)
  let K (I : Finset (Fin N)) := {z ∈ P | f z=g z ∧ ∀ i ∈ I, z ∈ C i}
  let point (I : Finset (Fin N)) := if h : (K I).Nonempty then h.choose else 0
  let bad := range (fun I => f (point I))
  refine ⟨bad,finite_range _,fun x hx he hfx => ?_⟩
  let I := Finset.univ.filter (fun i => x ∈ C i)
  have hi (i) : i ∈ I ↔ x ∈ C i := by simp [I]
  have hne : (K I).Nonempty := ⟨x,interior_subset hx,he,fun i h => (hi i).1 h⟩
  let y := point I
  have hy : y ∈ K I := by simpa [y,point,hne] using hne.choose_spec
  have hdiff : f y - f x ≠ 0 := sub_ne_zero.2 (fun h => hfx ⟨I,h⟩)
  let v := (f y-f x)⁻¹ • (y-x)
  have hnear : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ C i → x ∈ C i := by
    apply eventually_all.2
    intro i
    by_cases hit : x ∈ C i
    · exact Eventually.of_forall fun _ _ => hit
    · filter_upwards [(hC i).isClosed.isOpen_compl.mem_nhds hit] with z hz
      exact fun h => False.elim (hz h)
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hx) hnear)
  have hp : ball x r ⊆ P := hw.trans inter_subset_left
  let pr₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let pr₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have slope {u : E → ℝ} (pr : ℝ × ℝ →ᴬ[ℝ] ℝ) (hu : ContinuousOn u P)
      (eq : ∀ z ∈ P, u z = pr (f z,g z)) (dn : u y - u x = f y - f x) :
      ∀ z ∈ ball x r, ∀ t : ℝ, z+t • v ∈ ball x r → u (z+t • v) = u z+t := by
    apply parallel_on_ball (hu.mono hp) (fun i => pr.comp (B i))
    intro z hz
    obtain ⟨i,hi'⟩ := mem_iUnion.1 (cov (hp hz))
    have hix := (hw hz).2 i hi'
    have hiy := hy.2.2 i ((hi i).2 hix)
    have val (a) (ha : a ∈ P) (hb : a ∈ C i) : u a = (pr.comp (B i)) a :=
      (eq a ha).trans (congrArg pr (agree i ⟨ha,hb⟩))
    refine ⟨i,val z (hp hz) hi',?_⟩
    have hs : (pr.comp (B i)).contLinear (y-x) = f y - f x := by
      rw [← dn,val y hy.1 hiy,val x (interior_subset hx) hix]
      exact (pr.comp (B i)).toAffineMap.linear_apply_vsub y x
    change (pr.comp (B i)).contLinear ((f y-f x)⁻¹ • (y-x)) = 1
    rw [map_smul,hs,smul_eq_mul,inv_mul_cancel₀ hdiff]
  exact ⟨v,r,hr,hp,fun z hz t hzt => ⟨slope pr₁ hf.continuousOn (fun _ _ => rfl) rfl z hz t hzt,
    slope pr₂ hg.continuousOn (fun _ _ => rfl) (by rw [hy.2.1,he]) z hz t hzt⟩⟩

/-- A single PL function has a local unit-slope direction at every interior
point of every regular level. -/
theorem exists_regular_directions {P : Set E} {f : E → ℝ} (hf : IsPiecewiseAffineOn f P) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ x ∈ interior P, f x ∉ bad → ∃ v : E, ∃ r > 0,
      ball x r ⊆ P ∧ ∀ z ∈ ball x r, ∀ t : ℝ, z+t • v ∈ ball x r → f (z+t • v) = f z+t := by
  obtain ⟨bad,hbad,h⟩ := exists_regular_pair_directions hf hf
  refine ⟨bad,hbad,fun x hx hfx => ?_⟩
  obtain ⟨v,r,hr,hp,grow⟩ := h x hx rfl hfx
  exact ⟨v,r,hr,hp,fun z hz t hzt => (grow z hz t hzt).1⟩

end TopComb.MW.LinearFrame.LML
