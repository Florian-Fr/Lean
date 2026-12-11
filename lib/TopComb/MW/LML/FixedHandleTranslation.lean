module

public import TopComb.MW.LML.FixedHandleMotion

@[expose] public section

/-! # Small PL translations of an angular cut -/

noncomputable section
open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n : ℕ} {W : Type*} {f : V n → ℝ} {ψ : V n → W}

/-- Reverse the angular translation, keeping the neighborhood gauge fixed. -/
def HandleMotion.reverse (H : HandleMotion f ψ) : HandleMotion (fun z => -f z) ψ where
  field := fun z => -H.field z
  pl := Cap.isPLOn_neg H.pl
  off := fun z hz => by rw [H.off z hz,neg_zero]
  bound := H.bound
  bounded := fun z => by simpa using H.bounded z
  weight := H.weight
  weight_pl := H.weight_pl
  unit := H.unit
  radius := H.radius
  pos := H.pos
  shift := by
    intro e he z
    obtain ⟨f',ψ'⟩ := H.shift (-e) (by simpa using he) z
    simp only [neg_smul,neg_mul] at f' ψ'
    rw [smul_neg,f',ψ']
    exact ⟨by ring,rfl⟩

/-- Small translations by a bounded PL field vanishing outside the open cube
are global automorphisms of the closed cube. -/
theorem HandleMotion.exists_translation (H : HandleMotion f ψ) : ∃ δ > 0, ∀ e : ℝ, |e|<δ →
    ∃ U : PLEquiv (Cube n) (Cube n), ∀ z : Cube n, (U.toHomeomorph z : V n) = z.val + e • H.field z := by
  obtain ⟨c,hc⟩ := H.pl.exists_lipschitzOnWith_of_isCompact (isCompact_closedBall _ _) (convex_closedBall _ _)
  have c0 : (0:ℝ) ≤ c := c.2
  have lip : VertexMove.LipOn c H.field (Cube n) := fun x hx y hy => by
    simpa only [dist_eq_norm] using hc.dist_le_mul x hx y hy
  have global := VertexMove.lipOn_indicator isClosed_closedBall c0 lip (fun x _ hx => H.off x hx)
  have ieq : (Cube n).indicator H.field = H.field := by
    ext1 z
    by_cases hz : z ∈ Cube n
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,H.off z (fun h => hz (interior_subset h))]
  rw [ieq] at global
  refine ⟨1/(c+1),by positivity,fun e he => ?_⟩
  let g (z : V n) := z+e • H.field z
  have bound : |e| *(c:ℝ)<1 := by
    have h := (lt_div_iff₀ (by linarith : (0:ℝ)<c+1)).1 he
    nlinarith [abs_nonneg e]
  have einj : Function.Injective g := by
    intro z w eq
    have diff : z-w = e • (H.field w-H.field z) := by
      have e' : z + e • H.field z = w + e • H.field w := eq
      rw [smul_sub]
      abel_nf at e' ⊢
      linear_combination e'
    by_contra hn
    have hn' := norm_pos_iff.2 (sub_ne_zero.2 hn)
    have l := mul_le_mul_of_nonneg_left (global w trivial z trivial) (abs_nonneg e)
    rw [norm_sub_rev w z] at l
    have dh := congrArg norm diff
    rw [norm_smul,Real.norm_eq_abs] at dh
    nlinarith [mul_lt_mul_of_pos_right bound hn']
  have sur : Function.Surjective g := by
    intro w
    apply VertexMove.exists_add_eq (mul_nonneg (abs_nonneg e) c0) bound _ w
    intro z _ z' _
    change ‖e • H.field z-e • H.field z'‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (global z trivial z' trivial) (abs_nonneg e)
  have off (z : V n) (hz : z ∉ Cube n) : g z=z := by simp [g,H.off z (fun h => hz (interior_subset h))]
  have im : g '' Cube n = Cube n := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      by_contra hz
      exact hz ((einj (off _ hz)).symm ▸ hw)
    · intro hz
      obtain ⟨w,ew⟩ := sur z
      refine ⟨w,?_,ew⟩
      by_contra hn
      exact hn (((off _ hn).symm.trans ew).symm ▸ hz)
  let G := PLEquiv.ofInjOn' (isCell_closedBall n).isCompactPolyhedron
    (Cap.isPLOn_add (isPLOn_id _) ((Cap.isPLOn_clm (e • ContinuousLinearMap.id ℝ (V n)) univ).comp H.pl
      (mapsTo_univ _ _))) einj.injOn im
  exact ⟨G,fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z⟩

end TopComb.MW.LinearFrame.LML
