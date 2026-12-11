module

public import GHSpheres.CirclePacking
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Signed samples on one half-turn of the circle -/

noncomputable section
open Set TopComb Real

namespace GHSpheres

theorem circlePoint_add_pi (t : ℝ) : circlePoint (t + π) = - circlePoint t := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, cos_add_pi, sin_add_pi]

theorem circlePoint_surjective : Function.Surjective circlePoint := by
  intro x
  let z : ℂ := ⟨x.val 0,x.val 1⟩
  have hz : ‖z‖ = 1 := by
    have hu := EuclideanSpace.real_norm_sq_eq x.val
    change ‖x.val‖ ^ 2 = ∑ i : Fin 2, x.val i ^ 2 at hu
    rw [Rips.unit] at hu
    simp only [Fin.sum_univ_two, one_pow] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x.val 0 * x.val 0 + x.val 1 * x.val 1 = 1 ^ 2
    nlinarith
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz,one_mul] at hc hs
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact hc
  · exact hs

/-- Every unoriented line in the circle is represented by a phase in the
half-open interval starting at any prescribed angle. -/
theorem exists_halfTurn_rep (u : ℝ) (x : Rips.S 1) :
    ∃ a ∈ Ico (0:ℝ) π, x = circlePoint (u+a) ∨ x = -circlePoint (u+a) := by
  obtain ⟨w, hw⟩ := circlePoint_surjective x
  have per : Function.Periodic circlePoint (2 * π) :=
    (show Function.Antiperiodic circlePoint π from circlePoint_add_pi).periodic_two_mul
  let h : 0 < 2 * π := by positivity
  let v := toIcoMod h u w
  obtain ⟨⟨hu,hv⟩,z,hz⟩ := (toIcoMod_eq_iff h).mp (rfl : toIcoMod h u w = v)
  have eqv : circlePoint v = x := by
    rw [hz, per.zsmul z v] at hw
    exact hw
  by_cases half : v < u+π
  · refine ⟨v-u, ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [show u + (v-u) = v by ring]
    exact eqv.symm
  · refine ⟨v-u-π, ⟨by linarith, by linarith⟩, Or.inr ?_⟩
    rw [← circlePoint_add_pi, show u + (v-u-π) + π = v by ring]
    exact eqv.symm

/-- Sorting the projected sample on one half-turn, with its initial point
repeated at the far end using the opposite sign. Distinct signs force a gap
of more than `π-r`. -/
theorem exists_signed_samples_of_radius {r : ℝ} (hr : r < π) (C : Finset (Rips.S 1))
    (hne : C.Nonempty) (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < r) :
    ∃ u : ℝ, ∃ N : ℕ, ∃ t : Fin (N+1) → ℝ, ∃ b : Fin (N+1) → Bool,
      t 0 = 0 ∧ t (Fin.last N) = π ∧ b 0 = true ∧ b (Fin.last N) = false ∧ StrictMono t ∧
      (∀ i : Fin N, b i.castSucc ≠ b i.succ → π-r < t i.succ-t i.castSucc) ∧
      ∀ x ∈ C, ∃ i, x = if b i then circlePoint (u+t i) else -circlePoint (u+t i) := by
  classical
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨u,hu⟩ := circlePoint_surjective x₀
  have base : circlePoint u ∈ C := hu ▸ h₀
  have disjoint (x : Rips.S 1) (hx : x ∈ C) : -x ∉ C := by
    intro hn
    have bad := hclose x hx (-x) hn
    rw [Rips.neg_right, Rips.self, sub_zero] at bad
    exact hr.not_ge bad.le
  choose a ha hx using exists_halfTurn_rep u
  let T := insert (0:ℝ) (insert π (C.image a))
  have zero_mem : (0:ℝ) ∈ T := Finset.mem_insert_self _ _
  have pi_mem : π ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have at_phase {s : ℝ} (hs : s ∈ T) :
      0 ≤ s ∧ s ≤ π ∧ (circlePoint (u+s) ∈ C ∨ -circlePoint (u+s) ∈ C) := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨le_rfl,pi_pos.le,Or.inl (by simpa using base)⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨pi_pos.le,le_rfl,Or.inr (by simpa [circlePoint_add_pi] using base)⟩
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(ha x).1, (ha x).2.le, ?_⟩
    rcases hx x with eq | eq
    · exact Or.inl (eq ▸ mx)
    · exact Or.inr (eq ▸ mx)
  let N := T.card - 1
  have size : T.card = N+1 := by
    have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨0,zero_mem⟩)
    dsimp [N]
    omega
  let t := T.orderEmbOfFin size
  have mem (i : Fin (N+1)) : t i ∈ T := T.orderEmbOfFin_mem size i
  have hit {s : ℝ} (ms : s ∈ T) : ∃ i, t i = s :=
    ⟨(T.orderIsoOfFin size).symm ⟨s,ms⟩,
      congrArg Subtype.val ((T.orderIsoOfFin size).apply_symm_apply ⟨s,ms⟩)⟩
  have t0 : t 0 = 0 := by
    obtain ⟨i,hi⟩ := hit zero_mem
    exact (t.monotone (Fin.zero_le i) |>.trans_eq hi).antisymm (at_phase (mem 0)).1
  have tπ : t (Fin.last N) = π := by
    obtain ⟨i,hi⟩ := hit pi_mem
    exact (at_phase (mem _)).2.1.antisymm (hi ▸ t.monotone (Fin.le_last i))
  let b (i : Fin (N+1)) := decide (circlePoint (u+t i) ∈ C)
  have sample (i : Fin (N+1)) :
      (if b i then circlePoint (u+t i) else -circlePoint (u+t i)) ∈ C := by
    by_cases hp : circlePoint (u+t i) ∈ C
    · simp [b,hp]
    · simpa [b,hp] using (at_phase (mem i)).2.2.resolve_left hp
  refine ⟨u,N,t,b,t0,tπ,by simpa [b,t0] using base,?_,t.strictMono,?_,?_⟩
  · simpa [b,tπ,circlePoint_add_pi] using disjoint _ base
  · intro i flip
    have hi : t i.castSucc ≤ t i.succ := t.monotone (Fin.castSucc_le_succ i)
    have hlen : t i.succ - t i.castSucc ≤ π := by
      linarith [(at_phase (mem i.succ)).2.1,(at_phase (mem i.castSucc)).1]
    have e : Rips.θ (circlePoint (u+t i.castSucc)) (circlePoint (u+t i.succ)) =
        t i.succ - t i.castSucc := by
      rw [angle_circlePoint (by linarith) (by linarith)]
      ring
    have close := hclose _ (sample i.castSucc) _ (sample i.succ)
    cases h1 : b i.castSucc <;> cases h2 : b i.succ
    · exact (flip (h1.trans h2.symm)).elim
    · simp [h1,h2,Rips.neg_left,e] at close
      linarith
    · simp [h1,h2,Rips.neg_right,e] at close
      linarith
    · exact (flip (h1.trans h2.symm)).elim
  · intro x mx
    obtain ⟨i,ei⟩ := hit (s := a x) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a mx)))
    refine ⟨i,?_⟩
    rcases hx x with eq | eq
    · have hp : circlePoint (u+a x) ∈ C := eq ▸ mx
      simpa [b,ei,hp] using eq
    · have hp : circlePoint (u+a x) ∉ C := by
        intro h
        exact disjoint _ h (eq ▸ mx)
      simpa [b,ei,hp] using eq

/-- The angular radius from the circle critical-scale formula gives the explicit
gap `π/(2l+1)` at each sign change. -/
theorem exists_signed_samples {l : ℕ} (hl : 0 < l) (C : Finset (Rips.S 1))
    (hne : C.Nonempty) (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < 2*π*l/(2*(l:ℝ)+1)) :
    ∃ u : ℝ, ∃ N : ℕ, ∃ t : Fin (N+1) → ℝ, ∃ b : Fin (N+1) → Bool,
      t 0 = 0 ∧ t (Fin.last N) = π ∧ b 0 = true ∧ b (Fin.last N) = false ∧ StrictMono t ∧
      (∀ i : Fin N, b i.castSucc ≠ b i.succ → π/(2*(l:ℝ)+1) < t i.succ-t i.castSucc) ∧
      ∀ x ∈ C, ∃ i, x = if b i then circlePoint (u+t i) else -circlePoint (u+t i) := by
  have den : 0 < 2 * (l:ℝ) + 1 := by
    have h : 0 < (l:ℝ) := by exact_mod_cast hl
    linarith
  have hr : 2*π*l/(2*(l:ℝ)+1) < π := (div_lt_iff₀ den).mpr (by linarith only [pi_pos])
  have gap : π - 2*π*l/(2*(l:ℝ)+1) = π/(2*(l:ℝ)+1) := by
    field_simp
    ring
  simpa only [gap] using exists_signed_samples_of_radius hr C hne hclose

end GHSpheres
