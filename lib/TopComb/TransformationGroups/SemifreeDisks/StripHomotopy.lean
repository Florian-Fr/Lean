module

public import TopComb.TransformationGroups.SemifreeDisks.FixedTube

/-!
# The homotopy type of the complement of a linear ball

Let `K` be the contractible sublevel set `ψ ≤ b` in a space `N`, and let the sublevel set `ψ ≤ 1` be
a linear ball in the sense of `LinearBall`, of dimension at least `3`. Then the strip `ψ⁻¹[1, b]` is
simply connected (`simplyConnectedSpace_strip`), and its homology relative to the boundary `ψ⁻¹(1)`
of the ball vanishes (`relHomologyVanishes_strip`): the strip is a retract of the complement of the
centre of the ball in `K`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace TopComb.SemifreeDisks

/-- A retract of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (i : C(Y, X)) (ρ : C(X, Y)) (h : ∀ y, ρ (i y) = y) :
    SimplyConnectedSpace Y := by
  have hpc : PathConnectedSpace Y :=
    Surjective.pathConnectedSpace (f := ρ) (fun y => ⟨i y, h y⟩) ρ.continuous
  have hcomp : CategoryTheory.Functor.comp (FundamentalGroupoid.map i) (FundamentalGroupoid.map ρ) =
      CategoryTheory.Functor.id _ := by
    rw [map_comp_map, show ρ.comp i = ContinuousMap.id Y from ContinuousMap.ext h]
    exact FundamentalGroupoid.map_id
  have hf : (FundamentalGroupoid.map i).Faithful := by
    have : (CategoryTheory.Functor.comp (FundamentalGroupoid.map i)
        (FundamentalGroupoid.map ρ)).Faithful := by
      rw [hcomp]; infer_instance
    exact CategoryTheory.Functor.Faithful.of_comp _ (FundamentalGroupoid.map ρ)
  refine simply_connected_iff_paths_homotopic.2 ⟨hpc, fun x y => ⟨fun f g => ?_⟩⟩
  exact (FundamentalGroupoid.map i).map_injective (X := ⟨x⟩) (Y := ⟨y⟩)
    (Subsingleton.elim (α := Path.Homotopic.Quotient (i x) (i y)) _ _)

variable {V : Type} [NormedAddCommGroup V] [DistribMulAction Circle V]
  {N : Type} [TopologicalSpace N] [T2Space N] [MulAction Circle N]
  {χ : OpenPartialHomeomorph N V} {ψ : N → ℝ} {r : ℝ}

namespace LinearBall

variable (h : LinearBall χ ψ r)

include h

omit [T2Space N] in
theorem lt_iff {x : N} : ψ x < 1 ↔ x ∈ χ.source ∧ ‖χ x‖ < 1 := by
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := h.sublevel x hx.le
    have h3 := h.value x h1 (h2.trans_lt h.one_lt)
    refine ⟨h1, ?_⟩
    rw [h3] at hx
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hx
  · rintro ⟨h1, h2⟩
    rw [h.value x h1 (h2.trans h.one_lt)]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h2

omit [T2Space N] in
theorem le_iff {x : N} : ψ x ≤ 1 ↔ x ∈ χ.source ∧ ‖χ x‖ ≤ 1 := by
  refine ⟨h.sublevel x, fun ⟨h1, h2⟩ => ?_⟩
  rw [h.value x h1 (h2.trans_lt h.one_lt)]
  exact (sq_le_one_iff₀ (norm_nonneg _)).2 h2

omit [T2Space N] in
/-- The chart as a homeomorphism from a subset of a space onto a subset of the open ball of radius
`r`. -/
theorem exists_homeomorph {K : Type} [TopologicalSpace K] (i : K → N) (hi : IsEmbedding i)
    (S : Set V) (hS : ∀ v ∈ S, ‖v‖ < r) (B : Set K) (hB : ∀ x ∈ B, i x ∈ χ.source ∧ χ (i x) ∈ S)
    (hB' : ∀ v ∈ S, ∃ x ∈ B, i x = χ.symm v) :
    ∃ e : B ≃ₜ S, ∀ x, (e x : V) = χ (i x) := by
  have hc : Continuous fun x : B => χ (i x) :=
    χ.continuousOn.comp_continuous (hi.continuous.comp continuous_subtype_val) fun x => (hB x x.2).1
  have hs : Continuous fun v : S => χ.symm v :=
    χ.symm.continuousOn.comp_continuous continuous_subtype_val fun v => h.mem_target (hS v v.2)
  choose k hk hk' using hB'
  refine ⟨{ toFun := fun x => ⟨χ (i x), (hB x x.2).2⟩
            invFun := fun v => ⟨k v v.2, hk v v.2⟩
            left_inv := fun x => Subtype.ext (hi.injective ?_)
            right_inv := fun v => Subtype.ext ?_
            continuous_toFun := hc.subtype_mk _
            continuous_invFun := ?_ }, fun x => rfl⟩
  · change i (k (χ (i x)) (hB x x.2).2) = i x
    rw [hk' _ (hB x x.2).2, χ.left_inv (hB x x.2).1]
  · change χ (i (k v v.2)) = v
    rw [hk' _ v.2, χ.right_inv (h.mem_target (hS v v.2))]
  · refine Continuous.subtype_mk (hi.continuous_iff.2 ?_) _
    exact hs.congr fun v => (hk' v v.2).symm

end LinearBall

variable [InnerProductSpace ℝ V] (h : LinearBall χ ψ r) (hψ : Continuous ψ) {b : ℝ} (hb : 1 < b)
  (hK : ContractibleSpace {x : N // ψ x ≤ b}) (P : N → Prop) (hP : ∀ x, P x ↔ ψ x ∈ Icc 1 b)

include h hψ hb hP

omit [T2Space N] in
/-- **The strip as a retract** of the complement of the centre in the sublevel set. -/
theorem exists_strip_retraction :
    ∃ (i : C({x : N // P x}, {x : {x : N // ψ x ≤ b} // x.1 ≠ χ.symm 0}))
    (ρ : C({x : {x : N // ψ x ≤ b} // x.1 ≠ χ.symm 0}, {x : N // P x})), (∀ y, ρ (i y) = y) ∧
      (∀ y, ((i y).1.1 : N) = y) ∧ ∀ x, ψ x.1 ≤ 1 → ψ (ρ x) = 1 := by
  have hr : (0 : ℝ) < r := one_pos.trans h.one_lt
  have hp : ψ (χ.symm 0) = 0 := by rw [h.value_symm (by simpa using hr)]; simp
  let Y := {x : {x : N // ψ x ≤ b} // x.1 ≠ χ.symm 0}
  have hχ0 (x : Y) (hx : ψ x.1 ≤ 1) : χ x.1 ≠ 0 := fun h0 => by
    have h1 := (h.le_iff.1 hx).1
    exact x.2 ((χ.left_inv h1).symm.trans (congrArg χ.symm h0))
  have hunit (x : Y) (hx : ψ x.1 ≤ 1) : ‖‖χ x.1‖⁻¹ • χ x.1‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hχ0 x hx))]
  let R : Y → N := fun x => if 1 ≤ ψ x.1 then (x.1 : N) else χ.symm (‖χ x.1‖⁻¹ • χ x.1)
  have hψY : Continuous fun x : Y => ψ x.1 :=
    hψ.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hR1 (x : Y) (hx : ψ x.1 ≤ 1) : R x = χ.symm (‖χ x.1‖⁻¹ • χ x.1) := by
    by_cases h1 : 1 ≤ ψ x.1
    · have h2 := (h.norm_eq_one (le_antisymm hx h1))
      simp only [R, ite_eq_left h1, h2.2, inv_one, one_smul, χ.left_inv h2.1]
    · simp only [R, ite_eq_right h1]
  have hRψ (x : Y) (hx : ψ x.1 ≤ 1) : ψ (R x) = 1 := by
    rw [hR1 x hx, h.value_symm ((hunit x hx).trans_lt h.one_lt), hunit x hx, one_pow]
  have hRP (x : Y) : P (R x) := by
    rw [hP]
    by_cases h1 : 1 ≤ ψ x.1
    · simp only [R, ite_eq_left h1]
      exact ⟨h1, x.1.2⟩
    · rw [hRψ x (not_le.1 h1).le]
      exact ⟨le_rfl, hb.le⟩
  have hRc : Continuous R := by
    refine continuous_if_le continuous_const hψY
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn ?_ fun x hx => ?_
    · have h1 : ContinuousOn (fun x : Y => χ x.1) {x | ψ x.1 ≤ 1} :=
        χ.continuousOn.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
          fun x hx => (h.le_iff.1 hx).1
      refine χ.symm.continuousOn.comp
        ((h1.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (hχ0 x hx)).smul h1) fun x hx => ?_
      exact h.mem_target ((hunit x hx).trans_lt h.one_lt)
    · have := hR1 x hx.ge
      simp only [R, ite_eq_left hx.le] at this
      exact this
  refine ⟨⟨fun y => ⟨⟨y.1, ((hP _).1 y.2).2⟩, fun h0 => ?_⟩, by fun_prop⟩,
    ⟨fun x => ⟨R x, hRP x⟩, hRc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => rfl, hRψ⟩
  · have h1 := ((hP _).1 y.2).1
    rw [show (y.1 : N) = χ.symm 0 from h0, hp] at h1
    linarith
  · exact ite_eq_left ((hP _).1 y.2).1

include hK

/-- **The strip about a linear ball** of dimension at least `3` is simply connected. -/
theorem simplyConnectedSpace_strip (h3 : 2 < Module.rank ℝ V) :
    SimplyConnectedSpace {x : N // P x} := by
  have hr : (0 : ℝ) < r := one_pos.trans h.one_lt
  have hp : ψ (χ.symm 0) = 0 := by rw [h.value_symm (by simpa using hr)]; simp
  let K := {x : N // ψ x ≤ b}
  let A : Set K := {x | x.1 ≠ χ.symm 0}
  let B : Set K := {x | ψ x.1 < 1}
  have hAo : IsOpen A := isOpen_ne_fun continuous_subtype_val continuous_const
  have hBo : IsOpen B := isOpen_lt (hψ.comp continuous_subtype_val) continuous_const
  have hball : ∀ v ∈ Metric.ball (0 : V) 1, ‖v‖ < r := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans h.one_lt
  have hψv {v : V} (hv : v ∈ Metric.ball (0 : V) 1) : ψ (χ.symm v) < 1 := by
    rw [h.value_symm (hball v hv)]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 (mem_ball_zero_iff.1 hv)
  obtain ⟨e, he⟩ := h.exists_homeomorph (Subtype.val : K → N) .subtypeVal (Metric.ball 0 1) hball B
    (fun x hx => ⟨(h.lt_iff.1 hx).1, mem_ball_zero_iff.2 (h.lt_iff.1 hx).2⟩)
    fun v hv => ⟨⟨χ.symm v, (hψv hv).le.trans hb.le⟩, hψv hv, rfl⟩
  obtain ⟨e', he'⟩ := h.exists_homeomorph (Subtype.val : K → N) .subtypeVal
    (Metric.ball 0 1 \ {0}) (fun v hv => hball v hv.1) (A ∩ B)
    (fun x hx => ⟨(h.lt_iff.1 hx.2).1, mem_ball_zero_iff.2 (h.lt_iff.1 hx.2).2, fun h0 =>
      hx.1 (by rw [← show χ x.1 = 0 from h0, χ.left_inv (h.lt_iff.1 hx.2).1])⟩)
    fun v hv => ⟨⟨χ.symm v, (hψv hv.1).le.trans hb.le⟩, ⟨fun h0 => hv.2 (by
      have h1 := congrArg χ h0
      rwa [χ.right_inv (h.mem_target (hball v hv.1)),
        χ.right_inv (h.mem_target (by simpa using hr))] at h1), hψv hv.1⟩, rfl⟩
  have : ContractibleSpace ↥(Metric.ball (0 : V) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace ↥(Metric.ball (0 : V) 1 \ {0}) :=
    TauCeti.isSimplyConnected_ball_sdiff_singleton h3 0 one_pos
  have hff := fullyFaithful_of_fst (A := A) (B := B) (T := Unit)
    (e.trans (Homeomorph.punitProd _).symm) (e'.trans (Homeomorph.punitProd _).symm) fun x => rfl
  have := hff.1
  have := hff.2
  obtain ⟨z⟩ : Nonempty ↥(A ∩ B) := e'.symm.toEquiv.nonempty_congr.1 inferInstance
  have hpB : PathConnectedSpace B := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hA : SimplyConnectedSpace A := by
    have : SimplyConnectedSpace K := inferInstance
    refine simplyConnectedSpace_of_interior_cover (A := A) (B := B) ?_ ⟨z.1, z.2.1⟩
      fun x => ⟨z, PathConnectedSpace.joined _ _⟩
    rw [hAo.interior_eq, hBo.interior_eq]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.1 = χ.symm 0
    · right
      change ψ x.1 < 1
      rw [hx, hp]
      exact one_pos
    · exact Or.inl hx
  obtain ⟨i, ρ, hρi, -, -⟩ := exists_strip_retraction h hψ hb P hP
  exact simplyConnectedSpace_of_retract (X := A) i ρ hρi

/-- **The homology of the strip about a linear ball** relative to the boundary of the ball
vanishes. -/
theorem relHomologyVanishes_strip : relHomologyVanishes {x : N // P x} {x | ψ x.1 = 1} := by
  have hr : (0 : ℝ) < r := one_pos.trans h.one_lt
  have hp : ψ (χ.symm 0) = 0 := by rw [h.value_symm (by simpa using hr)]; simp
  let K := {x : N // ψ x ≤ b}
  let A : Set K := {x | x.1 ≠ χ.symm 0}
  let B : Set K := {x | ψ x.1 ≤ 1}
  have hAo : IsOpen A := isOpen_ne_fun continuous_subtype_val continuous_const
  have hball : ∀ v ∈ Metric.closedBall (0 : V) 1, ‖v‖ < r := fun v hv =>
    (mem_closedBall_zero_iff.1 hv).trans_lt h.one_lt
  have hψv {v : V} (hv : v ∈ Metric.closedBall (0 : V) 1) : ψ (χ.symm v) ≤ 1 := by
    rw [h.value_symm (hball v hv)]
    exact (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hv)
  obtain ⟨e, -⟩ := h.exists_homeomorph (Subtype.val : K → N) .subtypeVal (Metric.closedBall 0 1)
    hball B (fun x hx => ⟨(h.le_iff.1 hx).1, mem_closedBall_zero_iff.2 (h.le_iff.1 hx).2⟩)
    fun v hv => ⟨⟨χ.symm v, (hψv hv).trans hb.le⟩, hψv hv, rfl⟩
  have : ContractibleSpace ↥(Metric.closedBall (0 : V) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have hB : ContractibleSpace B := e.contractibleSpace_iff.2 this
  have h1 : relHomologyVanishes K B := relHomologyVanishes_of_contractible hB
  have h2 : relHomologyVanishes A (Subtype.val ⁻¹' B) := by
    refine relHomologyVanishes_excision (eq_univ_of_forall fun x => ?_) h1
    by_cases hx : x.1 = χ.symm 0
    · right
      refine mem_interior.2 ⟨{x | ψ x.1 < 1}, fun y (hy : ψ y.1 < 1) => show ψ y.1 ≤ 1 from hy.le,
        isOpen_lt (hψ.comp continuous_subtype_val) continuous_const, ?_⟩
      change ψ x.1 < 1
      rw [hx, hp]
      exact one_pos
    · exact Or.inl (hAo.interior_eq.symm ▸ hx)
  obtain ⟨i, ρ, hρi, hi, hρ⟩ := exists_strip_retraction h hψ hb P hP
  refine relHomologyVanishes_of_retract (Y := A) i ρ hρi (fun y hy => ?_) (fun x hx => hρ x hx) h2
  change ψ (i y).1.1 ≤ 1
  rw [hi]
  exact hy.le

end TopComb.SemifreeDisks
