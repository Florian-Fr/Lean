module

public import TopComb.PLMfd.ManifoldLink
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# A PL sphere is not a PL ball

## Main results

* `TopComb.isEmpty_homeomorph_frontier_unitCube`: `∂I^(n+1)` and `I^n` are not homeomorphic.
* `TopComb.IsPLSphere.not_isPLBall`: **no set is both a PL `n`-sphere and a PL `n`-ball.**
* `TopComb.IsPLManifold.isPLSphere_vertexLink_iff`: a vertex link is a PL sphere exactly when the
  vertex is off the boundary.

## Route

Radial projection `ρ` from the centre of the cube, restricted to a coordinate hyperplane
`{z k = a}` with `a ∈ {0, 1}`, is a continuous injection `ℝ^n → ∂I^(n+1)` through any given point
of that face. Compose it with a putative homeomorphism `∂I^(n+1) ≃ I^n` that sends the point to
the frontier point `0` of `I^n`. By invariance of domain (TauCeti's
`IsOpen.image_of_continuousOn_of_injOn`) the image of `ℝ^n` is open in `ℝ^n`, so `0` would be an
interior point of `I^n`.
-/

noncomputable section

open Set TauCeti TopComb

namespace TopComb

/-- The centre of the cube. -/
def cubeCentre (m : ℕ) : Fin m → ℝ := fun _ => 1 / 2

/-- Radial projection from the centre onto the boundary of the cube (sup norm). -/
def cubeRadial {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  cubeCentre m + (2 * ‖z - cubeCentre m‖)⁻¹ • (z - cubeCentre m)

private theorem exists_norm_eq_abs {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    ∃ i, ‖v‖ = |v i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => ‖v i‖₊
  refine ⟨i, ?_⟩
  have : ‖v‖₊ = ‖v i‖₊ := by rw [Pi.nnNorm_def, hi]
  rw [← Real.norm_eq_abs, ← coe_nnNorm, this, coe_nnNorm]

theorem cubeRadial_sub_half {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    cubeRadial z i - 1 / 2 = (2 * ‖z - cubeCentre m‖)⁻¹ * (z i - 1 / 2) := by
  simp only [cubeRadial, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cubeCentre]
  ring

/-- A point off the centre projects to the boundary of the cube. -/
theorem cubeRadial_mem_frontier {m : ℕ} [NeZero m] {z : Fin m → ℝ}
    (hz : z ≠ cubeCentre m) : cubeRadial z ∈ frontier (unitCube m) := by
  have hN : 0 < ‖z - cubeCentre m‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hcoord : ∀ i, |cubeRadial z i - 1 / 2| ≤ 1 / 2 := fun i => by
    rw [cubeRadial_sub_half, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * _)]
    have := norm_le_pi_norm (z - cubeCentre m) i
    simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre] at this
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [frontier_unitCube]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · have := abs_le.1 (hcoord i); simp only [Pi.zero_apply]; linarith
  · have := abs_le.1 (hcoord i); simp only [Pi.one_apply]; linarith
  · obtain ⟨i, hi⟩ := exists_norm_eq_abs (z - cubeCentre m)
    refine ⟨i, ?_⟩
    have habs : |cubeRadial z i - 1 / 2| = 1 / 2 := by
      rw [cubeRadial_sub_half, abs_mul, abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖z - cubeCentre m‖)]
      have : |z i - 1 / 2| = ‖z - cubeCentre m‖ := by rw [hi]; simp [cubeCentre]
      rw [this]
      field_simp
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 habs with h | h
    · right; linarith
    · left; linarith

/-- Radial projection fixes the boundary of the cube. -/
theorem cubeRadial_of_mem_frontier {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hx : x ∈ frontier (unitCube m)) : cubeRadial x = x := by
  rw [frontier_unitCube] at hx
  obtain ⟨⟨h0, h1⟩, i, hi⟩ := hx
  have hN : ‖x - cubeCentre m‖ = 1 / 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) ?_
    · simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre]
      have := h0 j
      have := h1 j
      simp only [Pi.zero_apply, Pi.one_apply] at *
      rw [abs_le]
      constructor <;> linarith
    · have := norm_le_pi_norm (x - cubeCentre m) i
      simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre] at this
      rcases hi with hi | hi <;> rw [hi] at this <;> norm_num at this <;> linarith
  simp only [cubeRadial, hN]
  norm_num

/-- **`∂I^(n+1)` and `I^n` are not homeomorphic.** -/
theorem isEmpty_homeomorph_frontier_unitCube (n : ℕ) :
    IsEmpty (frontier (unitCube (n + 1)) ≃ₜ unitCube n) := by
  refine ⟨fun h => ?_⟩
  cases n with
  | zero =>
    -- `I^0` is a point, `∂I^1` has two points
    have h0 : (0 : Fin 1 → ℝ) ∈ frontier (unitCube 1) := by
      rw [frontier_unitCube]
      exact ⟨⟨le_rfl, fun _ => zero_le_one⟩, 0, .inl rfl⟩
    have h1 : (1 : Fin 1 → ℝ) ∈ frontier (unitCube 1) := by
      rw [frontier_unitCube]
      exact ⟨⟨fun _ => zero_le_one, le_rfl⟩, 0, .inr rfl⟩
    have := h.injective (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) (Subsingleton.elim _ _)
    have := congrFun (congrArg Subtype.val this) 0
    simp at this
  | succ m =>
    -- the frontier point `0` of `I^(m+1)` and its preimage `x`
    have hy : (0 : Fin (m + 1) → ℝ) ∈ unitCube (m + 1) := ⟨le_rfl, fun _ => zero_le_one⟩
    set x := h.symm ⟨0, hy⟩
    obtain ⟨⟨hx0, hx1⟩, k, hk⟩ := (frontier_unitCube _ ▸ x.2 :
      (x : Fin (m + 2) → ℝ) ∈ {x | x ∈ unitCube (m + 2) ∧ ∃ i, x i = 0 ∨ x i = 1})
    set a := (x : Fin (m + 2) → ℝ) k
    have ha : a - 1 / 2 ≠ 0 := by rcases hk with hk | hk <;> rw [hk] <;> norm_num
    let ins : (Fin (m + 1) → ℝ) → Fin (m + 2) → ℝ := fun u => Fin.insertNth k a u
    have hins_ne : ∀ u, ins u ≠ cubeCentre (m + 2) := fun u h' => by
      have := congrFun h' k
      simp only [ins, Fin.insertNth_apply_same, cubeCentre] at this
      exact ha (by rw [this]; ring)
    have hmem : ∀ u, cubeRadial (ins u) ∈ frontier (unitCube (m + 2)) := fun u =>
      cubeRadial_mem_frontier (hins_ne u)
    let g : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun u => h ⟨cubeRadial (ins u), hmem u⟩
    have hins_cont : Continuous ins := Continuous.finInsertNth k continuous_const continuous_id
    have hsub : Continuous fun u => ins u - cubeCentre (m + 2) := hins_cont.sub continuous_const
    have hinv : Continuous fun u => (2 * ‖ins u - cubeCentre (m + 2)‖)⁻¹ :=
      Continuous.inv₀ (continuous_const.mul hsub.norm) fun u =>
        mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hins_ne u)))
    have hcont : Continuous g := by
      refine continuous_subtype_val.comp (h.continuous.comp (Continuous.subtype_mk ?_ hmem))
      exact continuous_const.add (hinv.smul hsub)
    have hinj : Function.Injective g := by
      intro u u' huu
      have h1 := congrArg Subtype.val (h.injective (Subtype.ext huu))
      simp only at h1
      -- equal radial projections of points of the hyperplane `{z k = a}` force equal points
      have hk := congrFun h1 k
      have hk' : cubeRadial (ins u) k - 1 / 2 = cubeRadial (ins u') k - 1 / 2 := by rw [hk]
      rw [cubeRadial_sub_half, cubeRadial_sub_half] at hk'
      simp only [ins, Fin.insertNth_apply_same] at hk'
      have hα := mul_right_cancel₀ ha hk'
      have hpos : 0 < (2 * ‖ins u - cubeCentre (m + 2)‖)⁻¹ := inv_pos.2 (mul_pos two_pos
        (norm_pos_iff.2 (sub_ne_zero.2 (hins_ne u))))
      have hz : ins u = ins u' := by
        have h2 : (2 * ‖ins u - cubeCentre (m + 2)‖)⁻¹ • (ins u - cubeCentre (m + 2)) =
            (2 * ‖ins u' - cubeCentre (m + 2)‖)⁻¹ • (ins u' - cubeCentre (m + 2)) := by
          simpa [cubeRadial] using h1
        rw [hα] at h2
        have := smul_right_injective _ (hα ▸ hpos.ne') h2
        simpa using this
      simpa [ins] using congrArg (Fin.removeNth k) hz
    -- invariance of domain
    have hopen : IsOpen (range g) := by
      rw [← image_univ]
      exact IsOpen.image_of_continuousOn_of_injOn (E := Fin (m + 1) → ℝ) (F := Fin (m + 1) → ℝ)
        isOpen_univ hcont.continuousOn hinj.injOn rfl
    have hrange : range g ⊆ unitCube (m + 1) := by
      rintro _ ⟨u, rfl⟩
      exact Subtype.coe_prop _
    have h0range : (0 : Fin (m + 1) → ℝ) ∈ range g := by
      refine ⟨Fin.removeNth k (x : Fin (m + 2) → ℝ), ?_⟩
      have hins : ins (Fin.removeNth k (x : Fin (m + 2) → ℝ)) = x := by
        simp only [ins, a]
        exact Fin.insertNth_self_removeNth k _
      have hx : cubeRadial (ins (Fin.removeNth k (x : Fin (m + 2) → ℝ))) = x := by
        rw [hins]
        exact cubeRadial_of_mem_frontier x.2
      simp only [g, hx]
      simp [x]
    have h0int := interior_maximal hrange hopen h0range
    have h0fr : (0 : Fin (m + 1) → ℝ) ∈ frontier (unitCube (m + 1)) := by
      rw [frontier_unitCube]
      exact ⟨hy, 0, .inl rfl⟩
    exact h0fr.2 h0int

/-- **No set is both a PL `n`-sphere and a PL `n`-ball.** -/
theorem IsPLSphere.not_isPLBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {S : Set E} (hS : IsPLSphere n S) : ¬ IsPLBallE n S := by
  rintro ⟨e₂⟩
  obtain ⟨e₁⟩ := hS
  exact (isEmpty_homeomorph_frontier_unitCube n).false
    (e₁.toHomeomorph.trans e₂.toHomeomorph.symm)

/-- **A vertex link is a PL sphere exactly when the vertex is off the boundary.** -/
theorem IsPLManifold.isPLSphere_vertexLink_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ} {M : Set E}
    (hM : IsPLManifold (n + 1) M) {K : Geometry.SimplicialComplex ℝ E} (hK : Triangulates K M)
    {v : E} (hv : v ∈ K.vertices) :
    IsPLSphere n (TopComb.faceLink K {v}).space ↔ v ∉ plManifoldBoundary n M :=
  ⟨fun h hb => h.not_isPLBall ((hM.isPLBall_vertexLink_iff hK hv).2 hb),
    hM.isPLSphere_vertexLink_of_notMem hK hv⟩

end TopComb
