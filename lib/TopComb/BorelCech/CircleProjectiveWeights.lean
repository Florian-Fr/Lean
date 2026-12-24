module

public import TopComb.BorelCech.CircleProjectiveCharts
public import TopComb.EquivariantHopf.RealSpheres.CharacterCoordinates
public import TopComb.TransformationGroups.FixedTorusDimension
public import TauCeti.Analysis.Fourier.AddCircle

/-!
# The existence of the normal representations of locally smooth circle actions

* `BorelCech.exists_circle_weights`: a finite-dimensional orthogonal representation of the circle is
  isomorphic to `ℂʳ × ℝˢ`, where `z ∈ S¹` acts by
  `(z₁, …, z_r, w) ↦ (z^{m₁} z₁, …, z^{m_r} z_r, w)` with nonzero integers `m_i`.
* `BorelCech.exists_hasNormalRepresentation`: every fixed point of a locally smooth action of the
  circle has a normal representation `∑ η^{m_i}`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb.Cech

namespace TopComb.BorelCech

section Weights

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A character of the circle whose square is trivial is trivial. -/
theorem eq_one_of_forall_sq_eq_one {χ : Circle →* Circle} (h : ∀ g, χ g ^ 2 = 1) (g : Circle) :
    χ g = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective g
  rw [show t = t / 2 + t / 2 by ring, Circle.exp_add, map_mul, ← sq]
  exact h _

/-- **The orthogonal representations of the circle**: a finite-dimensional orthogonal representation
of the circle is isomorphic to `ℂʳ × ℝˢ` with the action
`(z₁, …, z_r, w) ↦ (z^{m₁} z₁, …, z^{m_r} z_r, w)`, where the integers `m_i` are nonzero. -/
theorem exists_circle_weights (ρ : Circle →* (V ≃ₗᵢ[ℝ] V)) (hρ : ∀ v, Continuous fun g => ρ g v) :
    ∃ (r s : ℕ) (m : Fin r → ℤ) (e : V ≃ₗ[ℝ] (Fin r → ℂ) × EuclideanSpace ℝ (Fin s)),
      (∀ i, m i ≠ 0) ∧ ∀ g v, e (ρ g v) =
        (fun i => ((g ^ m i : Circle) : ℂ) * (e v).1 i, (e v).2) := by
  classical
  obtain ⟨J, _, χ, e, he, hr⟩ := RealRep.exists_coordinates ρ
  let P : J → Prop := fun j => ∃ g, χ j g ^ 2 ≠ 1
  have hP : ∀ j, ¬ P j → ∀ g, χ j g = 1 := fun j hj =>
    eq_one_of_forall_sq_eq_one fun g => by
      by_contra h
      exact hj ⟨g, h⟩
  -- the characters are powers
  have hm : ∀ j : {j // P j}, ∃ m : ℤ, m ≠ 0 ∧ ∀ g, χ j g = g ^ m := by
    rintro ⟨j, g₀, hg₀⟩
    obtain ⟨v, hv⟩ : EuclideanSpace.single j (1 : ℂ) ∈ Set.range e := (hr _).2 fun i hi => by
      have hij : i ≠ j := by
        rintro rfl
        exact hg₀ (hi g₀)
      rw [PiLp.single_apply, ite_eq_right hij, Complex.zero_im]
    have hc : Continuous (χ j) := by
      refine continuous_induced_rng.2 ?_
      have h₁ : (fun g => e (ρ g v) j) = fun g => ((χ j g : Circle) : ℂ) := by
        funext g
        rw [he, hv, PiLp.single_apply, ite_eq_left rfl, mul_one]
      change Continuous fun g => ((χ j g : Circle) : ℂ)
      rw [← h₁]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        (e.continuous.comp (hρ v)))
    obtain ⟨m, hm, -⟩ := (⟨χ j, hc⟩ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
    refine ⟨m, ?_, hm⟩
    rintro rfl
    exact hg₀ (by rw [show χ j g₀ = 1 from (hm g₀).trans (zpow_zero _), one_pow])
  choose m hm0 hm using hm
  -- the coordinates
  let f : V →ₗ[ℝ] ({j // P j} → ℂ) × ({j // ¬ P j} → ℝ) :=
    { toFun := fun v => (fun j => e v j, fun j => (e v j).re)
      map_add' := fun v w => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · exact congrArg (fun z : EuclideanSpace ℂ J => z j) (e.map_add v w)
        · exact congrArg (fun z : EuclideanSpace ℂ J => (z j).re) (e.map_add v w)
      map_smul' := fun c v => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · exact congrArg (fun z : EuclideanSpace ℂ J => z j) (e.map_smul c v)
        · exact (congrArg (fun z : EuclideanSpace ℂ J => (z j).re) (e.map_smul c v)).trans
            (Complex.smul_re c _) }
  have him : ∀ v (j : {j // ¬ P j}), (e v j).im = 0 := fun v j =>
    (hr (e v)).1 ⟨v, rfl⟩ j fun g => by rw [hP j j.2 g, one_pow]
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      refine e.injective (PiLp.ext fun j => ?_)
      by_cases hj : P j
      · exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
      · exact Complex.ext (congrFun (congrArg Prod.snd h) ⟨j, hj⟩)
          ((him v ⟨j, hj⟩).trans (him w ⟨j, hj⟩).symm)
    · rintro ⟨a, b⟩
      obtain ⟨v, hv⟩ : WithLp.toLp 2 (fun j => if hj : P j then a ⟨j, hj⟩ else (b ⟨j, hj⟩ : ℂ)) ∈
          Set.range e := (hr _).2 fun j hj => by
        have hj' : ¬ P j := fun ⟨g, hg⟩ => hg (hj g)
        change (if hj : P j then a ⟨j, hj⟩ else (b ⟨j, hj⟩ : ℂ)).im = 0
        rw [dite_eq_right hj', Complex.ofReal_im]
      have hv' : ∀ j, e v j = if hj : P j then a ⟨j, hj⟩ else (b ⟨j, hj⟩ : ℂ) := fun j => by
        rw [hv]
      refine ⟨v, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
      · exact (hv' j).trans (dite_eq_left j.2)
      · exact (congrArg Complex.re ((hv' j).trans (dite_eq_right j.2))).trans (Complex.ofReal_re _)
  let σ := (Fintype.equivFin {j // P j}).symm
  let τ := (Fintype.equivFin {j // ¬ P j}).symm
  let E₁ : ({j // P j} → ℂ) ≃ₗ[ℝ] (Fin (Fintype.card {j // P j}) → ℂ) :=
    LinearEquiv.funCongrLeft ℝ ℂ σ
  let E₂ : ({j // ¬ P j} → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card {j // ¬ P j})) :=
    (LinearEquiv.funCongrLeft ℝ ℝ τ).trans (WithLp.linearEquiv 2 ℝ _).symm
  refine ⟨_, _, fun i => m (σ i), (LinearEquiv.ofBijective f hf).trans (E₁.prodCongr E₂),
    fun i => hm0 _, fun g v => ?_⟩
  refine Prod.ext (funext fun i => ?_) (congrArg E₂ (funext fun j => ?_))
  · change e (ρ g v) (σ i) = _ * e v (σ i)
    rw [he, hm]
  · rw [he, hP j j.2, Circle.coe_one, one_mul]

end Weights

section Chart

/-- The isometries of an orthogonal representation. -/
def orthogonalIsometry {K : Type*} [Group K] {n : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) :
    K →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun g :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (orthogonalOp ρ g).toLinearMap
        (orthogonalOp ρ g⁻¹).toLinearMap (LinearMap.ext fun v => orthogonalOp_apply_inv_apply ρ g v)
        (LinearMap.ext fun v => orthogonalOp_inv_apply_apply ρ g v)
      norm_map' := norm_orthogonalOp_apply ρ g }
  map_one' := LinearIsometryEquiv.ext fun v => congrArg (· v) (orthogonalOp_one ρ)
  map_mul' g h := LinearIsometryEquiv.ext fun v => orthogonalOp_mul_apply ρ g h v

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- **The normal representation at a fixed point** (Bredon, *Introduction to Compact Transformation
Groups*, p. 397): for a locally smooth action of the circle every fixed point `x` has a normal
representation `∑ η^{m_i}`, where the `m_i` are nonzero integers. -/
theorem exists_hasNormalRepresentation (hS : IsLocallySmooth Circle X) {x : X}
    (hx : ∀ g : Circle, g • x = x) :
    ∃ (r : ℕ) (m : Fin r → ℤ), HasNormalRepresentation x m := by
  obtain ⟨S, hS₁, n, ρ, e, hρ, he⟩ := hS x
  let ι : Circle →* stabilizer Circle x :=
    { toFun := fun g => ⟨g, hx g⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  have hinv : ∀ (g : Circle) (y : S), g • (y : X) ∈ S := fun g y =>
    hS₁.smul_mem_of_mem_fixedPoints hx g y.2
  obtain ⟨r, s, m, f, hm0, hf⟩ := exists_circle_weights ((orthogonalIsometry ρ).comp ι)
    fun v => ((continuous_orthogonalOp ρ hρ).comp hι).clm_apply continuous_const
  have he' : ∀ (g : Circle) (y : S), e ⟨g • (y : X), hinv g y⟩ = orthogonalOp ρ (ι g) (e y) :=
    fun g y => by
      apply e.symm.injective
      apply Subtype.ext
      rw [e.symm_apply_apply, he, e.symm_apply_apply]
      rfl
  let f' : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin r → ℂ) × EuclideanSpace ℝ (Fin s) :=
    f.toContinuousLinearEquiv.toHomeomorph
  have key : ∀ (g : Circle) (y : S), f' (e ⟨g • (y : X), hinv g y⟩) =
      (fun i => ((g ^ m i : Circle) : ℂ) * (f' (e y)).1 i, (f' (e y)).2) := fun g y =>
    (congrArg f' (he' g y)).trans (hf g (e y))
  let v₀ := f' (e ⟨x, hS₁.mem⟩)
  have hv₀ : v₀.1 = 0 := by
    funext i
    by_contra h
    refine hm0 i ?_
    have h₁ : ∀ g : Circle, g ^ m i = 1 := fun g => by
      have h₂ := congrFun (congrArg Prod.fst (key g ⟨x, hS₁.mem⟩)) i
      have h₃ : (⟨g • x, hinv g ⟨x, hS₁.mem⟩⟩ : S) = ⟨x, hS₁.mem⟩ := Subtype.ext (hx g)
      rw [h₃] at h₂
      exact Circle.coe_eq_one.1 ((mul_eq_right₀ h).1 h₂.symm)
    obtain ⟨z, hz⟩ := Cech.exists_orderOf_eq_circle (Nat.succ_ne_zero (m i).natAbs)
    have h₂ := orderOf_dvd_iff_zpow_eq_one.2 (h₁ z)
    rw [hz] at h₂
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₂ (by rw [Int.natAbs_natCast]; omega)
  refine ⟨r, m, hm0, s, S, (e.trans f').trans (Homeomorph.addRight (-v₀)), hinv, hS₁.mem,
    hS₁.isOpen_of_mem_fixedPoints hx, add_neg_cancel _, fun g y => ?_⟩
  change f' (e ⟨g • (y : X), hinv g y⟩) + -v₀ = _
  rw [key]
  refine Prod.ext (funext fun i => ?_) rfl
  change _ * (f' (e y)).1 i + -v₀.1 i = _ * ((f' (e y)).1 i + -v₀.1 i)
  rw [hv₀]
  simp

end Chart

end TopComb.BorelCech
