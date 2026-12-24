module

public import TopComb.BorelCech.CircleProjectiveDimension

/-!
# The normal representation at a fixed point of a circle action

At a fixed point `x` of a locally smooth action of the circle on a manifold there is a linear chart
`U ≅ ℂʳ × ℝˢ` in which `z ∈ S¹` acts by `(z₁, …, z_r, w) ↦ (z^{m₁} z₁, …, z^{m_r} z_r, w)` with
nonzero integers `m_i`. The fixed set corresponds to `0 × ℝˢ`, and the normal representation is
`∑ η^{m_i}`, with `ηᵏ` the representation `z ↦ zᵏ`.

* `BorelCech.HasNormalRepresentation x m`: the normal representation at `x` is `∑ η^{m_i}`.
* `BorelCech.HasNormalRepresentation.exists_isLocallyEuclidean`: the component through `x` of the
  fixed set of the subgroup `C_q ⊂ S¹` is a manifold of dimension `s + 2 #{i : q ∣ m_i}`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb.Cech TopComb.CechBorel

namespace TopComb.BorelCech

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- **The normal representation at a fixed point** (Bredon, *Introduction to Compact Transformation
Groups*, p. 397): the point `x` has an invariant open neighborhood `U` with a homeomorphism
`U ≅ ℂʳ × ℝˢ` that takes `x` to `0` and the action of `z ∈ S¹` to
`(z₁, …, z_r, w) ↦ (z^{m₁} z₁, …, z^{m_r} z_r, w)`, where the integers `m_i` are nonzero. The
representation in the normal plane at `x` to the fixed set is then `∑ η^{m_i}`. -/
def HasNormalRepresentation (x : X) {r : ℕ} (m : Fin r → ℤ) : Prop :=
  (∀ i, m i ≠ 0) ∧ ∃ (s : ℕ) (U : Set X) (φ : U ≃ₜ (Fin r → ℂ) × EuclideanSpace ℝ (Fin s))
    (hU : ∀ (g : Circle) (y : U), g • (y : X) ∈ U) (hx : x ∈ U), IsOpen U ∧ φ ⟨x, hx⟩ = 0 ∧
      ∀ (g : Circle) (y : U), φ ⟨g • (y : X), hU g y⟩ =
        (fun i => ((g ^ m i : Circle) : ℂ) * (φ y).1 i, (φ y).2)

/-- The coordinates `z_i` on which the subgroup of order `q` acts trivially. -/
def rootsCoordinates {r : ℕ} (m : Fin r → ℤ) (q s : ℕ) :
    {v : (Fin r → ℂ) × EuclideanSpace ℝ (Fin s) // ∀ i, ¬ (q : ℤ) ∣ m i → v.1 i = 0} ≃ₜ
      ({i // (q : ℤ) ∣ m i} → ℂ) × EuclideanSpace ℝ (Fin s) where
  toFun v := (fun i => v.1.1 i, v.1.2)
  invFun w := ⟨(open Classical in fun i => if h : (q : ℤ) ∣ m i then w.1 ⟨i, h⟩ else 0, w.2),
    fun i hi => dite_eq_right hi⟩
  left_inv v := by
    refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
    by_cases h : (q : ℤ) ∣ m i
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (v.2 i h).symm
  right_inv w := Prod.ext (funext fun i => dite_eq_left i.2) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd) _
    by_cases h : (q : ℤ) ∣ m i
    · simp only [h, dite_true]
      fun_prop
    · simp only [h, dite_false]
      fun_prop

/-- The space of the coordinates `z_i` on which the subgroup of order `q` acts trivially is a cell
of dimension `s + 2 #{i : q ∣ m_i}`. -/
theorem nonempty_rootsCoordinates_homeomorph {r : ℕ} (m : Fin r → ℤ) (q s : ℕ) :
    Nonempty ((({i // (q : ℤ) ∣ m i} → ℂ) × EuclideanSpace ℝ (Fin s)) ≃ₜ
      EuclideanSpace ℝ (Fin (s + 2 * (Finset.univ.filter fun i => (q : ℤ) ∣ m i).card))) := by
  classical
  have h : Module.finrank ℝ (({i // (q : ℤ) ∣ m i} → ℂ) × EuclideanSpace ℝ (Fin s)) =
      s + 2 * (Finset.univ.filter fun i => (q : ℤ) ∣ m i).card := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ, Fintype.card_subtype,
      smul_eq_mul, mul_comm, add_comm]
  exact ⟨(ContinuousLinearEquiv.ofFinrankEq
    (h.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).toHomeomorph⟩

/-- A root of unity of order `q` acts trivially through the character `z ↦ zᵐ` if and only if `q`
divides `m`. -/
theorem forall_circleRoots_zpow_eq_one_iff {q : ℕ} (hq : q ≠ 0) (m : ℤ) :
    (∀ g : Cech.circleRoots q, (g : Circle) ^ m = 1) ↔ (q : ℤ) ∣ m := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Cech.exists_orderOf_eq_circle hq
    rw [← hz]
    exact orderOf_dvd_iff_zpow_eq_one.2 (h ⟨z, Cech.mem_circleRoots.2 (hz ▸ pow_orderOf_eq_one z)⟩)
  · rintro ⟨l, rfl⟩ g
    rw [zpow_mul, zpow_natCast, Cech.mem_circleRoots.1 g.2, one_zpow]

/-- **The dimension of the fixed set of `C_q` at a fixed point of the circle**: if the normal
representation at `x` is `∑ η^{m_i}`, then the component through `x` of the fixed set of the
subgroup of order `q ≥ 1` is a manifold of dimension `s + 2 #{i : q ∣ m_i}`, where `s` does not
depend on `q`. -/
theorem HasNormalRepresentation.exists_isLocallyEuclidean [T2Space X] [ContinuousSMul Circle X]
    (hS : IsLocallySmooth Circle X) {x : X} {r : ℕ} {m : Fin r → ℤ}
    (hx : HasNormalRepresentation x m) :
    ∃ s : ℕ, ∀ q : ℕ, q ≠ 0 → Cech.IsLocallyEuclidean
      (s + 2 * (Finset.univ.filter fun i => (q : ℤ) ∣ m i).card) (rootsComponent q x) := by
  obtain ⟨-, s, U, φ, hU, hxU, hUo, hφx, hφ⟩ := hx
  refine ⟨s, fun q hq => ?_⟩
  have hxF : ∀ g : Circle, g • x = x := fun g => by
    have h₁ : φ ⟨g • x, hU g ⟨x, hxU⟩⟩ = φ ⟨x, hxU⟩ := by
      rw [hφ g ⟨x, hxU⟩, hφx]
      refine Prod.ext (funext fun i => mul_zero _) rfl
    exact congrArg Subtype.val (φ.injective h₁)
  have hfix : ∀ y : U, (y : X) ∈ fixedPoints (Cech.circleRoots q) X ↔
      ∀ i, ¬ (q : ℤ) ∣ m i → (φ y).1 i = 0 := fun y => by
    constructor
    · intro hy i hi
      rw [← forall_circleRoots_zpow_eq_one_iff hq] at hi
      push Not at hi
      obtain ⟨g, hg⟩ := hi
      have h₁ := hφ g y
      have h₂ : (⟨(g : Circle) • (y : X), hU g y⟩ : U) = y := Subtype.ext (hy g)
      rw [h₂] at h₁
      have h₃ := congrFun (congrArg Prod.fst h₁) i
      by_contra h₄
      exact hg (Circle.coe_eq_one.1 ((mul_eq_right₀ h₄).1 h₃.symm))
    · intro hy g
      refine congrArg Subtype.val (φ.injective ((hφ g y).trans (Prod.ext (funext fun i => ?_) rfl)))
      by_cases h : (q : ℤ) ∣ m i
      · change ((g : Circle) ^ m i : Circle) * (φ y).1 i = _
        rw [(forall_circleRoots_zpow_eq_one_iff hq _).2 h g, Circle.coe_one, one_mul]
      · change _ * (φ y).1 i = (φ y).1 i
        rw [hy i h, mul_zero]
  let V : Set (fixedPoints (Cech.circleRoots q) X) := Subtype.val ⁻¹' U
  let e : V ≃ₜ {v : (Fin r → ℂ) × EuclideanSpace ℝ (Fin s) // ∀ i, ¬ (q : ℤ) ∣ m i → v.1 i = 0} :=
    { toFun := fun y => ⟨φ ⟨y.1.1, y.2⟩, (hfix ⟨y.1.1, y.2⟩).1 y.1.2⟩
      invFun := fun v => ⟨⟨(φ.symm v.1 : X), (hfix _).2 (by
        rw [φ.apply_symm_apply]; exact v.2)⟩, (φ.symm v.1).2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (congrArg (fun u : U => (u : X))
        (φ.symm_apply_apply ⟨y.1.1, y.2⟩)))
      right_inv := fun v => Subtype.ext (φ.apply_symm_apply v.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hV : Cech.IsOpenCell (s + 2 * (Finset.univ.filter fun i => (q : ℤ) ∣ m i).card) V :=
    ⟨hUo.preimage continuous_subtype_val, (nonempty_rootsCoordinates_homeomorph m q s).map
      fun f => (e.trans (rootsCoordinates m q s)).trans f⟩
  have hxF' : x ∈ fixedPoints (Cech.circleRoots q) X := fun g => hxF g
  have h₁ := (Cech.isLocallyEuclidean_connectedComponent (x := ⟨x, hxF'⟩) (fun z => by
    obtain ⟨W, -, k, -, hzW, -, -, ho, h, -⟩ :=
      (isLocallySmooth_circleRoots hS q).hasLinearFixedCells.exists_cell z.2
    exact ⟨k, _, ⟨ho, h⟩, hzW⟩) hV hxU).2
  exact h₁.homeomorph (connectedComponentHomeomorph hxF')

end TopComb.BorelCech
