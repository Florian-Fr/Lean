module

public import TopComb.KTheory.HopfInvariant.BottClasses
public import TopComb.KTheory.HopfInvariant.HopfSpace

/-!
# The square in the K-theory of the mapping cone of the Hopf construction

Let `X` be the mapping cone of the Hopf construction of a map `B : V × V → V` as in
`TopComb.KTheory.HopfSpace`, let `x ∈ K(X)` be an element which restricts to the Bott class of the
sphere `S^V ⊆ X`, and let `y ∈ K(X)` be the pullback of the Bott class of `S^{V ⊕ V}`. Then

  `x² = ± d₁ d₂ y`,

where `d₁` and `d₂` are the degrees of the maps `b ↦ B(s, b)` and `a ↦ B(a, s)` for a unit vector
`s` (`TopComb.KTheory.HopfSpace.exists_sq_eq`).

For the proof let `D₊` and `D₋` be the two hemispheres of the sphere `S(V ⊕ ℝ) ⊆ X`. The class `x`
comes from classes `x₁` of `X/D₊` and `x₂` of `X/D₋`. Hence `x²` is the pullback of the external
product of `x₁` and `x₂` under the diagonal `X → X/D₊ ∧ X/D₋`. This map factors through
`S^{V ⊕ V}`, and the maps `(a, b) ↦ [s a, b] ∧ [a, s b]`, `0 ≤ s ≤ 1`, are a homotopy from this
factor to the smash product of the maps given by the two axes of `V ⊕ V`.
-/

@[expose] public section

noncomputable section

open Metric Module Topology Filter Set unitInterval
open scoped OnePoint

namespace TopComb.KTheory

/-! ### Classes of quotients -/

/-- A class on a compact Hausdorff space whose restriction to a closed subspace `A ≠ ∅` is zero
comes from a class of rank zero on the quotient by `A`. -/
theorem exists_collapse_class {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) (hA' : A.Nonempty) {x : K X}
    (hx : pull (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) x = 0) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : CompactSpace Q) (_ : T2Space Q) (q₀ : Q)
      (c : C(X, Q)), (∀ a ∈ A, c a = q₀) ∧ ∃ y : K Q, K.rankAt q₀ y = 0 ∧ pull c y = x := by
  obtain ⟨a₀, ha₀⟩ := hA'
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let _ : MulAction OneElementGroup X :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let E : SubMulAction OneElementGroup X := ⟨A, fun _ _ h ↦ h⟩
  have h1 : T2Space (Collapse E) := AdjunctionSpace.t2Space hA continuous_const
  have h2 : CompactSpace (Collapse E) := by
    have h : Function.Surjective (Collapse.mk E) := fun z ↦ by
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨x, rfl⟩, ⟨a₀, Collapse.mk_of_mem ha₀⟩]
    exact h.compactSpace Collapse.continuous_mk
  let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let c : C(X, Collapse E) := ⟨Collapse.mk E, Collapse.continuous_mk⟩
  have hc : IsCollapse c (range j) (Collapse.pt E) := by
    refine PointedGSpace.isCollapse_of_compact c.continuous (fun z ↦ ?_) ?_ fun p p' h hp ↦ ?_
    · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨x, rfl⟩, ⟨a₀, Collapse.mk_of_mem ha₀⟩]
    · rintro _ ⟨a, rfl⟩
      exact Collapse.mk_of_mem a.2
    · exact (Collapse.mk_eq_mk_iff fun h' ↦ hp ⟨⟨p, h'⟩, rfl⟩).1 h
  obtain ⟨y, hy, hy'⟩ := exists_pull_eq_of_isCollapse (⟨a₀, ha₀⟩ : A) Subtype.val_injective hc hx
  exact ⟨Collapse E, inferInstance, h2, h1, Collapse.pt E, c, fun a ha ↦ Collapse.mk_of_mem ha,
    y, hy, hy'⟩

namespace HopfSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (B : BiradialMap V)

/-! ### The hemispheres -/

/-- The hemisphere `{∞} × {(v, t) : |v|² + t² = 1, ε t ≥ 0}` for a sign `ε`. -/
def hemisphere (ε : ℝ) : Set (HopfSpace B) := {x | x.1.1 = ∞ ∧ 0 ≤ ε * x.1.2.snd}

theorem isClosed_hemisphere (ε : ℝ) : IsClosed (hemisphere B ε) := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  have h := continuous_snd' (B := B)
  have h1 : Continuous fun x : HopfSpace B ↦ ε * x.1.2.snd := by fun_prop
  exact (isClosed_singleton.preimage continuous_fst').inter (isClosed_le continuous_const h1)

omit [FiniteDimensional ℂ V] in
theorem norm_snd_eq_one {x : HopfSpace B} (hx : x.1.1 = ∞) : ‖x.1.2‖ = 1 := by
  obtain ⟨p, ⟨a, b, h⟩ | h⟩ := x
  · refine absurd ((congrArg Prod.fst h).symm.trans hx) ?_
    rw [homPoint_one]
    exact OnePoint.coe_ne_infty _
  · exact h.2

/-- A class whose rank is zero on the sphere `S^V` restricts to zero on the hemispheres. -/
theorem pull_hemisphere {x : K (HopfSpace B)} (hx : ∀ u, K.rankAt (sphereIncl B u) x = 0) {ε : ℝ}
    (hε : ε * ε = 1) :
    pull (⟨Subtype.val, continuous_subtype_val⟩ : C(hemisphere B ε, HopfSpace B)) x = 0 := by
  have hs {v : V} (hv : v ∈ closedBall (0 : V) 1) : 0 ≤ 1 - ‖v‖ ^ 2 := by
    have := mem_closedBall_zero_iff.1 hv
    have := norm_nonneg v
    nlinarith
  let d : C(closedBall (0 : V) 1, HopfSpace B) :=
    ⟨fun v ↦ ⟨(∞, WithLp.toLp 2 (v.1, ε * √(1 - ‖v.1‖ ^ 2))), .inr ⟨rfl, by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      change ‖v.1‖ ^ 2 + ‖ε * √(1 - ‖v.1‖ ^ 2)‖ ^ 2 = 1 ^ 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hs v.2), sq ε, hε]
      ring⟩⟩, continuous_mk continuous_const (by fun_prop)⟩
  have : CompactSpace (closedBall (0 : V) 1) :=
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (closedBall (0 : V) 1) :=
    (convex_closedBall (0 : V) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h1 : pull d x = 0 := by
    let v₀ : closedBall (0 : V) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    rw [K.eq_rankAt_of_contractible v₀ (pull d x), K.rankAt_pull]
    obtain ⟨u, hu⟩ := (proj_eq_infty_iff B (d v₀)).1 rfl
    rw [← hu, hx, Int.cast_zero]
  have hn {y : HopfSpace B} (hy : y ∈ hemisphere B ε) : ‖y.1.2.fst‖ ^ 2 + y.1.2.snd ^ 2 = 1 := by
    have h2 := norm_snd_eq_one B hy.1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs,
      sq_abs, one_pow] at h2
    exact h2
  have hc := continuous_snd' (B := B)
  let r : C(hemisphere B ε, closedBall (0 : V) 1) := ⟨fun y ↦ ⟨y.1.1.2.fst,
    mem_closedBall_zero_iff.2 (by nlinarith [hn y.2, norm_nonneg y.1.1.2.fst])⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have h2 : (⟨Subtype.val, continuous_subtype_val⟩ : C(hemisphere B ε, HopfSpace B)) =
      d.comp r := by
    ext1 y
    refine HopfSpace.ext y.2.1 (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
    change y.1.1.2.snd = ε * √(1 - ‖y.1.1.2.fst‖ ^ 2)
    have h3 : 1 - ‖y.1.1.2.fst‖ ^ 2 = (ε * y.1.1.2.snd) ^ 2 := by
      rw [mul_pow, sq ε, hε, one_mul, ← hn y.2, add_sub_cancel_left]
    rw [h3, Real.sqrt_sq y.2.2, ← mul_assoc, hε, one_mul]
  rw [h2, pull_comp, RingHom.comp_apply, h1, map_zero]

end HopfSpace

/-! ### The axes -/

namespace BiradialMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : BiradialMap V)

/-- The radial map `b ↦ B(s, b)` for a unit vector `s`. -/
def left (s : V) (hs : ‖s‖ = 1) : RadialMap V V where
  toFun b := B.toFun (s, b)
  continuous_toFun := B.continuous_toFun.comp (by fun_prop)
  norm_map' b := by rw [B.norm_map', hs, one_mul]
  map_smul' r hr b := B.map_smul_right' r hr s b

/-- The map `(a, b) ↦ B(b, a)`. -/
def swap : BiradialMap V where
  toFun p := B.toFun p.swap
  continuous_toFun := B.continuous_toFun.comp continuous_swap
  norm_map' a b := (B.norm_map' b a).trans (mul_comm _ _)
  map_smul_left' r hr a b := B.map_smul_right' r hr b a
  map_smul_right' r hr a b := B.map_smul_left' r hr b a

theorem map_zero_left (b : V) : B.toFun (0, b) = 0 := by
  rw [← norm_eq_zero, B.norm_map', norm_zero, zero_mul]

end BiradialMap

namespace HopfSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (B : BiradialMap V)

omit [FiniteDimensional ℂ V] in
theorem axis_pos {s : V} (hs : ‖s‖ = 1) (t : ℝ) (b : V) :
    0 < ‖t • s‖ ^ 2 + ‖b‖ ^ 2 + (1 - t) ^ 2 := by
  rw [norm_smul, hs, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖b‖, sq_nonneg (t - 1 / 2)]

/-- The points `[t s : b : 1 - t]` and `(∞, (0, 1))`. For `t = 0` these are the points `(0, b)` of
the second axis, for `t = 1` they are the points `(∞, B(s, b))` of the sphere `S^V`. -/
def axisHomotopy (s : V) (hs : ‖s‖ = 1) (p : I × OnePoint V) : HopfSpace B :=
  p.2.elim (sphereIncl B ∞) fun b ↦ point B ((p.1 : ℝ) • s) b (1 - p.1) (axis_pos hs p.1 b)
    (sub_nonneg.2 p.1.2.2)

theorem continuous_axisHomotopy (s : V) (hs : ‖s‖ = 1) : Continuous (axisHomotopy B s hs) := by
  have : Nontrivial V := ⟨s, 0, fun h ↦ by rw [h, norm_zero] at hs; exact zero_ne_one hs⟩
  refine continuous_of_homPoint ?_
  have h (p : I × HalfSphere V) : 0 < ‖((p.1 : ℝ) * p.2.1.2) • s‖ ^ 2 + ‖p.2.1.1‖ ^ 2 +
      (p.2.1.2 * (1 - p.1)) ^ 2 := by
    obtain ⟨t, ⟨⟨b, r⟩, h1, h2⟩⟩ := p
    change ‖b‖ ^ 2 + r ^ 2 = 1 at h1
    change 0 < ‖((t : ℝ) * r) • s‖ ^ 2 + ‖b‖ ^ 2 + (r * (1 - t)) ^ 2
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : (1 : ℝ) / 2 ≤ (t : ℝ) ^ 2 + (1 - t) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    nlinarith [sq_nonneg ‖b‖, sq_nonneg r, mul_le_mul_of_nonneg_right h3 (sq_nonneg r)]
  refine Continuous.congr (continuous_point B (a := fun p : I × HalfSphere V ↦
    ((p.1 : ℝ) * p.2.1.2) • s) (b := fun p ↦ p.2.1.1) (r := fun p ↦ p.2.1.2 * (1 - p.1))
      (by fun_prop) (by fun_prop) (by fun_prop) h
        fun p ↦ mul_nonneg p.2.2.2 (sub_nonneg.2 p.1.2.2)) ?_
  rintro ⟨t, ⟨⟨b, r⟩, h1, h2⟩⟩
  change ‖b‖ ^ 2 + r ^ 2 = 1 at h1
  change 0 ≤ r at h2
  change _ = axisHomotopy B s hs (t, homPoint b r)
  rcases h2.eq_or_lt with rfl | hr
  · rw [homPoint_zero]
    refine HopfSpace.ext ?_ ?_
    · change homPoint (pair _ _) (0 * (1 - (t : ℝ))) = ∞
      rw [zero_mul, homPoint_zero]
    · change B.homValue (((t : ℝ) * 0) • s) b (0 * (1 - t)) = poleFun ∞
      have h3 : ‖b‖ ^ 2 = 1 := by simpa using h1
      rw [mul_zero, zero_smul, zero_mul, BiradialMap.homValue, BiradialMap.hopf, B.map_zero_left,
        h3, poleFun_infty]
      simp
  · rw [homPoint_of_ne b hr.ne']
    refine Eq.trans ?_ (point_smul B ((t : ℝ) • s) (r⁻¹ • b) (1 - t) hr ?_ ?_
      (axis_pos hs t _) (sub_nonneg.2 t.2.2))
    · refine HopfSpace.ext ?_ ?_
      · change homPoint (pair (((t : ℝ) * r) • s) b) _ = homPoint (pair (r • (t : ℝ) • s) _) _
        rw [smul_smul, smul_inv_smul₀ hr.ne', mul_comm r (t : ℝ)]
      · change B.homValue (((t : ℝ) * r) • s) b _ = B.homValue (r • (t : ℝ) • s) _ _
        rw [smul_smul, smul_inv_smul₀ hr.ne', mul_comm r (t : ℝ)]
    · have := h (t, ⟨(b, r), h1, h2⟩)
      rwa [smul_smul, smul_inv_smul₀ hr.ne', mul_comm r (t : ℝ)]
    · exact mul_nonneg hr.le (sub_nonneg.2 t.2.2)

/-- **The restriction to the second axis.** There is a map `j : S^V → X` with `j(b) = (0, b)` which
is homotopic to the composite of `b ↦ B(s, b)` and the inclusion of the sphere `S^V`. -/
theorem exists_axis (s : V) (hs : ‖s‖ = 1) : ∃ j : C(OnePoint V, HopfSpace B),
    j ∞ = sphereIncl B ∞ ∧ (∀ b : V, j b = cell B 0 b) ∧
      ∀ x, pull j x = pull (onePointRadialMap (B.left s hs)) (pull (sphereIncl B) x) := by
  let H : C(I × OnePoint V, HopfSpace B) := ⟨_, continuous_axisHomotopy B s hs⟩
  let j : C(OnePoint V, HopfSpace B) := ⟨fun u ↦ H (0, u), by fun_prop⟩
  refine ⟨j, rfl, fun b ↦ ?_, fun x ↦ ?_⟩
  · refine HopfSpace.ext ?_ ?_
    · change homPoint (pair ((0 : ℝ) • s) b) (1 - 0) = homPoint (pair 0 b) 1
      rw [zero_smul, sub_zero]
    · change B.homValue ((0 : ℝ) • s) b (1 - 0) = B.homValue 0 b 1
      rw [zero_smul, sub_zero]
  · have h : j.Homotopic ((sphereIncl B).comp (onePointRadialMap (B.left s hs))) := by
      refine ⟨⟨H, fun u ↦ rfl, fun u ↦ ?_⟩⟩
      induction u using OnePoint.rec with
      | infty => rfl
      | coe b =>
        refine HopfSpace.ext ?_ ?_
        · change homPoint (pair ((1 : ℝ) • s) b) (1 - 1) = ∞
          rw [sub_self, homPoint_zero]
        · change B.homValue ((1 : ℝ) • s) b (1 - 1) = poleFun ((B.toFun (s, b) : V) : OnePoint V)
          have h1 : ‖B.toFun (s, b)‖ = ‖b‖ := by rw [B.norm_map', hs, one_mul]
          rw [poleFun_coe, h1, one_smul, sub_self, BiradialMap.homValue, BiradialMap.hopf, hs]
          have h2 : (1 : ℝ) ^ 2 + ‖b‖ ^ 2 + 0 ^ 2 = ‖b‖ ^ 2 + 1 := by ring
          rw [h2]
          refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
          · change (‖b‖ ^ 2 + 1)⁻¹ • (2 : ℝ) • B.toFun (s, b) = _
            rw [smul_smul, inv_mul_eq_div]
          · change (‖b‖ ^ 2 + 1)⁻¹ * (‖b‖ ^ 2 - 1 ^ 2) = _
            rw [one_pow, inv_mul_eq_div]
    rw [pull_eq_of_homotopic h, pull_pull_apply]

/-! ### The exchange of the axes -/

/-- The exchange of the two summands of `V ⊕ V`. -/
def swapHomeomorph (V : Type*) [NormedAddCommGroup V] : Double V ≃ₜ Double V where
  toFun c := pair c.snd c.fst
  invFun c := pair c.snd c.fst
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism `((a, b), (v, t)) ↦ ((b, a), (v, -t))`. -/
def swap : C(HopfSpace B.swap, HopfSpace B) where
  toFun x := ⟨(OnePoint.map (swapHomeomorph V) x.1.1, WithLp.toLp 2 (x.1.2.fst, -x.1.2.snd)), by
    obtain ⟨p, ⟨a, b, rfl⟩ | ⟨h, h'⟩⟩ := x
    · refine .inl ⟨b, a, Prod.ext ?_ ?_⟩
      · change OnePoint.map _ (homPoint (pair a b) 1) = _
        rw [homPoint_one, homPoint_one]
        rfl
      · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · change (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2)⁻¹ • _ = (‖b‖ ^ 2 + ‖a‖ ^ 2 + 1 ^ 2)⁻¹ • _
          rw [add_comm (‖a‖ ^ 2)]
          rfl
        · change -((‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2)⁻¹ * (‖b‖ ^ 2 - ‖a‖ ^ 2)) =
            (‖b‖ ^ 2 + ‖a‖ ^ 2 + 1 ^ 2)⁻¹ * (‖a‖ ^ 2 - ‖b‖ ^ 2)
          rw [add_comm (‖a‖ ^ 2)]
          ring
    · refine .inr ⟨?_, ?_⟩
      · change OnePoint.map _ p.1 = _
        rw [h]
        rfl
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2] at h' ⊢
        change ‖p.2.fst‖ ^ 2 + ‖-p.2.snd‖ ^ 2 = 1 ^ 2
        rw [norm_neg]
        exact h'⟩
  continuous_toFun := by
    have := continuous_snd' (B := B.swap)
    exact continuous_mk ((swapHomeomorph V).onePointCongr.continuous.comp continuous_fst')
      (by fun_prop)

omit [FiniteDimensional ℂ V] in
theorem swap_cell (a b : V) : swap B (cell B.swap a b) = cell B b a := by
  refine HopfSpace.ext ?_ ?_
  · change OnePoint.map (swapHomeomorph V) (homPoint (pair a b) 1) = homPoint (pair b a) 1
    rw [homPoint_one, homPoint_one]
    rfl
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2)⁻¹ • _ = (‖b‖ ^ 2 + ‖a‖ ^ 2 + 1 ^ 2)⁻¹ • _
      rw [add_comm (‖a‖ ^ 2)]
      rfl
    · change -((‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 ^ 2)⁻¹ * (‖b‖ ^ 2 - ‖a‖ ^ 2)) =
        (‖b‖ ^ 2 + ‖a‖ ^ 2 + 1 ^ 2)⁻¹ * (‖a‖ ^ 2 - ‖b‖ ^ 2)
      rw [add_comm (‖a‖ ^ 2)]
      ring

variable (V) in
/-- The reflection `(v, t) ↦ (v, -t)` of `S^V ≅ S(V ⊕ ℝ)` acts on the Bott class by a sign. -/
theorem exists_reflection [Nontrivial V] : ∃ f : C(OnePoint V, OnePoint V), (∀ u, poleFun (f u) =
    WithLp.toLp 2 ((poleFun u).fst, -(poleFun u).snd)) ∧
      ∃ e : ℤ, e * e = 1 ∧ pull f (sphereBottK V) = e • sphereBottK V := by
  let P := poleHomeomorph V
  have hm (u : OnePoint V) : WithLp.toLp 2 ((poleFun u).fst, -(poleFun u).snd) ∈
      sphere (0 : WithLp 2 (V × ℝ)) 1 := by
    have h' := poleFun_mem u
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2] at h' ⊢
    change ‖(poleFun u).fst‖ ^ 2 + ‖-(poleFun u).snd‖ ^ 2 = 1 ^ 2
    rw [norm_neg]
    exact h'
  have hP (x) : poleFun (P.symm x) = x.1 := congrArg Subtype.val (P.apply_symm_apply x)
  let f : C(OnePoint V, OnePoint V) := ⟨fun u ↦ P.symm ⟨_, hm u⟩,
    P.symm.continuous.comp (Continuous.subtype_mk (by
      have := continuous_poleFun (V := V)
      fun_prop) _)⟩
  have hf (u) : poleFun (f u) = WithLp.toLp 2 ((poleFun u).fst, -(poleFun u).snd) := hP _
  refine ⟨f, hf, ?_⟩
  have hff : f.comp f = .id _ := by
    ext1 u
    refine poleFun_injective ((hf (f u)).trans ?_)
    rw [hf]
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl (neg_neg _))
  obtain ⟨e, he⟩ := exists_eq_smul_sphereBottK (u := pull f (sphereBottK V))
    (by rw [K.rankAt_pull, rankAt_sphereBottK])
  refine ⟨e, smul_sphereBottK_injective (V := V) ?_, he⟩
  have h1 := congrArg (pull f) he
  rw [pull_pull_apply, hff, pull_id, RingHom.id_apply, map_zsmul, he, smul_smul] at h1
  exact h1.symm.trans (one_smul ℤ _).symm

/-! ### The product formula -/

/-- Points of a finite-dimensional space tend to the point at infinity if and only if their norms
tend to infinity. -/
theorem tendsto_coe_infty_iff {E α : Type*} [NormedAddCommGroup E] [ProperSpace E] {l : Filter α}
    {c : α → E} : Tendsto (fun p ↦ (c p : OnePoint E)) l (𝓝 ∞) ↔
      Tendsto (fun p ↦ ‖c p‖) l atTop := by
  have h1 := tendsto_comap_iff (f := c) (g := OnePoint.some) (a := l) (c := 𝓝 (∞ : OnePoint E))
  have h2 := tendsto_comap_iff (f := c) (g := fun e : E ↦ ‖e‖) (a := l) (c := atTop)
  rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact] at h1
  rw [comap_norm_atTop, Metric.cobounded_eq_cocompact] at h2
  exact h1.symm.trans h2

/-- Points `(a, b)` of `V ⊕ V` which tend to infinity in the region `ε |b|² ≥ ε |a|²` have a limit
point in the corresponding hemisphere. -/
theorem exists_tendsto_cell {α : Type*} (g : Ultrafilter α) {a b : α → V} {ε : ℝ}
    (h : Tendsto (fun p ↦ ‖pair (a p) (b p)‖) g atTop)
    (h' : ∀ᶠ p in g, 0 ≤ ε * (‖b p‖ ^ 2 - ‖a p‖ ^ 2)) :
    ∃ x ∈ hemisphere B ε, Tendsto (fun p ↦ cell B (a p) (b p)) g (𝓝 x) := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  let y : α → HopfSpace B := fun p ↦ cell B (a p) (b p)
  have hy : Tendsto y g (𝓝 (g.map y).lim) := (g.map y).le_nhds_lim
  refine ⟨(g.map y).lim, ⟨?_, ?_⟩, hy⟩
  · refine tendsto_nhds_unique ((continuous_fst'.tendsto _).comp hy) ?_
    exact (tendsto_coe_infty_iff.2 h).congr fun p ↦ (homPoint_one (pair (a p) (b p))).symm
  · have hc := continuous_snd' (B := B)
    have h1 : Continuous fun x : HopfSpace B ↦ ε * x.1.2.snd := by fun_prop
    refine ge_of_tendsto ((h1.tendsto _).comp hy) (h'.mono fun p hp ↦ ?_)
    change 0 ≤ ε * ((‖a p‖ ^ 2 + ‖b p‖ ^ 2 + 1 ^ 2)⁻¹ * (‖b p‖ ^ 2 - ‖a p‖ ^ 2))
    rw [mul_left_comm]
    exact mul_nonneg (by positivity) hp

/-- **The square of a class `x ∈ K(X)`** which has rank zero on the sphere `S^V` is the pullback of
a class of `S^{V ⊕ V}`, whose pullback to `S^V × S^V` is the external product of the restrictions
of `x` to the two axes of `V ⊕ V`. -/
theorem exists_mul_self_eq {x : K (HopfSpace B)} (hx : ∀ u, K.rankAt (sphereIncl B u) x = 0)
    {j₁ j₂ : C(OnePoint V, HopfSpace B)} (h₁ : j₁ ∞ ∈ hemisphere B 1) (h₁' : ∀ b : V,
      j₁ b = cell B 0 b) (h₂ : j₂ ∞ ∈ hemisphere B (-1)) (h₂' : ∀ a : V, j₂ a = cell B a 0) :
    ∃ z : K (OnePoint (Double V)), x * x = pull (proj B) z ∧
      pull (sphereAddMap (WithLp.linearEquiv 2 ℂ (V × V)).symm) z =
        pull ContinuousMap.fst (pull j₁ x) * pull ContinuousMap.snd (pull j₂ x) := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  obtain ⟨Q₁, _, _, _, q₁, c₁, hc₁, x₁, hx₁, rfl⟩ := exists_collapse_class
    (isClosed_hemisphere B 1) ⟨_, h₁⟩ (pull_hemisphere B hx (one_mul 1))
  obtain ⟨Q₂, _, _, _, q₂, c₂, hc₂, x₂, hx₂, hx'⟩ := exists_collapse_class
    (isClosed_hemisphere B (-1)) ⟨_, h₂⟩ (pull_hemisphere B hx (by norm_num))
  obtain ⟨S, _, _, _, s₀, m, hm₁, hm₂, hm⟩ := exists_smash_eq_mul q₁ q₂
  obtain ⟨w, hw⟩ := hm x₁ x₂ hx₁ hx₂
  let M : I × OnePoint (Double V) → S := fun p ↦ p.2.elim s₀ fun c ↦
    m (c₁ (cell B ((p.1 : ℝ) • c.fst) c.snd), c₂ (cell B c.fst ((p.1 : ℝ) • c.snd)))
  have hM : Continuous M := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨s, u⟩
    induction u using OnePoint.rec with
    | coe c =>
      have h1 : IsOpenEmbedding (Prod.map id (↑) : I × Double V → I × OnePoint (Double V)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      refine (h1.continuousAt_iff (x := (s, c))).1 (Continuous.continuousAt ?_)
      have h2 : Continuous fun p : I × Double V ↦ cell B ((p.1 : ℝ) • p.2.fst) p.2.snd :=
        continuous_point B (by fun_prop) (by fun_prop) continuous_const _ _
      have h3 : Continuous fun p : I × Double V ↦ cell B p.2.fst ((p.1 : ℝ) • p.2.snd) :=
        continuous_point B (by fun_prop) (by fun_prop) continuous_const _ _
      exact m.continuous.comp ((c₁.continuous.comp h2).prodMk (c₂.continuous.comp h3))
    | infty =>
      refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg ↦ ?_
      change Tendsto M g (𝓝 s₀)
      by_cases h1 : ∀ᶠ p : I × OnePoint (Double V) in g, p.2 = ∞
      · refine tendsto_const_nhds.congr' (h1.mono fun p hp ↦ ?_)
        rw [show p = (p.1, ∞) from Prod.ext rfl hp]
        rfl
      rw [← Ultrafilter.eventually_not] at h1
      obtain ⟨c, hc⟩ : ∃ c : I × OnePoint (Double V) → Double V,
          ∀ᶠ p in g, p = (p.1, (c p : OnePoint (Double V))) := by
        refine ⟨fun p ↦ p.2.elim 0 id, h1.mono fun p hp ↦ ?_⟩
        obtain ⟨t, u⟩ := p
        obtain ⟨d, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
        rfl
      have h2 : Tendsto (fun p ↦ ‖c p‖) g atTop := tendsto_coe_infty_iff.1
        (((continuous_snd.tendsto (s, (∞ : OnePoint (Double V)))).mono_left hg).congr'
          (hc.mono fun p hp ↦ congrArg Prod.snd hp))
      refine Tendsto.congr' (hc.mono fun p hp ↦ (congrArg M hp).symm) ?_
      have h3 (d : I × OnePoint (Double V) → Double V)
          (hd : ∀ᶠ p in g, ‖c p‖ ^ 2 ≤ 2 * ‖d p‖ ^ 2) : Tendsto (fun p ↦ ‖d p‖) g atTop := by
        refine tendsto_atTop_mono' _ (hd.mono fun p hp ↦ ?_) (h2.atTop_div_const two_pos)
        nlinarith [norm_nonneg (c p), norm_nonneg (d p)]
      have h4 (t : I) (v : V) : ‖(t : ℝ) • v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        exact pow_le_pow_left₀ (mul_nonneg t.2.1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) t.2.2) 2
      let y₁ : I × OnePoint (Double V) → HopfSpace B := fun p ↦
        cell B ((p.1 : ℝ) • (c p).fst) (c p).snd
      let y₂ : I × OnePoint (Double V) → HopfSpace B := fun p ↦
        cell B (c p).fst ((p.1 : ℝ) • (c p).snd)
      suffices h : ∃ z₁ z₂, Tendsto y₁ g (𝓝 z₁) ∧ Tendsto y₂ g (𝓝 z₂) ∧
          m (c₁ z₁, c₂ z₂) = s₀ by
        obtain ⟨z₁, z₂, hz₁, hz₂, hz⟩ := h
        rw [← hz]
        exact (m.continuous.tendsto _).comp (((c₁.continuous.tendsto _).comp hz₁).prodMk_nhds
          ((c₂.continuous.tendsto _).comp hz₂))
      have hn (p) : ‖c p‖ ^ 2 = ‖(c p).fst‖ ^ 2 + ‖(c p).snd‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 _
      have h5 : ∀ᶠ p in g, ‖(c p).fst‖ ^ 2 ≤ ‖(c p).snd‖ ^ 2 ∨ ‖(c p).snd‖ ^ 2 ≤ ‖(c p).fst‖ ^ 2 :=
        .of_forall fun p ↦ le_total _ _
      rcases Ultrafilter.eventually_or.1 h5 with h5 | h5
      · obtain ⟨z, hz, hz'⟩ := exists_tendsto_cell B g (ε := 1)
          (a := fun p ↦ (p.1 : ℝ) • (c p).fst) (b := fun p ↦ (c p).snd)
          (h3 _ (h5.mono fun p hp ↦ by
            rw [hn, norm_pair_sq (V := V)]
            nlinarith [sq_nonneg ‖(p.1 : ℝ) • (c p).fst‖]))
          (h5.mono fun p hp ↦ by linarith [h4 p.1 (c p).fst])
        exact ⟨z, _, hz', (g.map y₂).le_nhds_lim, by rw [hc₁ z hz, hm₂]⟩
      · obtain ⟨z, hz, hz'⟩ := exists_tendsto_cell B g (ε := -1)
          (a := fun p ↦ (c p).fst) (b := fun p ↦ (p.1 : ℝ) • (c p).snd)
          (h3 _ (h5.mono fun p hp ↦ by
            rw [hn, norm_pair_sq (V := V)]
            nlinarith [sq_nonneg ‖(p.1 : ℝ) • (c p).snd‖]))
          (h5.mono fun p hp ↦ by linarith [h4 p.1 (c p).snd])
        exact ⟨_, z, (g.map y₁).le_nhds_lim, hz', by rw [hc₂ z hz, hm₁]⟩
  let M₁ : C(OnePoint (Double V), S) := ⟨fun u ↦ M (1, u), by fun_prop⟩
  let M₀ : C(OnePoint (Double V), S) := ⟨fun u ↦ M (0, u), by fun_prop⟩
  have hM₀ : M₀.Homotopic M₁ := ⟨⟨⟨M, hM⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  refine ⟨pull M₁ w, ?_, ?_⟩
  · have h : M₁.comp (proj B) = m.comp (c₁.prodMk c₂) := by
      ext1 y
      rcases eq_cell_or_eq_infty B y with ⟨a, b, rfl⟩ | hy
      · change M (1, homPoint (pair a b) 1) = m (c₁ (cell B a b), c₂ (cell B a b))
        rw [homPoint_one]
        change m (c₁ (cell B ((1 : ℝ) • a) b), c₂ (cell B a ((1 : ℝ) • b))) = _
        rw [one_smul, one_smul]
      · change M (1, y.1.1) = m (c₁ y, c₂ y)
        rw [hy]
        change s₀ = _
        rcases le_total 0 y.1.2.snd with ht | ht
        · rw [hc₁ y ⟨hy, by linarith⟩, hm₂]
        · rw [hc₂ y ⟨hy, by linarith⟩, hm₁]
    rw [pull_pull_apply, h, ← pull_pull_apply, hw, map_mul, pull_pull_apply, pull_pull_apply]
    exact congrArg (pull c₁ x₁ * ·) hx'.symm
  · have h : M₀.comp (sphereAddMap (WithLp.linearEquiv 2 ℂ (V × V)).symm) =
        m.comp (((c₁.comp j₁).comp .fst).prodMk ((c₂.comp j₂).comp .snd)) := by
      ext1 ⟨b, a⟩
      change _ = m (c₁ (j₁ b), c₂ (j₂ a))
      induction b using OnePoint.rec with
      | infty =>
        rw [hc₁ _ h₁, hm₂]
        change M (0, sphereAdd _ (a, ∞)) = M (0, ∞)
        rw [sphereAdd_infty_right]
      | coe b =>
        induction a using OnePoint.rec with
        | infty =>
          rw [hc₂ _ h₂, hm₁]
          rfl
        | coe a =>
          rw [h₁', h₂']
          change m (c₁ (cell B ((0 : ℝ) • a) b), c₂ (cell B a ((0 : ℝ) • b))) = _
          rw [zero_smul, zero_smul]
    have e₁ : pull ContinuousMap.fst (pull j₁ (pull c₁ x₁)) =
        pull (((c₁.comp j₁).comp .fst : C(OnePoint V × OnePoint V, Q₁))) x₁ := by
      rw [pull_pull_apply, pull_pull_apply]
      rfl
    have e₂ : pull ContinuousMap.snd (pull j₂ (pull c₁ x₁)) =
        pull (((c₂.comp j₂).comp .snd : C(OnePoint V × OnePoint V, Q₂))) x₂ := by
      rw [← hx', pull_pull_apply, pull_pull_apply]
      rfl
    rw [← pull_eq_of_homotopic hM₀, pull_pull_apply, h, ← pull_pull_apply, hw, map_mul,
      pull_pull_apply, pull_pull_apply, e₁, e₂]
    rfl

/-- **The square in the K-theory of the mapping cone of the Hopf construction.** If `x ∈ K(X)`
restricts to the Bott class of the sphere `S^V` and `y` is the pullback of the Bott class of
`S^{V ⊕ V}`, then `x² = ± d₁ d₂ y`, where `d₁` and `d₂` are the degrees of the maps `b ↦ B(s, b)`
and `a ↦ B(a, s)` for a unit vector `s`. -/
theorem exists_sq_eq {x : K (HopfSpace B)} (hx : pull (sphereIncl B) x = sphereBottK V) {s : V}
    (hs : ‖s‖ = 1) : ∃ e : ℤ, e * e = 1 ∧ x * x =
      (e * ((B.left s hs).degree * (B.swap.left s hs).degree)) •
        pull (proj B) (sphereBottK (Double V)) := by
  have : Nontrivial V := ⟨s, 0, fun h ↦ by rw [h, norm_zero] at hs; exact zero_ne_one hs⟩
  have hx' (u) : K.rankAt (sphereIncl B u) x = 0 := by
    rw [← K.rankAt_pull, hx, rankAt_sphereBottK]
  obtain ⟨j₁, h₁, h₁', hj₁⟩ := exists_axis B s hs
  obtain ⟨j₂, h₂, h₂', hj₂⟩ := exists_axis B.swap s hs
  obtain ⟨f, hf, e, he, hfe⟩ := exists_reflection V
  obtain ⟨z, hz, hz'⟩ := exists_mul_self_eq B hx' (j₁ := j₁) (j₂ := (swap B).comp j₂)
    (by
      rw [h₁]
      refine ⟨rfl, ?_⟩
      change (0 : ℝ) ≤ 1 * 1
      norm_num) h₁'
    (by
      change swap B (j₂ ∞) ∈ _
      rw [h₂]
      refine ⟨rfl, ?_⟩
      change (0 : ℝ) ≤ -1 * -1
      norm_num) fun a ↦ (congrArg (swap B) (h₂' a)).trans (swap_cell B 0 a)
  have h1 : pull j₁ x = (B.left s hs).degree • sphereBottK V := by
    rw [hj₁, hx, pull_radialMap_sphereBottK]
  have h2 : pull ((swap B).comp j₂) x = (e * (B.swap.left s hs).degree) • sphereBottK V := by
    have h3 : (swap B).comp (sphereIncl B.swap) = (sphereIncl B).comp f := by
      ext1 u
      exact HopfSpace.ext rfl (hf u).symm
    rw [← pull_pull_apply, hj₂, pull_pull_apply (sphereIncl B.swap), h3, ← pull_pull_apply, hx,
      hfe, map_zsmul, pull_radialMap_sphereBottK, smul_smul]
  have h3 : K.rankAt (∞ : OnePoint (Double V)) z = 0 := by
    have h4 := congrArg (K.rankAt (sphereIncl B ∞)) hz
    rw [map_mul, hx', zero_mul, K.rankAt_pull] at h4
    exact h4.symm
  obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK h3
  rw [map_zsmul, pull_sphereAdd_sphereBottK, h1, h2, map_zsmul, map_zsmul, smul_mul_smul_comm]
    at hz'
  refine ⟨e, he, ?_⟩
  rw [hz, map_zsmul, smul_mul_sphereBottK_injective hz', mul_left_comm]

end HopfSpace

end TopComb.KTheory
