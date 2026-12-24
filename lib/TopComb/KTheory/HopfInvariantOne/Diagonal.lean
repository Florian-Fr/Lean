module

public import TopComb.KTheory.HopfInvariantOne.TwoCellSpaces

/-!
# The reduced diagonal of a sphere with one cell attached

Let `T` be the space which is obtained from the sphere `S^V` by attaching a cell of dimension at
least two. The reduced diagonal `T → T ∧ T` factors up to homotopy through `S^V ∧ S^V`.

* `TopComb.KTheory.TwoCellSpace.Diagonal`: two self-maps `u₁` and `u₂` of `T`, homotopic to the
  identity, such that for every point `t` either both images `u₁(t)` and `u₂(t)` lie in `S^V`, or
  one of them is the point at infinity of `S^V`, and the resulting map `F : T → S^V ∧ S^V`.
* `TopComb.KTheory.TwoCellSpace.exists_diagonal`: such data exist, and `F` is homotopic to a map
  which is constant on `S^V`.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set Metric
open scoped OnePoint unitInterval

namespace TopComb.KTheory

namespace TwoCellSpace

variable {V E T W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space T]
  (X : TwoCellSpace V E T)

/-- The function `[0, 1] → [0, 1]` which is `1` up to `2 / 3` and then decreases to `0`. -/
def innerTime (r : ℝ) : I := projIcc 0 1 zero_le_one (3 - 3 * r)

/-- The function `[0, 1] → [0, 1]` which increases up to `1 / 3` and is `1` from there on. -/
def outerTime (r : ℝ) : I := projIcc 0 1 zero_le_one (3 * r)

@[fun_prop]
theorem continuous_innerTime : Continuous innerTime := continuous_projIcc.comp (by fun_prop)

@[fun_prop]
theorem continuous_outerTime : Continuous outerTime := continuous_projIcc.comp (by fun_prop)

theorem innerTime_of_le {r : ℝ} (h : r ≤ 2 / 3) : innerTime r = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem innerTime_of_ge {r : ℝ} (h : 1 ≤ r) : innerTime r = 0 :=
  projIcc_of_le_left _ (by linarith)

theorem outerTime_of_ge {r : ℝ} (h : 1 / 3 ≤ r) : outerTime r = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem outerTime_of_le {r : ℝ} (h : r ≤ 0) : outerTime r = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- A homotopy `H` of the sphere `∂D` with `H₀ = id` gives a self-map of `T` which is homotopic to
the identity and which maps `ρ θ` to `H(t(ρ), θ)` for `ρ ≥ 1 / 3`, where `t(ρ)` is one up to
`ρ = 2 / 3` and zero for `ρ = 1`. -/
theorem exists_pushSelfMap (H : C(I × sphere (0 : E) 1, sphere (0 : E) 1))
    (hH : ∀ x, H (0, x) = x) : ∃ u : C(T, T), u.Homotopic (.id T) ∧
      (∀ v, u (X.base v) = X.base v) ∧
      (∀ (r : I) x, 1 / 3 ≤ (r : ℝ) →
        u (X.cell (polar E (r, x))) = X.base (X.attach (H (innerTime r, x)))) ∧
      ∀ (r : I) x, (r : ℝ) ≤ 1 / 3 → H (1, x) = X.pt →
        u (X.cell (polar E (r, x))) = X.base ∞ := by
  let R : I × (I × sphere (0 : E) 1) → closedBall (0 : E) 1 := fun p ↦
    ⟨(p.1 : ℝ) • (p.2.1 : ℝ) • (p.2.2 : E) + (1 - (p.1 : ℝ)) •
      ((outerTime p.2.1 : ℝ) • (H (innerTime p.2.1, p.2.2) : E) +
        (1 - (outerTime p.2.1 : ℝ)) • (X.pt : E)), by
      have h1 := convex_closedBall (0 : E) 1
      have hs (x : sphere (0 : E) 1) : (x : E) ∈ closedBall (0 : E) 1 :=
        sphere_subset_closedBall x.2
      exact h1 (polar E p.2).2 (h1 (hs _) (hs _) (outerTime p.2.1).2.1
        (sub_nonneg.2 (outerTime p.2.1).2.2) (add_sub_cancel _ _)) p.1.2.1
        (sub_nonneg.2 p.1.2.2) (add_sub_cancel _ _)⟩
  have hR : Continuous R := Continuous.subtype_mk (by fun_prop) _
  have hR1 (s : I) (r : I) (x : sphere (0 : E) 1) (hr : 1 / 3 ≤ (r : ℝ)) :
      (R (s, (r, x)) : E) = (s : ℝ) • (r : ℝ) • (x : E) +
        (1 - (s : ℝ)) • (H (innerTime r, x) : E) := by
    change (s : ℝ) • (r : ℝ) • (x : E) + (1 - (s : ℝ)) • ((outerTime r : ℝ) • _ + _) = _
    rw [outerTime_of_ge hr, Icc.coe_one, one_smul, sub_self, zero_smul, add_zero]
  have hR2 (s : I) (x : sphere (0 : E) 1) : R (s, (1, x)) = polar E (1, x) := by
    refine Subtype.ext ?_
    rw [hR1 s 1 x (by norm_num), innerTime_of_ge Icc.coe_one.ge, hH, coe_polar, Icc.coe_one,
      one_smul, ← add_smul, add_sub_cancel, one_smul]
  obtain ⟨F, h1, h2⟩ := X.exists_desc (P := I) (Z := T) ⟨fun p ↦ X.base p.2, by fun_prop⟩
    ⟨fun p ↦ X.cell (R p), X.cell.continuous.comp hR⟩
    (fun s x ↦ (congrArg X.cell (hR2 s x)).trans (X.cell_polar_one x)) fun s x y ↦
      congrArg X.cell (Subtype.ext (by
        change (s : ℝ) • ((0 : I) : ℝ) • (x : E) + (1 - (s : ℝ)) • ((outerTime _ : ℝ) • _ + _) =
          (s : ℝ) • ((0 : I) : ℝ) • (y : E) + (1 - (s : ℝ)) • ((outerTime _ : ℝ) • _ + _)
        rw [outerTime_of_le Icc.coe_zero.le, Icc.coe_zero]
        simp only [zero_smul]))
  refine ⟨⟨fun t ↦ F (0, t), by fun_prop⟩, ⟨⟨F, fun t ↦ rfl, fun t ↦ ?_⟩⟩, fun v ↦ h1 0 v,
    fun r x hr ↦ ?_, fun r x hr hx ↦ ?_⟩
  · rcases X.base_or_polar t with ⟨v, rfl⟩ | ⟨r, x, -, rfl⟩
    · exact h1 1 v
    · refine (h2 1 r x).trans (congrArg X.cell (Subtype.ext ?_))
      change ((1 : I) : ℝ) • (r : ℝ) • (x : E) + (1 - ((1 : I) : ℝ)) • _ = _
      rw [Icc.coe_one, sub_self, zero_smul, add_zero, one_smul, coe_polar]
  · refine (h2 0 r x).trans (Eq.trans (congrArg X.cell (Subtype.ext ?_)) (X.cell_coe _))
    rw [hR1 0 r x hr, Icc.coe_zero, zero_smul, zero_add, sub_zero, one_smul]
  · refine (h2 0 r x).trans (Eq.trans (congrArg X.cell (Subtype.ext ?_))
      ((X.cell_coe X.pt).trans (congrArg X.base X.attach_pt)))
    change ((0 : I) : ℝ) • (r : ℝ) • (x : E) + (1 - ((0 : I) : ℝ)) •
      ((outerTime r : ℝ) • (H (innerTime r, x) : E) + (1 - (outerTime r : ℝ)) • (X.pt : E)) = _
    rw [innerTime_of_le (by linarith), hx, ← add_smul, add_sub_cancel, one_smul, Icc.coe_zero,
      zero_smul, zero_add, sub_zero, one_smul]

/-- **A factorization of the reduced diagonal through `S^V ∧ S^V`.** Identify `S^V ∧ S^V` with
`S^W` by an isomorphism `φ : V ⊕ V ≅ W`. The data are two maps `u₁, u₂ : T → T`, homotopic to the
identity, and a map `F : T → S^W` such that for the points `t` of an open set `P ⊇ S^V` the images
`u₁(t) = v₁` and `u₂(t) = v₂` are in `S^V` and `F(t) = v₁ ∧ v₂`, and for the other points `t` one of
the points `u₁(t)` and `u₂(t)` is `∞ ∈ S^V`, and `F(t) = ∞`. -/
structure Diagonal (φ : (V × V) ≃ₗ[ℝ] W) where
  /-- The first self-map. -/
  fst : C(T, T)
  /-- The second self-map. -/
  snd : C(T, T)
  /-- The map to `S^V ∧ S^V`. -/
  toSmash : C(T, OnePoint W)
  /-- The open set on which both self-maps have values in `S^V`. -/
  carrier : Set T
  isOpen_carrier : IsOpen carrier
  fst_homotopic : fst.Homotopic (.id T)
  snd_homotopic : snd.Homotopic (.id T)
  base_mem : ∀ v, X.base v ∈ carrier
  fst_base : ∀ v, fst (X.base v) = X.base v
  snd_base : ∀ v, snd (X.base v) = X.base v
  of_mem : ∀ t ∈ carrier, ∃ v₁ v₂, fst t = X.base v₁ ∧ snd t = X.base v₂ ∧
    toSmash t = sphereAdd φ (v₁, v₂)
  of_notMem : ∀ t ∉ carrier, toSmash t = ∞ ∧ (fst t = X.base ∞ ∨ snd t = X.base ∞)

/-- **The reduced diagonal factors through `S^V ∧ S^V`** for `dim E ≥ 2` and `V ≠ 0`, and the map
`F : T → S^V ∧ S^V` can be chosen homotopic to a map `F'` with `F'(S^V) = ∞`. -/
theorem exists_diagonal [Nontrivial V] [FiniteDimensional ℝ W] (hE : 2 ≤ finrank ℝ E)
    (φ : (V × V) ≃ₗ[ℝ] W) : ∃ (D : X.Diagonal φ) (F' : C(T, OnePoint W)),
      D.toSmash.Homotopic F' ∧ ∀ v, F' (X.base v) = ∞ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  obtain ⟨H₁, H₂, h₁, h₂, h₃⟩ := exists_sphere_pinch hE X.pt
  obtain ⟨u₁, hu₁, a₁, b₁, c₁⟩ := X.exists_pushSelfMap H₁ h₁
  obtain ⟨u₂, hu₂, a₂, b₂, c₂⟩ := X.exists_pushSelfMap H₂ h₂
  obtain ⟨G, g₀, g₁⟩ := exists_diagonal_homotopy φ
  -- the homotopy on the cell
  let A : ℝ × sphere (0 : E) 1 → OnePoint W := fun p ↦ sphereAdd φ
    (X.attach (H₁ (innerTime p.1, p.2)), X.attach (H₂ (innerTime p.1, p.2)))
  have hA : Continuous A := (continuous_sphereAdd φ).comp (by fun_prop)
  let B : ℝ × sphere (0 : E) 1 → OnePoint W := fun p ↦
    G (projIcc 0 1 zero_le_one (p.1 - 1), X.attach p.2)
  have hB : Continuous B := G.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop))
  let K : ℝ × sphere (0 : E) 1 → OnePoint W := fun p ↦ if p.1 ≤ 1 then A p else B p
  have hK : Continuous K := by
    refine Continuous.if_le hA hB continuous_fst continuous_const fun p hp ↦ ?_
    change sphereAdd φ _ = G _
    rw [innerTime_of_ge hp.ge, h₁, h₂, hp, sub_self, projIcc_left]
    exact (g₀ _).symm
  have hK0 (r : ℝ) (hr : r ≤ 2 / 3) (x : sphere (0 : E) 1) : K (r, x) = ∞ := by
    have h : K (r, x) = A (r, x) := ite_eq_left (by change r ≤ 1; linarith)
    rw [h]
    refine (sphereAdd_eq_infty_iff φ _).2 ?_
    change X.attach (H₁ (innerTime r, x)) = ∞ ∨ X.attach (H₂ (innerTime r, x)) = ∞
    rw [innerTime_of_le hr]
    exact (h₃ x).imp (fun h ↦ (congrArg X.attach h).trans X.attach_pt)
      fun h ↦ (congrArg X.attach h).trans X.attach_pt
  obtain ⟨Φ, k₁, k₂⟩ := X.exists_desc (P := I) G
    ⟨fun p ↦ K ((p.2.1 : ℝ) * (1 + (p.1 : ℝ)), p.2.2), hK.comp (by fun_prop)⟩ (fun s x ↦ by
      change K (((1 : I) : ℝ) * (1 + (s : ℝ)), x) = G (s, X.attach x)
      rw [Icc.coe_one, one_mul]
      by_cases hs : (s : ℝ) = 0
      · obtain rfl : s = 0 := Subtype.ext hs
        have h : K (1 + ((0 : I) : ℝ), x) = A (1 + ((0 : I) : ℝ), x) :=
          ite_eq_left (by change 1 + ((0 : I) : ℝ) ≤ 1; rw [Icc.coe_zero, add_zero])
        rw [h, g₀, Icc.coe_zero, add_zero]
        change sphereAdd φ (X.attach (H₁ (innerTime 1, x)), X.attach (H₂ (innerTime 1, x))) = _
        rw [innerTime_of_ge le_rfl, h₁, h₂]
      · have h : K (1 + (s : ℝ), x) = B (1 + (s : ℝ), x) := ite_eq_right (by
          change ¬ 1 + (s : ℝ) ≤ 1
          have := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          linarith)
        rw [h]
        change G (projIcc 0 1 zero_le_one (1 + (s : ℝ) - 1), X.attach x) = _
        rw [add_sub_cancel_left, projIcc_val]) fun s x y ↦ by
      change K (((0 : I) : ℝ) * (1 + (s : ℝ)), x) = K (((0 : I) : ℝ) * (1 + (s : ℝ)), y)
      rw [Icc.coe_zero, zero_mul, hK0 0 (by norm_num), hK0 0 (by norm_num)]
  have hF (r : I) (x : sphere (0 : E) 1) : Φ (0, X.cell (polar E (r, x))) = K ((r : ℝ), x) := by
    refine (k₂ 0 r x).trans ?_
    change K ((r : ℝ) * (1 + ((0 : I) : ℝ)), x) = _
    rw [Icc.coe_zero, add_zero, mul_one]
  let C : Set T := X.cell '' {x | ‖(x : E)‖ ≤ 1 / 3}
  have hC : IsClosed C := (IsCompact.image (isClosed_le (by fun_prop)
    continuous_const).isCompact X.cell.continuous).isClosed
  refine ⟨⟨u₁, u₂, ⟨fun t ↦ Φ (0, t), by fun_prop⟩, Cᶜ, hC.isOpen_compl, hu₁, hu₂, ?_, a₁, a₂,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ⟨fun t ↦ Φ (1, t), by fun_prop⟩,
    ⟨⟨Φ, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, fun v ↦ (k₁ 1 v).trans (g₁ v)⟩
  · rintro v ⟨x, hx, h⟩
    exact X.cell_ne_base x v (lt_of_le_of_lt hx (by norm_num)) h
  · rcases X.base_or_polar t with ⟨v, rfl⟩ | ⟨r, x, -, rfl⟩
    · exact ⟨v, v, a₁ v, a₂ v, (k₁ 0 v).trans (g₀ v)⟩
    · have hr : 1 / 3 ≤ (r : ℝ) := by
        by_contra h
        exact ht ⟨_, by rw [mem_ofPred_eq, norm_polar]; exact (not_le.1 h).le, rfl⟩
      exact ⟨_, _, b₁ r x hr, b₂ r x hr, (hF r x).trans (ite_eq_left r.2.2)⟩
  · obtain ⟨y, hy, rfl⟩ := not_not.1 ht
    obtain ⟨r, x, rfl⟩ := exists_polar_eq X.pt y
    rw [mem_ofPred_eq, norm_polar] at hy
    exact ⟨(hF r x).trans (hK0 _ (by linarith) x), (h₃ x).imp (c₁ r x hy) (c₂ r x hy)⟩

end TwoCellSpace

end TopComb.KTheory
