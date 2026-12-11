module

public import TopComb.MW.PLB.Finger.Map
public import TopComb.PLTop.Codim

@[expose] public section

/-!
# Generic choices for the fingers

* `TopComb.MW.L4.Finger.exists_affine_ball`: a PL map of the cube is affine on a small closed ball in
  the open cube (Baire: one cell of a finite closed cover of the open cube has interior there).
* `TopComb.MW.L4.Finger.dimLE_image`: the image of the cube by a PL map has dimension `≤ n` (2612's
  `DimLE`: covered by finitely many affine subspaces of dimension `≤ n`).
* `TopComb.MW.L4.Finger.exists_mem_ball_not_mem`: a set of dimension `< d` misses a point of every ball.
* `TopComb.MW.L4.Finger.exists_corners`: generic two-segment paths `pᵢ → cᵢ → mᵢ`, chosen one after the
  other, each avoiding (except at its endpoints) a given set of codimension `≥ 2` and all the
  earlier paths (2612's `exists_two_segment_avoiding`).
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Metric Module TopComb

/-! ### An affine ball -/

/-- `A x = A y + A.contLinear (x − y)`. -/
theorem continuousAffineMap_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ᴬ[ℝ] F) (x y : E) :
    A x = A y + A.contLinear (x - y) := by
  have := A.toAffineMap.linear_apply_vsub x y
  simp only [vsub_eq_sub] at this
  rw [ContinuousAffineMap.coe_contLinear, ← ContinuousAffineMap.coe_toAffineMap A, this]
  abel

/-- **A PL map is affine on a small closed ball in the open cube.** -/
theorem exists_affine_ball {n d : ℕ} {f : (Fin n → ℝ) → Fin d → ℝ}
    (hf : TauCeti.IsPiecewiseAffineOn f (closedBall 0 1)) :
    ∃ (x₀ : Fin n → ℝ) (ε : ℝ) (B : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)), 0 < ε ∧
      closedBall x₀ ε ⊆ ball 0 1 ∧ ∀ x ∈ closedBall x₀ ε, f x = f x₀ + B (x - x₀) := by
  obtain ⟨N, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  -- the cells, completed by the outside of the open ball, cover everything
  let C' : Fin N → Set (Fin n → ℝ) := fun k => C k ∪ (ball 0 1)ᶜ
  have hne : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hcov (mem_closedBall_self zero_le_one : (0 : Fin n → ℝ) ∈ closedBall 0 1)
    simp at this
  have hcl : ∀ k, IsClosed (C' k) := fun k => (hC k).isClosed.union isOpen_ball.isClosed_compl
  have hU : ⋃ k, C' k = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ball (0 : Fin n → ℝ) 1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (ball_subset_closedBall hx))
      exact mem_iUnion.2 ⟨k, Or.inl hk⟩
    · exact mem_iUnion.2 ⟨Classical.arbitrary _, Or.inr hx⟩
  have hdense := dense_iUnion_interior_of_closed hcl hU
  obtain ⟨y, hyB, hyU⟩ := hdense.inter_open_nonempty (ball 0 1) isOpen_ball
    ⟨0, mem_ball_self one_pos⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hyU
  -- the open set `interior C'ₖ ∩ ball` lies in `Cₖ`
  have hsub : interior (C' k) ∩ ball 0 1 ⊆ C k := fun x ⟨hx1, hx2⟩ =>
    (interior_subset hx1).resolve_right (not_not.2 hx2)
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_ball) y ⟨hk, hyB⟩
  refine ⟨y, ε' / 2, (A k).contLinear, by linarith, fun x hx => (hball (closedBall_subset_ball
    (by linarith) hx)).2, fun x hx => ?_⟩
  have hx' : x ∈ C k := hsub (hball (closedBall_subset_ball (by linarith) hx))
  have hy' : y ∈ C k := hsub (hball (mem_ball_self hε'))
  have hxB : x ∈ closedBall (0 : Fin n → ℝ) 1 :=
    ball_subset_closedBall (hball (closedBall_subset_ball (by linarith) hx)).2
  rw [heq k ⟨hxB, hx'⟩, heq k ⟨ball_subset_closedBall hyB, hy'⟩]
  exact continuousAffineMap_eq _ _ _

/-! ### Dimension of PL images -/

theorem dimLE_image {n d : ℕ} {f : (Fin n → ℝ) → Fin d → ℝ} {S : Set (Fin n → ℝ)}
    (hf : TauCeti.IsPiecewiseAffineOn f S) : DimLE (f '' S) n := by
  obtain ⟨N, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  refine ⟨N, fun k => (⊤ : AffineSubspace ℝ (Fin n → ℝ)).map (A k).toAffineMap, ?_, fun k => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [heq k ⟨hx, hk⟩]
    exact AffineSubspace.mem_map.2 ⟨x, AffineSubspace.mem_top _ _ _, rfl⟩
  · rw [AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top]
    have := LinearMap.finrank_range_le (A k).toAffineMap.linear
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this

/-- A segment has dimension `≤ 1`. -/
theorem dimLE_segment {d : ℕ} (a b : Fin d → ℝ) : DimLE (segment ℝ a b) 1 := by
  refine dimLE_of_subset (P := affineSpan ℝ {a, b}) ?_ ?_
  · rw [← convexHull_pair]
    exact convexHull_subset_affineSpan _
  · rw [direction_affineSpan, vectorSpan_pair]
    have := finrank_span_le_card (R := ℝ) ({a -ᵥ b} : Set (Fin d → ℝ))
    rw [Set.toFinset_singleton, Finset.card_singleton] at this
    exact_mod_cast this

/-- A point has dimension `≤ 0`. -/
theorem dimLE_singleton {d : ℕ} (a : Fin d → ℝ) : DimLE ({a} : Set (Fin d → ℝ)) 0 :=
  dimLE_of_subset (P := affineSpan ℝ {a}) (subset_affineSpan _ _) (by
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]; rfl)

/-- A coordinate hyperplane has dimension `≤ d − 1`. -/
theorem dimLE_hyperplane {d : ℕ} (a : Fin d) (b : ℝ) :
    DimLE {z : Fin d → ℝ | z a = b} (d - 1 : ℕ) := by
  let K : Submodule ℝ (Fin d → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a)
  have hd : 0 < d := Fin.pos a
  refine dimLE_of_subset (P := AffineSubspace.mk' (Pi.single a b : Fin d → ℝ) K) (fun z hz => ?_) ?_
  · change z ∈ AffineSubspace.mk' (Pi.single a b : Fin d → ℝ) K
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    have hz' : z a = b := hz
    simp [hz']
  · rw [AffineSubspace.direction_mk']
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a)
    have h2 : finrank ℝ (LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a))
        = 1 := by
      rw [LinearMap.range_eq_top.2 (fun t => ⟨Pi.single a t, by simp⟩), finrank_top,
        Module.finrank_self]
    rw [h2, Module.finrank_fin_fun] at h1
    have : finrank ℝ K = d - 1 := by
      change finrank ℝ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a)) = _
      omega
    rw [this]

/-! ### Avoiding sets of low dimension -/

/-- **A set of dimension `< d` misses a point of every ball.** -/
theorem exists_mem_ball_not_mem {d : ℕ} {S : Set (Fin d → ℝ)} {k : ℤ} (hS : DimLE S k)
    (hk : k < d) (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) : ∃ c ∈ ball z r, c ∉ S := by
  obtain ⟨N, P, hSP, hP⟩ := hS
  have hO : ∀ v ∈ (⊤ : Submodule ℝ (Fin d → ℝ)), ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      z + t • v ∈ ball z r := fun v _ => by
    refine ⟨r / (‖v‖ + 1), div_pos hr (by positivity), fun t ht => ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
    calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht.1, norm_nonneg v]
      _ < r / (‖v‖ + 1) * (‖v‖ + 1) := by
        exact mul_lt_mul_of_pos_right ht.2 (by positivity)
      _ = r := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c, hc, hcP⟩ := exists_mem_forall_not_mem hO P fun i h => by
    have h1 := Submodule.finrank_mono h
    rw [finrank_top, Module.finrank_fin_fun] at h1
    have := hP i
    omega
  exact ⟨c, hc, fun hcS => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP hcS)
    exact hcP i hi⟩

/-! ### Generic corners -/

/-- The two-segment path `p → c → m`. -/
def path2 {d : ℕ} (p c m : Fin d → ℝ) : Set (Fin d → ℝ) := segment ℝ p c ∪ segment ℝ c m

theorem dimLE_path2 {d : ℕ} (p c m : Fin d → ℝ) : DimLE (path2 p c m) 1 :=
  (dimLE_segment p c).union (dimLE_segment c m)

/-- **Generic corners, chosen one after the other**: for `d ≥ 3`, each path `pᵢ → cᵢ → mᵢ` with
`cᵢ ∈ Oᵢ` misses `Sᵢ` (of dimension `≤ d − 2`) and the earlier paths, except at `pᵢ` and `mᵢ`. -/
theorem exists_corners {d N : ℕ} (hd : 3 ≤ d) (p m : Fin N → Fin d → ℝ)
    (O : Fin N → Set (Fin d → ℝ)) (hO : ∀ i, IsOpen (O i)) (hOne : ∀ i, (O i).Nonempty)
    (S : Fin N → Set (Fin d → ℝ)) (hS : ∀ i, DimLE (S i) (d - 2 : ℕ)) :
    ∃ c : Fin N → Fin d → ℝ, ∀ i, c i ∈ O i ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap (p i) (c i) t ∉
        S i ∪ ⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c i') (m i')) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap (c i) (m i) t ∉
        S i ∪ ⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c i') (m i') := by
  -- the property of index `i`, which depends on `c` only through `c i'`, `i' ≤ i`
  let good : (Fin N → Fin d → ℝ) → Fin N → Prop := fun c i => c i ∈ O i ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap (p i) (c i) t ∉
        S i ∪ ⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c i') (m i')) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap (c i) (m i) t ∉
        S i ∪ ⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c i') (m i')
  have hgood : ∀ (c c' : Fin N → Fin d → ℝ) (i : Fin N), (∀ i', i' ≤ i → c' i' = c i') →
      good c i → good c' i := by
    intro c c' i hcc ⟨h1, h2, h3⟩
    have hU : (⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c' i') (m i')) =
        ⋃ i' ∈ {i' : Fin N | i' < i}, path2 (p i') (c i') (m i') := by
      refine iUnion₂_congr fun i' hi' => ?_
      rw [hcc i' (le_of_lt hi')]
    dsimp only [good]
    rw [hU, hcc i le_rfl]
    exact ⟨h1, h2, h3⟩
  suffices ∀ K ≤ N, ∃ c : Fin N → Fin d → ℝ, ∀ i : Fin N, i.1 < K → good c i by
    obtain ⟨c, hc⟩ := this N le_rfl
    exact ⟨c, fun i => hc i i.2⟩
  intro K hK
  induction K with
  | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    let i₀ : Fin N := ⟨K, by omega⟩
    let S' := S i₀ ∪ ⋃ i' ∈ {i' : Fin N | i' < i₀}, path2 (p i') (c i') (m i')
    have hS' : DimLE S' (d - 2 : ℕ) := by
      refine (hS i₀).union (DimLE.biUnion (toFinite _) fun i' _ => ?_)
      exact (dimLE_path2 _ _ _).mono subset_rfl (by omega)
    obtain ⟨c₀, hc₀⟩ := hOne i₀
    have hOv : ∀ v ∈ (⊤ : Submodule ℝ (Fin d → ℝ)), ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
        c₀ + t • v ∈ O i₀ := fun v _ => by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO i₀) c₀ hc₀
      refine ⟨r / (‖v‖ + 1), div_pos hr (by positivity), fun t ht => hball ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht.1, norm_nonneg v]
        _ < r / (‖v‖ + 1) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht.2 (by positivity)
        _ = r := div_mul_cancel₀ _ (by positivity)
    obtain ⟨c', hc'O, hc'1, hc'2⟩ := exists_two_segment_avoiding hOv hS'
      (by rw [finrank_top, Module.finrank_fin_fun]; omega) (p i₀) (m i₀)
    refine ⟨Function.update c i₀ c', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · refine hgood c _ i (fun i' hi' => ?_) (hc i hi)
      rw [Function.update_of_ne]
      intro h
      rw [h] at hi'
      exact absurd (lt_of_le_of_lt (Fin.le_def.1 hi') hi) (lt_irrefl _)
    · have hii : i = i₀ := Fin.ext hi
      subst hii
      have hU : (⋃ i' ∈ {i' : Fin N | i' < i₀},
          path2 (p i') (Function.update c i₀ c' i') (m i')) =
          ⋃ i' ∈ {i' : Fin N | i' < i₀}, path2 (p i') (c i') (m i') := by
        refine iUnion₂_congr fun i' hi' => ?_
        rw [Function.update_of_ne (ne_of_lt hi')]
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_self]; exact hc'O
      · rw [hU, Function.update_self]; exact hc'1
      · rw [hU, Function.update_self]; exact hc'2

end TopComb.MW.L4.Finger
