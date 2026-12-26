module

public import TopComb.FixedSetClosing.HandleAttachment
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

@[expose] public section

/-!
# Pull-backs of orientations

Comparison of the pull-backs of an orientation along open embeddings.

* `TopComb.FixedSetClosing.comap_eq_of_eqOn`: two embeddings of a connected manifold that are equal
  on a nonempty open set;
* `TopComb.FixedSetClosing.comap_comp_self`: the square of an open embedding of a connected manifold
  in itself preserves the orientations;
* `TopComb.FixedSetClosing.comap_flip`, `TopComb.FixedSetClosing.comap_prodMap_ballParam`: the
  corresponding statements for the map `(x, y) ↦ (-x, r(y))`, `r` the reflection in the first
  coordinate, and for the parametrizations of balls.
-/

noncomputable section

open Set Function Filter Topology TauCeti Module TopComb.SphereInvolution

namespace TopComb.FixedSetClosing

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E N] {n : ℕ}

/-- **An orientation of a connected manifold is determined by its restriction** along an open
embedding. -/
theorem comap_injective [ConnectedSpace N] [Nonempty M] {j : M → N} (hj : IsOpenEmbedding j) :
    Injective fun o : HomologicalOrientation N E n ↦ o.comap hj := fun o o' h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine HomologicalOrientation.eq_of_apply_eq (x := j x) ?_
  have h1 : o.comap hj x = o'.comap hj x := DFunLike.congr_fun h x
  rw [HomologicalOrientation.comap_apply, HomologicalOrientation.comap_apply] at h1
  exact (hj.localOrientationEquiv x n).symm.injective h1

/-- **Open embeddings that are equal on a nonempty open set** give the same orientation of a
connected manifold. -/
theorem comap_eq_of_eqOn [ConnectedSpace M] {f g : M → N} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) (h : EqOn f g U)
    (o : HomologicalOrientation N E n) : o.comap hf = o.comap hg := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have : Nonempty V := hne.to_subtype
  have hV : IsOpenEmbedding (Subtype.val : V → M) := hU.isOpenEmbedding_subtypeVal
  refine comap_injective hV ?_
  change (o.comap hf).comap hV = (o.comap hg).comap hV
  rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
  exact o.comap_congr _ _ (funext fun x ↦ h x.2)

/-- **The square of an open embedding** of a connected manifold in itself preserves the
orientations. -/
theorem comap_comp_self [ConnectedSpace M] (hE : finrank ℝ E = n) {f g : M → M}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (h : f ∘ f = g)
    (o : HomologicalOrientation M E n) : o.comap hg = o := by
  have h1 : (o.comap hf).comap hf = o.comap hg := by
    rw [HomologicalOrientation.comap_comap]
    exact o.comap_congr _ _ h
  rw [← h1]
  rcases HomologicalOrientation.eq_or_eq_neg hE o (o.comap hf) with h2 | h2
  · rw [h2, h2]
  · rw [h2, HomologicalOrientation.comap_neg, h2, neg_neg]

/-! ### The product of a line and a Euclidean space -/

section Model

variable {d : ℕ} (e : E ≃L[ℝ] ℝ × Euc d)

/-- A map of `ℝ × ℝᵈ` in the coordinates of `E`. -/
def conj (g : ℝ × Euc d → ℝ × Euc d) (p : E) : E := e.symm (g (e p))

omit [FiniteDimensional ℝ E] in
theorem apply_conj (g : ℝ × Euc d → ℝ × Euc d) (p : E) : e (conj e g p) = g (e p) :=
  e.apply_symm_apply _

omit [FiniteDimensional ℝ E] in
theorem isOpenEmbedding_conj {g : ℝ × Euc d → ℝ × Euc d} (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (conj e g) :=
  e.symm.toHomeomorph.isOpenEmbedding.comp (hg.comp e.toHomeomorph.isOpenEmbedding)

include e in
/-- The square of an open embedding of `ℝ × ℝᵈ` in itself preserves the orientations. -/
theorem comap_conj (hE : finrank ℝ E = n) {f g : ℝ × Euc d → ℝ × Euc d} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (h : f ∘ f = g) (o : HomologicalOrientation E E n) :
    o.comap (isOpenEmbedding_conj e hg) = o :=
  comap_comp_self hE (isOpenEmbedding_conj e hf) _ (funext fun p ↦ by
    rw [comp_apply, conj, apply_conj, ← h]
    rfl) o

/-- The rotation by a right angle in the plane of `x` and the first coordinate. -/
def quarterTurn (i : Fin d) (p : ℝ × Euc d) : ℝ × Euc d :=
  (-p.2 i, WithLp.toLp 2 fun j ↦ if j = i then p.1 else p.2 j)

theorem continuous_quarterTurn (i : Fin d) : Continuous (quarterTurn i) := by
  refine Continuous.prodMk (by fun_prop) ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ ?_))
  split_ifs <;> fun_prop

theorem quarterTurn_quarterTurn (i : Fin d) (hi : (i : ℕ) = 0) (p : ℝ × Euc d) :
    quarterTurn i (quarterTurn i p) = side false p := by
  refine Prod.ext ?_ (PiLp.ext fun j ↦ ?_)
  · simp [quarterTurn, side_false]
  · change (if j = i then -p.2 i else if j = i then p.1 else p.2 j) = reflectFirst d p.2 j
    rw [reflectFirst_apply]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left hi]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' ↦ h (Fin.ext (h'.trans hi.symm))]

/-- **The change of the side of the handle** preserves the orientations. -/
theorem comap_flip (hd : 0 < d) (hE : finrank ℝ E = n) (o : HomologicalOrientation E E n) :
    o.comap (isOpenEmbedding_conj e (side (d := d) false).toHomeomorph.isOpenEmbedding) = o := by
  let i : Fin d := ⟨0, hd⟩
  have h2 := quarterTurn_quarterTurn i rfl
  let h : (ℝ × Euc d) ≃ₜ ℝ × Euc d :=
    { toFun := quarterTurn i
      invFun := fun p ↦ side false (quarterTurn i p)
      left_inv := fun p ↦ (congrArg (side false) (h2 p)).trans (side_side false p)
      right_inv := fun p ↦ (congrArg (quarterTurn i) (h2 (quarterTurn i p)).symm).trans
        ((h2 _).trans ((congrArg (side false) (h2 p)).trans (side_side false p)))
      continuous_toFun := continuous_quarterTurn i
      continuous_invFun := (side false).continuous.comp (continuous_quarterTurn i) }
  exact comap_conj e hE h.isOpenEmbedding (g := side false)
    (side (d := d) false).toHomeomorph.isOpenEmbedding (funext h2) o

/-- The map `v ↦ c + v / √(1 + s ‖v‖²)`. -/
def shrink (s : ℝ) (v : Euc d) : Euc d := (√(1 + s * ‖v‖ ^ 2))⁻¹ • v

theorem shrink_shrink {s : ℝ} (hs : 0 ≤ s) (v : Euc d) :
    shrink s (shrink s v) = shrink (s + s) v := by
  have h1 : 0 < 1 + s * ‖v‖ ^ 2 := by positivity
  have h2 : 0 < 1 + (s + s) * ‖v‖ ^ 2 := by positivity
  have h3 : ‖shrink s v‖ ^ 2 = ‖v‖ ^ 2 / (1 + s * ‖v‖ ^ 2) := by
    rw [shrink, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1.le, div_eq_inv_mul]
  have h4 : 1 + s * ‖shrink s v‖ ^ 2 = (1 + (s + s) * ‖v‖ ^ 2) / (1 + s * ‖v‖ ^ 2) := by
    rw [h3]
    field_simp
    ring
  conv_lhs => rw [shrink]
  rw [h4, shrink, shrink, smul_smul, Real.sqrt_div h2.le]
  congr 1
  have h5 := (Real.sqrt_pos.2 h1).ne'
  have h6 := (Real.sqrt_pos.2 h2).ne'
  field_simp

theorem continuous_shrink {s : ℝ} (hs : 0 ≤ s) : Continuous (shrink (d := d) s) := by
  have h1 : Continuous fun v : Euc d ↦ √(1 + s * ‖v‖ ^ 2) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have h2 : ∀ v : Euc d, √(1 + s * ‖v‖ ^ 2) ≠ 0 := fun v ↦
    (Real.sqrt_pos.2 (by positivity)).ne'
  exact (h1.inv₀ h2).smul continuous_id

theorem shrink_one : shrink (d := d) 1 = ballParam 0 1 := funext fun v ↦ by
  rw [ballParam_apply 0 one_pos, shrink, one_mul, zero_add, one_smul]

theorem continuous_ballParam (c : Euc d) : Continuous (ballParam c 1) := by
  have h : ballParam c 1 = fun v ↦ c + shrink 1 v := by
    rw [shrink_one]
    refine funext fun v ↦ ?_
    rw [ballParam_apply c one_pos, ballParam_apply 0 one_pos, zero_add]
  rw [h]
  exact continuous_const.add (continuous_shrink zero_le_one)

/-- The product of the parametrization of a ball with the identity of the line. -/
theorem isOpenEmbedding_prodMap_ballParam (c : Euc d) :
    IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (ballParam c 1)) := by
  have h1 : IsOpenEmbedding (ballParam c 1) := Continuous.isOpenEmbedding_of_injective
    (E := Euc d) (F := Euc d) (continuous_ballParam c)
    (injective_ballParam c 1) rfl
  exact IsOpenEmbedding.id.prodMap h1

/-- **The parametrization of a ball** preserves the orientations. -/
theorem comap_prodMap_ballParam (hE : finrank ℝ E = n) (c : Euc d)
    (o : HomologicalOrientation E E n) :
    o.comap (isOpenEmbedding_conj e (isOpenEmbedding_prodMap_ballParam c)) = o := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs : shrink (d := d) (1 / 2) ∘ shrink (1 / 2) = ballParam 0 1 := by
    rw [← shrink_one]
    refine funext fun v ↦ (shrink_shrink h0 v).trans ?_
    norm_num
  have h1 : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (shrink (d := d) (1 / 2))) := by
    refine Continuous.isOpenEmbedding_of_injective (E := ℝ × Euc d) (F := ℝ × Euc d)
      (continuous_id.prodMap (continuous_shrink h0)) (injective_id.prodMap ?_) rfl
    have h2 := injective_ballParam (0 : Euc d) 1
    rw [← hs] at h2
    exact h2.of_comp
  let T : Euc d → (ℝ × Euc d) ≃ₜ ℝ × Euc d := fun c ↦
    (Homeomorph.refl ℝ).prodCongr (Homeomorph.addLeft c)
  have h3 := comap_conj e hE h1 (isOpenEmbedding_prodMap_ballParam 0) (funext fun p ↦
    Prod.ext rfl (congrFun hs p.2)) (o.comap (isOpenEmbedding_conj e (T c).isOpenEmbedding))
  have h4 := comap_conj e hE (T ((1 / 2 : ℝ) • c)).isOpenEmbedding (T c).isOpenEmbedding
    (funext fun p ↦ Prod.ext rfl (by
      change (1 / 2 : ℝ) • c + ((1 / 2 : ℝ) • c + p.2) = c + p.2
      rw [← add_assoc, ← add_smul]
      norm_num)) o
  rw [HomologicalOrientation.comap_comap, h4] at h3
  refine (o.comap_congr _ _ (funext fun p ↦ ?_)).trans h3
  rw [comp_apply, conj, conj, apply_conj]
  refine congrArg e.symm (Prod.ext rfl ?_)
  change ballParam c 1 (e p).2 = c + ballParam 0 1 (e p).2
  rw [ballParam_apply c one_pos, ballParam_apply 0 one_pos, zero_add]

/-- A strictly increasing homeomorphism of the line that is `exp` on `[-1, 0]` and the identity on
`[2, ∞)`. -/
theorem exists_line_homeomorph : ∃ h : ℝ → ℝ, IsOpenEmbedding h ∧
    (∀ t ∈ Ioo (-1 : ℝ) 0, h t = Real.exp t) ∧ ∀ t ∈ Ioi (2 : ℝ), h t = t := by
  let h : ℝ → ℝ := fun t ↦ max t (min (Real.exp t) (1 + t / 2))
  have hm : StrictMono h := fun a b hab ↦ max_lt_max hab
    (min_lt_min (Real.exp_lt_exp.2 hab) (by linarith))
  refine ⟨h, Continuous.isOpenEmbedding_of_injective (E := ℝ) (F := ℝ)
    (continuous_id.max (Real.continuous_exp.min (by fun_prop))) hm.injective rfl,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 : Real.exp t ≤ 1 + t / 2 := by
      have h2 := Real.add_one_le_exp (-t)
      have h3 := Real.exp_pos t
      have h4 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h5 : Real.exp t * (1 - t) ≤ 1 := by nlinarith
      nlinarith [ht.1, ht.2, mul_nonneg (show (0 : ℝ) ≤ -t by linarith [ht.2])
        (show (0 : ℝ) ≤ 1 + t by linarith [ht.1])]
    have h2 := Real.add_one_le_exp t
    simp only [h]
    rw [min_eq_left h1, max_eq_right (by linarith)]
  · refine max_eq_left ((min_le_right _ _).trans ?_)
    have := mem_Ioi.1 ht
    linarith

end Model

end TopComb.FixedSetClosing
