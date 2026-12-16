module

public import TopComb.Simplicial.SphereCyclesModTwo
public import TopComb.Simplicial.Homology.Join
public import TopComb.Simplicial.ChainMapModTwo

/-!
# The boundary of the top chain of a triangulated ball, mod 2

Let `J` be a subcomplex of a finite abstract simplicial complex `A` whose polyhedron is
homeomorphic to the closed ball `Bᵏ`, `k ≥ 1`, by a homeomorphism `g` that sends exactly the
polyhedron of a subcomplex `J' ≤ J` to the sphere `Sᵏ⁻¹ = ∂Bᵏ`. Then, with coefficients `ℤ/2`, the
boundary of the sum of the `k`-simplices of `J` is the sum of the `(k - 1)`-simplices of `J'`
(`TopComb.BallCycles.bd_faceChain_ball`): a `(k - 1)`-simplex of `J` lies in an odd number of
`k`-simplices of `J` exactly when it lies in `J'`.

The proof cones off the boundary: the complex `J ∪ (⊥ * J')` on `WithBot α` (`BallCycles.cone`)
is a triangulation of the sphere `Sᵏ`, the ball going to the upper hemisphere and the cone to the
lower one (`BallCycles.coneHomeomorph`), so the sum of its `k`-simplices is a cycle
(`TopComb.SphereCycles.bd_faceChain`). A `(k - 1)`-simplex `ρ` of `J` lies in the `k`-simplices of
`J` that contain it and, when `ρ ∈ J'`, in the one cone simplex `⊥ * ρ`.
-/

@[expose] public section

noncomputable section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles

namespace TopComb.BallCycles

variable {α : Type*} [LinearOrder α]

instance [Fintype α] : Fintype (WithBot α) := inferInstanceAs (Fintype (Option α))

omit [LinearOrder α] in
theorem sum_withBot [Fintype α] {M : Type*} [AddCommMonoid M] (F : WithBot α → M) :
    ∑ v, F v = F ⊥ + ∑ v : α, F v :=
  Fintype.sum_option F

/-! ### The cone on the boundary -/

/-- The vertices of `s` other than the apex. -/
def base (s : Finset (WithBot α)) : Finset α := s.preimage (↑) WithBot.coe_injective.injOn

omit [LinearOrder α] in
@[simp]
theorem mem_base {s : Finset (WithBot α)} {v : α} : v ∈ base s ↔ (v : WithBot α) ∈ s :=
  Finset.mem_preimage

omit [LinearOrder α] in
theorem base_mono {s t : Finset (WithBot α)} (h : t ⊆ s) : base t ⊆ base s :=
  fun _ hv => mem_base.2 (h (mem_base.1 hv))

/-- The coordinate embedding `α ↪ WithBot α`. -/
def coeEmb : α ↪ WithBot α := ⟨(↑), WithBot.coe_injective⟩

omit [LinearOrder α] in
@[simp]
theorem base_map (ρ : Finset α) : base (ρ.map coeEmb) = ρ := by
  ext v
  simp [coeEmb]

theorem base_insert_bot (ρ : Finset α) : base (insert ⊥ (ρ.map coeEmb)) = ρ := by
  ext v
  simp [coeEmb]

/-- The faces of `J` together with the cone from the apex `⊥` over `J'`. -/
def cone (J J' : PreAbstractSimplicialComplex α) (hJ' : J' ≤ J) :
    PreAbstractSimplicialComplex (WithBot α) where
  faces := {s | s.Nonempty ∧ if ⊥ ∈ s then base s = ∅ ∨ base s ∈ J' else base s ∈ J}
  isRelLowerSet_faces := by
    intro s ⟨hs, hsf⟩
    refine ⟨hs, fun t hts ht => ⟨ht, ?_⟩⟩
    have hb := base_mono hts
    split_ifs at hsf ⊢ with htb hsb hsb
    · rcases Finset.eq_empty_or_nonempty (base t) with h0 | hne
      · exact Or.inl h0
      · rcases hsf with h0 | hJ's
        · exact absurd (h0 ▸ hb (hne.choose_spec)) (Finset.notMem_empty _)
        · exact Or.inr ((J'.isRelLowerSet_faces hJ's).2 hb hne)
    · exact absurd (hts htb) hsb
    · have hne : (base t).Nonempty := by
        obtain ⟨x, hx⟩ := ht
        induction x using WithBot.recBotCoe with
        | bot => exact absurd hx htb
        | coe v => exact ⟨v, mem_base.2 hx⟩
      rcases hsf with h0 | hJ's
      · exact absurd (h0 ▸ hb hne.choose_spec) (Finset.notMem_empty _)
      · exact hJ' ((J'.isRelLowerSet_faces hJ's).2 hb hne)
    · have hne : (base t).Nonempty := by
        obtain ⟨x, hx⟩ := ht
        induction x using WithBot.recBotCoe with
        | bot => exact absurd hx htb
        | coe v => exact ⟨v, mem_base.2 hx⟩
      exact (J.isRelLowerSet_faces hsf).2 hb hne

variable {J J' : PreAbstractSimplicialComplex α} {hJ' : J' ≤ J}

theorem map_mem_cone {ρ : Finset α} : ρ.map coeEmb ∈ cone J J' hJ' ↔ ρ ∈ J := by
  have hbot : (⊥ : WithBot α) ∉ ρ.map coeEmb := by simp [coeEmb]
  change (ρ.map coeEmb).Nonempty ∧ _ ↔ _
  simp only [hbot, ↓reduceIte, base_map, Finset.map_nonempty]
  exact ⟨And.right, fun h => ⟨(J.isRelLowerSet_faces h).1, h⟩⟩

theorem insert_mem_cone {ρ : Finset α} :
    insert ⊥ (ρ.map coeEmb) ∈ cone J J' hJ' ↔ ρ = ∅ ∨ ρ ∈ J' := by
  change (insert ⊥ (ρ.map coeEmb)).Nonempty ∧ _ ↔ _
  simp only [Finset.mem_insert_self, ↓reduceIte, base_insert_bot]
  exact ⟨And.right, fun h => ⟨Finset.insert_nonempty _ _, h⟩⟩

/-! ### The cone is a sphere -/

section Homeomorph

variable [Fintype α] {m : ℕ} {A : AbstractSimplicialComplex α}
  (hJ : J ≤ A.toPreAbstractSimplicialComplex)
  (g : {x : A.Realization // x.1.support ∈ J} ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  (hg : ∀ x, ‖(g x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 ↔ x.1.1.support ∈ J')

/-- The full simplex on `WithBot α`, the ambient complex of the cone. -/
abbrev Top (α : Type*) : AbstractSimplicialComplex (WithBot α) := ⊤

variable (J J' hJ') in
/-- The points of the polyhedron of the cone. -/
abbrev ConePt : Type _ := {x : (Top α).Realization // x.1.support ∈ cone J J' hJ'}

/-- The coordinate vector with apex coordinate `t` and coordinates `y` on `α`. -/
def mkCone (t : ℝ) (y : α → ℝ) : WithBot α →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun a => WithBot.recBotCoe t y a

omit [LinearOrder α] in
@[simp] theorem mkCone_bot (t : ℝ) (y : α → ℝ) : mkCone t y ⊥ = t := rfl

omit [LinearOrder α] in
@[simp] theorem mkCone_coe (t : ℝ) (y : α → ℝ) (v : α) : mkCone t y v = y v := rfl

omit [LinearOrder α] in
theorem sum_mkCone (t : ℝ) (y : α → ℝ) : ∑ a, mkCone t y a = t + ∑ v, y v :=
  sum_withBot _

/-- A coordinate vector on `WithBot α` that is a point of the cone polyhedron. -/
def mkConePt (t : ℝ) (y : α → ℝ) (ht : 0 ≤ t) (hy : ∀ v, 0 ≤ y v) (hsum : t + ∑ v, y v = 1)
    (hc : (mkCone t y).support ∈ cone J J' hJ') : ConePt J J' hJ' :=
  ⟨⟨mkCone t y, mem_space _ (fun a => by induction a using WithBot.recBotCoe <;> simp [*])
    (by rw [sum_mkCone, hsum]) (σ := (mkCone t y).support)
    ((TauCeti.AbstractSimplicialComplex.mem_top_iff).2 ((cone J J' hJ').isRelLowerSet_faces hc).1)
    subset_rfl⟩, hc⟩

/-- The apex coordinate of a point of the cone. -/
def apexCoord (x : ConePt J J' hJ') : ℝ := x.1.1 ⊥

omit [Fintype α] in
theorem continuous_coord (a : WithBot α) : Continuous fun x : ConePt J J' hJ' => x.1.1 a :=
  (continuous_apply a).comp ((continuous_realization_coe _).comp continuous_subtype_val)

omit [Fintype α] in
theorem coord_nonneg (x : ConePt J J' hJ') (a : WithBot α) : 0 ≤ x.1.1 a :=
  Realization.nonneg _ x.1 a

theorem apex_add_sum (x : ConePt J J' hJ') : apexCoord x + ∑ v : α, x.1.1 v = 1 := by
  rw [apexCoord, ← sum_withBot (fun a => x.1.1 a)]
  exact sum_coord _ x.1

theorem apexCoord_le_one (x : ConePt J J' hJ') : apexCoord x ≤ 1 := by
  have := apex_add_sum x
  have : 0 ≤ ∑ v : α, x.1.1 v := Finset.sum_nonneg fun v _ => coord_nonneg x v
  linarith

omit [Fintype α] in
theorem ext_coord {x y : ConePt J J' hJ'} (h : ∀ a, x.1.1 a = y.1.1 a) : x = y :=
  Subtype.ext (Subtype.ext (Finsupp.ext h))

/-- The base coordinates `x(v) / (1 - t)` of a point of the cone off the apex. -/
def baseCoord (x : ConePt J J' hJ') : α →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun v => x.1.1 v / (1 - apexCoord x)

theorem support_baseCoord (x : ConePt J J' hJ') (ht : apexCoord x < 1) :
    (baseCoord x).support = base x.1.1.support := by
  ext v
  simp [baseCoord, (sub_pos.2 ht).ne']

theorem baseCoord_mem (x : ConePt J J' hJ') (ht : apexCoord x < 1) :
    (baseCoord x).support ∈ J := by
  rw [support_baseCoord x ht]
  have hx := x.2
  have hne : (base x.1.1.support).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have : ∑ v : α, x.1.1 v = 0 := Finset.sum_eq_zero fun v _ => by
      by_contra hv
      have : v ∈ base x.1.1.support := mem_base.2 (Finsupp.mem_support_iff.2 hv)
      simp [h0] at this
    have := apex_add_sum x
    linarith
  obtain ⟨-, hc⟩ := hx
  split_ifs at hc
  · rcases hc with h0 | h
    · exact absurd h0 hne.ne_empty
    · exact hJ' h
  · exact hc

theorem baseCoord_mem' (x : ConePt J J' hJ') (ht0 : 0 < apexCoord x) (ht : apexCoord x < 1) :
    (baseCoord x).support ∈ J' := by
  have hJx := baseCoord_mem x ht
  rw [support_baseCoord x ht] at hJx ⊢
  obtain ⟨-, hc⟩ := x.2
  have hb : (⊥ : WithBot α) ∈ x.1.1.support := Finsupp.mem_support_iff.2 ht0.ne'
  simp only [hb, ↓reduceIte] at hc
  rcases hc with h0 | h
  · rw [h0] at hJx
    exact absurd (J.isRelLowerSet_faces hJx).1 (by simp)
  · exact h

include hJ in
/-- The point of the ball over a point of the cone off the apex. -/
def basePt (x : ConePt J J' hJ') (ht : apexCoord x < 1) : {y : A.Realization // y.1.support ∈ J} :=
  ⟨⟨baseCoord x, mem_space A (fun v => div_nonneg (coord_nonneg x v) (sub_nonneg.2 ht.le))
    (by
      simp only [baseCoord, Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
      rw [div_eq_one_iff_eq (sub_pos.2 ht).ne']
      linarith [apex_add_sum x])
    (hJ (baseCoord_mem x ht)) subset_rfl⟩, baseCoord_mem x ht⟩

theorem continuous_basePt :
    Continuous fun x : {x : ConePt J J' hJ' // apexCoord x < 1} => basePt hJ x.1 x.2 := by
  refine Continuous.subtype_mk ?_ _
  rw [(A.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous_iff]
  refine continuous_pi fun v => ?_
  change Continuous fun x : {x : ConePt J J' hJ' // apexCoord x < 1} =>
    x.1.1.1 v / (1 - apexCoord x.1)
  exact ((continuous_coord _).comp continuous_subtype_val).div
    (continuous_const.sub ((continuous_coord ⊥).comp continuous_subtype_val))
    fun x => (sub_pos.2 x.2).ne'

/-- The unit vector `e₀` of the ball. -/
def e0 : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

include hJ in
/-- The point of the ball over a point of the cone, `g⁻¹(e₀)` at the apex. -/
def basePt' (x : ConePt J J' hJ') : {y : A.Realization // y.1.support ∈ J} :=
  if h : apexCoord x < 1 then basePt hJ x h else g.symm e0

theorem norm_g_le (x : ConePt J J' hJ') :
    ‖(g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (g (basePt' hJ g x)).2

include hg in
theorem norm_g_eq_one (x : ConePt J J' hJ') (ht0 : 0 < apexCoord x) :
    ‖(g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
  unfold basePt'
  split_ifs with ht
  · exact (hg _).2 (baseCoord_mem' x ht0 ht)
  · simp [e0]

/-- The first `k` coordinates of the image point: `(1 - t) g(p)`. -/
def coneG (x : ConePt J J' hJ') : EuclideanSpace ℝ (Fin (m + 1)) :=
  (1 - apexCoord x) • (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))

/-- The last coordinate of the image point: `√(1 - |g(p)|²) - √(1 - (1 - t)²)`. -/
def coneLast (x : ConePt J J' hJ') : ℝ :=
  √(1 - ‖(g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) - √(1 - (1 - apexCoord x) ^ 2)

/-- The image point in `ℝᵏ⁺¹`. -/
def coneVec (x : ConePt J J' hJ') : EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => coneG hJ g x i) (coneLast hJ g x))

theorem coneVec_castSucc (x : ConePt J J' hJ') (i : Fin (m + 1)) :
    coneVec hJ g x i.castSucc = coneG hJ g x i := by
  simp [coneVec]

theorem coneVec_last (x : ConePt J J' hJ') : coneVec hJ g x (Fin.last _) = coneLast hJ g x := by
  simp [coneVec]

theorem norm_sq_snoc (v : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖v‖ ^ 2 = ‖(WithLp.toLp 2 (fun i => v i.castSucc) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 +
      v (Fin.last _) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

include hg in
theorem norm_coneVec (x : ConePt J J' hJ') : ‖coneVec hJ g x‖ = 1 := by
  have hG : (WithLp.toLp 2 (fun i => coneVec hJ g x i.castSucc) :
      EuclideanSpace ℝ (Fin (m + 1))) = coneG hJ g x := by
    ext i
    simp [coneVec_castSucc]
  have hsq : ‖coneVec hJ g x‖ ^ 2 = 1 := by
    rw [norm_sq_snoc, hG, coneVec_last, coneG, coneLast, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have ht1 := apexCoord_le_one x
    have ht0 : 0 ≤ apexCoord x := coord_nonneg x ⊥
    have hle := norm_g_le hJ g x
    have hn0 := norm_nonneg ((g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1))))
    rcases ht0.lt_or_eq with htpos | ht0
    · rw [norm_g_eq_one hJ g hg x htpos]
      rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num, Real.sqrt_zero, zero_sub, neg_sq,
        Real.sq_sqrt (by nlinarith)]
      ring
    · simp only [← ht0, sub_zero, one_pow, sub_self, Real.sqrt_zero, one_mul]
      rw [Real.sq_sqrt (by nlinarith)]
      ring
  have := norm_nonneg (coneVec hJ g x)
  nlinarith

/-- The map from the cone to the sphere `Sᵏ`. -/
def coneMap (x : ConePt J J' hJ') : Sphere (m + 1) :=
  ⟨coneVec hJ g x, mem_sphere_zero_iff_norm.2 (norm_coneVec hJ g hg x)⟩

omit [Fintype α] in
theorem isOpen_apex_lt : IsOpen {x : ConePt J J' hJ' | apexCoord x < 1} :=
  isOpen_lt (continuous_coord ⊥) continuous_const

omit [Fintype α] in
theorem isOpen_apex_pos : IsOpen {x : ConePt J J' hJ' | 0 < apexCoord x} :=
  isOpen_lt continuous_const (continuous_coord ⊥)

/-- On the points off the apex, `x ↦ g(p(x))` is continuous. -/
theorem continuousOn_g :
    ContinuousOn (fun x => (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1))))
      {x : ConePt J J' hJ' | apexCoord x < 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {x : ConePt J J' hJ' | apexCoord x < 1}
      (fun x => (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))) =
      fun x => (g (basePt hJ x.1 x.2) : EuclideanSpace ℝ (Fin (m + 1))) := by
    funext x
    have hx : apexCoord x.1 < 1 := x.2
    simp only [Set.domRestrict_apply, basePt', hx, ↓reduceDIte]
  rw [this]
  exact continuous_subtype_val.comp (g.continuous.comp (continuous_basePt hJ))

theorem continuous_coneG : Continuous (coneG (J' := J') (hJ' := hJ') hJ g) := by
  have ht : Continuous fun x : ConePt J J' hJ' => apexCoord x := continuous_coord ⊥
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases h₀ : apexCoord x₀ < 1
  · exact ((continuous_const.sub ht).continuousOn.smul (continuousOn_g hJ g)).continuousAt
      (isOpen_apex_lt.mem_nhds h₀)
  · have h1 : apexCoord x₀ = 1 := le_antisymm (apexCoord_le_one x₀) (not_lt.1 h₀)
    have hx₀ : coneG hJ g x₀ = 0 := by simp [coneG, h1]
    rw [ContinuousAt, hx₀, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun x : ConePt J J' hJ' => 1 - apexCoord x) (nhds x₀) (nhds 0) := by
      have hc : Continuous fun x : ConePt J J' hJ' => 1 - apexCoord x := continuous_const.sub ht
      have := hc.tendsto x₀
      simp only [h1, sub_self] at this
      exact this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hlim
    rw [sub_zero, coneG, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (apexCoord_le_one x))]
    exact mul_le_of_le_one_right (sub_nonneg.2 (apexCoord_le_one x)) (norm_g_le hJ g x)

include hg in
theorem continuous_coneLast : Continuous (coneLast (J' := J') (hJ' := hJ') hJ g) := by
  have ht : Continuous fun x : ConePt J J' hJ' => apexCoord x := continuous_coord ⊥
  refine Continuous.sub ?_
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.sub ht).pow 2)))
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases h₀ : apexCoord x₀ < 1
  · exact (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub ((continuousOn_g hJ g).norm.pow 2))).continuousAt
      (isOpen_apex_lt.mem_nhds h₀)
  · have hpos : 0 < apexCoord x₀ := by linarith [not_lt.1 h₀]
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_apex_pos.mem_nhds hpos] with x hx
    simp [norm_g_eq_one hJ g hg x hx]

include hg in
theorem continuous_coneMap : Continuous (coneMap (J' := J') (hJ' := hJ') hJ g hg) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simpa using continuous_coneLast hJ g hg
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_coneG hJ g))

theorem basePt'_of_lt (x : ConePt J J' hJ') (ht : apexCoord x < 1) :
    basePt' hJ g x = basePt hJ x ht := by
  simp [basePt', ht]

theorem coord_eq (x : ConePt J J' hJ') (ht : apexCoord x < 1) (v : α) :
    x.1.1 v = (1 - apexCoord x) * (basePt hJ x ht).1.1 v := by
  change x.1.1 v = (1 - apexCoord x) * (x.1.1 v / (1 - apexCoord x))
  field_simp [(sub_pos.2 ht).ne']

theorem coord_eq_zero_of_apex (x : ConePt J J' hJ') (ht : apexCoord x = 1) (v : α) :
    x.1.1 v = 0 := by
  have hs := apex_add_sum x
  rw [ht, add_eq_left] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg fun (w : α) _ => coord_nonneg x (w : WithBot α)).1 hs v
    (Finset.mem_univ _)

theorem coneLast_of_zero (x : ConePt J J' hJ') (ht : apexCoord x = 0) :
    coneLast hJ g x = √(1 - ‖(g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) := by
  simp [coneLast, ht]

include hg in
theorem coneLast_of_pos (x : ConePt J J' hJ') (ht : 0 < apexCoord x) :
    coneLast hJ g x = -√(1 - (1 - apexCoord x) ^ 2) := by
  simp [coneLast, norm_g_eq_one hJ g hg x ht]

include hg in
theorem coneMap_injective : Injective (coneMap (J' := J') (hJ' := hJ') hJ g hg) := by
  intro x y hxy
  have hv : coneVec hJ g x = coneVec hJ g y := congrArg Subtype.val hxy
  have hlast : coneLast hJ g x = coneLast hJ g y := by
    rw [← coneVec_last, ← coneVec_last, hv]
  have hG : coneG hJ g x = coneG hJ g y := by
    ext i
    rw [← coneVec_castSucc, ← coneVec_castSucc, hv]
  -- the sign of the last coordinate tells whether the apex coordinate vanishes
  have hsign : ∀ z : ConePt J J' hJ', 0 < apexCoord z → coneLast hJ g z < 0 := fun z hz => by
    rw [coneLast_of_pos hJ g hg z hz, neg_lt_zero, Real.sqrt_pos]
    have := apexCoord_le_one z
    nlinarith
  have hnn : ∀ z : ConePt J J' hJ', apexCoord z = 0 → 0 ≤ coneLast hJ g z := fun z hz => by
    rw [coneLast_of_zero hJ g z hz]
    exact Real.sqrt_nonneg _
  -- equal base points give equal points
  have hbase : ∀ (ht : apexCoord x < 1) (ht' : apexCoord y < 1), apexCoord x = apexCoord y →
      basePt hJ x ht = basePt hJ y ht' → x = y := fun ht ht' heq hb => by
    refine ext_coord fun a => ?_
    induction a using WithBot.recBotCoe with
    | bot => exact heq
    | coe v => rw [coord_eq hJ x ht, coord_eq hJ y ht', heq, hb]
  have hgeq : ∀ (ht : apexCoord x < 1) (ht' : apexCoord y < 1),
      (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1))) = g (basePt' hJ g y) →
      basePt hJ x ht = basePt hJ y ht' := fun ht ht' h => by
    have := g.injective (Subtype.ext h)
    rwa [basePt'_of_lt hJ g x ht, basePt'_of_lt hJ g y ht'] at this
  rcases (coord_nonneg x ⊥).lt_or_eq with hx | hx <;>
    rcases (coord_nonneg y ⊥).lt_or_eq with hy | hy
  · -- both off the base
    have hx' : 0 < apexCoord x := hx
    have hy' : 0 < apexCoord y := hy
    rw [coneLast_of_pos hJ g hg x hx', coneLast_of_pos hJ g hg y hy', neg_inj] at hlast
    have h1 := apexCoord_le_one x
    have h2 := apexCoord_le_one y
    have hsq : (1 - apexCoord x) ^ 2 = (1 - apexCoord y) ^ 2 := by
      have := (Real.sqrt_inj (by nlinarith) (by nlinarith)).1 hlast
      linarith
    have heq : apexCoord x = apexCoord y := by
      have := (sq_eq_sq₀ (by linarith) (by linarith)).1 hsq
      linarith
    rcases h1.lt_or_eq with hlt | h1
    · refine hbase hlt (heq ▸ hlt) heq (hgeq hlt (heq ▸ hlt) ?_)
      have hne : (1 - apexCoord x) ≠ 0 := (sub_pos.2 hlt).ne'
      unfold coneG at hG
      rw [← heq] at hG
      exact smul_right_injective _ hne hG
    · refine ext_coord fun a => ?_
      induction a using WithBot.recBotCoe with
      | bot => exact heq
      | coe v => rw [coord_eq_zero_of_apex x h1, coord_eq_zero_of_apex y (heq ▸ h1)]
  · exact absurd hlast (ne_of_lt (lt_of_lt_of_le (hsign x hx) (hnn y hy.symm)))
  · exact absurd hlast (ne_of_gt (lt_of_lt_of_le (hsign y hy) (hnn x hx.symm)))
  · have hx' : apexCoord x = 0 := hx.symm
    have hy' : apexCoord y = 0 := hy.symm
    have hlt : apexCoord x < 1 := by rw [hx']; exact one_pos
    have hlt' : apexCoord y < 1 := by rw [hy']; exact one_pos
    refine hbase hlt hlt' (hx'.trans hy'.symm) (hgeq hlt hlt' ?_)
    simpa [coneG, hx', hy'] using hG

omit [LinearOrder α] in
theorem mem_support_mkCone_bot {t : ℝ} {y : α → ℝ} :
    ⊥ ∈ (mkCone t y).support ↔ t ≠ 0 := by
  simp

omit [LinearOrder α] in
theorem base_support_mkCone (t : ℝ) (y : α →₀ ℝ) :
    base (mkCone t (fun v => y v)).support = y.support := by
  ext v
  simp

omit [LinearOrder α] in
theorem base_support_mkCone_smul (t r : ℝ) (hr : r ≠ 0) (y : α →₀ ℝ) :
    base (mkCone t (fun v => r * y v)).support = y.support := by
  ext v
  simp [hr]

include hg in
theorem coneMap_surjective : Surjective (coneMap (J' := J') (hJ' := hJ') hJ g hg) := by
  intro z
  set q : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i => z.1 i.castSucc with hq
  set s := z.1 (Fin.last _) with hs
  have hnorm : ‖q‖ ^ 2 + s ^ 2 = 1 := by
    rw [← norm_sq_snoc, mem_sphere_zero_iff_norm.1 z.2, one_pow]
  have hp0 : ∀ p : {x : A.Realization // x.1.support ∈ J}, ∀ v, 0 ≤ p.1.1 v :=
    fun p v => Realization.nonneg A p.1 v
  have hp1 : ∀ p : {x : A.Realization // x.1.support ∈ J}, ∑ v, p.1.1 v = 1 :=
    fun p => sum_coord A p.1
  -- the target equation, coordinatewise
  have hext : ∀ x : ConePt J J' hJ', coneG hJ g x = q → coneLast hJ g x = s →
      coneMap hJ g hg x = z := fun x h1 h2 => by
    refine Subtype.ext ?_
    ext i
    induction i using Fin.lastCases with
    | last => exact (coneVec_last hJ g x).trans h2
    | cast i => exact (coneVec_castSucc hJ g x i).trans (by rw [h1, hq])
  rcases le_or_gt 0 s with hs0 | hs0
  · -- the upper hemisphere: a point of the ball
    have hq1 : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q]
    set p := g.symm ⟨q, mem_closedBall_zero_iff.2 hq1⟩ with hpdef
    have hc : (mkCone 0 fun v => p.1.1 v).support ∈ cone J J' hJ' := by
      have hbot : (⊥ : WithBot α) ∉ (mkCone 0 fun v => p.1.1 v).support := by simp
      refine ⟨?_, ?_⟩
      · obtain ⟨v, hv⟩ := (J.isRelLowerSet_faces p.2).1
        exact ⟨(v : WithBot α), by simpa using hv⟩
      · simp only [hbot, ↓reduceIte, base_support_mkCone]
        exact p.2
    let x := mkConePt 0 (fun v => p.1.1 v) le_rfl (hp0 p) (by rw [zero_add, hp1]) hc
    have hx0 : apexCoord x = 0 := rfl
    have hlt : apexCoord x < 1 := by rw [hx0]; exact one_pos
    have hbp : basePt hJ x hlt = p := by
      refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
      change p.1.1 v / (1 - 0) = p.1.1 v
      simp
    have hgp : (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1))) = q := by
      rw [basePt'_of_lt hJ g x hlt, hbp, hpdef, Homeomorph.apply_symm_apply]
    refine ⟨x, hext x ?_ ?_⟩
    · rw [coneG, hx0, sub_zero, one_smul, hgp]
    · rw [coneLast_of_zero hJ g x hx0, hgp, show 1 - ‖q‖ ^ 2 = s ^ 2 by linarith,
        Real.sqrt_sq hs0]
  · by_cases hq0 : q = 0
    · -- the apex
      have hbot : (⊥ : WithBot α) ∈ (mkCone 1 fun _ => (0 : ℝ)).support := by simp
      have hc : (mkCone 1 fun _ => (0 : ℝ)).support ∈ cone J J' hJ' := by
        refine ⟨⟨⊥, hbot⟩, ?_⟩
        simp only [hbot, ↓reduceIte]
        left
        ext v
        simp
      let x := mkConePt 1 (fun _ => (0 : ℝ)) zero_le_one (fun _ => le_rfl) (by simp) hc
      have hx1 : apexCoord x = 1 := rfl
      refine ⟨x, hext x ?_ ?_⟩
      · rw [coneG, hx1, sub_self, zero_smul, hq0]
      · rw [coneLast_of_pos hJ g hg x (by rw [hx1]; exact one_pos), hx1]
        have h1 : s ^ 2 = 1 := by rw [hq0, norm_zero] at hnorm; linarith
        have h2 : s = -1 := by nlinarith
        rw [h2]
        norm_num
    · -- the lower hemisphere: a point of the cone
      set r := ‖q‖ with hr
      have hr0 : 0 < r := norm_pos_iff.2 hq0
      have hr1 : r < 1 := by nlinarith
      have hu : ‖r⁻¹ • q‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, ← hr, inv_mul_cancel₀ hr0.ne']
      set p := g.symm ⟨r⁻¹ • q, mem_closedBall_zero_iff.2 hu.le⟩ with hpdef
      have hgp : (g p : EuclideanSpace ℝ (Fin (m + 1))) = r⁻¹ • q := by
        rw [hpdef, Homeomorph.apply_symm_apply]
      have hpJ' : p.1.1.support ∈ J' := (hg p).1 (by rw [hgp, hu])
      have hbot : (⊥ : WithBot α) ∈ (mkCone (1 - r) fun v => r * p.1.1 v).support := by
        simp only [mem_support_mkCone_bot]
        linarith
      have hc : (mkCone (1 - r) fun v => r * p.1.1 v).support ∈ cone J J' hJ' := by
        refine ⟨⟨⊥, hbot⟩, ?_⟩
        simp only [hbot, ↓reduceIte, base_support_mkCone_smul _ _ hr0.ne']
        exact Or.inr hpJ'
      let x := mkConePt (1 - r) (fun v => r * p.1.1 v) (by linarith)
        (fun v => mul_nonneg hr0.le (hp0 p v)) (by rw [← Finset.mul_sum, hp1]; ring) hc
      have hx : apexCoord x = 1 - r := rfl
      have hlt : apexCoord x < 1 := by rw [hx]; linarith
      have hbp : basePt hJ x hlt = p := by
        refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
        change r * p.1.1 v / (1 - (1 - r)) = p.1.1 v
        rw [sub_sub_cancel, mul_div_cancel_left₀ _ hr0.ne']
      have hg' : (g (basePt' hJ g x) : EuclideanSpace ℝ (Fin (m + 1))) = r⁻¹ • q := by
        rw [basePt'_of_lt hJ g x hlt, hbp, hgp]
      refine ⟨x, hext x ?_ ?_⟩
      · rw [coneG, hg', hx, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      · rw [coneLast_of_pos hJ g hg x (by rw [hx]; linarith), hx, sub_sub_cancel,
          show 1 - r ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg hs0, neg_neg]

instance : CompactSpace (ConePt J J' hJ') :=
  isCompact_iff_compactSpace.1 ((Top α).isCompact_setOf_support_mem
    (fun _ hσ => (TauCeti.AbstractSimplicialComplex.mem_top_iff).2
      ((cone J J' hJ').isRelLowerSet_faces hσ).1) (Set.toFinite _))

/-- **The cone over the boundary of a triangulated ball is a triangulated sphere.** -/
def coneHomeomorph : ConePt J J' hJ' ≃ₜ Sphere (m + 1) :=
  (continuous_coneMap hJ g hg).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨coneMap_injective hJ g hg, coneMap_surjective hJ g hg⟩)

end Homeomorph

/-! ### The boundary of the top chain of a ball -/

section Chains

/-- The pointwise boundary formula mod 2: `(∂c)(t) = ∑_{v ∉ t} c(t ∪ {v})`. -/
theorem bd_apply_zmodTwo {β : Type*} [LinearOrder β] [Fintype β] (c : Finset β →₀ ZMod 2)
    (t : Finset β) : bd (ZMod 2) c t = ∑ v, if v ∈ t then 0 else c (insert v t) := by
  rw [bd_apply, Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t <;> simp [hv, sgn_zmodTwo]

variable [Fintype α] {m : ℕ} {A : AbstractSimplicialComplex α}

/-- **The boundary of a triangulated ball, mod 2.** If the polyhedron of `J ≤ A` is homeomorphic
to `Bᵏ` (`k = m + 1`) with exactly the polyhedron of `J' ≤ J` going to the sphere `Sᵏ⁻¹`, then the
boundary of the sum of the `k`-simplices of `J` is the sum of the `(k - 1)`-simplices of `J'`. -/
theorem bd_faceChain_ball (hJJ' : J' ≤ J) (hJ : J ≤ A.toPreAbstractSimplicialComplex)
    (g : {x : A.Realization // x.1.support ∈ J} ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hg : ∀ x, ‖(g x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 ↔ x.1.1.support ∈ J') :
    bd (ZMod 2) (faceChain J (m + 2)) = faceChain J' (m + 1) := by
  classical
  have hle : cone J J' hJJ' ≤ (Top α).toPreAbstractSimplicialComplex := fun _ hσ =>
    (TauCeti.AbstractSimplicialComplex.mem_top_iff).2 ((cone J J' hJJ').isRelLowerSet_faces hσ).1
  have hS := bd_faceChain (A := Top α) (S := cone J J' hJJ') hle
    (coneHomeomorph (hJ' := hJJ') hJ g hg)
  ext ρ
  have hρ := congrArg (fun c => c (ρ.map coeEmb)) hS
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hρ
  rw [bd_apply_zmodTwo, sum_withBot] at hρ
  rw [bd_apply_zmodTwo]
  have hbot : (⊥ : WithBot α) ∉ ρ.map coeEmb := by simp [coeEmb]
  have hv : ∀ v : α, ((v : WithBot α) ∈ ρ.map coeEmb ↔ v ∈ ρ) := fun v => by simp [coeEmb]
  have hins : ∀ v : α, insert (v : WithBot α) (ρ.map coeEmb) = (insert v ρ).map coeEmb :=
    fun v => by rw [Finset.map_insert]; rfl
  have hcard : #(insert ⊥ (ρ.map coeEmb)) = #ρ + 1 := by
    rw [Finset.card_insert_of_notMem hbot, Finset.card_map]
  simp only [hbot, ↓reduceIte, hv, hins, faceChain_apply] at hρ
  have h1 : (if insert ⊥ (ρ.map coeEmb) ∈ cone J J' hJJ' ∧ #(insert ⊥ (ρ.map coeEmb)) = m + 2
      then (1 : ZMod 2) else 0) = if ρ ∈ J' ∧ #ρ = m + 1 then 1 else 0 := by
    have hiff : (insert ⊥ (ρ.map coeEmb) ∈ cone J J' hJJ' ∧ #(insert ⊥ (ρ.map coeEmb)) = m + 2) ↔
        (ρ ∈ J' ∧ #ρ = m + 1) := by
      rw [insert_mem_cone, hcard]
      constructor
      · rintro ⟨h | h, hc⟩
        · simp [h] at hc
        · exact ⟨h, by omega⟩
      · rintro ⟨h, hc⟩
        exact ⟨Or.inr h, by omega⟩
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hiff.1 ha) hb
    · exact absurd (hiff.2 hb) ha
    · rfl
  have h2 : ∀ x : α, (if (insert x ρ).map coeEmb ∈ cone J J' hJJ' ∧
      #((insert x ρ).map coeEmb) = m + 2 then (1 : ZMod 2) else 0) =
      faceChain J (m + 2) (insert x ρ) := fun x => by
    rw [faceChain_apply]
    have hiff : ((insert x ρ).map coeEmb ∈ cone J J' hJJ' ∧ #((insert x ρ).map coeEmb) = m + 2) ↔
        (insert x ρ ∈ J ∧ #(insert x ρ) = m + 2) := by
      rw [map_mem_cone, Finset.card_map]
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hiff.1 ha) hb
    · exact absurd (hiff.2 hb) ha
    · rfl
  rw [h1, Finset.sum_congr rfl fun x _ => by rw [h2 x]] at hρ
  rw [faceChain_apply, eq_neg_of_add_eq_zero_right hρ, ZMod.neg_eq_self_mod_two]

end Chains

end TopComb.BallCycles
