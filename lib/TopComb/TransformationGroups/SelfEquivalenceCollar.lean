module

public import TopComb.TransformationGroups.SelfEquivalencePaste
public import TopComb.TransformationGroups.CoveringHomotopy

/-!
# Extending homotopies of the tube across the collar

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
Theorem V.7.1 (p. 262): a homotopy of a self-equivalence of `Y = Y(ρ, (Q, f))` on the tube over
`c(B × [0, 1])` extends to a homotopy of the whole of `Y` which is stationary outside
`c(B × [0, 2))`, using the part of the collar `c(B × [1, 2])` inside `X₁`.

* `TopComb.collarExtend`: the extension of a homotopy `h` of a map on the end `x × {0}` of a
  cylinder `V × I` to a homotopy of a given map `y` of `V × I`, stationary on `V × {1}`.
* `TopComb.upperCollar c`: the collar `B × [1, 2] → X₁`, `(b, v) ↦ c(b, 1 + v)`.
* `TopComb.exists_collarHomotopy`: given a family `θ_z` of equivariant self-maps of `Y` over `X`
  and a homotopy `Φ_{z, r}` of their restrictions to the tube, a homotopy `F_{z, r}` of `θ_z`
  through equivariant self-maps over `X` restricting to `Φ_{z, r}` on the tube. The product
  structure of `Y` over `c(B × [1, 2])` comes from Theorem II.7.1.
* `TopComb.exists_secondClassCollarHomotopy`: the same for `Y = Y(ρ, (Q, f))` and its tube
  `M_π ×_S Q`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Extension of a homotopy across a cylinder -/

section Extend

variable {V V' Z : Type*} [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace Z]

/-- **Extension of a homotopy across a cylinder.** For a family `y(x, v, z)` of maps on `V × I`
and a homotopy `h(x, z, r)` of `y(·, 0, ·)`, the homotopy of `y` which is `h` on `V × {0}` and
stationary on `V × {1}`: `h(x, z, r - 2v)` for `2v ≤ r`, and `y(x, (2v - r)/(2 - r), z)`
otherwise. -/
def collarExtend (y : V × I × Z → V') (h : V × Z × I → V') (p : V × I × Z × I) : V' :=
  if 2 * (p.2.1 : ℝ) ≤ p.2.2.2 then h (p.1, p.2.2.1, projIcc 0 1 zero_le_one (p.2.2.2 - 2 * p.2.1))
  else y (p.1, projIcc 0 1 zero_le_one ((2 * p.2.1 - p.2.2.2) / (2 - p.2.2.2)), p.2.2.1)

omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace Z] in
theorem collarExtend_apply (y : V × I × Z → V') (h : V × Z × I → V') (x : V) (v : I) (z : Z)
    (r : I) : collarExtend y h (x, v, z, r) =
      if 2 * (v : ℝ) ≤ r then h (x, z, projIcc 0 1 zero_le_one (r - 2 * v))
      else y (x, projIcc 0 1 zero_le_one ((2 * v - r) / (2 - r)), z) :=
  rfl

theorem continuous_collarExtend {y : V × I × Z → V'} {h : V × Z × I → V'} (hy : Continuous y)
    (hh : Continuous h) (hyh : ∀ x z, h (x, z, 0) = y (x, 0, z)) :
    Continuous (collarExtend y h) := by
  have hr : Continuous fun p : V × I × Z × I => (p.2.2.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd.snd.snd
  have hv : Continuous fun p : V × I × Z × I => (p.2.1 : ℝ) :=
    continuous_subtype_val.comp continuous_snd.fst
  refine Continuous.if_le (hh.comp (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk
    (continuous_projIcc.comp (hr.sub (continuous_const.mul hv))))))
    (hy.comp (continuous_fst.prodMk ((continuous_projIcc.comp
      (((continuous_const.mul hv).sub hr).div (continuous_const.sub hr) fun p => ?_)).prodMk
      continuous_snd.snd.fst))) (continuous_const.mul hv) hr fun p hp => ?_
  · have := p.2.2.2.2.2
    show (2 : ℝ) - (p.2.2.2 : ℝ) ≠ 0
    exact sub_ne_zero.2 (ne_of_gt (by linarith))
  · change h (p.1, p.2.2.1, projIcc 0 1 zero_le_one (p.2.2.2 - 2 * p.2.1)) =
      y (p.1, projIcc 0 1 zero_le_one ((2 * p.2.1 - p.2.2.2) / (2 - p.2.2.2)), p.2.2.1)
    rw [hp, sub_self, zero_div, projIcc_left]
    exact hyh _ _

omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace Z] in
theorem collarExtend_zero_right {y : V × I × Z → V'} {h : V × Z × I → V'}
    (hyh : ∀ x z, h (x, z, 0) = y (x, 0, z)) (x : V) (v : I) (z : Z) :
    collarExtend y h (x, v, z, 0) = y (x, v, z) := by
  rw [collarExtend_apply]
  split_ifs with hv
  · have hv' : 2 * (v : ℝ) ≤ 0 := by simpa using hv
    have hv0 : v = 0 := Subtype.ext (show (v : ℝ) = 0 from le_antisymm (by linarith) v.2.1)
    subst hv0
    rw [Icc.coe_zero, mul_zero, sub_zero, projIcc_left]
    exact hyh x z
  · congr
    rw [Icc.coe_zero, sub_zero, sub_zero, mul_div_cancel_left₀ _ two_ne_zero]
    exact projIcc_val zero_le_one v

omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace Z] in
theorem collarExtend_zero_left (y : V × I × Z → V') (h : V × Z × I → V') (x : V) (z : Z)
    (r : I) : collarExtend y h (x, 0, z, r) = h (x, z, r) := by
  rw [collarExtend_apply]
  split_ifs with hr
  · rw [Icc.coe_zero, mul_zero, sub_zero]
    exact congrArg (fun r' => h (x, z, r')) (projIcc_val zero_le_one r)
  · exact absurd (by rw [Icc.coe_zero, mul_zero]; exact r.2.1) hr

omit [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace Z] in
theorem collarExtend_one_left (y : V × I × Z → V') (h : V × Z × I → V') (x : V) (z : Z)
    (r : I) : collarExtend y h (x, 1, z, r) = y (x, 1, z) := by
  have hr := r.2.2
  rw [collarExtend_apply]
  split_ifs with h2
  · rw [Icc.coe_one] at h2
    linarith
  · rw [Icc.coe_one, mul_one, div_self (by linarith)]
    exact congrArg (fun v => y (x, v, z)) (projIcc_right zero_le_one)

end Extend

/-! ### The upper half of the collar -/

section Upper

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

theorem one_add_mem_Icc (v : I) : (1 + (v : ℝ)) ∈ Icc (0 : ℝ) 2 :=
  ⟨by linarith [v.2.1], by linarith [v.2.2]⟩

/-- **The upper half `c(B × [1, 2])` of the collar**, `(b, v) ↦ c(b, 1 + v)`. -/
def upperCollar : C(B × I, X) :=
  c.toFun.comp ((ContinuousMap.id B).prodMap
    ⟨fun v => ⟨1 + (v : ℝ), one_add_mem_Icc v⟩,
      (continuous_const.add continuous_subtype_val).subtype_mk _⟩)

theorem upperCollar_apply (b : B) (v : I) :
    upperCollar c (b, v) = c.toFun (b, ⟨1 + (v : ℝ), one_add_mem_Icc v⟩) :=
  rfl

theorem isEmbedding_upperCollar : IsEmbedding (upperCollar c) := by
  have h1 : IsEmbedding fun v : I => (⟨1 + (v : ℝ), one_add_mem_Icc v⟩ : Icc (0 : ℝ) 2) :=
    ((Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
      one_add_mem_Icc
  exact c.isClosedEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap h1)

theorem range_upperCollar :
    range (upperCollar c) = c.toFun '' {p | (1 : ℝ) ≤ p.2} := by
  ext x
  constructor
  · rintro ⟨⟨b, v⟩, rfl⟩
    exact ⟨_, show (1 : ℝ) ≤ 1 + (v : ℝ) by linarith [v.2.1], rfl⟩
  · rintro ⟨⟨b, ⟨w, hw0, hw2⟩⟩, hw, rfl⟩
    have hw' : (1 : ℝ) ≤ w := hw
    refine ⟨(b, ⟨w - 1, by linarith, by linarith⟩), ?_⟩
    rw [upperCollar_apply]
    congr
    change 1 + (w - 1) = w
    ring

theorem isClosed_range_upperCollar : IsClosed (range (upperCollar c)) := by
  rw [range_upperCollar]
  exact c.isClosedEmbedding.isClosedMap _
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))

/-- The two halves of the collar meet in `c(B × {1})`. -/
theorem eq_zero_of_upperCollar_mem_range_onI {b : B} {v : I}
    (h : upperCollar c (b, v) ∈ range c.onI) : v = 0 := by
  obtain ⟨⟨b', t⟩, hbt⟩ := h
  rw [c.onI_apply, upperCollar_apply] at hbt
  have h2 := congrArg (fun p => (p.2 : ℝ)) (c.isClosedEmbedding.injective hbt)
  simp only at h2
  exact Subtype.ext (show (v : ℝ) = 0 from le_antisymm (by linarith [t.2.2]) v.2.1)

/-- The upper half of the collar leaves `c(B × [0, 2))` at `c(B × {2})`. -/
theorem eq_one_of_upperCollar_notMem {b : B} {v : I}
    (h : upperCollar c (b, v) ∉ c.toFun '' {p | (p.2 : ℝ) < 2}) : v = 1 := by
  refine Subtype.ext (show (v : ℝ) = 1 from le_antisymm v.2.2 ?_)
  by_contra hv
  exact h ⟨_, show 1 + (v : ℝ) < 2 by linarith [not_le.1 hv], rfl⟩

theorem upperCollar_zero (b : B) : upperCollar c (b, 0) = c.onI (b, 1) := by
  rw [upperCollar_apply, c.onI_apply]
  congr
  change 1 + (0 : ℝ) = 1
  ring

theorem upperCollar_ne_onI_zero (p : B × I) (b : B) : upperCollar c p ≠ c.onI (b, 0) := by
  intro h
  rw [upperCollar_apply, c.onI_apply] at h
  have h2 := congrArg (fun p => (p.2 : ℝ)) (c.isClosedEmbedding.injective h)
  simp only [Icc.coe_zero] at h2
  linarith [p.2.2.1]

theorem range_onI_subset_image_lt : range c.onI ⊆ c.toFun '' {p | (p.2 : ℝ) < 2} := by
  rintro _ ⟨⟨b, t⟩, rfl⟩
  exact ⟨_, show (t : ℝ) < 2 by linarith [t.2.2], rfl⟩

/-- `X` is covered by `c(B × [0, 1])`, `c(B × [1, 2])` and the complement of `c(B × [0, 2))`. -/
theorem mem_range_onI_or_upperCollar (x : X) :
    x ∈ range c.onI ∨ x ∈ range (upperCollar c) ∨ x ∉ c.toFun '' {p | (p.2 : ℝ) < 2} := by
  by_cases hx : x ∈ c.toFun '' {p | (p.2 : ℝ) < 2}
  · obtain ⟨⟨b, ⟨w, hw0, hw2⟩⟩, -, rfl⟩ := hx
    rcases le_or_gt w 1 with h | h
    · exact Or.inl ⟨(b, ⟨w, hw0, h⟩), rfl⟩
    · refine Or.inr (Or.inl ?_)
      rw [range_upperCollar]
      exact ⟨_, h.le, rfl⟩
  · exact Or.inr (Or.inr hx)

end Upper

/-! ### Continuity on closed pieces -/

theorem continuousOn_prod_univ_of_homeomorph {Y Z W A : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace A] {S : Set Y} (j : A ≃ₜ S)
    {F : Y × Z → W} (hF : Continuous fun p : A × Z => F (j p.1, p.2)) :
    ContinuousOn F (S ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let ι : ↥(S ×ˢ (univ : Set Z)) → A × Z := fun x => (j.symm ⟨x.1.1, x.2.1⟩, x.1.2)
  have hι : Continuous ι := (j.symm.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
    (continuous_snd.comp continuous_subtype_val)
  refine (hF.comp hι).congr fun x => ?_
  simp only [ι, comp_apply, Homeomorph.apply_symm_apply, domRestrict_apply]

/-! ### The homotopy over the collar -/

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  (s : SpaceOver τ Y) {T : Type*} [TopologicalSpace T] [MulAction G T]
  (j : T ≃ₜ ↥(s.proj ⁻¹' range c.onI)) (hj : ∀ (g : G) a, (j (g • a) : Y) = g • (j a : Y))

include hG hj in
/-- **Extension of a homotopy over `c(B × [0, 1])` across the collar.** Let `B` be hereditarily
paracompact, `Y` a Hausdorff `G`-space over `X` with orbit types constant along the lines of
`c(B × [1, 2])`, `j : T ≅ Y|c(B × [0, 1])` equivariant, `θ_z` a family of equivariant self-maps of
`Y` over `X`, and `Φ_{z, r}` an equivariant homotopy of their restrictions to `T`, over `X`. Then
there is an equivariant homotopy `F_{z, r}` of `θ_z` over `X` which is `Φ_{z, r}` on `T` and
stationary outside `c(B × [0, 2))`. On `c(B × [1, 2])`, where `Y` is a product (Theorem II.7.1),
it is `collarExtend`. -/
theorem exists_collarHomotopy (hB : HereditarilyParacompact B)
    (hτU : ∀ b (v v' : I), τ (upperCollar c (b, v)) = τ (upperCollar c (b, v')))
    {Z : Type*} [TopologicalSpace Z]
    (θ : C(Y × Z, Y)) (hθG : ∀ (g : G) w z, θ (g • w, z) = g • θ (w, z))
    (hθp : ∀ w z, s.proj (θ (w, z)) = s.proj w)
    (Φ : C(T × (Z × I), T)) (hΦG : ∀ (g : G) a p, Φ (g • a, p) = g • Φ (a, p))
    (hΦp : ∀ a p, s.proj (j (Φ (a, p))) = s.proj (j a))
    (hΦ0 : ∀ a z, (j (Φ (a, (z, 0))) : Y) = θ (j a, z)) :
    ∃ F : C(Y × (Z × I), Y), (∀ w z, F (w, (z, 0)) = θ (w, z)) ∧
      (∀ a p, F (j a, p) = j (Φ (a, p))) ∧
      (∀ (g : G) w p, F (g • w, p) = g • F (w, p)) ∧ ∀ w p, s.proj (F (w, p)) = s.proj w := by
  have hk := isEmbedding_upperCollar c
  let sW := s.restrictAlong hk
  have hconst : ∀ x x' : s.part (range (upperCollar c)),
      productBase sW.homeo x = productBase sW.homeo x' → orbitTypeOf G x = orbitTypeOf G x' :=
    fun x x' hxx' => by
      have key : ∀ p : B × I, τ (upperCollar c p) = τ (upperCollar c (p.1, 0)) := fun p =>
        hτU p.1 p.2 0
      rw [sW.orbitTypeOf_eq, sW.orbitTypeOf_eq]
      change τ (upperCollar c (sW.proj x)) = τ (upperCollar c (sW.proj x'))
      rw [key, key (sW.proj x'), show (sW.proj x).1 = (sW.proj x').1 from hxx']
  obtain ⟨ε, hε₁, hε₂, hε₃⟩ := exists_homeomorph_levelZero_prod hG hB sW.homeo hconst
  let L := levelZero sW.homeo
  -- the projection of `W = Y|c(B × [1, 2])` to `B × I`
  have hf1 : ∀ w, sW.proj w = (productBase sW.homeo ((ε w).1 : _), (ε w).2) := hε₂
  have hf3 : ∀ w : s.part (range (upperCollar c)),
      s.proj (w : Y) = upperCollar c (sW.proj w) := fun w =>
    (s.apply_restrictAlong_proj hk w).symm
  have hf2 : ∀ x : L, (sW.proj (x : s.part (range (upperCollar c)))).2 = 0 := fun x =>
    Subtype.ext (mem_levelZero.1 x.2)
  have hf4 : ∀ x : L, ε.symm (x, 0) = x := fun x => ε.symm_apply_eq.2 (hε₃ x).symm
  have hf6 : ∀ w : s.part (range (upperCollar c)), (sW.proj w).2 = 0 →
      ((ε w).1 : s.part (range (upperCollar c))) = w := fun w hw => by
    have h := hε₃ ⟨w, mem_levelZero.2 (congrArg Subtype.val hw)⟩
    rw [show ((⟨w, _⟩ : L) : s.part (range (upperCollar c))) = w from rfl] at h
    rw [h]
  have hsymm : ∀ (x : L) (v : I), sW.proj (ε.symm (x, v)) = (productBase sW.homeo (x : _), v) :=
    fun x v => by rw [hf1, ε.apply_symm_apply]
  have hθW : ∀ (w : s.part (range (upperCollar c))) z, s.proj (θ (w, z)) ∈
      range (upperCollar c) := fun w z => by rw [hθp]; exact w.2
  -- the family `y` on `W`
  obtain ⟨y, hy_def, hyc⟩ : ∃ y : L × I × Z → L, (∀ (x : L) (v : I) (z : Z),
      y (x, v, z) = (ε ⟨θ (ε.symm (x, v), z), hθW _ _⟩).1) ∧ Continuous y :=
    ⟨fun p => (ε ⟨θ (ε.symm (p.1, p.2.1), p.2.2), hθW _ _⟩).1, fun _ _ _ => rfl,
      continuous_fst.comp (ε.continuous.comp ((θ.continuous.comp
        ((continuous_subtype_val.comp (ε.symm.continuous.comp (continuous_fst.prodMk
          continuous_snd.fst))).prodMk continuous_snd.snd)).subtype_mk _))⟩
  have hyp : ∀ (x : L) v z, sW.proj ⟨θ (ε.symm (x, v), z), hθW _ _⟩ = (productBase sW.homeo
      (x : s.part (range (upperCollar c))), v) := fun x v z => by
    refine s.restrictAlong_proj_eq hk ?_
    change upperCollar c _ = s.proj (θ (_, z))
    rw [hθp, hf3, hsymm]
  -- the tube at the top level
  have hmemT : ∀ x : L, s.proj ((x : s.part (range (upperCollar c))) : Y) ∈ range c.onI :=
    fun x => by
      rw [hf3, show sW.proj (x : s.part (range (upperCollar c))) =
        ((sW.proj (x : s.part (range (upperCollar c)))).1, 0) from Prod.ext rfl (hf2 x),
        upperCollar_zero]
      exact mem_range_self _
  obtain ⟨tubeAt, htA, htAc⟩ : ∃ tubeAt : L × (Z × I) → Y,
      (∀ x p, tubeAt (x, p) = j (Φ (j.symm ⟨_, hmemT x⟩, p))) ∧ Continuous tubeAt :=
    ⟨fun p => j (Φ (j.symm ⟨_, hmemT p.1⟩, p.2)), fun _ _ => rfl,
      continuous_subtype_val.comp (j.continuous.comp (Φ.continuous.comp
        ((j.symm.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_fst)).subtype_mk _)).prodMk continuous_snd)))⟩
  have htubeAt : ∀ x p, s.proj (tubeAt (x, p)) =
      s.proj ((x : s.part (range (upperCollar c))) : Y) := fun x p => by
    rw [htA, hΦp, Homeomorph.apply_symm_apply]
  have hmemW : ∀ x p, s.proj (tubeAt (x, p)) ∈ range (upperCollar c) := fun x p => by
    rw [htubeAt]; exact (x : s.part (range (upperCollar c))).2
  have hprojW : ∀ x p, sW.proj ⟨tubeAt (x, p), hmemW x p⟩ =
      sW.proj (x : s.part (range (upperCollar c))) :=
    fun x p => s.restrictAlong_proj_eq hk (by rw [← hf3]; exact (htubeAt x p).symm)
  have hmemL : ∀ x p, (⟨tubeAt (x, p), hmemW x p⟩ : s.part (range (upperCollar c))) ∈ L :=
    fun x p => by
      have h1 : (sW.proj (⟨tubeAt (x, p), hmemW x p⟩ : s.part (range (upperCollar c)))).2 =
          0 := (congrArg Prod.snd (hprojW x p)).trans (hf2 x)
      exact mem_levelZero.2 (congrArg Subtype.val h1)
  obtain ⟨h, hh_def, hhc⟩ : ∃ h : L × Z × I → L, (∀ (x : L) (z : Z) (r : I),
      (((h (x, z, r) : L) : s.part (range (upperCollar c))) : Y) = tubeAt (x, (z, r))) ∧
      Continuous h :=
    ⟨fun p => ⟨⟨tubeAt (p.1, p.2), hmemW p.1 p.2⟩, hmemL p.1 p.2⟩, fun _ _ _ => rfl,
      Continuous.subtype_mk (Continuous.subtype_mk (htAc.comp (continuous_fst.prodMk
        continuous_snd)) fun p => hmemW p.1 p.2) fun p => hmemL p.1 p.2⟩
  have hyh : ∀ x z, h (x, z, 0) = y (x, 0, z) := fun x z => by
    apply Subtype.ext
    apply Subtype.ext
    have h1 : ((ε ⟨θ (ε.symm (x, 0), z), hθW _ _⟩).1 : s.part (range (upperCollar c))) =
        ⟨θ (ε.symm (x, 0), z), hθW _ _⟩ := hf6 _ (by rw [hyp])
    rw [hh_def, hy_def, h1, htA, hΦ0, Homeomorph.apply_symm_apply, hf4]
  obtain ⟨Gm, hGm_def⟩ : ∃ Gm : L × I × Z × I → L, Gm = collarExtend y h := ⟨_, rfl⟩
  have hGm : Continuous Gm := hGm_def ▸ continuous_collarExtend hyc hhc hyh
  -- equivariance and base of `y`, `h` and `Gm`
  have hprojEq : ∀ w w' : s.part (range (upperCollar c)), s.proj (w : Y) = s.proj (w' : Y) →
      sW.proj w = sW.proj w' := fun w w' hw =>
    s.restrictAlong_proj_eq hk (by rw [← hf3]; exact hw.symm)
  have e3 : ∀ q v, (ε q).2 = v → ε.symm ((ε q).1, v) = q := fun q v hq => by
    rw [← hq]; exact ε.symm_apply_apply q
  have hsymmG : ∀ (g : G) (x : L) (v : I), ε.symm (g • x, v) = g • ε.symm (x, v) :=
    fun g x v => by rw [ε.symm_apply_eq, hε₁, ε.apply_symm_apply]
  have hyG : ∀ (g : G) x v z, y (g • x, v, z) = g • y (x, v, z) := fun g x v z => by
    have h1 : (⟨θ (ε.symm (g • x, v), z), hθW _ _⟩ : s.part (range (upperCollar c))) =
        g • ⟨θ (ε.symm (x, v), z), hθW _ _⟩ := Subtype.ext (by
      rw [hsymmG]; exact hθG g _ z)
    rw [hy_def, hy_def, h1, hε₁]
  have htAG : ∀ (g : G) x p, tubeAt (g • x, p) = g • tubeAt (x, p) := fun g x p => by
    rw [htA, htA]
    have e1 : j.symm ⟨_, hmemT (g • x)⟩ = g • j.symm ⟨_, hmemT x⟩ := by
      rw [j.symm_apply_eq]
      apply Subtype.ext
      rw [hj, j.apply_symm_apply]
      rfl
    rw [e1, hΦG, hj]
  have hhG : ∀ (g : G) x z r, h (g • x, z, r) = g • h (x, z, r) := fun g x z r => by
    apply Subtype.ext
    apply Subtype.ext
    rw [hh_def, htAG, ← hh_def x z r]
    rfl
  have hGmG : ∀ (g : G) x v z r, Gm (g • x, v, z, r) = g • Gm (x, v, z, r) :=
    fun g x v z r => by
      rw [hGm_def, collarExtend_apply, collarExtend_apply]
      split_ifs
      · exact hhG g _ _ _
      · exact hyG g _ _ _
  have hyB : ∀ x v z, productBase sW.homeo ((y (x, v, z) : L) : s.part (range (upperCollar c))) =
      productBase sW.homeo (x : s.part (range (upperCollar c))) := fun x v z => by
    have h1 := congrArg Prod.fst (hf1 ⟨θ (ε.symm (x, v), z), hθW _ _⟩)
    have h2 := congrArg Prod.fst (hyp x v z)
    dsimp only at h1 h2
    rw [hy_def, ← h1, h2]
  have hhB : ∀ x z r, productBase sW.homeo ((h (x, z, r) : L) : s.part (range (upperCollar c))) =
      productBase sW.homeo (x : s.part (range (upperCollar c))) := fun x z r =>
    congrArg Prod.fst (hprojEq _ _ (by rw [hh_def, htubeAt]))
  have hGmB : ∀ x v z r, productBase sW.homeo ((Gm (x, v, z, r) : L) :
      s.part (range (upperCollar c))) = productBase sW.homeo (x : s.part (range (upperCollar c))) :=
    fun x v z r => by
      rw [hGm_def, collarExtend_apply]
      split_ifs
      · exact hhB _ _ _
      · exact hyB _ _ _
  have hGmZ : ∀ x v z, Gm (x, v, z, 0) = y (x, v, z) := fun x v z => by
    rw [hGm_def]; exact collarExtend_zero_right hyh x v z
  have hGm0 : ∀ x z r, Gm (x, 0, z, r) = h (x, z, r) := fun x z r => by
    rw [hGm_def]; exact collarExtend_zero_left y h x z r
  have hGm1 : ∀ x z r, Gm (x, 1, z, r) = y (x, 1, z) := fun x z r => by
    rw [hGm_def]; exact collarExtend_one_left y h x z r
  have hεv : ∀ u : s.part (range (upperCollar c)), (sW.proj u).2 = (ε u).2 := fun u =>
    congrArg Prod.snd (hf1 u)
  have hyv : ∀ x v z, (ε ⟨θ (ε.symm (x, v), z), hθW _ _⟩).2 = v := fun x v z =>
    (hεv _).symm.trans (congrArg Prod.snd (hyp x v z))
  -- the homotopy
  obtain ⟨F, hF1, hF2, hF3⟩ : ∃ F : Y × (Z × I) → Y,
      (∀ w p (hw : s.proj w ∈ range c.onI), F (w, p) = j (Φ (j.symm ⟨w, hw⟩, p))) ∧
      (∀ w p (hw : s.proj w ∈ range (upperCollar c)), F (w, p) =
        ε.symm (Gm ((ε ⟨w, hw⟩).1, (ε ⟨w, hw⟩).2, p.1, p.2), (ε ⟨w, hw⟩).2)) ∧
      (∀ w p, s.proj w ∉ c.toFun '' {p | (p.2 : ℝ) < 2} → F (w, p) = θ (w, p.1)) := by
    classical
    refine ⟨fun q => if h1 : s.proj q.1 ∈ range c.onI then j (Φ (j.symm ⟨q.1, h1⟩, q.2)) else
      if h2 : s.proj q.1 ∈ range (upperCollar c) then
        ε.symm (Gm ((ε ⟨q.1, h2⟩).1, (ε ⟨q.1, h2⟩).2, q.2.1, q.2.2), (ε ⟨q.1, h2⟩).2)
      else θ (q.1, q.2.1), fun w p hw => dite_eq_left hw, fun w p hw => ?_, fun w p hw => ?_⟩
    · dsimp only
      by_cases h1 : s.proj w ∈ range c.onI
      · rw [dite_eq_left h1]
        set u : s.part (range (upperCollar c)) := ⟨w, hw⟩
        have hu : (sW.proj u).2 = 0 := by
          have h3 := h1
          rw [show s.proj w = s.proj (u : Y) from rfl, hf3] at h3
          exact eq_zero_of_upperCollar_mem_range_onI c h3
        have hx : ((ε u).1 : s.part (range (upperCollar c))) = u := hf6 u hu
        rw [← hεv, hu, hGm0, hf4, hh_def, htA]
        rw [show (⟨(((ε u).1 : s.part (range (upperCollar c))) : Y), hmemT (ε u).1⟩ :
          s.proj ⁻¹' range c.onI) = ⟨w, h1⟩ from Subtype.ext (by
            change (((ε u).1 : s.part (range (upperCollar c))) : Y) = (u : Y)
            rw [hx])]
      · rw [dite_eq_right h1, dite_eq_left hw]
    · dsimp only
      have h1 : s.proj w ∉ range c.onI := fun h1 => hw (range_onI_subset_image_lt c h1)
      rw [dite_eq_right h1]
      by_cases h2 : s.proj w ∈ range (upperCollar c)
      · rw [dite_eq_left h2]
        set u : s.part (range (upperCollar c)) := ⟨w, h2⟩
        have hu : (ε u).2 = 1 := by
          rw [← hεv]
          have h3 := hw
          rw [show s.proj w = s.proj (u : Y) from rfl, hf3] at h3
          exact eq_one_of_upperCollar_notMem c h3
        rw [hu, hGm1, hy_def, e3 _ _ (hyv _ _ _)]
        show θ (↑(ε.symm ((ε u).1, 1)), p.1) = θ (w, p.1)
        rw [e3 u _ hu]
      · rw [dite_eq_right h2]
  -- continuity
  have hFj : ∀ a p, F (j a, p) = j (Φ (a, p)) := fun a p => by
    rw [hF1 _ _ (j a).2, Subtype.coe_eta, j.symm_apply_apply]
  have hFe : ∀ q : (L × I) × (Z × I), F (ε.symm q.1, q.2) =
      ε.symm (Gm (q.1.1, q.1.2, q.2.1, q.2.2), q.1.2) := fun q => by
    rw [hF2 _ _ (ε.symm q.1).2, Subtype.coe_eta, ε.apply_symm_apply]
  have hS₁ : IsClosed (s.proj ⁻¹' range c.onI) := c.isClosed_range_onI.preimage s.continuous_proj
  have hS₂ : IsClosed ((s.part (range (upperCollar c)) : Set Y)) := by
    rw [SpaceOver.coe_part]
    exact (isClosed_range_upperCollar c).preimage s.continuous_proj
  have hS₃ : IsClosed (s.proj ⁻¹' (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ) :=
    c.isOpen_image_lt.isClosed_compl.preimage s.continuous_proj
  have c₁ : ContinuousOn F ((s.proj ⁻¹' range c.onI) ×ˢ univ) :=
    continuousOn_prod_univ_of_homeomorph j ((continuous_subtype_val.comp
      (j.continuous.comp Φ.continuous)).congr fun q => (hFj q.1 q.2).symm)
  have c₂ : ContinuousOn F (((s.part (range (upperCollar c)) : Set Y)) ×ˢ univ) :=
    continuousOn_prod_univ_of_homeomorph ε.symm ((continuous_subtype_val.comp
      (ε.symm.continuous.comp ((hGm.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
        (continuous_snd.fst.prodMk continuous_snd.snd)))).prodMk continuous_fst.snd))).congr
        fun q => (hFe q).symm)
  have c₃ : ContinuousOn F ((s.proj ⁻¹' (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ) ×ˢ univ) :=
    (θ.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn.congr
      fun q hq => hF3 q.1 q.2 hq.1
  have hFc : Continuous F := by
    rw [← continuousOn_univ]
    refine ((c₁.union_of_isClosed c₂ (hS₁.prod isClosed_univ)
      (hS₂.prod isClosed_univ)).union_of_isClosed c₃ ((hS₁.prod isClosed_univ).union
        (hS₂.prod isClosed_univ)) (hS₃.prod isClosed_univ)).mono
      fun q _ => ?_
    rcases mem_range_onI_or_upperCollar c (s.proj q.1) with h | h | h
    · exact Or.inl (Or.inl ⟨h, trivial⟩)
    · exact Or.inl (Or.inr ⟨h, trivial⟩)
    · exact Or.inr ⟨h, trivial⟩
  refine ⟨⟨F, hFc⟩, fun w z => ?_, hFj, fun g w p => ?_, fun w p => ?_⟩
  · change F (w, z, 0) = θ (w, z)
    rcases mem_range_onI_or_upperCollar c (s.proj w) with h1 | h2 | h3
    · rw [hF1 _ _ h1, hΦ0, j.apply_symm_apply]
    · rw [hF2 _ _ h2]
      dsimp only
      rw [hGmZ, hy_def, e3 _ _ (hyv _ _ _)]
      show θ (↑(ε.symm ((ε ⟨w, h2⟩).1, (ε ⟨w, h2⟩).2)), z) = θ (w, z)
      rw [e3 _ _ rfl]
    · exact hF3 _ _ h3
  · change F (g • w, p) = g • F (w, p)
    rcases mem_range_onI_or_upperCollar c (s.proj w) with h1 | h2 | h3
    · have h1' : s.proj (g • w) ∈ range c.onI := by rw [s.proj_smul]; exact h1
      have e1 : j.symm ⟨g • w, h1'⟩ = g • j.symm ⟨w, h1⟩ := by
        rw [j.symm_apply_eq]
        apply Subtype.ext
        rw [hj, j.apply_symm_apply]
      rw [hF1 _ _ h1', hF1 _ _ h1, e1, hΦG, hj]
    · have h2' : s.proj (g • w) ∈ range (upperCollar c) := by rw [s.proj_smul]; exact h2
      rw [hF2 _ _ h2', hF2 _ _ h2,
        show (⟨g • w, h2'⟩ : s.part (range (upperCollar c))) = g • ⟨w, h2⟩ from rfl, hε₁]
      dsimp only
      rw [hGmG, hsymmG]
      rfl
    · have h3' : s.proj (g • w) ∉ c.toFun '' {p | (p.2 : ℝ) < 2} := by rw [s.proj_smul]; exact h3
      rw [hF3 _ _ h3', hF3 _ _ h3, hθG]
  · change s.proj (F (w, p)) = s.proj w
    rcases mem_range_onI_or_upperCollar c (s.proj w) with h1 | h2 | h3
    · rw [hF1 _ _ h1, hΦp, j.apply_symm_apply]
    · rw [hF2 _ _ h2, hf3, hsymm, hGmB, ← hf1, ← hf3]
    · rw [hF3 _ _ h3, hθp]

end Generic

/-! ### The homotopy on `Y(ρ, (Q, f))` -/

section Second

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Yc" => secondClassSpace hHK c hP hf hτH
set_option quotPrecheck false in
local notation "sY" => secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH
set_option quotPrecheck false in
local notation "tH" => secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK

/-- The tube `M_π ×_S Q ≅ Y|c(B × [0, 1])` is equivariant. -/
theorem coe_secondClassTubeHomeomorph_smul (g : G)
    (a : BalancedProduct (normalizerInfQuotient hHK) Mπ Q) :
    (tH (g • a) : Yc) = g • (tH a : Yc) := by
  induction a using Quotient.inductionOn with
  | h a =>
  obtain ⟨m, q⟩ := a
  change (tH (BalancedProduct.mk _ (g • m) q) : Yc) = g • (tH (BalancedProduct.mk _ m q) : Yc)
  induction m using ind with
  | cyl p =>
    obtain ⟨t, a⟩ := p
    rw [TopComb.MappingCylinder.smul_mkCyl, coe_secondClassTubeHomeomorph_mkCyl,
      coe_secondClassTubeHomeomorph_mkCyl, CylinderAttach.smul_cylMap topIncl_smul,
      TopComb.MappingCylinder.smul_mkCyl, secondClassTopHomeomorph_smul]
  | base y =>
    rw [TopComb.MappingCylinder.smul_mkBase, coe_secondClassTubeHomeomorph_mkBase,
      coe_secondClassTubeHomeomorph_mkBase, CylinderAttach.smul_cylMap topIncl_smul,
      TopComb.MappingCylinder.smul_mkBase]
    rfl

variable [T2Space P] [T2Space Q]

/-- **Extension of a homotopy of the tube to `Y(ρ, (Q, f))`** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.7.1, p. 262). For `B` hereditarily paracompact, a family
`θ_z` of equivariant self-maps of `Y = Y(ρ, (Q, f))` over `X` and an equivariant homotopy
`Φ_{z, r}` over `X` of their restrictions `Φ_{z, 0}` to the tube `M_π ×_S Q`, there is an
equivariant homotopy `F_{z, r}` of `θ_z` over `X` which is `Φ_{z, r}` on the tube. -/
theorem exists_secondClassCollarHomotopy (hB : HereditarilyParacompact B) {Z : Type*}
    [TopologicalSpace Z]
    (θ : C(Yc × Z, Yc)) (hθG : ∀ (g : G) w z, θ (g • w, z) = g • θ (w, z))
    (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    (Φ : C(BalancedProduct (normalizerInfQuotient hHK) Mπ Q × (Z × I),
      BalancedProduct (normalizerInfQuotient hHK) Mπ Q))
    (hΦG : ∀ (g : G) a p, Φ (g • a, p) = g • Φ (a, p))
    (hΦp : ∀ a p, (sY).proj (tH (Φ (a, p))) = (sY).proj (tH a))
    (hΦ0 : ∀ a z, (tH (Φ (a, (z, 0))) : Yc) = θ (tH a, z)) :
    ∃ F : C(Yc × (Z × I), Yc), (∀ w z, F (w, (z, 0)) = θ (w, z)) ∧
      (∀ a p, F (tH a, p) = tH (Φ (a, p))) ∧
      (∀ (g : G) w p, F (g • w, p) = g • F (w, p)) ∧
        ∀ w p, (sY).proj (F (w, p)) = (sY).proj w := by
  have := t2Space_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  have := continuousSMul_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  exact exists_collarHomotopy hG c (sY) (tH)
    (coe_secondClassTubeHomeomorph_smul hHK c hP hf hτH hG hH hK hτK) hB
    (fun b v v' => by
      rw [hτH _ (upperCollar_ne_onI_zero c _), hτH _ (upperCollar_ne_onI_zero c _)])
    θ hθG hθp Φ hΦG hΦp hΦ0

end Second

end TopComb
