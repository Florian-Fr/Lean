module

public import TopComb.BoxCriterion.EulerClasses
public import TopComb.BoxCriterion.SphericalCones

/-!
# A class on the sphere bundle of a representation

Let `G` be a finite elementary abelian `p`-group, `V` an orthogonal representation of dimension `N`
whose space `V₀` of fixed vectors is not zero, and `E` a highly connected compact free `G`-space.
There is a class in `Ȟ^{N-1}(E ×_G S(V); 𝔽_p)` whose restriction to `E ×_G S(V₀)` does not come from
`E/G`. This is the property of the class `Θ` of Lemma 3.5 of arXiv:2610.32086 that is used in the
proof of Theorem 3.6 there.

The class is constructed with the closed sets

`P k = {[e, x] | ⟨x, b k⟩ ≥ 0 and ⟨x, b i⟩ = 0 for i > k}`, `Q k = {[e, x] | ⟨x, b k⟩ ≤ 0, …}`

for an orthonormal basis `b 0, …, b (f - 1)` of `V₀`. Here `P 0 ∩ Q 0` is the part over the sphere
of the orthogonal complement of `V₀`, where a nonzero class of the base in degree `N - f` vanishes.

* `TopComb.BoxCriterion.exists_class_not_from_base`: the class.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory Topology MulAction TopComb.Cech Module
open TopComb.BorelCech hiding cohomology
open TopComb.OrbitDegree (fixedVec restrictOrthogonal)
open scoped RealInnerProductSpace

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (θ : G →* (V ≃ₗᵢ[ℝ] V))

/-! ### The spheres of the fixed vectors and of the complement -/

/-- The sphere of the space of fixed vectors, with the trivial action. -/
abbrev FixedSphere : Type := RepSphere (1 : G →* (fixedVec θ ⊤ ≃ₗᵢ[ℝ] fixedVec θ ⊤))

/-- The sphere of the orthogonal complement of the fixed vectors. -/
abbrev ComplementSphere : Type := RepSphere (restrictOrthogonal θ)

/-- The inclusion of the sphere of the fixed vectors. -/
def fixedIncl : C(FixedSphere θ, RepSphere θ) where
  toFun x := RepSphere.mk (RepSphere.val (T := fixedVec θ ⊤) _ x : V) (RepSphere.norm_val x)
  continuous_toFun := ((by fun_prop : Continuous fun v : fixedVec θ ⊤ => (v : V)).comp
    RepSphere.continuous_val).subtype_mk _

/-- The inclusion of the sphere of the complement of the fixed vectors. -/
def complementIncl : C(ComplementSphere θ, RepSphere θ) where
  toFun x := RepSphere.mk (RepSphere.val (T := (fixedVec θ ⊤)ᗮ) _ x : V) (RepSphere.norm_val x)
  continuous_toFun := ((by fun_prop : Continuous fun v : (fixedVec θ ⊤)ᗮ => (v : V)).comp
    RepSphere.continuous_val).subtype_mk _

@[simp] theorem val_fixedIncl (x : FixedSphere θ) :
    RepSphere.val θ (fixedIncl θ x) = (RepSphere.val (T := fixedVec θ ⊤) _ x : V) := rfl

@[simp] theorem val_complementIncl (x : ComplementSphere θ) :
    RepSphere.val θ (complementIncl θ x) =
      (RepSphere.val (T := (fixedVec θ ⊤)ᗮ) _ x : V) := rfl

theorem fixedIncl_smul (g : G) (x : FixedSphere θ) :
    fixedIncl θ (g • x) = g • fixedIncl θ x :=
  RepSphere.val_injective ((RepSphere.val (T := fixedVec θ ⊤) _ x).2 g (Subgroup.mem_top g)).symm

theorem complementIncl_smul (g : G) (x : ComplementSphere θ) :
    complementIncl θ (g • x) = g • complementIncl θ x :=
  RepSphere.val_injective rfl

/-! ### The hemispheres -/

variable (E : Type) [MulAction G E]

/-- The function `[e, x] ↦ ⟨x, v⟩` on `E ×_G S(V)` for a fixed vector `v`. -/
def innerFixed (v : fixedVec θ ⊤) : AssocSpace G E (RepSphere θ) → ℝ :=
  Quotient.lift (fun p => ⟪RepSphere.val θ p.2, (v : V)⟫) (by
    rintro ⟨e, x⟩ ⟨e', x'⟩ ⟨g, hg⟩
    have h : g • x' = x := congrArg Prod.snd hg
    change ⟪RepSphere.val θ x, (v : V)⟫ = ⟪RepSphere.val θ x', (v : V)⟫
    rw [← h, RepSphere.val_smul, ← LinearIsometryEquiv.inner_map_map (θ g) (RepSphere.val θ x'),
      v.2 g (Subgroup.mem_top g)])

@[simp] theorem innerFixed_mk (v : fixedVec θ ⊤) (e : E) (x : RepSphere θ) :
    innerFixed θ E v (Quotient.mk _ (e, x)) = ⟪RepSphere.val θ x, (v : V)⟫ := rfl

theorem continuous_innerFixed [TopologicalSpace E] (v : fixedVec θ ⊤) :
    Continuous (innerFixed θ E v) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (((RepSphere.continuous_val (θ := θ)).comp continuous_snd).inner continuous_const)

/-- The part of `E ×_G S(V)` where the product with `s • w k` is nonnegative and the products with
`w i`, `i > k`, are zero. -/
def hemisphere (w : ℕ → fixedVec θ ⊤) (s : ℝ) (k : ℕ) : Set (AssocSpace G E (RepSphere θ)) :=
  {y | (∀ i, k < i → innerFixed θ E (w i) y = 0) ∧ 0 ≤ s * innerFixed θ E (w k) y}

theorem isClosed_hemisphere [TopologicalSpace E] (w : ℕ → fixedVec θ ⊤) (s : ℝ) (k : ℕ) :
    IsClosed (hemisphere θ E w s k) := by
  have h : hemisphere θ E w s k = (⋂ (i) (_ : k < i), {y | innerFixed θ E (w i) y = 0}) ∩
      {y | 0 ≤ s * innerFixed θ E (w k) y} := by
    ext y
    simp [hemisphere]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq (continuous_innerFixed θ E _) continuous_const
  · exact isClosed_le continuous_const (continuous_const.mul (continuous_innerFixed θ E _))

/-- The intersection of two opposite hemispheres. -/
theorem mem_hemisphere_inter_iff (w : ℕ → fixedVec θ ⊤) (k : ℕ)
    (y : AssocSpace G E (RepSphere θ)) :
    y ∈ hemisphere θ E w 1 k ∩ hemisphere θ E w (-1) k ↔
      ∀ i, k ≤ i → innerFixed θ E (w i) y = 0 := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, -, h₃⟩ i hi
    rcases hi.eq_or_lt with rfl | hi
    · linarith
    · exact h₁ i hi
  · intro h
    exact ⟨⟨fun i hi => h i hi.le, by rw [h k le_rfl, mul_zero]⟩,
      fun i hi => h i hi.le, by rw [h k le_rfl, mul_zero]⟩

/-- The union of two opposite hemispheres. -/
theorem mem_hemisphere_union_iff (w : ℕ → fixedVec θ ⊤) (k : ℕ)
    (y : AssocSpace G E (RepSphere θ)) :
    y ∈ hemisphere θ E w 1 k ∪ hemisphere θ E w (-1) k ↔
      ∀ i, k < i → innerFixed θ E (w i) y = 0 := by
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total 0 (innerFixed θ E (w k) y) with h' | h'
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩

theorem hemisphere_inter_succ (w : ℕ → fixedVec θ ⊤) (k : ℕ) :
    hemisphere θ E w 1 (k + 1) ∩ hemisphere θ E w (-1) (k + 1) =
      hemisphere θ E w 1 k ∪ hemisphere θ E w (-1) k := by
  ext y
  rw [mem_hemisphere_inter_iff, mem_hemisphere_union_iff]
  rfl

/-! ### The part over the sphere of the complement -/

section Class

variable [Finite G] [TopologicalSpace E] [ContinuousConstSMul G E] [CompactSpace E] [T2Space E]
  [FiniteDimensional ℝ V] {E}

omit [Finite G] [ContinuousConstSMul G E] [CompactSpace E] [T2Space E] in
/-- A class of `E/G` that vanishes on `E ×_G S(V₀ᗮ)` vanishes on every set of points `[e, x]` with
`x` orthogonal to a spanning family of fixed vectors. -/
theorem baseMap_eq_zero_of_complement [Finite G] [ContinuousConstSMul G E] [CompactSpace E]
    [T2Space E] {R : Type} [CommRing R] {M : ModuleCat.{0} R} {m : ℕ} (w : ℕ → fixedVec θ ⊤)
    (hw : Submodule.span ℝ (range w) = ⊤) {C : Set (AssocSpace G E (RepSphere θ))}
    (hC : ∀ y, y ∈ C ↔ ∀ i, innerFixed θ E (w i) y = 0)
    {c : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ M m}
    (h : basePullback E (ComplementSphere θ) M m c = 0) :
    baseMap M (toBase G E (RepSphere θ)).continuous C m c = 0 := by
  have : T2Space (AssocSpace G E (RepSphere θ)) := t2Space_orbitRel_quotient_of_finite
  let j := borelMap E (complementIncl θ) (complementIncl_smul θ)
  have hj : ∀ y, j y ∈ C := by
    intro y
    rw [hC]
    induction y using Quotient.inductionOn with | h p
    exact fun i => (Submodule.mem_orthogonal' _ _).1
      (RepSphere.val (T := (fixedVec θ ⊤)ᗮ) _ p.2).2 _ (w i).2
  have hinj : Function.Injective j := by
    intro y y' hy
    induction y using Quotient.inductionOn with | h p
    induction y' using Quotient.inductionOn with | h p'
    obtain ⟨g, hg⟩ := Quotient.exact hy
    refine Quotient.sound ⟨g, Prod.ext (show g • p'.1 = p.1 from congrArg Prod.fst hg) ?_⟩
    have h1 : g • complementIncl θ p'.2 = complementIncl θ p.2 := congrArg Prod.snd hg
    rw [← complementIncl_smul] at h1
    exact RepSphere.val_injective (Subtype.ext (congrArg (RepSphere.val θ) h1))
  have hsurj : ∀ y ∈ C, ∃ z, j z = y := by
    intro y hy
    rw [hC] at hy
    induction y using Quotient.inductionOn with | h p
    have h1 : RepSphere.val θ p.2 ∈ (fixedVec θ ⊤)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have h2 : (⟨u, hu⟩ : fixedVec θ ⊤) ∈ Submodule.span ℝ (range w) := hw ▸ Submodule.mem_top
      refine Submodule.span_induction (s := range w)
        (p := fun (u : fixedVec θ ⊤) _ => ⟪RepSphere.val θ p.2, (u : V)⟫ = 0) ?_ ?_ ?_ ?_ h2
      · rintro _ ⟨i, rfl⟩
        exact hy i
      · exact inner_zero_right _
      · intro a b _ _ ha hb
        rw [Submodule.coe_add, inner_add_right, ha, hb, add_zero]
      · intro r a _ ha
        rw [Submodule.coe_smul, real_inner_smul_right, ha, mul_zero]
    exact ⟨Quotient.mk _ (p.1, RepSphere.mk ⟨_, h1⟩ (RepSphere.norm_val p.2)), rfl⟩
  let e : AssocSpace G E (ComplementSphere θ) ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun y => (⟨j y, hj y⟩ : C))
      ⟨fun y y' hy => hinj (congrArg Subtype.val hy), fun y => by
        obtain ⟨z, hz⟩ := hsurj y y.2
        exact ⟨z, Subtype.ext hz⟩⟩) (j.continuous.subtype_mk _)
  have key := cohomologyMap_apply_comp (M := M) (i := m) e.symm.continuous
    (toBase G E (ComplementSphere θ)).continuous
    ((toBase G E (RepSphere θ)).continuous.comp (continuous_subtype_val (p := (· ∈ C))))
    (fun y => by
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      exact (toBase_borelMap (complementIncl θ) (complementIncl_smul θ) z).symm)
    (empty_subset _) (empty_subset _) (empty_subset _) c
  exact key.symm.trans ((congrArg _ h).trans (map_zero _))

omit [Finite G] [ContinuousConstSMul G E] [CompactSpace E] [T2Space E] in
/-- The fibres over `E/G` of the part of `E ×_G S(V₀)` in a hemisphere have the cohomology of a
point. -/
theorem isIso_pointCohomologyMap_hemisphere {R : Type} [CommRing R] {M : ModuleCat.{0} R}
    (w : ℕ → fixedVec θ ⊤) {s : ℝ} (hs : s ≠ 0) {i : ℕ} (h₁ : ∀ j, i < j → ⟪w i, w j⟫ = 0)
    (h₂ : 0 < ⟪w i, w i⟫) (e : E) (n : ℕ) :
    IsIso (pointCohomologyMap ↥{x : FixedSphere θ | (Quotient.mk _ (e, x) :
      AssocSpace G E (FixedSphere θ)) ∈ borelMap E (fixedIncl θ) (fixedIncl_smul θ) ⁻¹'
        hemisphere θ E w s i} M n) := by
  have key := isIso_pointCohomologyMap_unit_vectors
    (1 : G →* (fixedVec θ ⊤ ≃ₗᵢ[ℝ] fixedVec θ ⊤)) M
    (K := {v | (∀ j, i < j → ⟪v, w j⟫ = 0) ∧ 0 ≤ s * ⟪v, w i⟫}) (v := s • w i) ?_ ?_ ?_ ?_ ?_ n
  · exact key
  · have h : {v : fixedVec θ ⊤ | (∀ j, i < j → ⟪v, w j⟫ = 0) ∧ 0 ≤ s * ⟪v, w i⟫} =
        (⋂ (j) (_ : i < j), {v | ⟪v, w j⟫ = 0}) ∩ {v | 0 ≤ s * ⟪v, w i⟫} := by
      ext v
      simp
    rw [h]
    exact (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop))
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    refine ⟨fun j hj => by rw [inner_add_left, hx j hj, hy j hj, add_zero], ?_⟩
    rw [inner_add_left, mul_add]
    exact add_nonneg hx' hy'
  · rintro c hc x ⟨hx, hx'⟩
    refine ⟨fun j hj => by rw [real_inner_smul_left, hx j hj, mul_zero], ?_⟩
    rw [real_inner_smul_left, mul_left_comm]
    exact mul_nonneg hc hx'
  · refine ⟨fun j hj => by rw [real_inner_smul_left, h₁ j hj, mul_zero], ?_⟩
    rw [real_inner_smul_left, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg s) h₂.le
  · rintro ⟨-, h⟩
    rw [inner_neg_left, real_inner_smul_left, mul_neg, ← mul_assoc] at h
    have := mul_pos (mul_self_pos.2 hs) h₂
    linarith

variable {p : ℕ} [Fact p.Prime]

/-- **The class on the sphere bundle** (compare Lemma 3.5 of arXiv:2610.32086). Let the elementary
abelian `p`-group `G` act orthogonally on the Euclidean space `V` of dimension `N`, let the space
`V₀` of the fixed vectors be different from zero, and let `E` be a compact `(N - 1)`-connected free
`G`-space. Then there is a class in `Ȟ^{N-1}(E ×_G S(V); 𝔽_p)` whose restriction to `E ×_G S(V₀)`
does not come from `E/G`. -/
theorem exists_class_not_from_base [Nonempty E] (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) (hE : IsENR E) (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
    (hconn : TopologicalSpace.IsConnBelow (finrank ℝ V) E)
    (hfix : 0 < finrank ℝ (fixedVec θ ⊤)) :
    ∃ t : cohomology PUnit.{1} (AssocSpace G E (RepSphere θ)) ∅
        (Smith.fieldCoeff.{0, 0} (ZMod p)) (finrank ℝ V - 1),
      borelPullback (E := E) _ (fixedIncl θ) (fixedIncl_smul θ) _ t ∉
        LinearMap.range (basePullback E (FixedSphere θ) (Smith.fieldCoeff.{0, 0} (ZMod p))
          (finrank ℝ V - 1)) := by
  have : T2Space (AssocSpace G E (RepSphere θ)) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (AssocSpace G E (FixedSphere θ)) := t2Space_orbitRel_quotient_of_finite
  have hdim := Submodule.finrank_add_finrank_orthogonal (fixedVec θ ⊤)
  obtain ⟨c, hc, hc'⟩ := exists_class_vanishing_on_unitSphere (p := p) hcomm hexp hE hfree
    (hconn.mono (by omega)) (restrictOrthogonal θ) fun v hv => by
      have h1 : (v : V) ∈ fixedVec θ ⊤ := fun g _ => congrArg Subtype.val (hv g)
      exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 v.2 _ h1))
  let b := stdOrthonormalBasis ℝ (fixedVec θ ⊤)
  let w : ℕ → fixedVec θ ⊤ := fun i =>
    if h : i < finrank ℝ (fixedVec θ ⊤) then b ⟨i, h⟩ else 0
  have hwb : ∀ i (h : i < finrank ℝ (fixedVec θ ⊤)), w i = b ⟨i, h⟩ := fun i h => dite_eq_left h
  have hw : Submodule.span ℝ (range w) = ⊤ := by
    refine top_le_iff.1 (b.toBasis.span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨i, by rw [hwb i i.2, OrthonormalBasis.coe_toBasis]⟩
  let q := borelMap E (fixedIncl θ) (fixedIncl_smul θ)
  have hπq : (toBase G E (RepSphere θ) ∘ q : _ → _) = toBase G E (FixedSphere θ) :=
    funext (toBase_borelMap (fixedIncl θ) (fixedIncl_smul θ))
  have hbij : ∀ s : ℝ, s ≠ 0 → ∀ i < finrank ℝ (fixedVec θ ⊤), ∀ n, Function.Bijective
      (baseMap (Smith.fieldCoeff.{0, 0} (ZMod p))
        ((toBase G E (RepSphere θ)).continuous.comp q.continuous)
        (q ⁻¹' hemisphere θ E w s i) n) := by
    intro s hs i hi n
    have h1 := (bijective_baseMap_of_fibres (M := Smith.fieldCoeff.{0, 0} (ZMod p)) (N := n + 1)
      hfree ((isClosed_hemisphere θ E w s i).preimage q.continuous)
      fun e n _ => isIso_pointCohomologyMap_hemisphere θ w hs (fun j hj => ?_) ?_ e n).1 n
        n.lt_succ_self
    · exact bijective_baseMap_congr hπq.symm _ _ h1
    · by_cases hj' : j < finrank ℝ (fixedVec θ ⊤)
      · rw [hwb i hi, hwb j hj']
        exact b.orthonormal.2 fun h => hj.ne (congrArg Fin.val h)
      · rw [show w j = 0 from dite_eq_right hj', inner_zero_right]
    · rw [hwb i hi, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
      exact one_pos
  have h0 := HasClass.of_sequence (toBase G E (RepSphere θ)).continuous q.continuous
    (P := hemisphere θ E w 1) (Q := hemisphere θ E w (-1))
    (fun i _ => isClosed_hemisphere θ E w 1 i) (fun i _ => isClosed_hemisphere θ E w (-1) i)
    (fun i _ => hemisphere_inter_succ θ E w i) (hbij 1 one_ne_zero)
    (hbij (-1) (neg_ne_zero.2 one_ne_zero)) hc
    (baseMap_eq_zero_of_complement θ w hw
      (fun y => (mem_hemisphere_inter_iff θ E w 0 y).trans (by simp)) hc')
    (finrank ℝ (fixedVec θ ⊤) - 1) (by omega)
  have huniv : hemisphere θ E w 1 (finrank ℝ (fixedVec θ ⊤) - 1) ∪
      hemisphere θ E w (-1) (finrank ℝ (fixedVec θ ⊤) - 1) = univ := by
    refine eq_univ_of_forall fun y => (mem_hemisphere_union_iff θ E w _ y).2 fun i hi => ?_
    have h1 : w i = 0 := dite_eq_right (by omega)
    rw [h1]
    induction y using Quotient.inductionOn with | h p
    exact inner_zero_right _
  rw [huniv, show finrank ℝ (fixedVec θ ⊤)ᗮ + (finrank ℝ (fixedVec θ ⊤) - 1) = finrank ℝ V - 1 by
    omega] at h0
  obtain ⟨t, ht⟩ := h0
  let u : AssocSpace G E (RepSphere θ) ≃ₜ (univ : Set (AssocSpace G E (RepSphere θ))) :=
    (Homeomorph.Set.univ _).symm
  let v : AssocSpace G E (FixedSphere θ) ≃ₜ
      (q ⁻¹' (univ : Set (AssocSpace G E (RepSphere θ)))) := (Homeomorph.Set.univ _).symm
  refine ⟨(Cech.cohomologyMap .rel _ _ u.continuous (punit_equivariant _)
    (empty_subset _)).hom t, ?_⟩
  rintro ⟨a, ha⟩
  refine ht ⟨a, (Cech.bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, 0} (ZMod p))
    (finrank ℝ V - 1) v (B := Subtype.val ⁻¹' ∅) rfl).1 ?_⟩
  have h1 := cohomologyMap_apply_comp (M := Smith.fieldCoeff.{0, 0} (ZMod p)) v.continuous
    (((toBase G E (RepSphere θ)).continuous.comp q.continuous).comp
      (continuous_subtype_val (p := (· ∈ q ⁻¹' univ)))) (toBase G E (FixedSphere θ)).continuous
    (fun y => congrFun hπq y) (empty_subset _) (empty_subset _) (empty_subset _) a
  have h2 := cohomologyMap_apply_comp (M := Smith.fieldCoeff.{0, 0} (ZMod p)) v.continuous
    (q.continuous.restrictPreimage (s := univ)) (u.continuous.comp q.continuous) (fun _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _) t
  have h3 := cohomologyMap_apply_comp (M := Smith.fieldCoeff.{0, 0} (ZMod p)) q.continuous
    u.continuous (u.continuous.comp q.continuous) (fun _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _) t
  exact h1.trans (ha.trans (h3.trans h2.symm))

end Class

end TopComb.BoxCriterion
