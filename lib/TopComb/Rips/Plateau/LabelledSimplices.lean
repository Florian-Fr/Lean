module

public import TopComb.Cohomology.DoubleCover.Associated
public import TopComb.Index.OddCover
public import TopComb.Rips.Plateau.Basic

/-!
# Labelled inscribed regular simplices

Let `ι` be a set with `m + 2` elements and let `P` be the compact space of the regular simplices
inscribed in `S^m` with vertices labelled by `ι`. The group `Perm ι × {±1}` acts on `P` by
permutations of the labels and by the antipodal map, and `P / Perm ι` is the space `F_m` of the
inscribed regular simplices.

* `LabelledSimplex m ι`: the space `P` with this action, which is free for `m ≥ 1`;
* `LabelledSimplex.law`: the projection `P → F_m`;
* `LabelledSimplex.heightLE_of_odd_index`: **let `W` be a subgroup of odd index of `Perm ι`. If the
  double cover `P / W → P / (W × {±1})` has height at most `n`, then so has `F_m`.** The space `P /
  W` is a covering of `F_m` with `[Perm ι : W]` sheets. Here `P / W` is written as the double cover
  `P ×_Γ {±1}` for `Γ = W × {±1}` and the projection `Γ → {±1}`.

This covering is used in Appendix A.1 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the
Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355, for a Sylow 2-subgroup `W`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology MulAction
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

open CriticalSphere CriticalSphere.RegularFrame Height.DoubleCover

/-- The regular simplices inscribed in `S^m` with vertices labelled by `ι`, for a set `ι` with
`m + 2` elements. -/
def LabelledSimplex (m : ℕ) (ι : Type) : Type :=
  {b : ι → AngSphere (SphereAmbient m) //
    ∀ i j, i ≠ j → ⟪(b i : SphereAmbient m), (b j : SphereAmbient m)⟫ = -1 / ((m : ℝ) + 1)}

namespace LabelledSimplex

variable {m : ℕ} {ι : Type}

/-- The vertex with the label `i`. -/
def vertex (b : LabelledSimplex m ι) (i : ι) : AngSphere (SphereAmbient m) := b.1 i

@[ext] theorem ext {b b' : LabelledSimplex m ι} (h : ∀ i, b.vertex i = b'.vertex i) : b = b' :=
  Subtype.ext (funext h)

theorem inner_vertex (b : LabelledSimplex m ι) {i j : ι} (h : i ≠ j) :
    ⟪(b.vertex i : SphereAmbient m), (b.vertex j : SphereAmbient m)⟫ = -1 / ((m : ℝ) + 1) :=
  b.2 i j h

theorem vertex_injective (b : LabelledSimplex m ι) : Function.Injective b.vertex := fun i j h => by
  by_contra hij
  have h1 := b.inner_vertex hij
  rw [h, real_inner_self_eq_norm_sq, AngSphere.coe_norm, eq_div_iff (by positivity)] at h1
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

instance : TopologicalSpace (LabelledSimplex m ι) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (LabelledSimplex m ι) := inferInstanceAs (T2Space (Subtype _))

theorem continuous_vertex (i : ι) :
    Continuous fun b : LabelledSimplex m ι => b.vertex i :=
  (continuous_apply i).comp continuous_subtype_val

instance : CompactSpace (LabelledSimplex m ι) := by
  have h : IsClosed {b : ι → AngSphere (SphereAmbient m) | ∀ i j, i ≠ j →
      ⟪(b i : SphereAmbient m), (b j : SphereAmbient m)⟫ = -1 / ((m : ℝ) + 1)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((AngSphere.continuous_coe.comp (continuous_apply i)).inner
        (AngSphere.continuous_coe.comp (continuous_apply j))) continuous_const
  exact isCompact_iff_compactSpace.1 h.isCompact

/-! ### The action -/

theorem inner_smul_units {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : ℤˣ)
    (x y : AngSphere E) : ⟪((e • x : AngSphere E) : E), ((e • y : AngSphere E) : E)⟫ =
      ⟪(x : E), (y : E)⟫ := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_units_smul, neg_one_units_smul, AngSphere.coe_neg, AngSphere.coe_neg, inner_neg_neg]

/-- Permutations of the labels and the antipodal map: `((σ, e) b)_i = e b_{σ⁻¹ i}`. -/
instance : MulAction (Equiv.Perm ι × ℤˣ) (LabelledSimplex m ι) where
  smul g b := ⟨fun i => g.2 • b.vertex (g.1⁻¹ i), fun i j h => by
    have h1 := b.inner_vertex (g.1⁻¹.injective.ne h)
    rw [← h1]
    exact inner_smul_units g.2 _ _⟩
  one_smul b := ext fun i => one_smul ℤˣ (b.vertex i)
  mul_smul g h b := ext fun i => mul_smul g.2 h.2 (b.vertex (h.1⁻¹ (g.1⁻¹ i)))

@[simp] theorem vertex_smul (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) (i : ι) :
    (g • b).vertex i = g.2 • b.vertex (g.1⁻¹ i) := rfl

instance : ContinuousConstSMul (Equiv.Perm ι × ℤˣ) (LabelledSimplex m ι) where
  continuous_const_smul g := Continuous.subtype_mk
    (continuous_pi fun i => (continuous_const_smul g.2).comp (continuous_vertex (g.1⁻¹ i))) _

variable [Fintype ι]

theorem isRegularSphereSimplex [DecidableEq (AngSphere (SphereAmbient m))]
    (hι : Fintype.card ι = m + 2) (b : LabelledSimplex m ι) :
    IsRegularSphereSimplex (Finset.univ.image b.vertex) := by
  refine mem_regularVertexSets_iff.2
    ⟨by rw [Finset.card_image_of_injective _ b.vertex_injective, Finset.card_univ, hι], ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  exact b.inner_vertex fun h => hxy (congrArg _ h)

theorem sum_vertex (hι : Fintype.card ι = m + 2) (b : LabelledSimplex m ι) :
    ∑ i, (b.vertex i : SphereAmbient m) = 0 := by
  classical
  have h := sum_eq_zero_of_isRegularSphereSimplex (by simp) (b.isRegularSphereSimplex hι)
  rwa [Finset.sum_image fun _ _ _ _ h => b.vertex_injective h] at h

/-! ### The projection to the space of simplices -/

/-- The uniform probability measure on a finite set. -/
def uniformLaw (ι : Type) [Fintype ι] [Nonempty ι] : FiniteProbability ι where
  toStdSimplex :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card ι : ℝ)⁻¹
      nonneg := fun _ => by
        change (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹
        positivity
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] }

theorem uniformLaw_weights [Nonempty ι] (i : ι) :
    (uniformLaw ι).weights i = (Fintype.card ι : ℝ)⁻¹ := rfl

theorem support_uniformLaw [Nonempty ι] : (uniformLaw ι).weights.support = Finset.univ := by
  ext i
  simp only [Finsupp.mem_support_iff, Finset.mem_univ, iff_true, uniformLaw_weights]
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem nonempty_of_card (hι : Fintype.card ι = m + 2) : Nonempty ι :=
  Fintype.card_pos_iff.1 (by omega)

/-- The simplex with the vertices `b i`, represented by the uniform measure on its vertices. -/
def law (hι : Fintype.card ι = m + 2) (b : LabelledSimplex m ι) : SimplexSpace m := by
  classical
  have := nonempty_of_card hι
  refine ⟨⟨(uniformLaw ι).map b.vertex, ?_⟩, ?_⟩
  · rw [FiniteProbability.support_map, support_uniformLaw]
    exact (b.isRegularSphereSimplex hι).mem_vietorisRipsLe
  · change sphereMean ((uniformLaw ι).map b.vertex) = 0
    rw [sphereMean, FiniteProbability.weights_map, Finsupp.sum_mapDomain_index
      (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_fintype _ _ fun _ => by simp]
    simp only [uniformLaw_weights]
    rw [← Finset.smul_sum, sum_vertex hι, smul_zero]

variable (hι : Fintype.card ι = m + 2)

theorem support_law [DecidableEq (AngSphere (SphereAmbient m))] (b : LabelledSimplex m ι) :
    (law hι b).1.1.weights.support = Finset.univ.image b.vertex := by
  have := nonempty_of_card hι
  exact (FiniteProbability.support_map _ _).trans (by rw [support_uniformLaw])

theorem continuous_law : Continuous (law hι : LabelledSimplex m ι → SimplexSpace m) := by
  have := nonempty_of_card hι
  rw [continuous_iff_continuousAt]
  intro b
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous fun b' : LabelledSimplex m ι =>
      (uniformLaw ι).linearExt fun i => dist (b'.vertex i) (b.vertex i) := by
    unfold FiniteProbability.linearExt Finsupp.sum
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_vertex i).dist continuous_const)
  have h := (hc.continuousAt (x := b)).tendsto
  rw [show (uniformLaw ι).linearExt (fun i => dist (b.vertex i) (b.vertex i)) = 0 by simp] at h
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun b' => FiniteProbability.dist_map_map_le b'.vertex b.vertex (uniformLaw ι)) h

theorem law_smul (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) :
    law hι (g • b) = g.2 • law hι b := by
  classical
  refine zeroMean_eq_of_support_eq ?_
  rw [support_smul_zeroMeanLaws, support_law, support_law, Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, vertex_smul]
  exact ⟨fun ⟨i, hi⟩ => ⟨g.1⁻¹ i, hi⟩, fun ⟨i, hi⟩ => ⟨g.1 i,
    (congrArg (fun j => g.2 • b.vertex j) (g.1.symm_apply_apply i)).trans hi⟩⟩

theorem law_surjective : Function.Surjective (law hι : LabelledSimplex m ι → SimplexSpace m) := by
  classical
  intro P
  have hP := isRegularSphereSimplex_support P
  have hc := mem_regularVertexSets_iff.1 hP
  let e : ι ≃ P.1.1.weights.support :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc.1, hι])
  let b : LabelledSimplex m ι := ⟨fun i => e i, fun i j h =>
    hc.2 _ (e i).2 _ (e j).2 fun h' => h (e.injective (Subtype.ext h'))⟩
  refine ⟨b, zeroMean_eq_of_support_eq ?_⟩
  rw [support_law]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩,
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Two labellings of a simplex differ by a permutation. -/
theorem exists_perm_smul_eq {b b' : LabelledSimplex m ι} (h : law hι b = law hι b') :
    ∃ σ : Equiv.Perm ι, ((σ, 1) : Equiv.Perm ι × ℤˣ) • b' = b := by
  classical
  have hs : Set.range b.vertex = Set.range b'.vertex := by
    have h1 := congrArg (fun P : SimplexSpace m => P.1.1.weights.support) h
    rw [show (law hι b).1.1.weights.support = _ from support_law hι b,
      show (law hι b').1.1.weights.support = _ from support_law hι b'] at h1
    simpa using congrArg (fun s : Finset _ => (s : Set (AngSphere (SphereAmbient m)))) h1
  let σ : Equiv.Perm ι := (Equiv.ofInjective _ b.vertex_injective).trans
    ((Set.equivOfEq hs).trans (Equiv.ofInjective _ b'.vertex_injective).symm)
  have hσ (i : ι) : b'.vertex (σ i) = b.vertex i := by
    have h2 := (Equiv.ofInjective _ b'.vertex_injective).apply_symm_apply
      (Set.equivOfEq hs (Equiv.ofInjective _ b.vertex_injective i))
    exact congrArg Subtype.val h2
  refine ⟨σ⁻¹, ext fun i => ?_⟩
  rw [vertex_smul, one_smul, inv_inv, hσ]

include hι in
theorem isCancelSMul (hm : 1 ≤ m) : IsCancelSMul (Equiv.Perm ι × ℤˣ) (LabelledSimplex m ι) := by
  have := isCancelSMul_simplexSpace hm
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g b h => ?_
  have h2 : g.2 = 1 := IsCancelSMul.eq_one_of_smul
    ((law_smul hι g b).symm.trans (congrArg _ h))
  refine Prod.ext (inv_eq_one.1 (Equiv.ext fun i => ?_)) h2
  have h3 := congrArg (fun b : LabelledSimplex m ι => b.vertex i) h
  rw [vertex_smul, h2, one_smul] at h3
  exact b.vertex_injective h3

include hι in
theorem isCancelSMul_subgroup (hm : 1 ≤ m) (Γ : Subgroup (Equiv.Perm ι × ℤˣ)) :
    IsCancelSMul Γ (LabelledSimplex m ι) :=
  have := isCancelSMul hι hm
  ⟨fun _ _ b h => Subtype.ext (IsCancelSMul.right_cancel _ _ b h)⟩

/-! ### Coverings of odd degree -/

/-- The projection `W × {±1} → {±1}`. -/
def signHom (W : Subgroup (Equiv.Perm ι)) : ↥(W.prod (⊤ : Subgroup ℤˣ)) →* ℤˣ :=
  (MonoidHom.snd _ _).comp (Subgroup.subtype _)

/-- The covering space `P / W` of `F_m`, as the double cover of `P / (W × {±1})`. -/
abbrev CoverOfSubgroup (m : ℕ) (W : Subgroup (Equiv.Perm ι)) : Type :=
  AssociatedCover (LabelledSimplex m ι) (signHom W)

/-- The map `(b, e) ↦ e P(b)`, where `P(b)` is the simplex with the labelling `b`. -/
def signedLaw (z : LabelledSimplex m ι × ℤˣ) : SimplexSpace m := z.2 • law hι z.1

theorem continuous_signedLaw : Continuous (signedLaw hι : LabelledSimplex m ι × ℤˣ → _) :=
  continuous_prod_of_discrete_right.2 fun e => (continuous_const_smul e).comp (continuous_law hι)

theorem signedLaw_smul (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) (e : ℤˣ) :
    signedLaw hι (g • b, g.2 * e) = signedLaw hι (b, e) := by
  change (g.2 * e) • law hι (g • b) = e • law hι b
  rw [law_smul, smul_smul, mul_right_comm, Int.units_mul_self, one_mul]

/-- The projection `P / W → F_m`. -/
def coverProjection (W : Subgroup (Equiv.Perm ι)) : C(CoverOfSubgroup m W, SimplexSpace m) where
  toFun := Quotient.lift (signedLaw hι) fun _ b ⟨g, hg⟩ =>
    (congrArg (signedLaw hι) hg.symm).trans (signedLaw_smul hι g.1 b.1 b.2)
  continuous_toFun := continuous_quot_lift _ (continuous_signedLaw hι)

theorem coverProjection_mk (W : Subgroup (Equiv.Perm ι))
    (z : SignedProduct (LabelledSimplex m ι) (signHom W)) :
    coverProjection hι W (AssociatedCover.mk _ z) = z.2 • law hι z.1 := rfl

theorem coverProjection_smul (W : Subgroup (Equiv.Perm ι)) (e : ℤˣ) (z : CoverOfSubgroup m W) :
    coverProjection hι W (e • z) = e • coverProjection hι W z := by
  obtain ⟨z, rfl⟩ := AssociatedCover.mk_surjective _ z
  exact mul_smul e z.2 (law hι z.1)

theorem isLocalHomeomorph_coverProjection (hm : 1 ≤ m) (W : Subgroup (Equiv.Perm ι)) :
    IsLocalHomeomorph (coverProjection (m := m) hι W) := by
  classical
  have := isCancelSMul hι hm
  let χ : Equiv.Perm ι × ℤˣ →* ℤˣ := MonoidHom.snd _ _
  let Φ : SignedProduct (LabelledSimplex m ι) χ → SimplexSpace m := signedLaw hι
  have hΦ : Continuous Φ := continuous_signedLaw hι
  have hsurj : Function.Surjective Φ := fun P => by
    obtain ⟨b, rfl⟩ := law_surjective hι P
    exact ⟨(b, 1), one_smul _ _⟩
  have hcov : IsQuotientCoveringMap Φ (Equiv.Perm ι × ℤˣ) := by
    refine (hΦ.isClosedMap.isQuotientMap hΦ hsurj).isQuotientCoveringMap_of_finite fun {x y} => ?_
    constructor
    · intro h
      have h1 : law hι x.1 = law hι (((1, x.2 * y.2) : Equiv.Perm ι × ℤˣ) • y.1) := by
        rw [law_smul, mul_smul]
        change x.2 • law hι x.1 = y.2 • law hι y.1 at h
        rw [← h, smul_smul, Int.units_mul_self, one_smul]
      obtain ⟨σ, hσ⟩ := exists_perm_smul_eq hι h1
      refine ⟨(σ, x.2 * y.2), Prod.ext ?_ (by
        change x.2 * y.2 * y.2 = x.2
        rw [mul_assoc, Int.units_mul_self, mul_one])⟩
      change ((σ, x.2 * y.2) : Equiv.Perm ι × ℤˣ) • y.1 = x.1
      rw [← hσ, smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
    · rintro ⟨g, hg⟩
      exact (congrArg Φ hg.symm).trans (signedLaw_smul hι g y.1 y.2)
  have := isCancelSMul_subgroup hι hm (W.prod (⊤ : Subgroup ℤˣ))
  have h1 : IsLocalHomeomorph (coverProjection (m := m) hι W ∘ AssociatedCover.mk (signHom W)) :=
    hcov.isLocalHomeomorph
  exact isLocalHomeomorph_of_comp_surjective h1
    (AssociatedCover.isQuotientCoveringMap_mk (signHom W)).isLocalHomeomorph
    (AssociatedCover.mk_surjective _)

/-- The points of `P / W` over a simplex correspond to the cosets of `W`. -/
theorem card_fiber_coverProjection (hm : 1 ≤ m) (W : Subgroup (Equiv.Perm ι)) (Q : SimplexSpace m) :
    Nat.card (coverProjection (m := m) hι W ⁻¹' {Q}) = W.index := by
  have := isCancelSMul hι hm
  obtain ⟨b, rfl⟩ := law_surjective hι Q
  let p (σ : Equiv.Perm ι) : CoverOfSubgroup m W :=
    AssociatedCover.mk (signHom W) ((((σ⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b, 1) :
      LabelledSimplex m ι × ℤˣ)
  have hp (σ τ : Equiv.Perm ι) : p σ = p τ ↔ σ⁻¹ * τ ∈ W := by
    refine (AssociatedCover.mk_eq_mk_iff _).trans ?_
    constructor
    · rintro ⟨g, hg⟩
      have h1 : g.1 • ((τ⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b = ((σ⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b :=
        congrArg Prod.fst hg
      rw [smul_smul] at h1
      have h2 : g.1.1 * τ⁻¹ = σ⁻¹ := congrArg Prod.fst (IsCancelSMul.right_cancel _ _ b h1)
      rw [← h2, inv_mul_cancel_right]
      exact g.2.1
    · intro h
      refine ⟨⟨(σ⁻¹ * τ, 1), h, Subgroup.mem_top _⟩, Prod.ext ?_ (one_mul 1)⟩
      change ((σ⁻¹ * τ, 1) : Equiv.Perm ι × ℤˣ) • ((τ⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b = _
      rw [smul_smul, Prod.mk_mul_mk, mul_inv_cancel_right, one_mul]
  have hq (σ : Equiv.Perm ι) : coverProjection hι W (p σ) = law hι b := by
    change (1 : ℤˣ) • law hι (((σ⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b) = _
    rw [law_smul, one_smul, one_smul]
  let f : Equiv.Perm ι ⧸ W → coverProjection (m := m) hι W ⁻¹' {law hι b} :=
    Quotient.lift (fun σ => ⟨p σ, hq σ⟩) fun σ τ h =>
      Subtype.ext ((hp σ τ).2 (QuotientGroup.leftRel_apply.1 h))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro x y h
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 ((hp σ τ).1 (congrArg Subtype.val h))
  · rintro ⟨z, hz⟩
    obtain ⟨⟨b', e⟩, rfl⟩ := AssociatedCover.mk_surjective _ z
    have hz' : e • law hι b' = law hι b := hz
    have h1 : law hι (((1, e) : Equiv.Perm ι × ℤˣ) • b') = law hι b := (law_smul hι _ _).trans hz'
    obtain ⟨σ, hσ⟩ := exists_perm_smul_eq hι h1
    refine ⟨QuotientGroup.mk σ⁻¹, Subtype.ext ?_⟩
    change p σ⁻¹ = _
    refine (AssociatedCover.mk_eq_mk_iff _).2
      ⟨⟨(1, e), W.one_mem, Subgroup.mem_top _⟩, Prod.ext ?_ (Int.units_mul_self e)⟩
    change ((1, e) : Equiv.Perm ι × ℤˣ) • b' = ((σ⁻¹⁻¹, 1) : Equiv.Perm ι × ℤˣ) • b
    rw [inv_inv, hσ]

include hι in
/-- **Coverings of odd degree.** If `W` has odd index in the group of the permutations of the labels
and the double cover `P / W → P / (W × {±1})` has height at most `n`, then `F_m` has height at most
`n`. -/
theorem heightLE_of_odd_index (hm : 1 ≤ m) {W : Subgroup (Equiv.Perm ι)} (hW : Odd W.index) {n : ℕ}
    (h : Z2.HeightLE (CoverOfSubgroup m W) n) : Z2.HeightLE (SimplexSpace m) n := by
  classical
  have := isCancelSMul_subgroup hι hm (W.prod (⊤ : Subgroup ℤˣ))
  have := isCancelSMul_simplexSpace hm
  have : IsCancelSMul ℤˣ (CoverOfSubgroup m W) := AssociatedCover.isCancelSMul _
    (Y := orbitRel.Quotient (W.prod (⊤ : Subgroup ℤˣ)) (LabelledSimplex m ι))
    (q := ⟨Quotient.mk _, continuous_quot_mk⟩)
    (IsFreeAction.isQuotientCoveringMap_of_finite fun _ _ => IsCancelSMul.eq_one_of_smul)
  exact h.of_odd_cover ⟨coverProjection hι W, coverProjection_smul hι W⟩
    (isLocalHomeomorph_coverProjection hι hm W) hW (card_fiber_coverProjection hι hm W)

end LabelledSimplex

end TopComb.Rips.Plateau
