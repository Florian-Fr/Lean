module

public import TopComb.PeriodicTriangulations.Standard
public import TopComb.PeriodicTriangulations.IntegerSublattice
public import TopComb.Smith.Realization
public import TopComb.Trisp.QuotientComplex
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Quotients of the standard triangulation of `ℝⁿ` by sublattices of `ℤⁿ`

Let `T` be the standard triangulation of `ℝⁿ` (`standardTriangulation n`) and let `A` be a subgroup
of `ℤⁿ`, which acts on `T` by translations.

* `T/A` is a *simplicial cell complex* if the vertices of each simplex lie in different orbits. This
  is Condition (A) of Bredon (`Smith.ConditionA`) for the action, and it holds if and only if `A`
  has no nonzero element with coordinates in `{0, 1}` (`conditionA_iff_hasNoEdges`). Then the
  orbits of the simplices form a generalized simplicial complex `cellQuotient A`
  (`TopComb.GeneralizedComplex`: cells that are simplices with different vertices, where several
  cells may have the same vertices), whose space is homeomorphic to `ℝⁿ/A`
  (`cellQuotientHomeomorph`).
* `T/A` is a *simplicial complex* if in addition a simplex of `T/A` is determined by its vertices.
  This holds if and only if `A` has no nonzero element with coordinates in `{0, 1, 2}` or in
  `{-1, 0, 1}` (`injective_vert_iff_hasNoShortVectors`), that is, no element is the sum or the
  difference of two edges of `T`. Then `T/A` is the abstract simplicial complex
  `(standardTriangulation n).quotient (Multiplicative A)`, whose simplices are the images of the
  simplices of `T`, and its realization is homeomorphic to `ℝⁿ/A` (`simplicialQuotientHomeomorph`).

If `A` has finite index, then `ℝⁿ/A` is an `n`-dimensional torus, and in both cases the number of
vertices is the index of `A` (`card_vertexOrbits`).
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.SetLike AbstractSimplicialComplex MulAction

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb.PeriodicTriangulations

variable {n : ℕ} (A : AddSubgroup (Fin n → ℤ))

/-- The subgroup `A` has no nonzero vector with coordinates in `{0, 1}`. -/
def HasNoEdges : Prop := ∀ a ∈ A, (∀ i, a i = 0 ∨ a i = 1) → a = 0

/-- The subgroup `A` has no nonzero vector with all coordinates in `{0, 1, 2}` and none with all
coordinates in `{-1, 0, 1}`. -/
def HasNoShortVectors : Prop :=
  ∀ a ∈ A, (∀ i, a i = 0 ∨ a i = 1 ∨ a i = 2) ∨ (∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) → a = 0

variable {A} in
theorem HasNoShortVectors.hasNoEdges (h : HasNoShortVectors A) : HasNoEdges A := fun a ha h' =>
  h a ha (Or.inl fun i => (h' i).imp_right Or.inl)

/-- The orbits of the vertices of the standard triangulation. -/
abbrev VertexOrbits : Type := orbitRel.Quotient (Multiplicative A) (Fin n → ℤ)

variable {A} in
theorem smul_apply (g : Multiplicative A) (v : Fin n → ℤ) (i : Fin n) :
    (g • v) i = (g.toAdd : Fin n → ℤ) i + v i := rfl

/-- **The number of vertices** of the quotient of the standard triangulation by `A` is the index
of `A`. -/
theorem card_vertexOrbits : Nat.card (VertexOrbits A) = A.index := by
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun u v => ?_)
  rw [QuotientAddGroup.leftRel_apply]
  constructor
  · rintro ⟨g, rfl⟩
    have : -(g • v) + v = -(g.toAdd : Fin n → ℤ) := by
      ext i
      simp [smul_apply]
    change -(g • v) + v ∈ A
    rw [this]
    exact A.neg_mem g.toAdd.2
  · intro h
    refine ⟨Multiplicative.ofAdd ⟨-(-u + v), A.neg_mem h⟩, ?_⟩
    ext i
    simp [smul_apply]

/-- Translations are automorphisms of the standard triangulation. -/
instance isSimplicialAction_standardTriangulation :
    (standardTriangulation n).IsSimplicialAction (Multiplicative A) where
  smul_mem g s hs := by
    refine ⟨hs.1.map, fun u hu v hv => ?_⟩
    obtain ⟨u, hu', rfl⟩ := mem_map.1 hu
    obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
    refine (hs.2 u hu' v hv').imp (fun h => ⟨fun i => ?_, fun i => ?_⟩)
      (fun h => ⟨fun i => ?_, fun i => ?_⟩)
    all_goals
      have h₁ := h.1 i
      have h₂ := h.2 i
      simp only [Function.Embedding.coeFn_mk, Pi.add_apply, Pi.one_apply, smul_apply] at h₁ h₂ ⊢
      omega

/-! ### Simplicial cell complexes -/

theorem pair_mem_standardTriangulation {u v : Fin n → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) :
    ({u, v} : Finset (Fin n → ℤ)) ∈ standardTriangulation n := by
  have huv : u ≤ v ∧ v ≤ u + 1 := by
    simp only [Pi.le_def, Pi.add_apply, Pi.one_apply, ← forall_and]
    intro i
    have := h i
    omega
  have hw : ∀ w : Fin n → ℤ, w ≤ w ∧ w ≤ w + 1 := fun w => ⟨le_rfl, fun i => by simp⟩
  refine ⟨insert_nonempty _ _, fun x hx y hy => ?_⟩
  rw [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [Or.inl (hw _), Or.inl huv, Or.inr huv, Or.inl (hw _)]

/-- **`T/A` is a simplicial cell complex if and only if `A` has no nonzero `{0, 1}`-vector.** -/
theorem conditionA_iff_hasNoEdges :
    Smith.ConditionA (standardTriangulation n) (Multiplicative A) ↔ HasNoEdges A := by
  rw [Smith.conditionA_iff_conditionA']
  constructor
  · intro h a ha h01
    have := h (Multiplicative.ofAdd ⟨a, ha⟩) (pair_mem_standardTriangulation (u := 0) (v := a)
      fun i => by simpa using h01 i) 0 (by simp) (by
        refine mem_insert_of_mem (mem_singleton.2 ?_)
        ext i
        simp [smul_apply])
    ext i
    simpa [smul_apply] using congrFun this i
  · intro h g s hs v hv hgv
    have key : (g.toAdd : Fin n → ℤ) = 0 := by
      rcases hs.2 v hv _ hgv with h' | h'
      · refine h _ g.toAdd.2 fun i => ?_
        have h₁ := h'.1 i
        have h₂ := h'.2 i
        simp only [Pi.add_apply, Pi.one_apply, smul_apply] at h₁ h₂
        omega
      · refine neg_eq_zero.1 (h _ (A.neg_mem g.toAdd.2) fun i => ?_)
        have h₁ := h'.1 i
        have h₂ := h'.2 i
        simp only [Pi.add_apply, Pi.one_apply, smul_apply] at h₁ h₂
        rw [Pi.neg_apply]
        omega
    ext i
    rw [smul_apply, key]
    simp

variable {A}

/-- **The simplicial cell complex `T/A`**: the cells are the orbits of the simplices of the standard
triangulation, and the vertices are the orbits of its vertices. -/
def cellQuotient (h : HasNoEdges A) : GeneralizedComplex (VertexOrbits A) :=
  quotientComplex (standardTriangulation n) (Multiplicative A) ((conditionA_iff_hasNoEdges A).2 h)

/-! ### The space of the quotient -/

/-- The affine homeomorphism `|T| → ℝⁿ` is equivariant for translations. -/
theorem standardRealizationHomeomorph_smul (g : Multiplicative A)
    (x : (standardTriangulation n).Realization) : standardRealizationHomeomorph n (g • x)
      = intCastPi n g.toAdd + standardRealizationHomeomorph n x := by
  classical
  ext i
  have h : (g • x).1 = Finsupp.mapDomain (g • ·) x.1 := realizationMulAction_smul_val ..
  have hinj : Function.Injective fun v : Fin n → ℤ => g • v := MulAction.injective g
  rw [standardRealizationHomeomorph_apply, h, Finsupp.mapDomain_support_of_injective hinj,
    sum_image hinj.injOn]
  simp only [Finsupp.mapDomain_apply_of_injective hinj, smul_apply, Int.cast_add, mul_add,
    sum_add_distrib, ← sum_mul, sum_support_eq_one, one_mul, Pi.add_apply, intCastPi_apply,
    standardRealizationHomeomorph_apply]

variable (A) in
/-- The orbit space of `|T|` is `ℝⁿ/A`, by the affine homeomorphism `|T| → ℝⁿ`. -/
def orbitSpaceHomeomorph :
    orbitRel.Quotient (Multiplicative A) (standardTriangulation n).Realization ≃ₜ
      (Fin n → ℝ) ⧸ realLattice A :=
  Homeomorph.Quotient.congr (standardRealizationHomeomorph n) fun x y => by
    rw [QuotientAddGroup.leftRel_apply]
    constructor
    · rintro ⟨g, rfl⟩
      change -(standardRealizationHomeomorph n (g • y)) + standardRealizationHomeomorph n y ∈ _
      rw [standardRealizationHomeomorph_smul, neg_add, add_assoc, neg_add_cancel, add_zero]
      exact (realLattice A).neg_mem ⟨_, g.toAdd.2, rfl⟩
    · rintro ⟨a, ha, hax⟩
      refine ⟨Multiplicative.ofAdd ⟨-a, A.neg_mem ha⟩,
        (standardRealizationHomeomorph n).injective ?_⟩
      refine (standardRealizationHomeomorph_smul _ y).trans ?_
      change intCastPi n (-a) + _ = _
      rw [map_neg, hax, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]

/-- The homeomorphism maps the orbit of a point of `|T|` to the class of the corresponding point
of `ℝⁿ`. -/
theorem orbitSpaceHomeomorph_mk (x : (standardTriangulation n).Realization) :
    orbitSpaceHomeomorph A (Quotient.mk _ x)
      = QuotientAddGroup.mk (standardRealizationHomeomorph n x) := rfl

/-- **The space of the simplicial cell complex `T/A` is `ℝⁿ/A`.** -/
def cellQuotientHomeomorph (h : HasNoEdges A) :
    (cellQuotient h).Space ≃ₜ (Fin n → ℝ) ⧸ realLattice A :=
  (quotientComplexHomeomorph _ _ ((conditionA_iff_hasNoEdges A).2 h)).symm.trans
    (orbitSpaceHomeomorph A)

/-- The composition `|T| → |T/A| → ℝⁿ/A` is the affine map `|T| → ℝⁿ` followed by the projection. -/
theorem cellQuotientHomeomorph_toQuotientSpace (h : HasNoEdges A)
    (x : (standardTriangulation n).Realization) :
    cellQuotientHomeomorph h (toQuotientSpace (Multiplicative A)
      ((conditionA_iff_hasNoEdges A).2 h) x)
      = QuotientAddGroup.mk (standardRealizationHomeomorph n x) :=
  (congrArg (orbitSpaceHomeomorph A)
    ((quotientComplexHomeomorph _ _ ((conditionA_iff_hasNoEdges A).2 h)).symm_apply_apply
      (Quotient.mk _ x))).trans (orbitSpaceHomeomorph_mk x)

/-- For a sublattice of finite index the space of the simplicial cell complex `T/A` is a torus. -/
theorem nonempty_cellQuotient_homeomorph_torus [A.FiniteIndex] (h : HasNoEdges A) :
    Nonempty ((cellQuotient h).Space ≃ₜ UnitAddTorus (Fin n)) :=
  (nonempty_quotient_realLattice_homeomorph_torus A).map (cellQuotientHomeomorph h).trans

/-! ### Simplicial complexes -/

/-- If `A` has no short vectors, then the translations of a simplex by different elements of `A` do
not meet a common simplex: the action is regular in the sense of Bredon. -/
theorem HasNoShortVectors.isRegularAction (h : HasNoShortVectors A) :
    Smith.IsRegularAction (standardTriangulation n) (Multiplicative A) where
  conditionB H := by
    intro s hs t ht f hf
    obtain ⟨v₀, hv₀⟩ := hs.1
    refine ⟨f v₀, fun v hv => ?_⟩
    let a : Fin n → ℤ := ((f v : Multiplicative A).toAdd : Fin n → ℤ)
    let a₀ : Fin n → ℤ := ((f v₀ : Multiplicative A).toAdd : Fin n → ℤ)
    have haA : a - a₀ ∈ A := A.sub_mem (f v : Multiplicative A).toAdd.2
      (f v₀ : Multiplicative A).toAdd.2
    have key : a - a₀ = 0 := by
      have h₂ := ht.2 _ (hf v hv) _ (hf v₀ hv₀)
      have hc : ∀ i, ((f v : Multiplicative A) • v) i = a i + v i := fun i => rfl
      have hc₀ : ∀ i, ((f v₀ : Multiplicative A) • v₀) i = a₀ i + v₀ i := fun i => rfl
      simp only [Pi.le_def, Pi.add_apply, Pi.one_apply, hc, hc₀] at h₂
      have h₁ := hs.2 v hv v₀ hv₀
      simp only [Pi.le_def, Pi.add_apply, Pi.one_apply] at h₁
      rcases h₁ with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h₂ with ⟨p', q'⟩ | ⟨p', q'⟩
      · refine h _ haA (Or.inr fun i => ?_)
        have := p i; have := q i; have := p' i; have := q' i
        rw [Pi.sub_apply]; omega
      · refine h _ haA (Or.inl fun i => ?_)
        have := p i; have := q i; have := p' i; have := q' i
        rw [Pi.sub_apply]; omega
      · refine neg_eq_zero.1 (h _ (A.neg_mem haA) (Or.inl fun i => ?_))
        have := p i; have := q i; have := p' i; have := q' i
        rw [Pi.neg_apply, Pi.sub_apply]; omega
      · refine h _ haA (Or.inr fun i => ?_)
        have := p i; have := q i; have := p' i; have := q' i
        rw [Pi.sub_apply]; omega
    ext i
    have := congrFun key i
    change a₀ i + v i = a i + v i
    rw [Pi.sub_apply, Pi.zero_apply] at this
    omega

/-- **The simplicial complex `T/A` is a triangulation of `ℝⁿ/A`** if `A` has no nonzero vector with
coordinates in `{0, 1, 2}` or in `{-1, 0, 1}`. -/
def simplicialQuotientHomeomorph (h : HasNoShortVectors A) :
    ((standardTriangulation n).quotient (Multiplicative A)).Realization ≃ₜ
      (Fin n → ℝ) ⧸ realLattice A :=
  letI := h.isRegularAction
  (Smith.realizationQuotientHomeomorph (standardTriangulation n) (Multiplicative A)).symm.trans
    (orbitSpaceHomeomorph A)

/-- The composition `|T| → |T/A| → ℝⁿ/A` is the affine map `|T| → ℝⁿ` followed by the projection;
in particular every simplex of `T/A` is the bijective image of a simplex of `T`. -/
theorem simplicialQuotientHomeomorph_orbitMap (h : HasNoShortVectors A)
    (x : (standardTriangulation n).Realization) :
    simplicialQuotientHomeomorph h (Smith.realizationOrbitMap _ (Multiplicative A) x)
      = QuotientAddGroup.mk (standardRealizationHomeomorph n x) := by
  let := h.isRegularAction
  exact (congrArg (orbitSpaceHomeomorph A)
    ((Smith.realizationQuotientHomeomorph (standardTriangulation n)
      (Multiplicative A)).symm_apply_apply (Quotient.mk _ x))).trans (orbitSpaceHomeomorph_mk x)

/-- For a sublattice of finite index without short vectors, `T/A` is a triangulation of the
torus. -/
theorem nonempty_simplicialQuotient_homeomorph_torus [A.FiniteIndex] (h : HasNoShortVectors A) :
    Nonempty (((standardTriangulation n).quotient (Multiplicative A)).Realization ≃ₜ
      UnitAddTorus (Fin n)) :=
  (nonempty_quotient_realLattice_homeomorph_torus A).map (simplicialQuotientHomeomorph h).trans

/-- The simplicial cell complex `T/A` is a simplicial complex, that is, its cells are determined by
their vertices, **if and only if `A` has no nonzero vector with coordinates in `{0, 1, 2}` or in
`{-1, 0, 1}`**. -/
theorem injective_vert_iff_hasNoShortVectors (h : HasNoEdges A) :
    Function.Injective (cellQuotient h).vert ↔ HasNoShortVectors A := by
  classical
  constructor
  · intro hinj a ha hshort
    -- a vertex `p` that is joined by edges to `0` and to `a`
    obtain ⟨p, hp, hpa⟩ : ∃ p : Fin n → ℤ, (∀ i, p i = 0 ∨ p i = 1) ∧
        ((∀ i, a i = p i ∨ a i = p i + 1) ∨ ∀ i, p i = a i ∨ p i = a i + 1) := by
      rcases hshort with h' | h'
      · refine ⟨fun i => if a i = 0 then 0 else 1, fun i => ?_, Or.inl fun i => ?_⟩ <;>
          have := h' i <;> beta_reduce <;> split_ifs <;> omega
      · refine ⟨fun i => if a i = 1 then 1 else 0, fun i => ?_, Or.inr fun i => ?_⟩ <;>
          have := h' i <;> beta_reduce <;> split_ifs <;> omega
    let σ : Face (standardTriangulation n) :=
      ⟨{0, p}, pair_mem_standardTriangulation fun i => by simpa using hp i⟩
    let τ : Face (standardTriangulation n) := ⟨{p, a}, by
      rcases hpa with h' | h'
      · exact pair_mem_standardTriangulation h'
      · rw [pair_comm]
        exact pair_mem_standardTriangulation h'⟩
    have h0a : orbitQuotMk (Multiplicative A) (0 : Fin n → ℤ) = orbitQuotMk (Multiplicative A) a :=
      (Quotient.sound ⟨Multiplicative.ofAdd ⟨a, ha⟩, by ext i; simp [smul_apply]⟩ :
        orbitQuotMk (Multiplicative A) a = _).symm
    have hστ : simplexOrbitMk (Multiplicative A) σ = simplexOrbitMk (Multiplicative A) τ := by
      refine hinj ((SimplexOrbit.vert_mk σ).trans (Eq.trans ?_ (SimplexOrbit.vert_mk τ).symm))
      rw [image_insert, image_insert, image_singleton, image_singleton, h0a, pair_comm]
    obtain ⟨g, hg⟩ := SimplexOrbit.mk_eq_mk_iff.1 hστ
    let b : Fin n → ℤ := (g.toAdd : Fin n → ℤ)
    have hb : b ∈ A := g.toAdd.2
    have hmem : ∀ v ∈ τ.1, b + v = 0 ∨ b + v = p := fun v hv => by
      have : g • v ∈ (SimplexOrbit.translate g τ).1 := SimplexOrbit.mem_translate.2 ⟨v, hv, rfl⟩
      rw [hg] at this
      exact (mem_insert.1 this).imp id mem_singleton.1
    have hb0 : b = 0 := by
      rcases hmem p (mem_insert_self _ _) with h' | h'
      · have hpA : p ∈ A := by
          rw [← neg_eq_of_add_eq_zero_right h']
          exact A.neg_mem hb
        rw [h p hpA hp, add_zero] at h'
        exact h'
      · exact add_eq_right.1 h'
    rcases hmem a (mem_insert_of_mem (mem_singleton_self _)) with h' | h'
    · rwa [hb0, zero_add] at h'
    · rw [hb0, zero_add] at h'
      exact h a ha (h' ▸ hp)
  · intro hs α β hαβ
    obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
    obtain ⟨τ, rfl⟩ := SimplexOrbit.mk_surjective β
    have := hs.isRegularAction
    have hστ : σ.1.image (orbitQuotMk (Multiplicative A))
        = τ.1.image (orbitQuotMk (Multiplicative A)) :=
      (SimplexOrbit.vert_mk σ).symm.trans (hαβ.trans (SimplexOrbit.vert_mk τ))
    obtain ⟨g, hg⟩ := (Smith.IsRegularAction.conditionB (K := standardTriangulation n)
      (G := Multiplicative A) ⊤).exists_smul_eq_of_image_eq σ.2 τ.2 hστ
    refine (SimplexOrbit.mk_eq_mk_iff.2 ⟨g, Subtype.ext ?_⟩).symm
    rw [← hg]
    exact map_eq_image _ _

end TopComb.PeriodicTriangulations
