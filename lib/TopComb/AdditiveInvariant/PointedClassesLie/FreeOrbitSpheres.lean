module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitConnectivity
public import TopComb.AdditiveInvariant.PointedClassesLie.AddedBasePoints
public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitFiniteness
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# Iterated suspensions of free orbits

For a set `J` let `F_J` be the disjoint union of copies of `G`, one for every element of `J`, with a
base point added (`PointedGSpace.freeOrbits G J`). The iterated suspension `Σⁿ F_J` is a pointed
`G`-complex, free outside the base point.

* `isFiniteTypeGComplex_freeOrbits`: for finite `J` and a compact Lie group `G` the space `F_J` is a
  complex of finite type.
* `exists_iterSusp_hom`: if the homotopy groups of `X` vanish in the degrees less than `n + 2`,
  then for every family `x_j` of elements of `H̃_{n+2}(X)` there is a pointed `G`-map `Σⁿ⁺² F_J → X`
  which maps the class of `j` to `x_j`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits MulAction unitInterval Function
open scoped Topology.Homotopy

namespace TopComb

/-- The homology groups of a compact Euclidean neighbourhood retract are finitely generated. -/
theorem IsENR.finite_singH {X : Type} [TopologicalSpace X] [CompactSpace X] (hX : IsENR X) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of X)) := by
  let : MulAction PUnit.{1} X := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have hP : TopologicalGroup.IsFiniteDimRealLieGroup PUnit.{1} :=
    isFiniteDimRealLieGroup_of_finite
  have h := (isGENR_of_trivial (X := X) hP hX fun _ _ ↦ rfl).finite_singH_balancedOrbits hP
    (fun _ ↦ Subsingleton.elim _ _) PUnit.{1} (finite_singH_of_finite PUnit.{1}) n
  let q : X × PUnit.{1} → BalancedOrbits PUnit.{1} X PUnit.{1} := BalancedOrbits.mk PUnit.{1}
  have hq : IsHomeomorph q := by
    have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
    refine ⟨BalancedOrbits.isOpenQuotientMap_mk.continuous,
      BalancedOrbits.isOpenQuotientMap_mk.isOpenMap, fun a b hab ↦ ?_, BalancedOrbits.mk_surjective⟩
    obtain ⟨w, hw⟩ := BalancedOrbits.mk_eq_mk_iff.1 hab
    exact hw.symm.trans rfl
  exact finite_singH_congr ((Homeomorph.prodPUnit X).symm.trans hq.homeomorph).symm h

namespace PointedGSpace

variable (G : Type) [Group G] [TopologicalSpace G]

/-- The disjoint union of the copies of `G`, one for every element of `J`. -/
abbrev OrbitCopies (J : Type) : Type := Σ _ : J, G ⧸ (⊥ : Subgroup G)

variable {G} {J : Type}

omit [TopologicalSpace G] in
/-- The group acts freely on the disjoint union of copies of `G`. -/
theorem stabilizer_orbitCopies (x : OrbitCopies G J) : stabilizer G x = ⊥ := by
  obtain ⟨j, x⟩ := x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine bot_unique fun g hg ↦ ?_
  have h : (g • (a : G ⧸ (⊥ : Subgroup G))) = a := eq_of_heq (Sigma.mk.inj hg).2
  have h' : (g * a)⁻¹ * a ∈ (⊥ : Subgroup G) := QuotientGroup.eq.1 h
  rw [Subgroup.mem_bot, inv_mul_eq_one, mul_eq_right] at h'
  exact h'

variable (G J) in
/-- **The pointed `G`-space `F_J`**: the copies of `G` with a base point added. -/
def freeOrbits : PointedGSpace.{0} G :=
  ⟨Collapse (⊥ : SubMulAction G (OrbitCopies G J)), Collapse.pt _, Collapse.smul_pt⟩

/-- The point of `F_J` given by an element of `G` in the copy with the index `j`. -/
def orbitPt (j : J) (g : G) : freeOrbits G J := Collapse.mk _ ⟨j, (g : G ⧸ (⊥ : Subgroup G))⟩

/-- The group acts freely on `F_J` outside the base point. -/
theorem stabilizer_freeOrbits (x : freeOrbits G J) (hx : x ≠ (freeOrbits G J).pt) :
    stabilizer G x = ⊥ := by
  obtain ⟨x, rfl⟩ := (Collapse.mk_or_pt x).resolve_right hx
  refine Eq.trans (Subgroup.ext fun g ↦ ?_) (stabilizer_orbitCopies x)
  exact Collapse.mk_eq_mk_iff (E := (⊥ : SubMulAction G (OrbitCopies G J))) (x := g • x)
    (x' := x) fun h ↦ h

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

instance : ContinuousSMul G (freeOrbits G J) :=
  inferInstanceAs (ContinuousSMul G (Collapse (⊥ : SubMulAction G (OrbitCopies G J))))

variable [T1Space G]

omit [LocallyCompactSpace G] in
variable (G J) in
/-- `F_J` is a pointed `G`-complex of dimension `0`. -/
theorem exists_complex_freeOrbits : ∃ K : RelGCWComplex G (univ : Set (freeOrbits G J))
    {(freeOrbits G J).pt}, K.skeletonLT 1 = univ := by
  let K₀ : GCWComplex G (univ : Set (OrbitCopies G J)) :=
    (RelGCWComplex.sigma fun _ : J ↦ orbitComplex (⊥ : Subgroup G) isClosed_singleton).copy rfl (by
      ext p
      simp)
  have h₀ : K₀.skeletonLT 1 = univ := eq_univ_of_forall fun p ↦ by
    change p.2 ∈ (orbitComplex (⊥ : Subgroup G) isClosed_singleton).skeletonLT 1
    simp [orbitComplex]
  refine ⟨RelGCWComplex.quotient K₀.isSubcomplex_base, eq_univ_of_forall fun z ↦ ?_⟩
  rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
  · exact .inl ⟨x, h₀.symm.subset (mem_univ x), rfl⟩
  · exact .inr rfl

/-- For a finite set `J` the pointed `G`-space `F_J` is an object of `𝔄_G`. -/
theorem isFiniteTypeGComplex_freeOrbits [Finite J]
    (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G))) :
    IsFiniteTypeGComplex (freeOrbits G J) := by
  obtain ⟨K, hK⟩ := exists_complex_freeOrbits G J
  refine ⟨inferInstance, ⟨K, 1, hK⟩, (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset ?_,
    fun H _ m ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact orbitTypeOf_eq_iff.2 (stabilizer_freeOrbits z hz)
  · let S : SubMulAction G (OrbitCopies G J) := ⊥
    let e : (addBasepoint (OrbitCopies G J) : PointedGSpace.{0} G) ≅ freeOrbits G J :=
      addBasepointIso S fun x h ↦ h
    let K₀ : GCWComplex G (univ : Set (OrbitCopies G J)) :=
      (RelGCWComplex.sigma fun _ : J ↦
        orbitComplex (⊥ : Subgroup G) isClosed_singleton).copy rfl (by
        ext p
        simp)
    refine finite_singH_congr (fixedPointsHomeomorph e H)
      (finite_singH_fixedPoints_addBasepoint K₀ H (fun n ↦ ?_) m)
    by_cases hH : H = ⊥
    · subst hH
      let : TopologicalSpace J := ⊥
      have : DiscreteTopology J := ⟨rfl⟩
      let e₁ : (Σ _ : J, G ⧸ (⊥ : Subgroup G)) ≃ₜ J × G :=
        { toFun p := (p.1, (quotientBotHomeomorph G).symm p.2)
          invFun p := ⟨p.1, quotientBotHomeomorph G p.2⟩
          left_inv p := by simp
          right_inv p := by simp
          continuous_toFun := continuous_sigma fun j ↦ continuous_const.prodMk
            (quotientBotHomeomorph G).symm.continuous
          continuous_invFun := continuous_prod_of_discrete_left.2 fun j ↦
            continuous_sigmaMk.comp (quotientBotHomeomorph G).continuous }
      exact finite_singH_congr (e₁.symm.trans (Cech.fixedPointsBotHomeomorph G _).symm)
        (finite_singH_prod (finite_singH_of_finite J) hG n)
    · have : IsEmpty (fixedPoints H (OrbitCopies G J)) := ⟨fun x ↦ hH (bot_unique
        (le_trans (fun h hh ↦ x.2 ⟨h, hh⟩ : H ≤ stabilizer G x.1) (stabilizer_orbitCopies x.1).le))⟩
      exact finite_singH_of_finite _ n

/-! ### Maps on the iterated suspensions -/

section Maps

omit [T1Space G]

omit [IsTopologicalGroup G] in
/-- The action on an iterated suspension is continuous. -/
theorem continuousSMul_iterSusp {X : PointedGSpace.{0} G} [ContinuousSMul G X] :
    ∀ n, ContinuousSMul G (iterSusp n X)
  | 0 => ‹_›
  | n + 1 => by
    have := continuousSMul_iterSusp (X := X) n
    exact continuousSMul_coneSusp (X := iterSusp n X)

instance {X : PointedGSpace.{0} G} [ContinuousSMul G X] (n : ℕ) : ContinuousSMul G (iterSusp n X) :=
  continuousSMul_iterSusp n

omit [LocallyCompactSpace G] in
/-- **Pointed `G`-maps on `Σⁿ F_J`**: a family `p_j` of maps `(Iⁿ, ∂Iⁿ) → (X, *)` is given by a
pointed `G`-map on `Σⁿ F_J`. -/
theorem exists_iterSusp_desc {X : PointedGSpace.{0} G} [ContinuousSMul G X] {n : ℕ}
    (p : J → Ω^ (Fin n) X X.pt) : ∃ f : iterSusp n (freeOrbits G J) ⟶ X,
      ∀ j t, (map f).1 (cubePt n (orbitPt j 1) t) = p j t := by
  let S : SubMulAction G (OrbitCopies G J) := ⊥
  let e : (addBasepoint (OrbitCopies G J) : PointedGSpace.{0} G) ≅ freeOrbits G J :=
    addBasepointIso S fun x h ↦ h
  let r := (quotientBotHomeomorph G).symm
  have hr (g a) : r (g • a) = g * r a := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact ((quotientBotHomeomorph G).symm_apply_apply (g * a)).trans
      (congrArg (g * ·) ((quotientBotHomeomorph G).symm_apply_apply a)).symm
  let φ (j : J) : C(G ⧸ (⊥ : Subgroup G), C(Fin n → I, X)) :=
    ContinuousMap.curry ⟨fun q ↦ r q.1 • p j q.2,
      (r.continuous.comp continuous_fst).smul ((p j).1.continuous.comp continuous_snd)⟩
  let Φ : C(AddBasepoint (OrbitCopies G J), C(Fin n → I, X)) :=
    ⟨Sum.elim (fun q ↦ φ q.1 q.2) fun _ ↦ .const _ X.pt,
      (continuous_sigma fun j ↦ (φ j).continuous).sumElim continuous_const⟩
  let F (z : freeOrbits G J) : C(Fin n → I, X) := Φ ((map e.inv).1 z)
  have hF : Continuous fun q : freeOrbits G J × (Fin n → I) ↦ F q.1 q.2 :=
    ContinuousEval.continuous_eval.comp
      (((Φ.continuous.comp (map e.inv).1.continuous).comp continuous_fst).prodMk continuous_snd)
  refine ⟨iterDesc (fun z t ↦ F z t) hF (fun g z t ↦ ?_) (fun z t h ↦ ?_), fun j t ↦ ?_⟩
  · change Φ ((map e.inv).1 (g • z)) t = g • Φ ((map e.inv).1 z) t
    rw [(map e.inv).1.map_smul]
    rcases (map e.inv).1 z with ⟨j, a⟩ | _
    · change r (g • a) • p j t = g • r a • p j t
      rw [hr, mul_smul]
    · exact (X.smul_pt g).symm
  · change Φ ((map e.inv).1 z) t = X.pt
    rcases h with rfl | h
    · rw [(map e.inv).2]
      rfl
    · rcases (map e.inv).1 z with ⟨j, a⟩ | _
      · exact (congrArg (r a • ·) ((p j).2 t h)).trans (X.smul_pt _)
      · rfl
  · refine (iterDesc_cubePt _ _ _ _ _ t).trans ?_
    change r ((1 : G) : G ⧸ (⊥ : Subgroup G)) • p j t = p j t
    rw [show r ((1 : G) : G ⧸ (⊥ : Subgroup G)) = 1 from
      (quotientBotHomeomorph G).symm_apply_apply 1, one_smul]

/-- The map of the cube into `Σⁿ F_J` which belongs to the element `j`. -/
def iterLoop (n : ℕ) (j : J) :
    Ω^ (Fin n) (iterSusp n (freeOrbits G J)) (iterSusp n (freeOrbits G J)).pt :=
  ⟨⟨fun t ↦ cubePt n (orbitPt j 1) t,
    (continuous_cubePt n).comp (continuous_const.prodMk continuous_id)⟩,
      fun _ ht ↦ cubePt_eq_pt_iff.2 (.inr ht)⟩

/-- The class in `H̃_{n+1}(Σⁿ⁺¹ F_J)` which belongs to the element `j`. -/
def iterClass (n : ℕ) (j : J) : reducedHomology (iterSusp (n + 1) (freeOrbits G J)) (n + 1) :=
  (absoluteEquiv (iterSusp (n + 1) (freeOrbits G J)) n).symm
    ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (iterLoop (n + 1) j)).hom 1)

/-- **Realization of homology classes**: if the homotopy groups of `X` vanish in the degrees less
than `n + 2`, then for each family `x_j` in `H̃_{n+2}(X)` there is a pointed `G`-map `Σⁿ⁺² F_J → X`
which maps the class of `j` to `x_j`. -/
theorem exists_iterSusp_hom {X : PointedGSpace.{0} G} [ContinuousSMul G X] {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X X.pt))
    (x : J → reducedHomology X (n + 2)) : ∃ f : iterSusp (n + 2) (freeOrbits G J) ⟶ X,
      ∀ j, reducedHomologyMap f (n + 2) (iterClass (n + 1) j) = x j := by
  have h (j : J) : ∃ p : Ω^ (Fin (n + 2)) X X.pt,
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 = absoluteEquiv X (n + 1) (x j) := by
    obtain ⟨a, ha⟩ := (HomotopyGroup.hurewiczAddEquiv hX).surjective (absoluteEquiv X (n + 1) (x j))
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
    refine ⟨p, ?_⟩
    rw [← ha, ← HomotopyGroup.hurewiczAddEquiv_ofMul_mk hX]
    exact congrArg _ (congrArg Additive.ofMul hp)
  choose p hp using h
  obtain ⟨f, hf⟩ := exists_iterSusp_desc (G := G) p
  let W := iterSusp (n + 2) (freeOrbits G J)
  let f' : C(W, X) := ⟨(map f).1, (map f).1.continuous⟩
  have hw (j : J) : GenLoop.map f' (map f).2 (iterLoop (n + 2) j) = p j :=
    Subtype.ext (ContinuousMap.ext fun t ↦ (GenLoop.map_apply f' _ _ t).trans (hf j t))
  refine ⟨f, fun j ↦ (absoluteEquiv X (n + 1)).injective ?_⟩
  refine (absoluteEquiv_map f (n + 1) _).trans ?_
  rw [iterClass, AddEquiv.apply_symm_apply, ← hp j, ← hw j]
  have h := GenLoop.hurewicz_map (ModuleCat.of ℤ ℤ) f' (map f).2 (iterLoop (n + 2) j)
  exact (ConcreteCategory.congr_hom h (1 : ℤ)).symm

end Maps

end PointedGSpace

end TopComb
