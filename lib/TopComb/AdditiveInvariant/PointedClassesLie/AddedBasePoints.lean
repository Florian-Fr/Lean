module

public import TopComb.AdditiveInvariant.PointedClasses.DeltaHomology
public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeClass
public import TopComb.AdditiveInvariant.PointedClassesLie.ProductDomination
public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients

/-!
# Complexes with a base point added

* `IsBoundedFiniteType G E`: `E` is a finite-dimensional `G`-complex with finitely many orbit types
  and finitely generated homology groups `H_n(E^H; ℤ)`, without a base point;
* `IsBoundedFiniteType.isFiniteTypeGSpace_addBasepoint`: the space `E⁺` obtained by adding a base
  point has the pointed `G`-homotopy type of a finite-dimensional pointed `G`-complex of finite
  type;
* `PointedGSpace.homotopyEquivalent_cone_basePointIncl`: if the base point of `X` is a
  `G`-cofibration, then `X` is homotopy equivalent to the mapping cone of `{x₀}⁺ → X⁺`;
* `PointedGSpace.deltaSmashPlusIso`: `A⁺ ∧ B⁺ ≅ (A × B)⁺`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

open PointedGSpace GHomologyTheory

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### Complexes without a base point -/

/-- `E` is a finite-dimensional `G`-complex with finitely many orbit types for which all homology
groups `H_n(E^H; ℤ)` are finitely generated. -/
structure IsBoundedFiniteType (G : Type) [Group G] [TopologicalSpace G] (E : Type)
    [TopologicalSpace E] [MulAction G E] : Prop extends IsBoundedGComplex G E where
  finite_homology : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ n,
    Module.Finite ℤ ((singH n).obj (TopCat.of (MulAction.fixedPoints H E)))

variable {E : Type} [TopologicalSpace E] [MulAction G E]

/-- A pointed `G`-complex of finite type is a complex without base point of finite type. -/
theorem PointedGSpace.IsFiniteTypeGComplex.isBoundedFiniteType {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) : IsBoundedFiniteType G X where
  continuousSMul := hX.continuousSMul
  exists_complex := by
    obtain ⟨K, n, hn⟩ := hX.exists_complex
    refine ⟨K.ofPoint X.smul_pt, n + 1, univ_subset_iff.1 ?_⟩
    rw [RelGCWComplex.ofPoint_skeletonLT, ite_eq_right n.succ_ne_zero]
    exact hn.symm.subset.trans (K.skeletonLT_subset_succ n)
  finite_orbitTypeOf := by
    refine (hX.finite_orbitTypes.insert (orbitTypeOf G X.pt)).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = X.pt
    · exact .inl (congrArg _ hx)
    · exact .inr ⟨x, hx, rfl⟩
  finite_homology := hX.finite_homology

/-- The homology groups of `(E⁺)^H` are finitely generated if those of `E^H` are. -/
theorem finite_singH_fixedPoints_addBasepoint [ContinuousSMul G E]
    (K : GCWComplex G (univ : Set E)) (H : Subgroup G)
    (h : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (MulAction.fixedPoints H E)))) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj
      (TopCat.of (MulAction.fixedPoints H (addBasepoint E : PointedGSpace.{0} G)))) := by
  have hc : ContinuousSMul G (AddBasepoint E) := continuousSMul_sum
  let Q : GTopPair G := ⟨AddBasepoint E, ⟨{Sum.inr ()}, fun g x hx ↦ congrArg (g • ·) hx⟩⟩
  let θ := integralFixedPointHomology (G := G) H
  let s : EquivariantMap G (point.{0} G) Q.sub :=
    ⟨⟨fun _ ↦ ⟨Sum.inr (), rfl⟩, continuous_const⟩, fun g _ ↦ rfl⟩
  let t : EquivariantMap G Q.sub (point.{0} G) :=
    ⟨⟨fun _ ↦ (point.{0} G).pt, continuous_const⟩, fun _ _ ↦ rfl⟩
  have hQ : θ.IsFinitelyGenerated (GTopPair.ofSpace Q.sub) :=
    (IsFinitelyGenerated.congr (GTopPair.ofMap s) fun q ↦
      θ.bijective_map_of_inverse q _ (GTopPair.ofMap t) (fun _ ↦ rfl)
        fun p ↦ Subtype.ext (Eq.symm p.2)).1 (isFinitelyGeneratedOn_point H)
  let φ : GTopPair.ofSpace E ⟶ Q := ⟨⟨⟨Sum.inl, continuous_inl⟩, fun _ _ ↦ rfl⟩,
    fun p hp ↦ hp.elim⟩
  refine (isFinitelyGenerated_integralFixedPointHomology_iff H (AddBasepoint E)).1
    (hQ.space ((IsFinitelyGenerated.congr φ fun q ↦ θ.bijective_map_of_isQuotientMap φ
      K.isGCofibration ?_ (fun p hp ↦ (Sum.inl_ne_inr hp).elim)
        (fun p p' _ he ↦ Sum.inl_injective he) q).1
          ((isFinitelyGenerated_integralFixedPointHomology_iff H E).2 h))) n
  let f : AddBasepoint E → E ⊕ Q.sub := Sum.map id fun _ ↦ ⟨Sum.inr (), rfl⟩
  refine IsQuotientMap.of_comp (f := f)
    (g := Sum.elim φ.toMap (Subtype.val : Q.sub → Q.carrier))
    (continuous_id.sumMap continuous_const) (φ.toMap.continuous.sumElim continuous_subtype_val) ?_
  convert IsQuotientMap.id (X := AddBasepoint E) using 1
  funext x
  rcases x with x | x <;> rfl

/-- `E⁺` as the quotient of `E` by the empty set. -/
def addBasepointIso (S : SubMulAction G E) (hS : ∀ x, x ∉ S) :
    (addBasepoint E : PointedGSpace.{0} G) ≅ ⟨Collapse S, Collapse.pt S, Collapse.smul_pt⟩ where
  hom := ⟨⟨⟨Sum.elim (Collapse.mk S) fun _ ↦ Collapse.pt S,
    Collapse.continuous_mk.sumElim continuous_const⟩, fun _ x ↦ by rcases x with x | x <;> rfl⟩,
      rfl⟩
  inv := ⟨Collapse.descendEquivariant (E := S) (y₀ := (Sum.inr () : AddBasepoint E))
    ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ ↦ rfl⟩ (fun _ ↦ rfl) fun x hx ↦ (hS x hx).elim, rfl⟩
  hom_inv_id := hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl
  inv_hom_id := hom_ext_apply fun z ↦ by
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl <;> rfl

/-- **Adding a base point**: if `E` is a finite-dimensional `G`-complex of finite type, then `E⁺`
has the pointed `G`-homotopy type of a finite-dimensional pointed `G`-complex of finite type. -/
theorem IsBoundedFiniteType.isFiniteTypeGSpace_addBasepoint [LocallyCompactSpace G]
    (hE : IsBoundedFiniteType G E) : IsFiniteTypeGSpace (addBasepoint E : PointedGSpace.{0} G) := by
  have := hE.continuousSMul
  obtain ⟨K, n, hn⟩ := hE.exists_complex
  let S := K.isSubcomplex_base.toSubMulAction
  have hS (x : E) : x ∉ S := fun h ↦ h
  let e := addBasepointIso S hS
  refine ⟨continuousSMul_sum, _, ⟨inferInstanceAs (ContinuousSMul G (Collapse S)),
    ⟨RelGCWComplex.quotient K.isSubcomplex_base, n, ?_⟩, ?_, fun H hH m ↦ ?_⟩, .of_iso e⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · exact .inl ⟨x, hn.symm.subset (mem_univ x), rfl⟩
    · exact .inr rfl
  · refine hE.finite_orbitTypeOf.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (Collapse.mk_or_pt z).resolve_right hz
    exact ⟨x, (orbitTypeOf_of_injective (Collapse.mk S)
      (fun x y h ↦ (Collapse.mk_eq_mk_iff (hS x)).1 h) (fun _ _ ↦ rfl) x).symm⟩
  · exact finite_singH_congr (fixedPointsHomeomorph e H)
      (finite_singH_fixedPoints_addBasepoint K H (hE.finite_homology H hH) m)

namespace PointedGSpace

/-! ### The base point as a cofibration -/

/-- The pair `(X, {x₀})`. -/
def basePointPair (X : PointedGSpace.{0} G) [ContinuousSMul G X] : GTopPair G :=
  ⟨X, ⟨{X.pt}, fun g _ hx ↦ (congrArg (g • ·) hx).trans (X.smul_pt g)⟩⟩

/-- `X/{x₀} ≅ X`. -/
def quotSpaceBasePointIso (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    (basePointPair X).quotSpace ≅ X where
  hom := ⟨Collapse.descendEquivariant (E := (basePointPair X).sub) (y₀ := X.pt) (.id G X)
    X.smul_pt fun _ hx ↦ hx, rfl⟩
  inv := ⟨⟨⟨Collapse.mk (basePointPair X).sub, Collapse.continuous_mk⟩, fun _ _ ↦ rfl⟩,
    Collapse.mk_of_mem rfl⟩
  hom_inv_id := hom_ext_apply fun z ↦ by
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · rfl
    · exact Collapse.mk_of_mem rfl
  inv_hom_id := hom_ext_apply fun _ ↦ rfl

/-- **The base point**: if the base point `x₀` of `X` is a `G`-cofibration, then `X` is homotopy
equivalent to the mapping cone of `{x₀}⁺ → X⁺`. -/
theorem homotopyEquivalent_cone_basePointIncl (X : PointedGSpace.{0} G) [ContinuousSMul G X]
    (h : IsGCofibration G ({X.pt} : Set X)) :
    HomotopyEquivalent X (cone (basePointPair X).plusIncl) := by
  obtain ⟨r, h₁, h₂⟩ := (basePointPair X).exists_coneToQuot_inverse h
  exact (HomotopyEquivalent.of_iso (quotSpaceBasePointIso X).symm).trans ⟨r, _, h₂, h₁⟩

/-! ### Smash products -/

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]

omit [TopologicalSpace G] in
/-- The map `(A⁺) × (B⁺) → (A × B)⁺` is continuous for the product of delta-generated spaces. -/
theorem continuous_plusPair [DeltaGeneratedSpace A] :
    Continuous fun p : DeltaProd (AddBasepoint A) (AddBasepoint B) ↦
      (p.1.elim (fun a ↦ p.2.elim (fun b ↦ .inl (show DeltaProd A B from (a, b))) fun _ ↦ .inr ())
        fun _ ↦ .inr () : AddBasepoint (DeltaProd A B)) := by
  refine DeltaProd.continuous_of fun n y ↦ continuous_of_sum_prod ?_ continuous_const
  rcases Sum.isPreconnected_iff.1 (isPreconnected_range y.continuous) with
    ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · have h (u) : ∃ b, Sum.inl b = y u := by
      obtain ⟨b, -, hb⟩ := ht.subset (mem_range_self u)
      exact ⟨b, hb⟩
    choose y' hy' using h
    have hc : Continuous y' := IsEmbedding.inl.continuous_iff.2 (y.continuous.congr fun u ↦
      (hy' u).symm)
    have h1 : Continuous fun p : A × (Fin n → ℝ) ↦
        (.inl (show DeltaProd A B from (p.1, y' p.2)) : AddBasepoint (DeltaProd A B)) :=
      continuous_inl.comp (DeltaProd.continuous_mk continuous_fst (hc.comp continuous_snd))
    refine h1.congr fun p ↦ ?_
    change _ = Sum.elim _ _ (y p.2)
    rw [← hy']
    rfl
  · refine (continuous_const (y := (.inr () : AddBasepoint (DeltaProd A B)))).congr fun p ↦ ?_
    obtain ⟨b, -, hb⟩ := ht.subset (mem_range_self p.2)
    change _ = Sum.elim _ _ (y p.2)
    rw [← hb]
    rfl

omit [TopologicalSpace G] in
/-- **`A⁺ ∧ B⁺ ≅ (A × B)⁺`**, for delta-generated `A`. -/
def deltaSmashPlusIso (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [MulAction G A]
    [MulAction G B] [DeltaGeneratedSpace A] :
    deltaSmash (addBasepoint A : PointedGSpace.{0} G) (addBasepoint B) ≅
      addBasepoint (DeltaProd A B) where
  hom := deltaSmashDesc (X := addBasepoint A) (Y := addBasepoint B)
    (Z := addBasepoint (DeltaProd A B))
    (fun a b ↦ Sum.elim (fun a ↦ Sum.elim (fun b ↦ .inl (show DeltaProd A B from (a, b)))
      (fun _ ↦ .inr ()) b) (fun _ ↦ .inr ()) a) continuous_plusPair
    (by rintro g (a | a) (b | b) <;> rfl) (by
      rintro (a | a) (b | b) h
      · exact (h.elim Sum.inl_ne_inr Sum.inl_ne_inr).elim
      all_goals rfl)
  inv := ⟨⟨⟨Sum.elim (fun p ↦ deltaSmashPt (X := addBasepoint A) (Y := addBasepoint B)
    (.inl p.1) (.inl p.2)) fun _ ↦ (deltaSmash (addBasepoint A) (addBasepoint B)).pt,
      ((continuous_inl.comp DeltaProd.continuous_fst).deltaSmashPt
        (continuous_inl.comp DeltaProd.continuous_snd)).sumElim continuous_const⟩,
          by rintro g (p | p) <;> rfl⟩, rfl⟩
  hom_inv_id := deltaSmash_hom_ext fun a b ↦ by
    rcases a with a | a
    · rcases b with b | b
      · rfl
      · exact (deltaSmashPt_eq_pt (.inr rfl)).symm
    · exact (deltaSmashPt_eq_pt (.inl rfl)).symm
  inv_hom_id := hom_ext_apply fun p ↦ by rcases p with p | p <;> rfl

end PointedGSpace

end TopComb
