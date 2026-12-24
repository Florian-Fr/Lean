module

public import TopComb.AdditiveInvariant.Over.Group

/-!
# The coefficients of `[f]` in `U(G; X)`

Let `f : Z → X` be a `G`-map from a finite `G`-complex and `β` an isomorphism class of objects of
the component category `π₀(G, X)`. We express the coefficient of `[β]` in `[f] ∈ U(G; X)`
(T. tom Dieck, *Transformation Groups*, IV(1.16), (1.18)).

* `TopComb.FiniteGComplex.typeSet f β = Z(β)`: the points `z` such that `f | G z` belongs to `β`.
  It is the union of the open cells of type `β` (`typeSet_eq_iUnion`).
* `FiniteGComplex.cellNumberOver f β i = n(β, i)`, the number of `i`-cells of type `β`, and
  `FiniteGComplex.cellEulerOver f β = n(β) = ∑ (-1)ⁱ n(β, i)`.
* `UniversalAdditiveGroupOver.basis_repr_mk`, `mk_eq_finsum`: `[f] = ∑ n(β) [β]`.
* `FiniteGComplex.isSubcomplex_typeGe`, `isSubcomplex_typeGt`: the points whose type `γ` admits a
  morphism `β → γ`, and those which in addition do not have type `β`, form subcomplexes
  `Z_{≥ β}`, `Z_{> β}`, with difference `Z(β)`.
* `FiniteGComplex.cellEulerOver_eq_eulerChar_sub`: `n(β) = χ(Z_{≥ β}/G) - χ(Z_{> β}/G)`. This is the
  Euler characteristic of the pair, that is, the Euler characteristic with compact supports of
  `Z(β)/G`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction TauCeti

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

/-- An alternating sum over the elements with a property `P` of a graded finite set. -/
theorem finsum_neg_one_pow_mul_card_subtype {ι : ℕ → Type u} [Finite (Σ n, ι n)]
    (P : ∀ n, ι n → Prop) [DecidablePred fun p : Σ n, ι n ↦ P p.1 p.2] :
    ∑ᶠ n, (-1 : ℤ) ^ n * Nat.card {j : ι n // P n j} =
      ∑ᶠ p : Σ n, ι n, if P p.1 p.2 then (-1 : ℤ) ^ p.1 else 0 := by
  have h := finsum_neg_one_pow_mul_card (ι := ι) (F := fun n j ↦ PLift (P n j))
  rw [show (∑ᶠ n, (-1 : ℤ) ^ n * Nat.card {j : ι n // P n j}) = ∑ᶠ n, (-1 : ℤ) ^ n *
    Nat.card (Σ j, PLift (P n j)) from finsum_congr fun n ↦ by
      let e : {j : ι n // P n j} ≃ Σ j, PLift (P n j) :=
        ⟨fun j ↦ ⟨j.1, ⟨j.2⟩⟩, fun j ↦ ⟨j.1, j.2.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e], h]
  refine finsum_congr fun p ↦ ?_
  by_cases hp : P p.1 p.2
  · have : Unique (PLift (P p.1 p.2)) := ⟨⟨⟨hp⟩⟩, fun _ ↦ rfl⟩
    rw [Nat.card_unique, Nat.cast_one, mul_one, ite_eq_left hp]
  · have : IsEmpty (PLift (P p.1 p.2)) := ⟨fun h ↦ hp h.down⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero, ite_eq_right hp]

namespace FiniteGComplex

variable {Z : FiniteGComplex G} (f : Z.space ⟶ X)

/-- The set `Z(β)` of the points `z` such that the map `G z → X` belongs to the class `β`
(tom Dieck, p. 233). -/
def typeSet (c : ComponentClass G X) : Set Z.space := {z | pointClass f z = c}

/-- `Z(β)` is the union of the open cells of type `β`. -/
theorem typeSet_eq_iUnion (c : ComponentClass G X) :
    typeSet f c = ⋃ p : {p : Z.complex.Cells // cellClass f p = c}, p.1.openCell := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, j, h⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
    have h' : z ∈ RelGCWComplex.Cells.openCell (⟨n, j⟩ : Z.complex.Cells) := h
    exact mem_iUnion.2 ⟨⟨⟨n, j⟩, (pointClass_eq_cellClass f h').symm.trans hz⟩, h'⟩
  · intro hz
    obtain ⟨p, hp⟩ := mem_iUnion.1 hz
    exact (pointClass_eq_cellClass f hp).trans p.2

/-- The type is constant on orbits. -/
theorem pointClass_smul (g : G) (z : Z.space) : pointClass f (g • z) = pointClass f z := by
  refine ComponentClass.ofPoint_eq_of_smul g (fun h ↦ ?_) (f.map_smul g z)
  rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- The number `n(β, i)` of `i`-cells of type `β` (tom Dieck IV(1.18)). -/
def cellNumberOver (c : ComponentClass G X) (i : ℕ) : ℕ :=
  Nat.card {j : Z.complex.cell i // cellClass f ⟨i, j⟩ = c}

/-- The number `n(β) = ∑ (-1)ⁱ n(β, i)` (tom Dieck IV(1.18)). -/
def cellEulerOver (c : ComponentClass G X) : ℤ :=
  ∑ᶠ i, (-1 : ℤ) ^ i * cellNumberOver f c i

omit [IsTopologicalGroup G] in
open scoped Classical in
theorem cellEulerOver_eq (c : ComponentClass G X) : cellEulerOver f c =
    ∑ᶠ p : Z.complex.Cells, if cellClass f p = c then (-1 : ℤ) ^ p.dim else 0 :=
  finsum_neg_one_pow_mul_card_subtype (ι := Z.complex.cell) fun i j ↦ cellClass f ⟨i, j⟩ = c

omit [IsTopologicalGroup G] in
/-- A cell sum is the sum of `n(β) w(β)` over the isomorphism classes `β`. -/
theorem cellSumOver_eq_finsum {M : Type*} [AddCommGroup M] (w : ComponentClass G X → M) :
    cellSumOver f w = ∑ᶠ c, cellEulerOver f c • w c := by
  classical
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  have h1 : ∀ c, cellEulerOver f c • w c =
      ∑ p : Z.complex.Cells, if cellClass f p = c then (-1 : ℤ) ^ p.dim • w c else 0 := fun c ↦ by
    rw [cellEulerOver_eq, finsum_eq_sum_of_fintype, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [cellSumOver_eq_sum, finsum_congr h1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [finsum_eq_single _ (cellClass f p) fun c hc ↦ ite_eq_right hc.symm, ite_eq_left rfl]
  · exact fun p _ ↦ (finite_singleton (cellClass f p)).subset fun c hc ↦ by
      by_contra h
      exact hc (ite_eq_right fun h' ↦ h h'.symm)

end FiniteGComplex

open FiniteGComplex

/-! ### The subcomplexes `Z_{≥ β}` and `Z_{> β}` -/

namespace ComponentClass

/-- There is a morphism from the class of `x ∈ X^H` to the class of `y ∈ X^K` when `H ⊆ g K g⁻¹`
and `x`, `g y` are joined by a path in `X^H`. -/
theorem ofPoint_le_ofPoint_iff {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X} :
    ofPoint H hH hx ≤ ofPoint K hK hy ↔
      ∃ g : G, (∀ h ∈ H, g⁻¹ * h * g ∈ K) ∧ JoinedIn (fixedSet H X) x (g • y) := by
  rw [ofPoint, ofPoint, mk_le_mk_iff, OrbitComponent.nonempty_hom_iff]
  refine exists_congr fun g ↦ and_congr_right fun hg ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y', hy', h⟩
    have h1 : JoinedIn (fixedSet H X) x (g • y') :=
      (OrbitComponent.component_ofPoint hH hx).subset h
    have h2 : JoinedIn (fixedSet K X) y y' := (OrbitComponent.component_ofPoint hK hy).subset hy'
    exact h1.trans (h2.symm.smul_fixedSet hg)
  · exact ⟨y, OrbitComponent.mem_component_ofPoint hK hy,
      (OrbitComponent.component_ofPoint hH hx).symm.subset h⟩

end ComponentClass

variable [CompactSpace G]

namespace FiniteGComplex

variable {Z : FiniteGComplex G} (f : Z.space ⟶ X)

omit [CompactSpace G] in
/-- On a closed cell of type `β` the types `γ` of the points admit a morphism `β → γ`. -/
theorem cellClass_le_pointClass {p : Z.complex.Cells} {z : Z.space}
    (hz : z ∈ Z.complex.closedCell p.1 p.2) : cellClass f p ≤ pointClass f z := by
  obtain ⟨n, j⟩ := p
  obtain ⟨⟨g, x⟩, rfl⟩ := hz
  let c := Z.complex.cells n
  change cellClass f ⟨n, j⟩ ≤ pointClass f (g • c.charMap j x)
  rw [pointClass_smul]
  refine ComponentClass.ofPoint_le_ofPoint_iff.2 ⟨1, fun h hh ↦ ?_, ?_⟩
  · rw [inv_one, one_mul, mul_one]
    exact c.smul_charMap j h hh x
  · rw [one_smul]
    have h1 : PathConnectedSpace (CubeDisk n) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨γ⟩ := h1.joined (CubeDisk.center n) x
    exact ⟨(γ.map (c.charMap j).continuous).map f.toFun.continuous, fun t k hk ↦ by
      change k • f.toFun (c.charMap j (γ t)) = f.toFun (c.charMap j (γ t))
      rw [← f.map_smul, c.smul_charMap j k hk]⟩

/-- The points whose type lies in an upward closed set of isomorphism classes form a subcomplex. -/
theorem isSubcomplex_of_isUpperSet {S : Set (ComponentClass G X)} (hS : IsUpperSet S) :
    Z.complex.IsSubcomplex {z | pointClass f z ∈ S} ∅ := by
  have := Z.finite
  have := Z.t2Space
  have hcell : ∀ p : Z.complex.Cells, (p.openCell ∩ {z | pointClass f z ∈ S}).Nonempty →
      cellClass f p ∈ S := by
    rintro p ⟨z, hz, hzS⟩
    rw [← pointClass_eq_cellClass f hz]
    exact hzS
  refine .of_openCell (subset_univ _) ?_ (inter_empty _) (fun g z hz ↦ ?_) fun p hp z hz ↦ ?_
  · have h1 : {z | pointClass f z ∈ S} = ⋃ p : {p : Z.complex.Cells // cellClass f p ∈ S},
        Z.complex.closedCell p.1.1 p.1.2 := by
      ext z
      constructor
      · intro hz
        obtain ⟨n, j, h⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
        exact mem_iUnion.2 ⟨⟨⟨n, j⟩, hcell ⟨n, j⟩ ⟨z, h, hz⟩⟩,
          (Z.complex.cells n).openCell_subset_closedCell j h⟩
      · intro hz
        obtain ⟨p, hp⟩ := mem_iUnion.1 hz
        exact hS (cellClass_le_pointClass f hp) p.2
    rw [h1]
    exact isClosed_iUnion_of_finite fun p ↦
      (isCompact_range (f := (Z.complex.cells p.1.1).cellMap p.1.2) (by
        exact continuous_fst.smul
          ((Z.complex.cells p.1.1).charMap p.1.2).continuous.snd')).isClosed
  · change pointClass f (g • z) ∈ S
    rwa [pointClass_smul]
  · change pointClass f z ∈ S
    rw [pointClass_eq_cellClass f hz]
    exact hcell p hp

/-- The subcomplex `Z_{≥ β}`. -/
theorem isSubcomplex_typeGe (c : ComponentClass G X) :
    Z.complex.IsSubcomplex {z | pointClass f z ∈ Ici c} ∅ :=
  isSubcomplex_of_isUpperSet f (IsUpperSet.Ici c)

/-- The subcomplex `Z_{> β}`. -/
theorem isSubcomplex_typeGt (c : ComponentClass G X) :
    Z.complex.IsSubcomplex {z | pointClass f z ∈ Ioi c} ∅ :=
  isSubcomplex_of_isUpperSet f (IsUpperSet.Ioi c)

/-- `Z(β) = Z_{≥ β} ∖ Z_{> β}`. -/
theorem typeSet_eq_diff (c : ComponentClass G X) :
    typeSet f c = {z | pointClass f z ∈ Ici c} \ {z | pointClass f z ∈ Ioi c} := by
  ext z
  constructor
  · rintro rfl
    exact ⟨le_refl (pointClass f z), fun h ↦ lt_irrefl (pointClass f z) h⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 (lt_of_le_not_ge h1 fun h ↦ h3 (ComponentClass.le_antisymm' h h1))

/-- **The Euler characteristic of the orbit space** of a finite `G`-complex is the alternating
number of its cells. -/
theorem finiteCWType_orbitSpace_and_eulerChar [T2Space G] (Z : FiniteGComplex G) :
    ∃ _ : FiniteCWType (orbitRel.Quotient G Z.space),
      eulerChar (orbitRel.Quotient G Z.space) = Z.cellSum fun _ ↦ (1 : ℤ) := by
  have := Z.t2Space
  have hT : T2Space (orbitRel.Quotient G Z.space) := t2Space_orbitRel_quotient
  obtain ⟨C, hC⟩ := RelGCWComplex.exists_orbitCW Z.complex
  have e : ∀ n, RelCWComplex.cell (univ : Set (orbitRel.Quotient G Z.space)) n ≃
      Z.complex.cell n := fun n ↦ (hC n (Z.complex.cells n)).some
  have hX : Finite (Σ n, Z.complex.cell n) := Z.finite
  have hfin : Finite (Σ n, RelCWComplex.cell (univ : Set (orbitRel.Quotient G Z.space)) n) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun n ↦ (e n).symm)
  have := RelCWComplex.finite_of_finite_cells hfin
  have h1 : FiniteCWType (orbitRel.Quotient G Z.space) :=
    (Homeomorph.Set.univ (orbitRel.Quotient G Z.space)).symm.finiteCWType
  refine ⟨h1, ?_⟩
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv, cwEulerChar_def]
  have h2 := finsum_neg_one_pow_mul_card (ι := Z.complex.cell) (F := fun _ _ ↦ PUnit.{1})
  rw [show (∑ᶠ n, (-1 : ℤ) ^ n *
      Nat.card (RelCWComplex.cell (univ : Set (orbitRel.Quotient G Z.space)) n)) =
        ∑ᶠ n, (-1 : ℤ) ^ n * Nat.card (Σ _ : Z.complex.cell n, PUnit.{1}) from
          finsum_congr fun n ↦ by
            rw [Nat.card_congr ((e n).trans (Equiv.sigmaPUnit _).symm)], h2]
  exact finsum_congr fun p ↦ by simp

omit [CompactSpace G] in
/-- An open cell lies in `{z | type of z ∈ S}` exactly when its type belongs to `S`. -/
theorem openCell_subset_iff (S : Set (ComponentClass G X)) (p : Z.complex.Cells) :
    p.openCell ⊆ {z | pointClass f z ∈ S} ↔ cellClass f p ∈ S := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := p.openCell_nonempty
    rw [← pointClass_eq_cellClass f hz]
    exact h hz
  · intro h z hz
    rwa [mem_ofPred_eq, pointClass_eq_cellClass f hz]

/-- **`n(β) = χ(Z_{≥ β}/G) - χ(Z_{> β}/G)`**, the Euler characteristic with compact supports of
`Z(β)/G`, where `Z(β) = Z_{≥ β} ∖ Z_{> β}` (tom Dieck IV(1.16)). -/
theorem cellEulerOver_eq_eulerChar_sub [T2Space G] (c : ComponentClass G X)
    [FiniteCWType (orbitRel.Quotient G (sub (isSubcomplex_typeGe f c)).space)]
    [FiniteCWType (orbitRel.Quotient G (sub (isSubcomplex_typeGt f c)).space)] :
    cellEulerOver f c =
      eulerChar (orbitRel.Quotient G (sub (isSubcomplex_typeGe f c)).space) -
        eulerChar (orbitRel.Quotient G (sub (isSubcomplex_typeGt f c)).space) := by
  classical
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  obtain ⟨i₁, h1⟩ := (sub (isSubcomplex_typeGe f c)).finiteCWType_orbitSpace_and_eulerChar
  obtain ⟨i₂, h2⟩ := (sub (isSubcomplex_typeGt f c)).finiteCWType_orbitSpace_and_eulerChar
  have h3 : ∀ S : Set (ComponentClass G X), (∑ᶠ p ∈ {p : Z.complex.Cells |
      p.openCell ⊆ {z | pointClass f z ∈ S}}, (-1 : ℤ) ^ p.dim • (1 : ℤ)) =
        ∑ p : Z.complex.Cells, if cellClass f p ∈ S then (-1 : ℤ) ^ p.dim else 0 := fun S ↦ by
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [finsum_eq_if, smul_eq_mul, mul_one]
    exact if_congr (openCell_subset_iff f S p) rfl rfl
  rw [h1, h2, cellSum_sub_eq_finsum_mem, cellSum_sub_eq_finsum_mem, h3, h3,
    ← Finset.sum_sub_distrib, cellEulerOver_eq, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : cellClass f p = c
  · rw [ite_eq_left hp, ite_eq_left (show _ ∈ Ici c from hp.ge),
      ite_eq_right (show _ ∉ Ioi c from fun h ↦ (lt_irrefl c)
        (lt_of_lt_of_eq h hp)), sub_zero]
  · rw [ite_eq_right hp]
    by_cases h : c ≤ cellClass f p
    · rw [ite_eq_left (show _ ∈ Ici c from h), ite_eq_left (show _ ∈ Ioi c from
        lt_of_le_not_ge h fun h' ↦ hp (ComponentClass.le_antisymm' h' h)), sub_self]
    · rw [ite_eq_right (show _ ∉ Ici c from h),
        ite_eq_right (show _ ∉ Ioi c from fun h' ↦ h h'.le), sub_zero]

end FiniteGComplex

namespace UniversalAdditiveGroupOver

variable [T2Space G] [FiniteFixedOrbits G] {Z : FiniteGComplex G} (f : Z.space ⟶ X)

/-- **`[f] = ∑ n(β) [β]`** (tom Dieck IV(1.16), (1.18)). -/
theorem mk_eq_finsum : mk f = ∑ᶠ c, cellEulerOver f c • orbitClass c := by
  rw [mk_eq_cellSumOver, cellSumOver_eq_finsum]

/-- The coefficient of `[β]` in `[f]` is `n(β)`. -/
theorem basis_repr_mk (c : ComponentClass G X) : (basis X).repr (mk f) c = cellEulerOver f c := by
  classical
  let φ : UniversalAdditiveGroupOver X →+ ℤ :=
    ((Finsupp.lapply c).comp (basis X).repr.toLinearMap).toAddMonoidHom
  change φ (mk f) = _
  have h1 : ∀ d, φ (orbitClass d) = if d = c then 1 else 0 := fun d ↦ by
    change (basis X).repr (orbitClass d) c = _
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [mk_eq_cellSumOver, map_cellSumOver, cellEulerOver_eq]
  refine finsum_congr fun p ↦ ?_
  change (-1 : ℤ) ^ p.dim • φ (orbitClass (cellClass f p)) = _
  rw [h1, smul_eq_mul, mul_ite, mul_one, mul_zero]

end UniversalAdditiveGroupOver

end TopComb
