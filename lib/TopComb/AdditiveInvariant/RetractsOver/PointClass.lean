module

public import TopComb.AdditiveInvariant.RetractsOver.Fibre
public import TopComb.AdditiveInvariant.Over.CellTypes
public import TopComb.EquivariantRetracts.Products
public import TopComb.EulerCharacteristic.OrbitTypeSum

@[expose] public section

/-!
# The types of the points of a space over `X`

Let `f : Z → X` be a `G`-map of `G`-spaces. A point `z ∈ Z` defines an isomorphism class of objects
of the component category `π₀(G, X)`, that of the restriction `G z → X` of `f` to its orbit
(T. tom Dieck, *Transformation Groups*, p. 233).

* `pointComponentClass f z`: the class of `z`. For `z ∈ Z(f, β)` it is at least `[β]`
  (`mk_le_pointComponentClass`), with equality if and only if the isotropy group of `z` is the
  subgroup `H` of `β : G/H → X` (`pointComponentClass_eq_mk_iff`); every point of class `[β]` is a
  translate of such a point (`exists_smul_mem_fiber`).
* `IsGENR.finite_range_pointComponentClass`: a compact `G`-ENR over `X` has finitely many types.
* `strictFiber β f`: the points of `Z(f, β)` of a larger type. It is a closed subspace and an
  `N_β H`-ENR (`IsGENR.isGENR_strictFiber`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

/-- **Finite Hausdorff spaces are Euclidean neighbourhood retracts.** -/
theorem isENR_of_finite (E : Type*) [TopologicalSpace E] [T2Space E] [Finite E] : IsENR E := by
  classical
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · exact Or.inl hE
  have := Fintype.ofFinite E
  let g : E → ℝ := fun e => (((Fintype.equivFin E e : ℕ) : ℤ) : ℝ)
  have hg : ∀ (x : ℝ) (a b : E), |x - g a| < 1 / 3 → |x - g b| < 1 / 3 → a = b := by
    intro x a b ha hb
    have h : |g a - g b| < 1 := by
      calc |g a - g b| ≤ |g a - x| + |x - g b| := abs_sub_le _ _ _
        _ < 1 := by rw [abs_sub_comm (g a)]; linarith
    have h' : |((Fintype.equivFin E a : ℕ) : ℤ) - (Fintype.equivFin E b : ℕ)| < 1 := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_sub, Int.cast_one]
      exact h
    have h₂ := Int.abs_lt_one_iff.1 h'
    exact (Fintype.equivFin E).injective (Fin.ext (by omega))
  let r : ℝ → E := fun x => if h : ∃ e, |x - g e| < 1 / 3 then h.choose else e₀
  have hr : ∀ (x : ℝ) (e : E), |x - g e| < 1 / 3 → r x = e := fun x e he => by
    have h : ∃ e, |x - g e| < 1 / 3 := ⟨e, he⟩
    rw [show r x = h.choose from dite_eq_left h]
    exact hg x _ _ h.choose_spec he
  have hball : ∀ e, IsOpen {x : ℝ | |x - g e| < 1 / 3} := fun e =>
    isOpen_lt (by fun_prop) continuous_const
  refine isENR_of_retraction (F := ℝ) (g := g) continuous_of_discreteTopology
    (U := ⋃ e, {x | |x - g e| < 1 / 3}) (isOpen_iUnion hball)
    (fun e => mem_iUnion.2 ⟨e, by simp⟩) (r := r) (fun x hx => ?_) fun e => hr _ _ (by simp)
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  refine ContinuousAt.continuousWithinAt
    (ContinuousAt.congr (f := fun _ => e) continuousAt_const ?_)
  filter_upwards [(hball e).mem_nhds he] with y hy
  exact (hr y e hy).symm

/-- **Finite Hausdorff `G`-spaces are `G`-ENRs**, for a compact Lie group `G`. -/
theorem isGENR_of_finite_t2Space {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (E : Type*) [TopologicalSpace E] [T2Space E]
    [Finite E] [MulAction G E] [ContinuousSMul G E] : IsGENR G E := by
  have h := isENR_of_finite E
  exact (isGENR_iff hG).2 ⟨h.metrizableSpace, h.separableSpace, h.exists_hasCoveringDimLE,
    h.locallyCompactSpace, finite_range _, fun x => isENR_of_finite _⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}
  {Z : GSpaceCat.{u} G} [T2Space Z]

/-- **The type of a point** `z` of a space `f : Z → X` over `X`: the isomorphism class of the map
`G z → X` in the component category `π₀(G, X)` (tom Dieck, p. 233). -/
def pointComponentClass (f : Z ⟶ X) (z : Z) : ComponentClass G X :=
  .ofPoint (stabilizer G z) (isClosed_stabilizer_of_continuousSMul z)
    (f.map_mem_fixedSet fun _ h => h)

/-- The type is constant on orbits. -/
theorem pointComponentClass_smul (f : Z ⟶ X) (g : G) (z : Z) :
    pointComponentClass f (g • z) = pointComponentClass f z := by
  refine ComponentClass.ofPoint_eq_of_smul g (fun h => ?_) (f.map_smul g z)
  rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- The points of `Z(f, β)` have a type at least `[β]`. -/
theorem mk_le_pointComponentClass {f : Z ⟶ X} {β : OrbitComponent G X} {z : Z}
    (hz : z ∈ β.fiber f) : ComponentClass.mk β ≤ pointComponentClass f z := by
  rw [show ComponentClass.mk β = .ofPoint β.sub β.isClosed_sub (β.component_subset hz.2) from
    congrArg _ (OrbitComponent.eq_ofPoint hz.2)]
  refine ComponentClass.ofPoint_le_ofPoint_iff.2 ⟨1, fun h hh => ?_, ?_⟩
  · rw [inv_one, one_mul, mul_one]
    exact hz.1 h hh
  · rw [one_smul]
    exact JoinedIn.refl (β.component_subset hz.2)

variable [CompactSpace G]

/-- **The points of type `β` in `Z(f, β)`** are those with isotropy group `H`, for `β : G/H → X`. -/
theorem pointComponentClass_eq_mk_iff {f : Z ⟶ X} {β : OrbitComponent G X} {z : Z}
    (hz : z ∈ β.fiber f) : pointComponentClass f z = .mk β ↔ stabilizer G z = β.sub := by
  have h₀ : ComponentClass.mk β = .ofPoint β.sub β.isClosed_sub (β.component_subset hz.2) :=
    congrArg _ (OrbitComponent.eq_ofPoint hz.2)
  constructor
  · intro h
    rw [h₀] at h
    obtain ⟨g, hg, -⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 h
    have hN : g⁻¹ ∈ Subgroup.normalizer (β.sub : Set G) :=
      (mem_normalizer_iff_forall_conj_mem β.isClosed_sub).2 fun k hk => by
        simpa using (hg k).1 (hz.1 k hk)
    ext k
    exact (hg k).trans (by simpa using (Subgroup.mem_normalizer_iff.1 hN k).symm)
  · intro h
    rw [h₀]
    refine ComponentClass.ofPoint_eq_of_smul 1 (fun k => ?_) (one_smul G _).symm
    rw [inv_one, one_mul, mul_one, h]

omit [CompactSpace G] in
/-- **Every point of type `β`** has a translate in `Z(f, β)` with isotropy group `H`, for
`β : G/H → X`. -/
theorem exists_smul_mem_fiber {f : Z ⟶ X} {β : OrbitComponent G X} {z : Z}
    (h : pointComponentClass f z = .mk β) :
    ∃ g : G, g • z ∈ β.fiber f ∧ stabilizer G (g • z) = β.sub := by
  obtain ⟨x, hx⟩ := β.component_nonempty
  have h₀ : ComponentClass.mk β = .ofPoint β.sub β.isClosed_sub (β.component_subset hx) :=
    congrArg _ (OrbitComponent.eq_ofPoint hx)
  obtain ⟨g, hg, hj⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 (h₀.symm.trans h.symm)
  have hst : stabilizer G (g • z) = β.sub := by
    ext k
    rw [hg k, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  refine ⟨g, ⟨fun k hk => ?_, ?_⟩, hst⟩
  · rw [← hst] at hk
    exact hk
  · rw [f.map_smul]
    exact (OrbitComponent.mem_component_iff_joinedIn hx).2 hj

omit [T2Space Z] in
/-- **Finitely many types**: a compact `G`-ENR over `X` has points of finitely many types. -/
theorem IsGENR.finite_range_pointComponentClass [T2Space Z] [CompactSpace Z]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hZ : IsGENR G Z) (f : Z ⟶ X) :
    (range (pointComponentClass f)).Finite := by
  have hfin := hZ.finite_range_orbitTypeOf hG
  let c : OrbitType G → Set (ComponentClass G X) := fun o =>
    {d | ∃ (hH : IsClosed ((o.out : Subgroup G) : Set G)) (z : fixedSubMulAction o.out Z),
      ComponentClass.mk (fixedPointComponent f hH z) = d}
  refine (hfin.biUnion (t := c) fun o _ => ?_).subset ?_
  · by_cases hH : IsClosed ((o.out : Subgroup G) : Set G)
    · have : CompactSpace (fixedSubMulAction o.out Z) :=
        isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := o.out) (X := Z)).isCompact
      refine ((isLocallyConstant_fixedPointComponent hZ f hH).range_finite.image
        ComponentClass.mk).subset ?_
      rintro _ ⟨_, z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · exact finite_empty.subset fun d ⟨h, _⟩ => hH h
  · rintro _ ⟨z, rfl⟩
    refine mem_biUnion (mem_range_self z) ?_
    set H : Subgroup G := (orbitTypeOf G z).out with hHdef
    have ho : OrbitType.mk (stabilizer G z) = OrbitType.mk H := (Quotient.out_eq _).symm
    have hH : IsClosed (H : Set G) :=
      isClosed_of_orbitType_eq ho (isClosed_stabilizer_of_continuousSMul z)
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ho
    have hst : stabilizer G (g • z) = H := by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact hg
    refine ⟨hH, ⟨g • z, fun k hk => (hst.ge hk : k ∈ stabilizer G (g • z))⟩, ?_⟩
    rw [← pointComponentClass_smul f g z]
    refine ComponentClass.ofPoint_eq_of_smul 1 (fun k => ?_) (one_smul G _).symm
    rw [inv_one, one_mul, mul_one, hst]

/-! ### The points of larger type -/

omit [T2Space Z] [CompactSpace G] in
/-- **The points of a larger type in `Z(f, β)`**, for `β : G/H → X`: those whose isotropy group is
different from `H`. -/
def strictFiber (β : OrbitComponent G X) (f : Z ⟶ X) :
    SubMulAction β.stabilizer (β.fiber f) where
  carrier := {z | stabilizer G (z : Z) ≠ β.sub}
  smul_mem' n z hz h := hz (by
    have h' : stabilizer G ((n : G) • (z : Z)) = β.sub := h
    ext k
    rw [Subgroup.mem_normalizer_iff.1 n.2.1 k, ← h', mem_stabilizer_iff, mem_stabilizer_iff,
      mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff])

/-- The points of `Z(f, β)` of a larger type are those whose orbit type is larger than `(H)`. -/
theorem strictFiber_eq_fiberIn (β : OrbitComponent G X) (f : Z ⟶ X) :
    strictFiber β f = fiberIn β f (pointsOfTypeIn {o | OrbitType.mk β.sub < o} Z) := by
  ext z
  have hle : β.sub ≤ stabilizer G (z : Z) := fun k hk => z.2.1 k hk
  change stabilizer G (z : Z) ≠ β.sub ↔ OrbitType.mk β.sub < orbitTypeOf G (z : Z)
  constructor
  · intro h
    refine lt_of_le_not_ge (orbitType_mk_mono hle) fun h' => h ?_
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
      (orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul _) h'
        (orbitType_mk_mono hle))
    exact eq_of_le_of_map_conj_eq β.isClosed_sub hle ha
  · intro h h'
    exact h.ne (congrArg OrbitType.mk h'.symm)

/-- **The points of larger type form a closed subspace, which is an `N_β H`-ENR.** -/
theorem IsGENR.isClosed_and_isGENR_strictFiber (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (β : OrbitComponent G X) (f : Z ⟶ X) :
    IsClosed (strictFiber β f : Set (β.fiber f)) ∧ IsGENR β.stabilizer (strictFiber β f) := by
  obtain ⟨h₁, h₂⟩ := hZ.isClosed_and_isGENR_pointsOfTypeIn hG
    (S := {o | OrbitType.mk β.sub < o}) fun _ _ hx hxy => lt_of_lt_of_le hx hxy
  rw [strictFiber_eq_fiberIn]
  exact ⟨h₁.preimage continuous_subtype_val, h₂.isGENR_fiberIn hG f β⟩

end TopComb
