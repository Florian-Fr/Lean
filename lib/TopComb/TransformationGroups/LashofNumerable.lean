module

public import TopComb.TransformationGroups.AbelianBundleAlpha

/-!
# From ordinary to equivariant numerability

An ordinary classifying map of total spaces `l : E → EA` can be replaced by
the map `z ↦ (g ↦ l(gz))` into `C(G, EA)`. The latter carries commuting actions
of the structure group by pointwise translation and of the acting group by
right translation in the argument. Evaluation at the identity gives principal
charts. Its orbit space is metrizable, so the twisted bundle there is numerable.
Pulling its numeration back avoids imposing any separation or covering conditions
on the original base.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace MulAction

namespace TopComb.Lashof

open AbelianBundle TwistedBundle

variable {G A E X F Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace E] [MulAction G E] [MulAction A E]
  [TopologicalSpace X] [MulAction G X] {p : E → X}
  [TopologicalSpace F] [MulAction G F] [MulAction A F]
  [TopologicalSpace Y] [MulAction G Y] {q : F → Y}

local notation "α₀" => (1 : G →* MulAut A)

omit [IsTopologicalGroup G] [IsTopologicalGroup A] in
/-- Numerability pulls back along a morphism of equivariant principal bundles. -/
theorem numerable_of_map (h : IsTwistedBundle α₀ p) (k : IsTwistedBundle α₀ q)
    (hn : k.IsNumerable) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (L : C(E, F)) (hp : ∀ z, q (L z) = f (p z))
    (ha : ∀ (a : A) z, L (a • z) = a • L z)
    (hg : ∀ (g : G) z, L (g • z) = g • L z) : h.IsNumerable := by
  let := h.action
  let := k.action
  obtain ⟨π, hi, hF⟩ := hn
  let ρ : PartitionOfUnity ℕ X := {
    toFun i := (π i).comp f
    locallyFinite' := π.locallyFinite.preimage_continuous f.continuous
    nonneg' i x := π.nonneg i (f x)
    sum_eq_one' x _ := π.sum_eq_one (mem_univ (f x))
    sum_le_one' x := π.sum_le_one (f x) }
  refine ⟨ρ, fun i g x => (congrArg (π i) (hf g x)).trans (hi _ _ _), fun i => ?_⟩
  obtain ⟨U, hU⟩ := hF i
  have hm (x : {z : E // 0 < ρ i (p z)}) : 0 < π i (q (L x.val)) := by
    rw [hp]
    exact x.property
  let V : C({z : E // 0 < ρ i (p z)}, {z : F // 0 < π i (q z)}) :=
    ⟨fun x => ⟨L x.val, hm x⟩, (L.continuous.comp continuous_subtype_val).subtype_mk hm⟩
  refine ⟨U.comp V, fun a z hz => ?_⟩
  have he : L (a • z.val) = a • L z.val :=
    (ha a.left _).trans (congrArg (a.left • ·) (hg a.right z.val))
  have ht : 0 < π i (q (a • (V z).val)) := by
    change 0 < π i (q (a • L z.val))
    rw [← he]
    exact hm ⟨_, hz⟩
  exact (congrArg U (Subtype.ext he)).trans (hU a (V z) ht)

section FunctionSpace

variable (G A)

/-- Right translation on the argument of a function `G → EA`. -/
abbrev shiftAction : MulAction G C(G, MilnorJoin A) where
  smul g z := z.comp (ContinuousMap.mulRight g)
  one_smul z := ContinuousMap.ext fun g => congrArg z (mul_one g)
  mul_smul g h z := ContinuousMap.ext fun k => congrArg z (mul_assoc k g h).symm

attribute [local instance] shiftAction

omit [CommGroup A] [IsTopologicalGroup A] in
theorem continuous_shiftAction [CompactSpace G] :
    ContinuousSMul G C(G, MilnorJoin A) := by
  constructor
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.snd.eval (continuous_snd.mul continuous_fst.fst)

/-- The action descends to the orbit space for the structure group. -/
abbrev shiftQuotient : MulAction G (orbitRel.Quotient A C(G, MilnorJoin A)) where
  smul g := Quotient.map' (fun z => g • z) (by
    rintro _ z ⟨a, rfl⟩
    exact ⟨a, rfl⟩)
  one_smul z := Quotient.inductionOn z fun w =>
    congrArg (Quotient.mk (orbitRel A _)) (one_smul G w)
  mul_smul g h z := Quotient.inductionOn z fun w =>
    congrArg (Quotient.mk (orbitRel A _)) (mul_smul g h w)

attribute [local instance] shiftQuotient

/-- The function space with pointwise structure action is a principal bundle.
Evaluation at `1` is an ordinary classifying map on total spaces. -/
theorem shiftBundle [CompactSpace G] :
    IsTwistedBundle α₀ (Quotient.mk (orbitRel A C(G, MilnorJoin A))) := by
  have := continuous_shiftAction G A
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel A C(G, MilnorJoin A))) :=
    isOpenQuotientMap_quotientMk
  let ev : C(C(G, MilnorJoin A), MilnorJoin A) :=
    ⟨fun f => f 1, continuous_id.eval continuous_const⟩
  refine ⟨continuous_snd, MilnorJoin.principal ev (fun _ _ => rfl), inferInstance,
    inferInstance, ⟨(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.mpr ?_⟩,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact hq.continuous.comp (continuous_fst.smul continuous_snd)

end FunctionSpace

attribute [local instance] shiftAction shiftQuotient

variable [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

include hG hA in
/-- **Ordinary numerability implies equivariant numerability** for compact
Lie groups. The ordinary hypothesis is the existence of an `A`-map to `EA`. -/
theorem numerable_of_principal (h : IsTwistedBundle α₀ p)
    (hn : MilnorJoin.IsNumerablePrincipal A E) : h.IsNumerable := by
  have := h.continuous_total
  have : T2Space A := hA.1
  have : MetrizableSpace A := by
    obtain ⟨-, n, cA, -⟩ := hA
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) A
    infer_instance
  have := MilnorJoin.metrizableSpace A
  let := metrizableSpaceMetric (MilnorJoin A)
  let Z := C(G, MilnorJoin A)
  have : MetrizableSpace Z := by unfold Z; infer_instance
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := A) (X := Z)
  let k := shiftBundle G A
  have hk := numerable_of_metrizable hG hA k
  obtain ⟨l, hl⟩ := hn
  let L : C(E, Z) := ⟨fun z => ⟨fun g => l (g • z), by fun_prop⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact l.continuous.comp (continuous_snd.smul continuous_fst)⟩
  have ha (a : A) (z : E) : L (a • z) = a • L z := by
    refine ContinuousMap.ext fun g => ?_
    change l (g • (a • z)) = a • l (g • z)
    rw [h.twist, hl]
    rfl
  have hg (g : G) (z : E) : L (g • z) = g • L z :=
    ContinuousMap.ext fun r => congrArg l (mul_smul r g z).symm
  let u := MilnorJoin.onOrbits L ha
  let f : C(X, orbitRel.Quotient A Z) :=
    u.comp (h.principal.orbitHomeomorph.symm : C(X, _))
  have hp (z : E) : Quotient.mk (orbitRel A Z) (L z) = f (p z) := by
    change u (Quotient.mk _ z) = u (h.principal.orbitHomeomorph.symm (p z))
    rw [← h.principal.orbitHomeomorph_mk z, h.principal.orbitHomeomorph.symm_apply_apply]
  refine numerable_of_map h k hk f ?_ L hp ha hg
  intro g x
  obtain ⟨z, rfl⟩ := h.principal.surjective x
  rw [← h.proj_smul, ← hp, ← hp, hg]
  rfl

end TopComb.Lashof
