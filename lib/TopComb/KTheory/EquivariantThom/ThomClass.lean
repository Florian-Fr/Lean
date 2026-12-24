module

public import TopComb.KTheory.EquivariantThom.IndexMap
public import TopComb.KTheory.EquivariantThom.KoszulBundles

/-!
# The Bott class of a unitary representation

Let `V` be a unitary representation of the finite group `G`, and let `Lᵢ` be the `i`-th line bundle
over `P(V ⊕ ℂ)`. The class `β = ∑ᵢ (-1)ⁱ [Λⁱ V] [Lᵢ]` in `K_G(P(V ⊕ ℂ))`
(`TopComb.EquivariantThom.projThomK`) has the following properties.

* The restriction of `β` to `P(V)` is zero (`TopComb.EquivariantThom.pull_projThomK_eq_zero`).
* The index of the pullback of `β` to `X × P(V ⊕ ℂ)` is one
  (`TopComb.EquivariantThom.indexK_projThomK`).
* The restriction of `β` to a point given by a fixed unit vector is the class
  `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]` (`TopComb.EquivariantThom.pull_projThomK_const`).

Since `S^V` is the quotient of `P(V ⊕ ℂ)` by `P(V)`, there is a class `b_V` in `K_G(S^V)`
(`TopComb.EquivariantThom.repBottK`) with restriction zero to the point at infinity and with
pullback `β`. Its restriction to the origin is the Euler class `λ₋₁(V)`
(`TopComb.EquivariantThom.pull_origin_repBottK`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Filter Module
open scoped Classical MonoidalCategory ComplexConjugate InnerProductSpace OnePoint

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization UnitSphere ExteriorCharacters

universe u v w

/-! ### The line bundles at fixed points -/

section FixedPoint

variable {G : Type u} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W] [DistribMulAction G W] [SMulCommClass G ℂ W]
  [IsIsometricSMul G W] {X : Type v} [TopologicalSpace X] [MulAction G X]

variable (X) in
/-- The constant map with value the line of a fixed unit vector. -/
def constLine (s : UnitSphere W) (hs : ∀ g : G, g • s = s) : X →[G] ProjSpace W :=
  ⟨fun _ ↦ ProjSpace.mk s, fun g _ ↦ (congrArg ProjSpace.mk (hs g)).symm⟩

variable {s : UnitSphere W} (hs : ∀ g : G, g • s = s)

omit [FiniteDimensional ℂ W] [Nontrivial W] in
theorem continuous_constLine : Continuous (constLine X s hs) := continuous_const

theorem triangle_incl {C : Type*} [Category* C] {A B D : C} {a : A ⟶ A} {b : B ⟶ B} {f : A ⟶ B}
    {k : B ⟶ D} (h1 : a ≫ f = f ≫ b) (h2 : b ≫ k = k) : a ≫ f ≫ k = (f ≫ k) ≫ 𝟙 D := by
  rw [reassoc_of% h1, h2, Category.comp_id]

theorem triangle_proj {C : Type*} [Category* C] {A B D : C} {a : D ⟶ D} {b : B ⟶ B} {p : B ⟶ D}
    {k : A ⟶ B} (h1 : b ≫ p = p ≫ a) (h2 : k ≫ b = k) : 𝟙 A ≫ k ≫ p = (k ≫ p) ≫ a := by
  rw [Category.assoc, ← h1, reassoc_of% h2, Category.id_comp]

/-- The restriction of the line bundles to a point given by a fixed unit vector is trivial. -/
theorem nonempty_iso_line_const (i : ℕ) : Nonempty
    ((pull (constLine X s hs) (continuous_constLine hs)).obj (lineBundle G W i) ≅ 𝟙_ _) := by
  let E := (pull (constLine X s hs) (continuous_constLine hs)).obj (lineBundle G W i)
  let T : ContinuousBundle G X := 𝟙_ _
  let f : E.ambient.V ⟶ T.ambient.V := lineIncl G i s ≫ ofOp (lineForm i s)
  let f' : T.ambient.V ⟶ E.ambient.V := ofOp (lineMap i s) ≫ lineProj G i s
  have hE (x) : idemFun E x = idemFun (lineBundle G W i) (ProjSpace.mk s) := rfl
  have hT (x) : idemFun T x = 𝟙 _ := idemFun_trivial (𝟙_ _) x
  have hf : ∀ (g : G) (_ : X), actionHom E.ambient g ≫ f = f ≫ actionHom T.ambient g := by
    intro g _
    have h1 := actionHom_lineIncl (G := G) i g s
    have h2 := actionHom_lineForm i g s
    rw [hs] at h1 h2
    exact triangle_incl h1 h2
  have hf' : ∀ (g : G) (_ : X), actionHom T.ambient g ≫ f' = f' ≫ actionHom E.ambient g := by
    intro g _
    have h1 := actionHom_lineProj (G := G) i g s
    have h2 := lineMap_actionHom i g s
    rw [hs] at h1 h2
    exact triangle_proj h1 h2
  let a : E ⟶ T := homOfAmbientFun (fun _ ↦ f) hf (.const _)
  let a' : T ⟶ E := homOfAmbientFun (fun _ ↦ f') hf' (.const _)
  have ha (x) : ambientFun a x = f := ambientFun_homOfAmbientFun _ hf _
    (fun x ↦ (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ofOp (lineForm i s)) (idem_comp_lineIncl i s)))
    (fun x ↦ (congrArg (f ≫ ·) (hT x)).trans (Category.comp_id _)) x
  have ha' (x) : ambientFun a' x = f' := ambientFun_homOfAmbientFun _ hf' _
    (fun x ↦ (congrArg (· ≫ f') (hT x)).trans (Category.id_comp _))
    (fun x ↦ (Category.assoc _ _ _).trans
      (congrArg (ofOp (lineMap i s) ≫ ·) (lineProj_comp_idem i s))) x
  have h1 : f ≫ f' = idemFun (lineBundle G W i) (ProjSpace.mk s) := by
    have h : f ≫ f' = lineIncl G i s ≫ ofOp (lineOp i i s s) ≫ lineProj G i s := rfl
    rw [h, lineOp_comp_lineProj, lineIncl_comp_lineProj]
  have h2 : f' ≫ f = 𝟙 _ := by
    have h : f' ≫ f = ofOp (lineMap i s) ≫ (lineProj G i s ≫ lineIncl G i s) ≫
      ofOp (lineForm i s) := rfl
    have h4 : (lineForm i s ∘L lineOp i i s s) ∘L lineMap i s = .id ℂ ℂ := by
      calc _ = (lineForm i s ∘L lineMap i s) ∘L (lineForm i s ∘L lineMap i s) := rfl
        _ = _ := by
          rw [lineForm_comp_lineMap, inner_coe_self, one_pow, one_smul]
          rfl
    rw [h, lineProj_comp_lineIncl]
    exact congrArg ofOp h4
  refine ⟨⟨a, a', ambientFun_injective fun x ↦ ?_, ambientFun_injective fun x ↦ ?_⟩⟩
  · rw [ambientFun_comp_apply, ha, ha', h1]
    rfl
  · rw [ambientFun_comp_apply, ha, ha', h2]
    exact (hT x).symm

end FixedPoint

section ThomClass

variable {G : Type u} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]

variable (G V) in
/-- The class `∑ᵢ (-1)ⁱ [Λⁱ V] [Lᵢ]` in `K_G(P(V ⊕ ℂ))`. -/
def projThomK : ContinuousK G (ProjSpace (ExtRep V)) :=
  ∑ i ∈ Finset.range (finrank ℂ V + 1), (-1) ^ i *
    (productBundleK G _ (SplitK0.of (power (repObj G V) i)) *
      SplitK0.of (lineBundle G (ExtRep V) i))

section Pull

variable {X : Type v} [TopologicalSpace X] [MulAction G X] (f : X →[G] ProjSpace (ExtRep V))
  (hf : Continuous f)

theorem pull_projThomK : pullContinuousK f hf (projThomK G V) =
    ∑ i ∈ Finset.range (finrank ℂ V + 1), (-1) ^ i *
      (productBundleK G X (SplitK0.of (power (repObj G V) i)) *
        pullContinuousK f hf (SplitK0.of (lineBundle G (ExtRep V) i))) := by
  rw [projThomK, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, pullContinuousK_productBundleK]

/-- **The restriction of the class to `P(V)` is zero.** -/
theorem pull_projThomK_eq_zero (h : ∀ x, f x ∈ horizon V) :
    pullContinuousK f hf (projThomK G V) = 0 := by
  rw [pull_projThomK, ← sum_koszulBundle f hf h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [productBundleK_of, pullContinuousK_of, SplitK0.of_mul_of, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rfl

/-- The restriction of the class to a point given by a fixed unit vector is the class
`λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. -/
theorem pull_projThomK_const {s : UnitSphere (ExtRep V)} (hs : ∀ g : G, g • s = s) :
    pullContinuousK (constLine X s hs) (continuous_constLine hs) (projThomK G V) =
      productBundleK G X (lambda (repObj G V)) := by
  refine (pull_projThomK (constLine X s hs) (continuous_constLine hs)).trans ?_
  rw [lambda_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : pullContinuousK (constLine X s hs) (continuous_constLine hs)
      (SplitK0.of (lineBundle G (ExtRep V) i)) = 1 :=
    (pullContinuousK_of _ _ _).trans (SplitK0.of_congr (nonempty_iso_line_const hs i).some)
  rw [h, mul_one, map_mul, map_pow, map_neg, map_one]

end Pull

/-- **The index of the pullback of the class to `X × P(V ⊕ ℂ)` is one.** -/
theorem indexK_projThomK [Finite G] {X : Type v} [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] : indexK (UnitSphere (ExtRep V))
      (pullContinuousK (baseSnd G X (ProjSpace (ExtRep V))) continuous_baseSnd (projThomK G V)) =
        ((1 : ContinuousK G X) : Germ (atTop : Filter ℕ) (ContinuousK G X)) := by
  have h1 (i : ℕ) : indexK (UnitSphere (ExtRep V)) ((-1) ^ i *
      (productBundleK G (X × ProjSpace (ExtRep V)) (SplitK0.of (power (repObj G V) i)) *
        pullContinuousK (baseSnd G X (ProjSpace (ExtRep V))) continuous_baseSnd
          (SplitK0.of (lineBundle G (ExtRep V) i)))) =
      Germ.ofFun (l := (atTop : Filter ℕ)) fun n ↦ productBundleK G X ((-1) ^ i *
        (SplitK0.of (power (repObj G V) i) *
          SplitK0.of (scalarRep G (UnitSphere (ExtRep V)) (n - i)))) := by
    have h2 : (-1) ^ i * productBundleK G (X × ProjSpace (ExtRep V))
        (SplitK0.of (power (repObj G V) i)) =
        pullContinuousK (baseFst G X (ProjSpace (ExtRep V))) continuous_baseFst
          ((-1) ^ i * productBundleK G X (SplitK0.of (power (repObj G V) i))) := by
      rw [map_mul, map_pow, map_neg, map_one, pullContinuousK_productBundleK]
    rw [← mul_assoc, h2, indexK_mul, pullContinuousK_of, indexK_of (isIndex_line i)]
    refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
    rw [← mul_assoc, map_mul, map_mul, map_pow, map_neg, map_one, productBundleK_of G X
      (scalarRep G (UnitSphere (ExtRep V)) (n - i))]
  rw [pull_projThomK, map_sum, Finset.sum_congr rfl fun i _ ↦ h1 i]
  have h3 (s : Finset ℕ) (F : ℕ → ℕ → ContinuousK G X) :
      ∑ i ∈ s, Germ.ofFun (l := (atTop : Filter ℕ)) (F i) =
        Germ.ofFun (l := (atTop : Filter ℕ)) fun n ↦ ∑ i ∈ s, F i n := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
        (funext fun n ↦ (Finset.sum_insert (f := fun i ↦ F i n) ha).symm)
  rw [h3]
  refine Germ.coe_eq.2 ((eventually_ge_atTop (finrank ℂ V)).mono fun n hn ↦ ?_)
  change ∑ i ∈ _, productBundleK G X _ = 1
  rw [← map_sum, sum_power_mul_scalarRep hn, map_one]

/-! ### The Bott class of the representation sphere -/

variable (G V) in
/-- The map `P(V ⊕ ℂ) → S^V` which collapses `P(V)`. -/
def chartHom : ProjSpace (ExtRep V) →[G] OnePoint V := ⟨chart, chart_smul⟩

omit [FiniteDimensional ℂ V] in
theorem continuous_chartHom : Continuous (chartHom G V) :=
  continuous_chart

variable (V) in
/-- The constant map to the point at infinity. -/
def constInfty (X : Type v) [MulAction G X] : X →[G] OnePoint V := ⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩

variable (V) in
/-- The constant map to the origin. -/
def constZero (X : Type v) [MulAction G X] : X →[G] OnePoint V :=
  ⟨fun _ ↦ ((0 : V) : OnePoint V), fun g _ ↦ (congrArg _ (smul_zero g)).symm⟩

/-- A class of `P(V ⊕ ℂ)` with restriction zero to `P(V)` is the pullback of a class of `S^V`
with restriction zero to the point at infinity. -/
theorem exists_pull_chartHom_eq [Finite G] (a : ContinuousK G (ProjSpace (ExtRep V)))
    (ha : ∀ {X : Type u} [TopologicalSpace X] [MulAction G X] (f : X →[G] ProjSpace (ExtRep V))
      (hf : Continuous f), (∀ x, f x ∈ horizon V) → pullContinuousK f hf a = 0) :
    ∃ b : ContinuousK G (OnePoint V),
      pullContinuousK (chartHom G V) continuous_chartHom b = a ∧
        pullContinuousK (constInfty V PUnit.{1}) continuous_const b = 0 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let τ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let X := ULift.{u} (ProjSpace (ExtRep V))
  have : ContinuousConstSMul G X := ⟨fun g ↦ continuous_uliftUp.comp
    ((continuous_const_smul (T := ProjSpace (ExtRep V)) g).comp continuous_uliftDown)⟩
  have : ContinuousSMul G X := continuousSMul_of_discreteTopology G X
  let P : GTopPair G :=
    { carrier := X
      sub :=
        { carrier := {x | x.down ∈ horizon V}
          smul_mem' := fun g x hx ↦ by
            change chart (g • x.down) = ∞
            rw [chart_smul, show chart x.down = ∞ from hx]
            rfl } }
  have : CompactSpace P.carrier := inferInstanceAs (CompactSpace X)
  have : T2Space P.carrier := inferInstanceAs (T2Space X)
  have hP : IsClosed (P.sub : Set P.carrier) :=
    (isClosed_singleton (x := (∞ : OnePoint V))).preimage
      (continuous_chart.comp continuous_uliftDown)
  let d : X →[G] ProjSpace (ExtRep V) := ⟨ULift.down, fun _ _ ↦ rfl⟩
  let e : ProjSpace (ExtRep V) →[G] X := ⟨ULift.up, fun _ _ ↦ rfl⟩
  let i : P.sub →[G] P.carrier := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let m : P.carrier →[G] P.quotSpace := ⟨Collapse.mk P.sub, fun _ _ ↦ rfl⟩
  have hm : Continuous m := Collapse.continuous_mk
  obtain ⟨y, hy⟩ := (exact_quotSpace P hP (pullContinuousK d continuous_uliftDown a)).1
    ((pullContinuousK_comp i continuous_subtype_val d continuous_uliftDown a).symm.trans
      (ha (d.comp i) (continuous_uliftDown.comp continuous_subtype_val) fun x ↦ x.2))
  -- the homeomorphism of the quotient with `S^V`
  let q : EquivariantMap G P.quotSpace (OnePoint V) :=
    Collapse.descendEquivariant (E := P.sub) (y₀ := (∞ : OnePoint V))
      ⟨⟨fun x : X ↦ chart x.down, continuous_chart.comp continuous_uliftDown⟩,
        fun g x ↦ chart_smul g x.down⟩ (fun _ ↦ rfl) fun x hx ↦ hx
  have hq : Function.Bijective q := by
    refine ⟨fun z z' h ↦ ?_, fun z ↦ ?_⟩
    · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl <;>
        rcases Collapse.mk_or_pt z' with ⟨x', rfl⟩ | rfl
      · by_cases hx : x.down ∈ horizon V
        · have hx' : x'.down ∈ horizon V := Eq.trans (Eq.symm h) hx
          exact (Collapse.mk_of_mem hx).trans (Collapse.mk_of_mem hx').symm
        · exact congrArg _ (ULift.down_injective (eq_of_chart_eq h hx))
      · exact Collapse.mk_of_mem h
      · exact (Collapse.mk_of_mem (Eq.symm h)).symm
      · rfl
    · induction z using OnePoint.rec with
      | infty => exact ⟨Collapse.pt _, rfl⟩
      | coe v => exact ⟨Collapse.mk _ (ULift.up (ProjSpace.mk (affinePoint v))),
          chart_affinePoint v⟩
  have : CompactSpace P.quotSpace := (isCompactT2_quotSpace P hP).compactSpace
  let h : P.quotSpace ≃ₜ OnePoint V :=
    q.toContinuousMap.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq)
  let k : OnePoint V →[G] P.quotSpace := ⟨h.symm, fun g z ↦ by
    refine h.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (q.map_smul g (h.symm z)).symm
    exact congrArg (g • ·) (h.apply_symm_apply z).symm⟩
  have hk : Continuous k := h.symm.continuous
  refine ⟨pullContinuousK k hk y.1, ?_, ?_⟩
  · refine (pullContinuousK_comp (chartHom G V) continuous_chartHom k hk y.1).symm.trans ?_
    have h1 : k.comp (chartHom G V) = m.comp e :=
      MulActionHom.ext fun x ↦ h.symm_apply_eq.2 rfl
    have h2 : pullContinuousK (m.comp e) (hm.comp continuous_uliftUp) y.1 = a := by
      refine (pullContinuousK_comp e continuous_uliftUp m hm y.1).trans ?_
      rw [show pullContinuousK m hm y.1 = _ from hy]
      exact (pullContinuousK_comp e continuous_uliftUp d continuous_uliftDown a).symm.trans
        (pullContinuousK_id a)
    simp only [h1]
    exact h2
  · refine (pullContinuousK_comp (constInfty V PUnit.{1}) continuous_const k hk y.1).symm.trans ?_
    have h1 : k.comp (constInfty V PUnit.{1}) = baseMap P.quotSpace :=
      MulActionHom.ext fun x ↦ h.symm_apply_eq.2 rfl
    simp only [h1]
    exact mem_reducedContinuousK.1 y.2

variable [Finite G]

theorem exists_repBottK : ∃ b : ContinuousK G (OnePoint V),
    pullContinuousK (chartHom G V) continuous_chartHom b = projThomK G V ∧
      pullContinuousK (constInfty V PUnit.{1}) continuous_const b = 0 :=
  exists_pull_chartHom_eq _ fun f hf h ↦ pull_projThomK_eq_zero f hf h

variable (G V) in
/-- **The Bott class** `b_V` of a unitary representation `V` in `K_G(S^V)`. -/
def repBottK : ContinuousK G (OnePoint V) := exists_repBottK.choose

/-- The pullback of the Bott class to `P(V ⊕ ℂ)` is `∑ᵢ (-1)ⁱ [Λⁱ V] [Lᵢ]`. -/
theorem pull_chartHom_repBottK :
    pullContinuousK (chartHom G V) continuous_chartHom (repBottK G V) = projThomK G V :=
  exists_repBottK.choose_spec.1

/-- The restriction of the Bott class to the point at infinity is zero. -/
theorem pull_infty_repBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constInfty V X) continuous_const (repBottK G V) = 0 := by
  let q : X →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  refine (pullContinuousK_comp q continuous_const (constInfty V PUnit.{1}) continuous_const
    _).trans ?_
  rw [repBottK, exists_repBottK.choose_spec.2, map_zero]

/-- **The Euler class.** The restriction of the Bott class `b_V` to the origin is
`λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. -/
theorem pull_origin_repBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constZero V X) continuous_const (repBottK G V) =
      productBundleK G X (lambda (repObj G V)) := by
  rw [← pull_projThomK_const (X := X) (fun g ↦ smul_affinePoint_zero (V := V) g),
    ← pull_chartHom_repBottK]
  refine Eq.trans ?_ (pullContinuousK_comp (constLine X (affinePoint 0) smul_affinePoint_zero)
    (continuous_constLine _) (chartHom G V) continuous_chartHom _)
  have h : constZero V X =
      (chartHom G V).comp (constLine X (affinePoint 0) smul_affinePoint_zero) :=
    MulActionHom.ext fun x ↦ (chart_affinePoint 0).symm
  simp only [h]

end ThomClass

end TopComb.EquivariantThom
