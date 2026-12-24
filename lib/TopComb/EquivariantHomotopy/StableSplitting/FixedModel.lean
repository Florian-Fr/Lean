module

public import TopComb.EquivariantHomotopy.StableSplitting.Inflation

/-!
# Models of fixed point spaces

Let `φ : K → W` be a surjective homomorphism of groups with kernel `H`. For a `K`-space `Y` the
group `W` acts on the fixed point space `Y^H`. A closed embedding `i : Y₀ → Y` of a `W`-space `Y₀`
with image `Y^H` and `i(φ(k) y) = k i(y)` is called a model of the fixed point space
(`TopComb.FixedModel`).

* `TopComb.FixedModel.fixedMap`: a pointed `K`-map `f : Z → Y` induces a unique pointed `W`-map
  `f₀ : Z₀ → Y₀` between models, and homotopic maps induce homotopic maps;
* `TopComb.FixedModel.smash`: smash products of models are models;
* `TopComb.exists_fixedRep`: the fixed vectors of a complex representation of `K`.

The maps between the fixed point sets of suspensions are used in T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, Section II.7, for `K = NH` and `W = WH`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {K W : Type*} [Group K] [Group W] {φ : K →* W}

/-- A **model of the fixed point space** of the kernel of `φ : K → W` in the pointed `K`-space `Y`:
a closed embedding `i : Y₀ → Y` of a pointed `W`-space with `i(φ(k) y) = k i(y)`, whose image is the
set of the points which are fixed by the kernel of `φ`. -/
structure FixedModel (φ : K →* W) {Y₀ Y : Type*} [TopologicalSpace Y₀] [MulAction W Y₀]
    [TopologicalSpace Y] [MulAction K Y] (y₀' : Y₀) (y₀ : Y) where
  /-- The embedding. -/
  toMap : C(Y₀, Y)
  map_base : toMap y₀' = y₀
  isClosedEmbedding : IsClosedEmbedding toMap
  map_smul : ∀ (k : K) y, toMap (φ k • y) = k • toMap y
  exists_eq : ∀ y, (∀ k, φ k = 1 → k • y = y) → ∃ y', toMap y' = y
  isClosed_base : IsClosed ({y₀} : Set Y)

namespace FixedModel

section Maps

variable {Y₀ Y Z₀ Z : Type*} [TopologicalSpace Y₀] [MulAction W Y₀] [TopologicalSpace Y]
  [MulAction K Y] [TopologicalSpace Z₀] [MulAction W Z₀] [TopologicalSpace Z] [MulAction K Z]
  {y₀' : Y₀} {y₀ : Y} {z₀' : Z₀} {z₀ : Z}

theorem injective (i : FixedModel φ y₀' y₀) : Function.Injective i.toMap :=
  i.isClosedEmbedding.injective

theorem smul_toMap (i : FixedModel φ y₀' y₀) {k : K} (hk : φ k = 1) (y : Y₀) :
    k • i.toMap y = i.toMap y := by
  rw [← i.map_smul, hk, one_smul]

theorem eq_base_iff (i : FixedModel φ y₀' y₀) {y : Y₀} : i.toMap y = y₀ ↔ y = y₀' :=
  ⟨fun h ↦ i.injective (h.trans i.map_base.symm), fun h ↦ (congrArg _ h).trans i.map_base⟩

theorem isClosed_base' (i : FixedModel φ y₀' y₀) : IsClosed ({y₀'} : Set Y₀) := by
  convert i.isClosed_base.preimage i.toMap.continuous using 1
  ext y
  exact i.eq_base_iff.symm

/-- Lifting of a family of maps to the models. -/
theorem exists_family (hφ : Function.Surjective φ) (j : FixedModel φ z₀' z₀)
    (i : FixedModel φ y₀' y₀) {T : Type*} [TopologicalSpace T] (f : T × Z → Y) (hf : Continuous f)
    (hG : ∀ t (k : K) z, f (t, k • z) = k • f (t, z)) :
    ∃ F : T × Z₀ → Y₀, Continuous F ∧ (∀ t z, i.toMap (F (t, z)) = f (t, j.toMap z)) ∧
      ∀ t (w : W) z, F (t, w • z) = w • F (t, z) := by
  have h : ∀ p : T × Z₀, ∃ y, i.toMap y = f (p.1, j.toMap p.2) := fun p ↦
    i.exists_eq _ fun k hk ↦ by rw [← hG, j.smul_toMap hk]
  choose F hF using h
  refine ⟨F, i.isClosedEmbedding.isEmbedding.continuous_iff.2 ?_, fun t z ↦ hF _, fun t w z ↦ ?_⟩
  · exact (hf.comp (continuous_fst.prodMk (j.toMap.continuous.comp continuous_snd))).congr
      fun p ↦ (hF p).symm
  · obtain ⟨k, rfl⟩ := hφ w
    refine i.injective ?_
    rw [hF, i.map_smul, hF, j.map_smul, hG]

theorem exists_map (hφ : Function.Surjective φ) (j : FixedModel φ z₀' z₀)
    (i : FixedModel φ y₀' y₀) (f : PointedEquivariantMap K Z Y z₀ y₀) :
    ∃ F : PointedEquivariantMap W Z₀ Y₀ z₀' y₀', ∀ z, i.toMap (F.1 z) = f.1 (j.toMap z) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_family hφ j i (T := Unit) (fun p ↦ f.1 p.2)
    (f.1.continuous.comp continuous_snd) fun _ k z ↦ f.1.map_smul k z
  refine ⟨⟨⟨⟨fun z ↦ F ((), z), hF.comp (Continuous.prodMk_right ())⟩, h2 ()⟩, ?_⟩, h1 ()⟩
  refine i.eq_base_iff.1 ((h1 () _).trans ?_)
  change f.1 (j.toMap z₀') = y₀
  rw [j.map_base, f.2]

/-- **The map of fixed point spaces** `f₀ : Z₀ → Y₀` induced by a pointed `K`-map `f : Z → Y`. -/
def fixedMap (hφ : Function.Surjective φ) (j : FixedModel φ z₀' z₀) (i : FixedModel φ y₀' y₀)
    (f : PointedEquivariantMap K Z Y z₀ y₀) : PointedEquivariantMap W Z₀ Y₀ z₀' y₀' :=
  (exists_map hφ j i f).choose

theorem toMap_fixedMap (hφ : Function.Surjective φ) (j : FixedModel φ z₀' z₀)
    (i : FixedModel φ y₀' y₀) (f : PointedEquivariantMap K Z Y z₀ y₀) (z : Z₀) :
    i.toMap ((fixedMap hφ j i f).1 z) = f.1 (j.toMap z) :=
  (exists_map hφ j i f).choose_spec z

/-- Homotopic maps induce homotopic maps between the fixed point spaces. -/
theorem homotopic_of (hφ : Function.Surjective φ) (j : FixedModel φ z₀' z₀)
    (i : FixedModel φ y₀' y₀) {f f' : PointedEquivariantMap K Z Y z₀ y₀}
    (h : PointedEquivariantHomotopic f f') {F F' : PointedEquivariantMap W Z₀ Y₀ z₀' y₀'}
    (hF : ∀ z, i.toMap (F.1 z) = f.1 (j.toMap z)) (hF' : ∀ z, i.toMap (F'.1 z) = f'.1 (j.toMap z)) :
    PointedEquivariantHomotopic F F' := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨H, hH, h1, h2⟩ := exists_family hφ j i (fun p ↦ L p) L.continuous
    fun t k z ↦ L.map_smul t k z
  refine ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun z ↦ i.injective ?_
    map_one_left := fun z ↦ i.injective ?_
    prop' := h2 }, fun t ↦ i.eq_base_iff.1 ((h1 t _).trans ?_)⟩
  · exact (h1 0 z).trans ((L.apply_zero _).trans (hF z).symm)
  · exact (h1 1 z).trans ((L.apply_one _).trans (hF' z).symm)
  · rw [j.map_base]
    exact hL t

end Maps

/-! ### Constructions of models -/

section Constructions

/-- The inflation of a `W`-space is its own fixed point space. -/
def infl (φ : K →* W) {Q : Type*} [TopologicalSpace Q] [MulAction W Q] {q₀ : Q}
    (hq : IsClosed ({q₀} : Set Q)) : FixedModel φ q₀ (Inflated.of φ q₀) where
  toMap := ContinuousMap.id Q
  map_base := rfl
  isClosedEmbedding := .id
  map_smul _ _ := rfl
  exists_eq q _ := ⟨q, rfl⟩
  isClosed_base := hq

variable {S₀ S X₀ X : Type*} [TopologicalSpace S₀] [MulAction W S₀] [TopologicalSpace S]
  [MulAction K S] [TopologicalSpace X₀] [MulAction W X₀] [TopologicalSpace X] [MulAction K X]
  {s₀' : S₀} {s₀ : S} {x₀' : X₀} {x₀ : X} {hs₀' : ∀ w : W, w • s₀' = s₀'}
  {hs₀ : ∀ k : K, k • s₀ = s₀}

/-- **The smash product of two models** is a model of the fixed point space of `S ∧ X`. -/
def smash (j : FixedModel φ s₀' s₀) (i : FixedModel φ x₀' x₀) (hx₀' : ∀ w : W, w • x₀' = x₀')
    (hx₀ : ∀ k : K, k • x₀ = x₀) : FixedModel φ (Smash.base : Smash hs₀' hx₀')
      (Smash.base : Smash hs₀ hx₀) where
  toMap := smashFun hx₀' hx₀ j.toMap i.toMap j.map_base i.map_base
  map_base := rfl
  isClosedEmbedding := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap (ContinuousMap.continuous _) ?_ ?_
    · intro p q h
      have hw : ∀ s x, (s, x) ∈ wedgeSubMulAction hs₀' hx₀' ↔
          (j.toMap s, i.toMap x) ∈ wedgeSubMulAction hs₀ hx₀ := fun s x ↦
        or_congr j.eq_base_iff.symm i.eq_base_iff.symm
      induction p using Smash.mk_induction with
      | h s x =>
      induction q using Smash.mk_induction with
      | h s' x' =>
        by_cases h1 : (s, x) ∈ wedgeSubMulAction hs₀' hx₀'
        · have h2 : (s', x') ∈ wedgeSubMulAction hs₀' hx₀' := (hw _ _).2
            (Collapse.mk_eq_pt_iff.1 (h.symm.trans (Collapse.mk_of_mem ((hw _ _).1 h1))))
          exact (Collapse.mk_of_mem h1).trans (Collapse.mk_of_mem h2).symm
        · have h3 := (Collapse.mk_eq_mk_iff fun h' ↦ h1 ((hw _ _).2 h')).1 h
          have h4 : s = s' := j.injective (congrArg Prod.fst h3)
          have h5 : x = x' := i.injective (congrArg Prod.snd h3)
          rw [h4, h5]
    · intro C hC
      have h1 : IsClosed ((fun p : S₀ × X₀ ↦ (Smash.mk p.1 p.2 : Smash hs₀' hx₀')) ⁻¹' C) :=
        hC.preimage Collapse.continuous_mk
      have h2 := (j.isClosedEmbedding.prodMap i.isClosedEmbedding).isClosedMap _ h1
      have h3 := Smash.isClosedMap_mk (hs₀ := hs₀) (hy₀ := hx₀) j.isClosed_base i.isClosed_base _ h2
      convert h3 using 1
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        induction p using Smash.mk_induction with
        | h s x => exact ⟨(j.toMap s, i.toMap x), ⟨(s, x), hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨_, hp, rfl⟩
  map_smul k p := by
    induction p using Smash.mk_induction with
    | h s x => exact congrArg₂ (fun s x ↦ Smash.mk s x) (j.map_smul k s) (i.map_smul k x)
  exists_eq p hp := by
    rcases Collapse.mk_or_pt p with ⟨⟨s, x⟩, rfl⟩ | rfl
    · by_cases h : (s, x) ∈ wedgeSubMulAction hs₀ hx₀
      · exact ⟨Smash.base, (Collapse.mk_of_mem h).symm⟩
      · have h1 : ∀ k, φ k = 1 → (k • s, k • x) = (s, x) := fun k hk ↦
          ((Collapse.mk_eq_mk_iff h).1 (hp k hk).symm).symm
        obtain ⟨s', rfl⟩ := j.exists_eq s fun k hk ↦ congrArg Prod.fst (h1 k hk)
        obtain ⟨x', rfl⟩ := i.exists_eq x fun k hk ↦ congrArg Prod.snd (h1 k hk)
        exact ⟨Smash.mk s' x', rfl⟩
    · exact ⟨Smash.base, rfl⟩
  isClosed_base := by
    have h := Smash.isClosedMap_mk (hs₀ := hs₀) (hy₀ := hx₀) j.isClosed_base i.isClosed_base
      {(s₀, x₀)} (by
        rw [← singleton_prod_singleton]
        exact j.isClosed_base.prod i.isClosed_base)
    rwa [image_singleton, Smash.mk_left] at h

end Constructions

end FixedModel

/-! ### The fixed vectors of a representation -/

/-- The linear map `ι : U → V` identifies the representation `U` of `W` with the fixed vectors of
the kernel of `φ : K → W` in the representation `V` of `K`. -/
structure IsFixedRep (φ : K →* W) {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [DistribMulAction W U] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction K V]
    (ι : U →ₗ[ℂ] V) : Prop where
  injective : Function.Injective ι
  map_smul : ∀ (k : K) u, ι (φ k • u) = k • ι u
  exists_eq : ∀ v, (∀ k, φ k = 1 → k • v = v) → ∃ u, ι u = v

section Rep

variable {U U' V V' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U]
  [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U'] [DistribMulAction W U']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction K V']

/-- The model `S^U → S^V` of the fixed point set of a sphere. -/
def IsFixedRep.model {ι : U →ₗ[ℂ] V} (h : IsFixedRep φ ι) :
    FixedModel φ (∞ : OnePoint U) (∞ : OnePoint V) where
  toMap := ⟨OnePoint.map ι, OnePoint.continuous_map ι.continuous_of_finiteDimensional <| by
    simpa only [Filter.coclosedCompact_eq_cocompact] using (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 h.injective)).tendsto_cocompact⟩
  map_base := rfl
  isClosedEmbedding := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap (ContinuousMap.continuous _) ?_
      (ContinuousMap.continuous _).isClosedMap
    exact Option.map_injective h.injective
  map_smul k u := by
    cases u with
    | infty => rfl
    | coe u => exact congrArg OnePoint.some (h.map_smul k u)
  exists_eq v hv := by
    cases v with
    | infty => exact ⟨(∞ : OnePoint U), rfl⟩
    | coe v =>
      obtain ⟨u, rfl⟩ := h.exists_eq v fun k hk ↦ OnePoint.coe_injective (hv k hk)
      exact ⟨(u : OnePoint U), rfl⟩
  isClosed_base := OnePoint.isClosed_infty

/-- The fixed vectors of a complex representation of `K`, as a representation of `W`. -/
theorem exists_fixedRep (hφ : Function.Surjective φ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V] :
    ∃ (M : ComplexModule W) (ι : M.Space →ₗ[ℂ] V), IsFixedRep φ ι := by
  let F : Submodule ℂ V :=
    { carrier := {v | ∀ k, φ k = 1 → k • v = v}
      add_mem' := fun ha hb k hk ↦ by rw [smul_add, ha k hk, hb k hk]
      zero_mem' := fun k _ ↦ smul_zero k
      smul_mem' := fun c v hv k hk ↦ by rw [smul_comm, hv k hk] }
  have hF : ∀ (k : K) (v : F), k • (v : V) ∈ F := fun k v l hl ↦ by
    have h := v.2 (k⁻¹ * l * k) (by rw [map_mul, map_mul, hl, mul_one, map_inv, inv_mul_cancel])
    calc l • k • (v : V) = k • (k⁻¹ * l * k) • (v : V) := by simp only [smul_smul]; group
      _ = _ := by rw [h]
  have hF' : ∀ (k l : K), φ k = φ l → ∀ v : F, k • (v : V) = l • (v : V) := fun k l h v ↦ by
    have h := v.2 (l⁻¹ * k) (by rw [map_mul, map_inv, h, inv_mul_cancel])
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h
  let s := Function.surjInv hφ
  have hs : ∀ w, φ (s w) = w := Function.surjInv_eq hφ
  let _ : DistribMulAction W F :=
    { smul := fun w v ↦ ⟨s w • (v : V), hF _ v⟩
      one_smul := fun v ↦ Subtype.ext ((hF' _ 1 (by rw [hs, map_one]) v).trans (one_smul K _))
      mul_smul := fun w w' v ↦ Subtype.ext ((hF' _ (s w * s w') (by
        rw [hs, map_mul, hs, hs]) v).trans (mul_smul _ _ _))
      smul_zero := fun w ↦ Subtype.ext (smul_zero _)
      smul_add := fun w a b ↦ Subtype.ext (smul_add _ _ _) }
  have : SMulCommClass W ℂ F := ⟨fun w c v ↦ Subtype.ext (smul_comm (s w) c (v : V))⟩
  obtain ⟨M, e, he⟩ := exists_complexModule W F
  refine ⟨M, F.subtype ∘ₗ (e.symm : M.Space →ₗ[ℂ] F), F.subtype_injective.comp e.symm.injective,
    fun k u ↦ ?_, fun v hv ↦ ⟨e ⟨v, hv⟩, ?_⟩⟩
  · change ((e.symm (φ k • u) : F) : V) = k • ((e.symm u : F) : V)
    rw [symm_smul_of_smul he]
    exact hF' _ _ (hs _) _
  · change ((e.symm (e ⟨v, hv⟩) : F) : V) = v
    rw [LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ V] in
/-- Two descriptions of the fixed vectors differ by an isomorphism. -/
theorem IsFixedRep.exists_equiv {ι : U →ₗ[ℂ] V} (h : IsFixedRep φ ι) {ι' : U' →ₗ[ℂ] V}
    (h' : IsFixedRep φ ι') (hφ : Function.Surjective φ) :
    ∃ e : U ≃ₗ[ℂ] U', (∀ u, ι' (e u) = ι u) ∧ ∀ (w : W) u, e (w • u) = w • e u := by
  have hr : LinearMap.range ι = LinearMap.range ι' := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact h'.exists_eq _ fun k hk ↦ by rw [← h.map_smul, hk, one_smul]
    · rintro ⟨u, rfl⟩
      exact h.exists_eq _ fun k hk ↦ by rw [← h'.map_smul, hk, one_smul]
  let e : U ≃ₗ[ℂ] U' := (LinearEquiv.ofInjective ι h.injective).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective ι' h'.injective).symm)
  have he : ∀ u, ι' (e u) = ι u := fun u ↦ congrArg Subtype.val
    ((LinearEquiv.ofInjective ι' h'.injective).apply_symm_apply _)
  refine ⟨e, he, fun w u ↦ h'.injective ?_⟩
  obtain ⟨k, rfl⟩ := hφ w
  rw [he, h.map_smul, h'.map_smul, he]

end Rep

end TopComb
