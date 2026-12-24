module

public import TopComb.EquivariantHomotopy.StableStemInduction.SmashInduction
public import TopComb.EquivariantHomotopy.StableStemInduction.StemInvariants
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller

/-!
# Multiplicative induction of self-maps of representation spheres

Let `H` be a subgroup of a finite group `G`. For a complex representation `V` of `H` the functions
`v : G → V` with `v(h a) = h v(a)` are the induced representation `m V` of `G`. The sphere of `m V`
is the smash product of the spheres of the representations `gH ×_H V` over the cosets of `H`, and a
pointed `H`-map `f : S^V → S^V` induces the pointed `G`-map `m f : S^{m V} → S^{m V}`,
`v ↦ f ∘ v` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(4.14), Exercise 8, p. 37).
This gives a map `ω₀ᴴ → ω₀ᴳ` (loc. cit., IV.(2.17), p. 245).

* `TopComb.MulIndRep H V`: the representation `m V`.
* `TopComb.mulIndSphereHomeomorph`: the homeomorphism `S^{m V} ≅ ⋀_{gH} (gH ×_H S^V)`, and
  `TopComb.mulIndProj`, the map `Hom_H(G, S^V) → S^{m V}`.
* `TopComb.mulIndSphereMap`: the map `m f`, with `TopComb.mulIndSphereMap_comp`,
  `TopComb.mulIndSphereMap_homotopic` and `TopComb.mulIndSphereMap_smash`: `m(f ∧ f') = m f ∧ m f'`.
* `TopComb.stemMulInd H : ω₀ᴴ → ω₀ᴳ`, `[f] ↦ [m f]`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### The induced representation -/

section Rep

variable {G : Type*} [Group G] (H : Subgroup G) (V : Type*) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [DistribMulAction H V] [SMulCommClass H ℂ V]

/-- The functions `v : G → V` with `v(h a) = h v(a)` for `h ∈ H`. -/
def mulIndSubmodule : Submodule ℂ (G → V) where
  carrier := {v | ∀ (h : H) a, v (h * a) = h • v a}
  add_mem' hv hw h a := (congrArg₂ (· + ·) (hv h a) (hw h a)).trans (smul_add h _ _).symm
  zero_mem' h _ := (smul_zero h).symm
  smul_mem' c v hv h a := (congrArg (c • ·) (hv h a)).trans (smul_comm h c (v a)).symm

/-- **The induced representation** `m V = Hom_H(G, V)` of a complex representation `V` of a subgroup
`H` of `G`. The group `G` acts by `(g v)(a) = v(a g)`. -/
def MulIndRep : Type _ := mulIndSubmodule H V

namespace MulIndRep

section

variable {H V}

/-- The function `G → V` given by an element of `m V`. -/
def eval (v : MulIndRep H V) : G → V := Subtype.val (p := (· ∈ mulIndSubmodule H V)) v

/-- The element of `m V` given by a function `G → V`. -/
def ofFun (v : G → V) (hv : ∀ (h : H) a, v (h * a) = h • v a) : MulIndRep H V := ⟨v, hv⟩

theorem eval_ofFun (v : G → V) (hv : ∀ (h : H) a, v (h * a) = h • v a) :
    (ofFun v hv).eval = v := rfl

theorem eval_mul (v : MulIndRep H V) (h : H) (a : G) : v.eval (h * a) = h • v.eval a :=
  Subtype.prop (p := (· ∈ mulIndSubmodule H V)) v h a

/-- Two elements of `m V` with the same values are equal. -/
theorem ext {v w : MulIndRep H V} (h : ∀ a, v.eval a = w.eval a) : v = w :=
  Subtype.ext (funext h)

variable (H V) [Finite G]

instance : NormedAddCommGroup (MulIndRep H V) :=
  letI := Fintype.ofFinite G
  inferInstanceAs (NormedAddCommGroup (mulIndSubmodule H V))

instance : NormedSpace ℂ (MulIndRep H V) :=
  letI := Fintype.ofFinite G
  inferInstanceAs (NormedSpace ℂ (mulIndSubmodule H V))

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (MulIndRep H V) :=
  letI := Fintype.ofFinite G
  inferInstanceAs (FiniteDimensional ℂ (mulIndSubmodule H V))

instance : DistribMulAction G (MulIndRep H V) where
  smul g v := ofFun (fun a ↦ v.eval (a * g)) fun h a ↦
    (congrArg v.eval (mul_assoc _ _ _)).trans (v.eval_mul h (a * g))
  one_smul v := ext fun a ↦ congrArg v.eval (mul_one a)
  mul_smul g g' v := ext fun a ↦ congrArg v.eval (mul_assoc a g g').symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass G ℂ (MulIndRep H V) := ⟨fun _ _ _ ↦ ext fun _ ↦ rfl⟩

end

variable {H V}

variable [Finite G]

theorem smul_apply (g : G) (v : MulIndRep H V) (a : G) : (g • v).eval a = v.eval (a * g) := rfl

variable (H V) in
/-- The space of `m V` is the coinduced space `Hom_H(G, V)`. -/
def homeomorphCoinduced : MulIndRep H V ≃ₜ Coinduced H V where
  toFun v := ⟨v.eval, v.eval_mul⟩
  invFun v := ofFun v.toFun v.map_mul
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Coinduced.continuous_iff.2 fun a ↦
    (continuous_apply a).comp (continuous_subtype_val (p := fun v ↦ v ∈ mulIndSubmodule H V))
  continuous_invFun := Continuous.subtype_mk (p := fun v ↦ v ∈ mulIndSubmodule H V)
    (continuous_pi fun a ↦ Coinduced.continuous_apply a) _

end MulIndRep

end Rep

/-! ### The sphere of the induced representation -/

section Sphere

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction H V] [SMulCommClass H ℂ V]

variable (H V) in
/-- **The homeomorphism** `S^{m V} ≅ ⋀_{gH} (gH ×_H S^V)` (T. tom Dieck, *Transformation Groups*,
I.(4.14), Exercise 8). -/
def mulIndSphereHomeomorph : OnePoint (MulIndRep H V) ≃ₜ SmashInduced H (∞ : OnePoint V) :=
  haveI := continuousConstSMul_of_complex (G := H) V
  haveI := FiniteDimensional.proper ℂ V
  (MulIndRep.homeomorphCoinduced H V).onePointCongr.trans (onePointCoinducedHomeomorph H V)

theorem mulIndSphereHomeomorph_coe (v : MulIndRep H V) :
    mulIndSphereHomeomorph H V v =
      SmashInduced.mk ∞ (coindToOnePoint (MulIndRep.homeomorphCoinduced H V v)) :=
  haveI := continuousConstSMul_of_complex (G := H) V
  haveI := FiniteDimensional.proper ℂ V
  onePointCoinducedHomeomorph_coe _

theorem mulIndSphereHomeomorph_infty :
    mulIndSphereHomeomorph H V ∞ = SmashInduced.base H ∞ :=
  haveI := continuousConstSMul_of_complex (G := H) V
  haveI := FiniteDimensional.proper ℂ V
  onePointCoinducedHomeomorph_infty

theorem mulIndSphereHomeomorph_smul (g : G) (z : OnePoint (MulIndRep H V)) :
    mulIndSphereHomeomorph H V (g • z) = g • mulIndSphereHomeomorph H V z := by
  cases z with
  | infty =>
    refine mulIndSphereHomeomorph_infty.trans ?_
    rw [mulIndSphereHomeomorph_infty, SmashInduced.smul_base]
  | coe v =>
    refine (mulIndSphereHomeomorph_coe (g • v)).trans ?_
    rw [mulIndSphereHomeomorph_coe, SmashInduced.smul_mk]
    rfl

/-- **The projection** `Hom_H(G, S^V) → S^{m V}`: a function `y : G → S^V` with values in `V` is
sent to `y`, and a function which takes the value `∞` is sent to `∞`. -/
def mulIndProj (y : Coinduced H (OnePoint V)) : OnePoint (MulIndRep H V) :=
  (mulIndSphereHomeomorph H V).symm (SmashInduced.mk ∞ y)

theorem mulIndProj_coe {y : Coinduced H (OnePoint V)} {v : MulIndRep H V}
    (h : ∀ a, y a = (v.eval a : OnePoint V)) : mulIndProj y = v := by
  refine (mulIndSphereHomeomorph H V).symm_apply_eq.2 ?_
  rw [mulIndSphereHomeomorph_coe]
  exact congrArg (SmashInduced.mk ∞) (Coinduced.ext h)

theorem mulIndProj_infty {y : Coinduced H (OnePoint V)} (h : ∃ a, y a = ∞) : mulIndProj y = ∞ := by
  refine (mulIndSphereHomeomorph H V).symm_apply_eq.2 ?_
  rw [mulIndSphereHomeomorph_infty]
  exact SmashInduced.mk_eq_base_iff.2 h

omit [Finite G] [FiniteDimensional ℂ V] in
/-- A function in `Hom_H(G, S^V)` takes the value `∞`, or it is an element of `m V`. -/
theorem exists_infty_or_exists_mulIndRep (y : Coinduced H (OnePoint V)) :
    (∃ a, y a = ∞) ∨ ∃ v : MulIndRep H V, ∀ a, y a = (v.eval a : OnePoint V) := by
  by_cases h : ∃ a, y a = ∞
  · exact .inl h
  · obtain ⟨v, hv⟩ : y ∈ range (coindToOnePoint (H := H) (V := V)) := by
      rw [range_coindToOnePoint]
      exact h
    exact .inr ⟨.ofFun v.toFun v.map_mul, fun a ↦ congrArg (fun y : Coinduced H (OnePoint V) ↦ y a)
      hv.symm⟩

theorem mulIndProj_surjective :
    Function.Surjective (mulIndProj : Coinduced H (OnePoint V) → OnePoint (MulIndRep H V)) :=
  (mulIndSphereHomeomorph H V).symm.surjective.comp
    (SmashInduced.isCollapse_mk (H := H) (X := OnePoint V) onePoint_smul_infty
      ).isQuotientMap.surjective

theorem mulIndSphereHomeomorph_proj (y : Coinduced H (OnePoint V)) :
    mulIndSphereHomeomorph H V (mulIndProj y) = SmashInduced.mk ∞ y :=
  (mulIndSphereHomeomorph H V).apply_symm_apply _

variable (H V) in
/-- The homeomorphism `S^{m V} ≅ ⋀_{gH} (gH ×_H S^V)` as a pointed `G`-map. -/
def mulIndSphereToSmash : PointedEquivariantMap G (OnePoint (MulIndRep H V))
    (SmashInduced H (∞ : OnePoint V)) ∞ (SmashInduced.base H ∞) :=
  ⟨⟨⟨mulIndSphereHomeomorph H V, (mulIndSphereHomeomorph H V).continuous⟩,
    mulIndSphereHomeomorph_smul⟩, mulIndSphereHomeomorph_infty⟩

variable (H V) in
/-- The homeomorphism `⋀_{gH} (gH ×_H S^V) ≅ S^{m V}` as a pointed `G`-map. -/
def mulIndSphereOfSmash : PointedEquivariantMap G (SmashInduced H (∞ : OnePoint V))
    (OnePoint (MulIndRep H V)) (SmashInduced.base H ∞) ∞ :=
  ⟨⟨⟨(mulIndSphereHomeomorph H V).symm, (mulIndSphereHomeomorph H V).symm.continuous⟩, fun g z ↦
    (mulIndSphereHomeomorph H V).symm_apply_eq.2 ((mulIndSphereHomeomorph_smul g _).trans
      (congrArg (g • ·) ((mulIndSphereHomeomorph H V).apply_symm_apply z))).symm⟩,
    (mulIndSphereHomeomorph H V).symm_apply_eq.2 mulIndSphereHomeomorph_infty.symm⟩

/-- **The map `m f : S^{m V} → S^{m V}`** induced by a pointed `H`-map `f : S^V → S^V` (T. tom
Dieck, *Transformation Groups*, I.(4.14), Exercise 8): the smash product of the maps
`gH ×_H f : gH ×_H S^V → gH ×_H S^V`. -/
def mulIndSphereMap (f : SphereSelfMap H V) : SphereSelfMap G (MulIndRep H V) :=
  (mulIndSphereOfSmash H V).comp
    ((SmashInduced.map onePoint_smul_infty f).comp (mulIndSphereToSmash H V))

/-- The map `m f` is `y ↦ f ∘ y` on the functions `y : G → S^V`. -/
theorem mulIndSphereMap_proj (f : SphereSelfMap H V) (y : Coinduced H (OnePoint V)) :
    (mulIndSphereMap f).1 (mulIndProj y) =
      mulIndProj (SmashInduced.post f.1 f.1.map_smul y) := by
  refine congrArg (mulIndSphereHomeomorph H V).symm ?_
  refine Eq.trans ?_ (SmashInduced.map_mk onePoint_smul_infty f y)
  exact congrArg (SmashInduced.map onePoint_smul_infty f).1 (mulIndSphereHomeomorph_proj y)

/-- Two pointed self-maps of `S^{m V}` which agree on the functions `G → S^V` are equal. -/
theorem mulIndSphere_ext {F F' : SphereSelfMap G (MulIndRep H V)}
    (h : ∀ y, F.1 (mulIndProj y) = F'.1 (mulIndProj y)) : F = F' :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨y, rfl⟩ := mulIndProj_surjective z
    exact h y)

/-- `m(id) = id`. -/
theorem mulIndSphereMap_id :
    mulIndSphereMap (.id H ∞ : SphereSelfMap H V) = .id G ∞ :=
  mulIndSphere_ext fun y ↦ mulIndSphereMap_proj _ y

/-- `m(f ∘ f') = m f ∘ m f'`. -/
theorem mulIndSphereMap_comp (f f' : SphereSelfMap H V) :
    mulIndSphereMap (f.comp f') = (mulIndSphereMap f).comp (mulIndSphereMap f') :=
  mulIndSphere_ext fun y ↦ by
    rw [PointedEquivariantMap.comp_apply, mulIndSphereMap_proj, mulIndSphereMap_proj,
      mulIndSphereMap_proj]
    rfl

/-- Pointed `H`-homotopic maps `f` have pointed `G`-homotopic maps `m f`. -/
theorem mulIndSphereMap_homotopic {f f' : SphereSelfMap H V}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (mulIndSphereMap f) (mulIndSphereMap f') :=
  (PointedEquivariantHomotopic.refl _).comp
    ((SmashInduced.map_homotopic onePoint_smul_infty h).comp (.refl _))

end Sphere

/-! ### Direct sums -/

section Sum

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction H U]
  [SMulCommClass H ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction H V]
  [SMulCommClass H ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction H W]
  [SMulCommClass H ℂ W]
  (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (h : H) p, φ (h • p) = h • φ p)

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The isomorphism** `m U ⊕ m V ≅ m W` induced by an isomorphism `U ⊕ V ≅ W`. -/
def mulIndIso : (MulIndRep H U × MulIndRep H V) ≃ₗ[ℂ] MulIndRep H W where
  toFun p := .ofFun (fun a ↦ φ (p.1.eval a, p.2.eval a)) fun h a ↦ by
    rw [p.1.eval_mul h a, p.2.eval_mul h a, ← hφ]
    rfl
  map_add' p q := MulIndRep.ext fun a ↦
    map_add φ (p.1.eval a, p.2.eval a) (q.1.eval a, q.2.eval a)
  map_smul' c p := MulIndRep.ext fun a ↦ map_smul φ c (p.1.eval a, p.2.eval a)
  invFun w := (.ofFun (fun a ↦ (φ.symm (w.eval a)).1) fun h a ↦ by
      rw [w.eval_mul h a, φ.symm_apply_eq.2 (by rw [hφ, φ.apply_symm_apply] :
        h • w.eval a = φ (h • φ.symm (w.eval a)))]
      rfl,
    .ofFun (fun a ↦ (φ.symm (w.eval a)).2) fun h a ↦ by
      rw [w.eval_mul h a, φ.symm_apply_eq.2 (by rw [hφ, φ.apply_symm_apply] :
        h • w.eval a = φ (h • φ.symm (w.eval a)))]
      rfl)
  left_inv p := Prod.ext
    (MulIndRep.ext fun a ↦ congrArg Prod.fst (φ.symm_apply_apply (p.1.eval a, p.2.eval a)))
    (MulIndRep.ext fun a ↦ congrArg Prod.snd (φ.symm_apply_apply (p.1.eval a, p.2.eval a)))
  right_inv w := MulIndRep.ext fun a ↦ φ.apply_symm_apply (w.eval a)

theorem mulIndIso_apply (p : MulIndRep H U × MulIndRep H V) (a : G) :
    (mulIndIso φ hφ p).eval a = φ (p.1.eval a, p.2.eval a) := rfl

theorem mulIndIso_smul (g : G) (p : MulIndRep H U × MulIndRep H V) :
    mulIndIso φ hφ (g • p) = g • mulIndIso φ hφ p := rfl

omit [Finite G] [SMulCommClass H ℂ U] [SMulCommClass H ℂ V] [SMulCommClass H ℂ W] in
/-- The function `a ↦ φ(y(a), y'(a))` with values in `S^W`, for functions `y` and `y'` with values
in `S^U` and `S^V`. -/
def coindSphereAdd (y : Coinduced H (OnePoint U)) (y' : Coinduced H (OnePoint V)) :
    Coinduced H (OnePoint W) :=
  ⟨fun a ↦ sphereAdd (φ.restrictScalars ℝ) (y a, y' a), fun h a ↦ by
    rw [y.map_mul, y'.map_mul]
    exact sphereAdd_smul (φ.restrictScalars ℝ) hφ h (y a, y' a)⟩

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem sphereAdd_mulIndProj (y : Coinduced H (OnePoint U)) (y' : Coinduced H (OnePoint V)) :
    sphereAdd ((mulIndIso φ hφ).restrictScalars ℝ) (mulIndProj y, mulIndProj y') =
      mulIndProj (coindSphereAdd φ hφ y y') := by
  rcases exists_infty_or_exists_mulIndRep y with ⟨a, ha⟩ | ⟨u, hu⟩
  · rw [mulIndProj_infty ⟨a, ha⟩, mulIndProj_infty (y := coindSphereAdd φ hφ y y')
      ⟨a, (sphereAdd_eq_infty_iff _ _).2 (.inl ha)⟩]
    exact (sphereAdd_eq_infty_iff _ _).2 (.inl rfl)
  rcases exists_infty_or_exists_mulIndRep y' with ⟨a, ha⟩ | ⟨v, hv⟩
  · rw [mulIndProj_infty ⟨a, ha⟩, mulIndProj_infty (y := coindSphereAdd φ hφ y y')
      ⟨a, (sphereAdd_eq_infty_iff _ _).2 (.inr ha)⟩]
    exact (sphereAdd_eq_infty_iff _ _).2 (.inr rfl)
  rw [mulIndProj_coe hu, mulIndProj_coe hv]
  refine (mulIndProj_coe (v := mulIndIso φ hφ (u, v)) fun a ↦ ?_).symm
  exact congrArg₂ (fun x x' ↦ sphereAdd (φ.restrictScalars ℝ) (x, x')) (hu a) (hv a)

/-- **The map `m(f ∧ f')` is `m f ∧ m f'`.** -/
theorem mulIndSphereMap_smash (f : SphereSelfMap H U) (f' : SphereSelfMap H V) :
    mulIndSphereMap (sphereSmash (φ.restrictScalars ℝ) hφ f f') =
      sphereSmash ((mulIndIso φ hφ).restrictScalars ℝ) (mulIndIso_smul φ hφ) (mulIndSphereMap f)
        (mulIndSphereMap f') := by
  refine sphereExtend_ext ((mulIndIso φ hφ).restrictScalars ℝ) fun p ↦ ?_
  obtain ⟨p, p'⟩ := p
  obtain ⟨y, rfl⟩ := mulIndProj_surjective p
  obtain ⟨y', rfl⟩ := mulIndProj_surjective p'
  refine Eq.trans ?_ (sphereSmash_sphereAdd ((mulIndIso φ hφ).restrictScalars ℝ)
    (mulIndIso_smul φ hφ) (mulIndSphereMap f) (mulIndSphereMap f') _).symm
  rw [sphereAdd_mulIndProj, mulIndSphereMap_proj, mulIndSphereMap_proj, mulIndSphereMap_proj,
    sphereAdd_mulIndProj]
  exact congrArg mulIndProj (Coinduced.ext fun a ↦
    sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ f f' (y a, y' a))

end Sum

/-! ### The map `ω₀ᴴ → ω₀ᴳ` -/

section Stem

variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

/-- The function `f ↦ [m f]` on self-maps of representation spheres. -/
def mulIndInvariant : StemInvariant H (StableStem G) where
  toFun f := stemClass (mulIndSphereMap f)
  homotopic h := stemClass_eq_of_homotopic (mulIndSphereMap_homotopic h)
  id_smash φ hφ f := by
    refine (congrArg stemClass (mulIndSphereMap_smash φ hφ (.id H ∞) f)).trans ?_
    rw [mulIndSphereMap_id]
    exact stemClass_id_smash (mulIndIso φ hφ) (mulIndIso_smul φ hφ) (mulIndSphereMap f)

/-- **The multiplicative induction** `ω₀ᴴ → ω₀ᴳ` (T. tom Dieck, *Transformation Groups*, IV.(2.17)):
the class of a pointed `H`-map `f : S^V → S^V` is sent to the class of `m f : S^{m V} → S^{m V}`. -/
def stemMulInd : StableStem H → StableStem G := (mulIndInvariant H).lift

theorem stemMulInd_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction H V] [SMulCommClass H ℂ V]
    (f : SphereSelfMap H V) : stemMulInd H (stemClass f) = stemClass (mulIndSphereMap f) :=
  (mulIndInvariant H).lift_stemClass f

end Stem

end TopComb
