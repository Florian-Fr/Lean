module

public import TopComb.TransformationGroups.SphereHomogeneous
public import TopComb.TransformationGroups.VectorBundle.Equivariant
public import Mathlib.Topology.CompactOpen

/-!
# Orthogonal `G`-vector bundle structures on `X × ℝⁿ`

For a `G`-space `X`, the orthogonal `G`-vector bundle structures on the product bundle `X × ℝⁿ`
over `X` correspond to the equivariant maps `θ : X → Map(G, e; O(n), 1)`, by
`g (x, v) = (g x, θ(x)(g) v)`. Here `Map(G, e; O(n), 1)` is the space of maps `θ : G → O(n)` with
`θ(1) = 1` in the compact-open topology, with the action `(g θ)(h) = θ(h g) θ(g)⁻¹`. (Bredon,
*Introduction to Compact Transformation Groups*, Proposition VI.11.1 and Exercise VI.14.)

* `TopComb.BasedOrthogonalMaps G n`: the `G`-space `Map(G, e; O(n), 1)`;
* `TopComb.OrthogonalBundleStructure G X n`: the actions of `G` on `X × ℝⁿ` over `X` which are
  orthogonal on the fibres, and `TopComb.OrthogonalBundleStructure.toEquivariantVectorBundle`;
* `TopComb.OrthogonalBundleStructure.equivMaps`: the correspondence, for locally compact `G`, with
  its naturality in `X` (`TopComb.OrthogonalBundleStructure.equivMaps_pullback`);
* `TopComb.OrthogonalBundleStructure.equivalent_ofMap_iff`: the structures of `θ` and `θ'` are
  orthogonally equivalent over `X` if and only if `θ'(x)(g) = φ(g x) θ(x)(g) φ(x)⁻¹` for a map
  `φ : X → O(n)`.
-/

@[expose] public section

noncomputable section

open Set Matrix Bundle MulAction Topology

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

/-! ### The space `Map(G, e; O(n), 1)` -/

variable (G) in
/-- The space `Map(G, e; O(n), 1)` of maps `θ : G → O(n)` with `θ(1) = 1`, in the compact-open
topology. -/
def BasedOrthogonalMaps (n : ℕ) : Type _ :=
  {θ : C(G, orthogonalGroup (Fin n) ℝ) // θ 1 = 1}

namespace BasedOrthogonalMaps

variable {n : ℕ}

instance : TopologicalSpace (BasedOrthogonalMaps G n) :=
  inferInstanceAs (TopologicalSpace {θ : C(G, orthogonalGroup (Fin n) ℝ) // θ 1 = 1})

instance : FunLike (BasedOrthogonalMaps G n) G (orthogonalGroup (Fin n) ℝ) where
  coe θ := θ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[ext]
theorem ext {θ θ' : BasedOrthogonalMaps G n} (h : ∀ g, θ g = θ' g) : θ = θ' :=
  DFunLike.ext _ _ h

@[simp]
theorem apply_one (θ : BasedOrthogonalMaps G n) : θ 1 = 1 :=
  θ.2

theorem continuous (θ : BasedOrthogonalMaps G n) : Continuous θ :=
  θ.1.continuous

/-- A map into `Map(G, e; O(n), 1)` is continuous if the corresponding map on the product with `G`
is. -/
theorem continuous_of_uncurry {Z : Type*} [TopologicalSpace Z] {F : Z → BasedOrthogonalMaps G n}
    (hF : Continuous fun p : Z × G => F p.1 p.2) : Continuous F :=
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ hF)

/-- Evaluation is continuous for locally compact `G`. -/
theorem continuous_eval [LocallyCompactSpace G] :
    Continuous fun p : BasedOrthogonalMaps G n × G => p.1 p.2 :=
  (ContinuousEval.continuous_eval (F := C(G, orthogonalGroup (Fin n) ℝ))).comp
    (continuous_subtype_val.prodMap continuous_id)

variable [IsTopologicalGroup G]

/-- The action `(g θ)(h) = θ(h g) θ(g)⁻¹` of `G` on `Map(G, e; O(n), 1)` (Bredon, p. 359). -/
instance : MulAction G (BasedOrthogonalMaps G n) where
  smul g θ := ⟨⟨fun h => θ (h * g) * (θ g)⁻¹,
    (θ.continuous.comp (continuous_mul_const g)).mul continuous_const⟩, by simp⟩
  one_smul θ := ext fun h => by
    change θ (h * 1) * (θ 1)⁻¹ = θ h
    simp
  mul_smul g g' θ := ext fun h => by
    change θ (h * (g * g')) * (θ (g * g'))⁻¹ =
      θ (h * g * g') * (θ g')⁻¹ * (θ (g * g') * (θ g')⁻¹)⁻¹
    rw [mul_assoc h g g']
    group

theorem smul_apply (g : G) (θ : BasedOrthogonalMaps G n) (h : G) :
    (g • θ) h = θ (h * g) * (θ g)⁻¹ :=
  rfl

/-- The action of a locally compact group on `Map(G, e; O(n), 1)` is continuous. -/
instance [LocallyCompactSpace G] : ContinuousSMul G (BasedOrthogonalMaps G n) :=
  ⟨continuous_of_uncurry (F := fun p : G × BasedOrthogonalMaps G n => p.1 • p.2)
    ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))).mul
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst))).inv)⟩

end BasedOrthogonalMaps

/-! ### Orthogonal bundle structures -/

private theorem orthogonalGroup_ext {n : ℕ} {A B : orthogonalGroup (Fin n) ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin n), A • v = B • v) : A = B := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun j => ?_)
  exact congrArg WithLp.ofLp (h (WithLp.toLp 2 (Pi.single j 1)))

private theorem continuous_orthogonalGroup_iff_smul {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    {F : Z → orthogonalGroup (Fin n) ℝ}
    (hF : ∀ v : EuclideanSpace ℝ (Fin n), Continuous fun z => F z • v) : Continuous F := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  refine ((PiLp.continuous_apply 2 _ i).comp (hF (EuclideanSpace.single j 1))).congr fun z => ?_
  change (F z • EuclideanSpace.single j (1 : ℝ)).ofLp i = _
  rw [ofLp_orthogonalGroup_smul]
  simp [Matrix.mulVec, dotProduct]

variable (G) in
/-- **An orthogonal `G`-vector bundle structure on `X × ℝⁿ` over `X`**: a continuous action of `G`
on `X × ℝⁿ` such that `g` maps `{x} × ℝⁿ` to `{g x} × ℝⁿ` by an orthogonal map. -/
@[ext]
structure OrthogonalBundleStructure (X : Type*) [TopologicalSpace X] [MulAction G X] (n : ℕ) where
  /-- The action of `G` on `X × ℝⁿ`. -/
  act : G → X × EuclideanSpace ℝ (Fin n) → X × EuclideanSpace ℝ (Fin n)
  act_one : ∀ p, act 1 p = p
  act_mul : ∀ g h p, act (g * h) p = act g (act h p)
  continuous_act : Continuous fun q : G × (X × EuclideanSpace ℝ (Fin n)) => act q.1 q.2
  exists_orthogonal : ∀ g x, ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, act g (x, v) = (g • x, A • v)

namespace OrthogonalBundleStructure

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {n : ℕ}

/-- The orthogonal map by which `g` maps the fibre over `x` to the fibre over `g x`. -/
def orth (s : OrthogonalBundleStructure G X n) (x : X) (g : G) : orthogonalGroup (Fin n) ℝ :=
  (s.exists_orthogonal g x).choose

theorem act_apply (s : OrthogonalBundleStructure G X n) (g : G) (x : X)
    (v : EuclideanSpace ℝ (Fin n)) : s.act g (x, v) = (g • x, s.orth x g • v) :=
  (s.exists_orthogonal g x).choose_spec v

theorem orth_eq (s : OrthogonalBundleStructure G X n) {g : G} {x : X}
    {A : orthogonalGroup (Fin n) ℝ} (h : ∀ v, s.act g (x, v) = (g • x, A • v)) :
    s.orth x g = A :=
  orthogonalGroup_ext fun v => congrArg Prod.snd ((s.act_apply g x v).symm.trans (h v))

theorem orth_one (s : OrthogonalBundleStructure G X n) (x : X) : s.orth x 1 = 1 :=
  s.orth_eq fun v => by rw [s.act_one, one_smul, one_smul]

/-- The cocycle identity `θ(x)(h g) = θ(g x)(h) θ(x)(g)`. -/
theorem orth_mul (s : OrthogonalBundleStructure G X n) (x : X) (h g : G) :
    s.orth x (h * g) = s.orth (g • x) h * s.orth x g :=
  s.orth_eq fun v => by rw [s.act_mul, s.act_apply g, s.act_apply h, mul_smul, mul_smul]

theorem continuous_orth (s : OrthogonalBundleStructure G X n) :
    Continuous fun p : X × G => s.orth p.1 p.2 :=
  continuous_orthogonalGroup_iff_smul fun v =>
    (continuous_snd.comp (s.continuous_act.comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))).congr fun p =>
        congrArg Prod.snd (s.act_apply p.2 p.1 v)

/-- An orthogonal `G`-vector bundle structure on `X × ℝⁿ` makes the product bundle an equivariant
vector bundle. -/
def toEquivariantVectorBundle (s : OrthogonalBundleStructure G X n) :
    EquivariantVectorBundle ℝ G X :=
  let e := TopVectorBundle.productHomeomorph ℝ X (EuclideanSpace ℝ (Fin n))
  letI : MulAction G (TopVectorBundle.product ℝ X (EuclideanSpace ℝ (Fin n))).Total :=
    { smul := fun g p => e.symm (s.act g (e p))
      one_smul := fun p => by
        change e.symm (s.act 1 (e p)) = p
        rw [s.act_one, e.symm_apply_apply]
      mul_smul := fun g h p => by
        change e.symm (s.act (g * h) (e p)) = e.symm (s.act g (e (e.symm (s.act h (e p)))))
        rw [s.act_mul, e.apply_symm_apply] }
  haveI : ContinuousSMul G (TopVectorBundle.product ℝ X (EuclideanSpace ℝ (Fin n))).Total :=
    ⟨e.symm.continuous.comp (s.continuous_act.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩
  { toTopVectorBundle := TopVectorBundle.product ℝ X (EuclideanSpace ℝ (Fin n))
    linearAt_smul := fun g x =>
      ⟨(orthogonalOp (MonoidHom.id _) (s.orth x g)).toLinearMap, fun v =>
        congrArg e.symm (s.act_apply g x v)⟩ }

/-- The pull-back of an orthogonal structure along an equivariant map `f : Y → X`: the structure
on `Y × ℝⁿ` by which `g` maps the fibre over `y` as the fibre over `f y`. -/
def pullback {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (s : OrthogonalBundleStructure G X n) (f : C(Y, X)) (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    OrthogonalBundleStructure G Y n where
  act g p := (g • p.1, (s.act g (f p.1, p.2)).2)
  act_one p := by rw [one_smul, s.act_one]
  act_mul g h p := by
    rw [mul_smul, s.act_mul, hf, s.act_apply h]
  continuous_act := (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp (s.continuous_act.comp (continuous_fst.prodMk
      ((f.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))))
  exists_orthogonal g y := ⟨s.orth (f y) g, fun v => by rw [s.act_apply]⟩

variable [IsTopologicalGroup G]

/-- The orthogonal structure `g (x, v) = (g x, θ(x)(g) v)` of an equivariant map
`θ : X → Map(G, e; O(n), 1)`. -/
def ofMap [LocallyCompactSpace G] [ContinuousSMul G X] (θ : C(X, BasedOrthogonalMaps G n))
    (hθ : ∀ (g : G) x, θ (g • x) = g • θ x) : OrthogonalBundleStructure G X n where
  act g p := (g • p.1, θ p.1 g • p.2)
  act_one p := by rw [one_smul, BasedOrthogonalMaps.apply_one, one_smul]
  act_mul g h p := by
    rw [mul_smul, hθ, BasedOrthogonalMaps.smul_apply, ← mul_smul (_ * _), inv_mul_cancel_right]
  continuous_act := by
    have := continuousSMul_orthogonalGroup_euclideanSpace n
    exact (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      ((BasedOrthogonalMaps.continuous_eval.comp
        ((θ.continuous.comp (continuous_fst.comp continuous_snd)).prodMk continuous_fst)).smul
        (continuous_snd.comp continuous_snd))
  exists_orthogonal g x := ⟨θ x g, fun _ => rfl⟩

/-- **The orthogonal `G`-vector bundle structures on `X × ℝⁿ` over `X` correspond to the
equivariant maps `X → Map(G, e; O(n), 1)`** (Bredon, Proposition VI.11.1). -/
def equivMaps [LocallyCompactSpace G] [ContinuousSMul G X] :
    {θ : C(X, BasedOrthogonalMaps G n) // ∀ (g : G) x, θ (g • x) = g • θ x} ≃
      OrthogonalBundleStructure G X n where
  toFun θ := ofMap θ.1 θ.2
  invFun s :=
    ⟨⟨fun x => ⟨⟨s.orth x, s.continuous_orth.comp (continuous_const.prodMk continuous_id)⟩,
        s.orth_one x⟩, BasedOrthogonalMaps.continuous_of_uncurry s.continuous_orth⟩,
      fun g x => BasedOrthogonalMaps.ext fun h =>
        eq_mul_inv_of_mul_eq (s.orth_mul x h g).symm⟩
  left_inv θ := Subtype.ext (ContinuousMap.ext fun _ => BasedOrthogonalMaps.ext fun _ =>
    (ofMap θ.1 θ.2).orth_eq fun _ => rfl)
  right_inv s := OrthogonalBundleStructure.ext (funext fun g => funext fun p =>
    (s.act_apply g p.1 p.2).symm)

theorem equivMaps_act [LocallyCompactSpace G] [ContinuousSMul G X]
    (θ : {θ : C(X, BasedOrthogonalMaps G n) // ∀ (g : G) x, θ (g • x) = g • θ x}) (g : G) (x : X)
    (v : EuclideanSpace ℝ (Fin n)) : (equivMaps θ).act g (x, v) = (g • x, θ.1 x g • v) :=
  rfl

/-- **Naturality of the correspondence**: for an equivariant map `f : Y → X`, the structure of
`θ ∘ f` is the pull-back of the structure of `θ`. -/
theorem equivMaps_pullback [LocallyCompactSpace G] [ContinuousSMul G X] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (θ : {θ : C(X, BasedOrthogonalMaps G n) // ∀ (g : G) x, θ (g • x) = g • θ x}) (f : C(Y, X))
    (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    equivMaps ⟨θ.1.comp f, fun g y => (congrArg θ.1 (hf g y)).trans (θ.2 g (f y))⟩ =
      (equivMaps θ).pullback f hf :=
  rfl

omit [IsTopologicalGroup G] in
/-- Two orthogonal structures on `X × ℝⁿ` are **orthogonally equivalent over `X`** if an
equivariant homeomorphism of `X × ℝⁿ` maps every fibre `{x} × ℝⁿ` to itself by an orthogonal
map. -/
def Equivalent (s t : OrthogonalBundleStructure G X n) : Prop :=
  ∃ Φ : (X × EuclideanSpace ℝ (Fin n)) ≃ₜ (X × EuclideanSpace ℝ (Fin n)),
    (∀ x, ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, Φ (x, v) = (x, A • v)) ∧
      ∀ g p, Φ (s.act g p) = t.act g (Φ p)

/-- **Exercise VI.14** (Bredon): the structures of `θ` and `θ'` are orthogonally equivalent over `X`
if and only if there is a map `φ : X → O(n)` with `θ'(x)(g) = φ(g x) θ(x)(g) φ(x)⁻¹`. -/
theorem equivalent_ofMap_iff [LocallyCompactSpace G] [ContinuousSMul G X]
    {θ θ' : C(X, BasedOrthogonalMaps G n)} (hθ : ∀ (g : G) x, θ (g • x) = g • θ x)
    (hθ' : ∀ (g : G) x, θ' (g • x) = g • θ' x) :
    (ofMap θ hθ).Equivalent (ofMap θ' hθ') ↔
      ∃ φ : C(X, orthogonalGroup (Fin n) ℝ), ∀ x g, θ' x g = φ (g • x) * θ x g * (φ x)⁻¹ := by
  constructor
  · rintro ⟨Φ, hΦ, hΦs⟩
    choose A hA using hΦ
    refine ⟨⟨A, continuous_orthogonalGroup_iff_smul fun v =>
      (continuous_snd.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))).congr
        fun x => congrArg Prod.snd (hA x v)⟩, fun x g => eq_mul_inv_of_mul_eq
          (orthogonalGroup_ext fun v => ?_)⟩
    have h : Φ (g • x, θ x g • v) = (g • (Φ (x, v)).1, θ' (Φ (x, v)).1 g • (Φ (x, v)).2) :=
      hΦs g (x, v)
    rw [hA, hA] at h
    exact ((mul_smul _ _ _).trans (congrArg Prod.snd h).symm).trans (mul_smul _ _ _).symm
  · rintro ⟨φ, hφ⟩
    have := continuousSMul_orthogonalGroup_euclideanSpace n
    refine ⟨{ toFun := fun p => (p.1, φ p.1 • p.2)
              invFun := fun p => (p.1, (φ p.1)⁻¹ • p.2)
              left_inv := fun p => by simp
              right_inv := fun p => by simp
              continuous_toFun := continuous_fst.prodMk
                ((φ.continuous.comp continuous_fst).smul continuous_snd)
              continuous_invFun := continuous_fst.prodMk
                ((φ.continuous.comp continuous_fst).inv.smul continuous_snd) },
      fun x => ⟨φ x, fun _ => rfl⟩, fun g p => ?_⟩
    change (g • p.1, φ (g • p.1) • θ p.1 g • p.2) = (g • p.1, θ' p.1 g • φ p.1 • p.2)
    rw [hφ, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

end OrthogonalBundleStructure

end TopComb
