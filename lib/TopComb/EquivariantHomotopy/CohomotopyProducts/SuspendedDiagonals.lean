module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.CapMaps

/-!
# Suspensions of diagonal maps

A pointed `G`-map `θ : Y → K ∧ Y'` has the suspension
`S^D ∧ Y → S^D ∧ K ∧ Y' ≅ K ∧ S^D ∧ Y'`. The class along the suspension of `θ` of a stable map
`z : S^A ∧ K → S^B` is the suspension of the class of `z` along `θ`, up to the exchange of the
spheres. This is used for the compatibility of the products of stable cohomotopy with the suspension
isomorphisms (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193).

* `smashExchange`: the map `S^D ∧ (K ∧ Y) → K ∧ (S^D ∧ Y)`.
* `suspendSmash`: the suspension of `θ`.
* `StableClasses.map_twistMap_cap`: the comparison of the classes.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe u

namespace TopComb

variable {G : Type*} [Group G] (D : Type*)
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  {K Y Y' : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} (hk₀ : ∀ g : G, g • k₀ = k₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} (hy₀' : ∀ g : G, g • y₀' = y₀')

/-- The space `S^D ∧ (K ∧ Y)` is the quotient of `S^D × K × Y` which collapses the points with one
coordinate equal to the base point. -/
theorem isCollapse_smashSphere :
    IsCollapse (fun p : OnePoint D × (K × Y) ↦
        (Smash.mk p.1 (Smash.mk p.2.1 p.2.2) : RepSuspension G D (smashBase hk₀ hy₀)))
      {p | p.1 ∈ {d : OnePoint D | d = ∞} ∨ p.2 ∈ {p : K × Y | p.1 = k₀ ∨ p.2 = y₀}} Smash.base :=
  IsCollapse.comp_prodMap (q := fun p : OnePoint D × Smash hk₀ hy₀ ↦
      (Smash.mk p.1 p.2 : RepSuspension G D (smashBase hk₀ hy₀)))
    (Smash.isCollapse_mk onePoint_smul_infty (smashBase hk₀ hy₀))
    (Smash.isCollapse_mk hk₀ hy₀) fun _ h ↦ Collapse.mk_eq_pt_iff.1 h

/-- The values of the exchange map on `S^D × K × Y`. -/
def exchangeFun (p : OnePoint D × (K × Y)) : Smash hk₀ (suspBase D hy₀) :=
  Smash.mk p.2.1 (Smash.mk p.1 p.2.2)

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace K] [TopologicalSpace Y] in
theorem exchangeFun_eq_base (p : OnePoint D × (K × Y))
    (hp : p.1 ∈ {d : OnePoint D | d = ∞} ∨ p.2 ∈ {p : K × Y | p.1 = k₀ ∨ p.2 = y₀}) :
    exchangeFun D hk₀ hy₀ p = Smash.base := by
  obtain ⟨d, k, y⟩ := p
  rcases hp with rfl | rfl | rfl
  · exact (congrArg (Smash.mk k) (Smash.mk_left y)).trans (Smash.mk_right k)
  · exact Smash.mk_left _
  · exact (congrArg (Smash.mk k) (Smash.mk_right d)).trans (Smash.mk_right k)

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
theorem continuous_exchangeFun : Continuous (exchangeFun D hk₀ hy₀) :=
  Collapse.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
    (Collapse.continuous_mk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- The exchange map as a function. -/
def smashExchangeFun : RepSuspension G D (smashBase hk₀ hy₀) → Smash hk₀ (suspBase D hy₀) :=
  (isCollapse_smashSphere D hk₀ hy₀).desc (exchangeFun D hk₀ hy₀)

theorem smashExchangeFun_mk (d : OnePoint D) (k : K) (y : Y) :
    smashExchangeFun D hk₀ hy₀ (Smash.mk d (Smash.mk k y)) = Smash.mk k (Smash.mk d y) :=
  (isCollapse_smashSphere D hk₀ hy₀).desc_apply (exchangeFun_eq_base D hk₀ hy₀) (d, k, y)

theorem continuous_smashExchangeFun : Continuous (smashExchangeFun D hk₀ hy₀) :=
  ((isCollapse_smashSphere D hk₀ hy₀).continuous_desc (T := Unit)
    (f := fun _ ↦ exchangeFun D hk₀ hy₀) (fun _ ↦ exchangeFun_eq_base D hk₀ hy₀)
    ((continuous_exchangeFun D hk₀ hy₀).comp continuous_snd)).comp
      ((continuous_const (y := ())).prodMk continuous_id)

/-- **The exchange map** `S^D ∧ (K ∧ Y) → K ∧ (S^D ∧ Y)`, `d ∧ k ∧ y ↦ k ∧ d ∧ y`. -/
def smashExchange : PointedEquivariantMap G (RepSuspension G D (smashBase hk₀ hy₀))
    (Smash hk₀ (suspBase D hy₀)) Smash.base Smash.base :=
  ⟨⟨⟨smashExchangeFun D hk₀ hy₀, continuous_smashExchangeFun D hk₀ hy₀⟩, fun g z ↦ by
      induction z using Smash.mk_induction with
      | h d z =>
        induction z using Smash.mk_induction with
        | h k y =>
          exact (smashExchangeFun_mk D hk₀ hy₀ (g • d) (g • k) (g • y)).trans
            (congrArg (g • ·) (smashExchangeFun_mk D hk₀ hy₀ d k y)).symm⟩, by
    have h : (Smash.base : RepSuspension G D (smashBase hk₀ hy₀)) =
        Smash.mk ∞ (Smash.mk k₀ y₀) := (Smash.mk_left _).symm
    refine (congrArg (smashExchangeFun D hk₀ hy₀) h).trans ?_
    exact (smashExchangeFun_mk D hk₀ hy₀ ∞ k₀ y₀).trans (Smash.mk_left _)⟩

variable {hk₀ hy₀'}

/-- **The suspension** `S^D ∧ Y → K ∧ (S^D ∧ Y')` of a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def suspendSmash (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base) :
    PointedEquivariantMap G (RepSuspension G D hy₀) (Smash hk₀ (suspBase D hy₀')) Smash.base
      Smash.base :=
  (smashExchange D hk₀ hy₀').comp (repSmashMap hy₀ (smashBase hk₀ hy₀') D θ)

variable {D} in
theorem suspendSmash_mk {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base} {y : Y}
    {k : K} {y' : Y'} (h : θ.1 y = Smash.mk k y') (d : OnePoint D) :
    (suspendSmash D hy₀ θ).1 (Smash.mk d y) = Smash.mk k (Smash.mk d y') :=
  (congrArg (fun z ↦ (smashExchange D hk₀ hy₀').1 (Smash.mk d z)) h).trans
    (smashExchangeFun_mk D hk₀ hy₀' d k y')

namespace StableClasses

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction G B]

/-- **The class along the suspension of `θ`** corresponds to the suspension of the class along `θ`
under the exchange of the spheres. -/
theorem map_twistMap_cap (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base)
    (z : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    (StableClasses.map (.id G Smash.base) (twistMap hy₀' B D)
        (cap (suspBase D hy₀) (suspendSmash D hy₀ θ) z) :
      StableClasses (suspBase A (suspBase D hy₀)) (suspBase D (suspBase B hy₀'))) =
        StableClasses.map (twistMap hy₀ A D) (.id G Smash.base) (suspend D (cap hy₀ θ z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (cap_stableClass (suspBase D hy₀) (suspendSmash D hy₀ θ) f)).trans
    ((map_stableClass _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ StableClasses.map _ _ (suspend D z))
    (cap_stableClass hy₀ θ f)).symm
  refine Eq.trans ?_ (congrArg _ (suspend_stableClass D _)).symm
  refine Eq.trans ?_ (map_stableClass _ _ _).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_ext _ fun w a y ↦ ?_)
  rw [repSmashMap_id, repSmashMap_id]
  change (repSmashMap (suspBase B (suspBase D hy₀')) (suspBase D (suspBase B hy₀')) M.Space
      (twistMap hy₀' B D)).1 ((capMap (hy₀ := suspBase D hy₀) f (suspendSmash D hy₀ θ)).1
        (Smash.mk w (Smash.mk a y))) =
    (suspendMap D (capMap (hy₀ := hy₀) f θ)).1
      (Smash.mk w ((twistMap hy₀ A D).1 (Smash.mk a y)))
  induction y using Smash.mk_induction with
  | h d x =>
    obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 x)
    rw [capMap_mk f (suspendSmash_mk hy₀ h d), twistMap_mk]
    cases d with
    | infty =>
      have h1 : ∀ z : SphereSpace.{u} G M.Space B, (repSmashMap (suspBase B (suspBase D hy₀'))
          (suspBase D (suspBase B hy₀')) M.Space (twistMap hy₀' B D)).1
            (fibreIncl (suspBase D hy₀') (Smash.mk ∞ y') z) = Smash.base := fun z ↦ by
        obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
        rw [fibreIncl_mk]
        refine (congrArg (Smash.mk w') (twistMap_mk hy₀' b ∞ y')).trans ?_
        exact (congrArg (Smash.mk w') (Smash.mk_left _)).trans (Smash.mk_right _)
      rw [h1]
      refine Eq.symm ?_
      refine Eq.trans (congrArg _ ?_) (suspendMap D (capMap (hy₀ := hy₀) f θ)).2
      exact (congrArg (Smash.mk w) (Smash.mk_left _)).trans (Smash.mk_right _)
    | coe d =>
      rw [← insertPoint_mk_onePoint, suspendMap_insertPoint, capMap_mk f h]
      generalize f.1 (Smash.mk w (Smash.mk a k)) = z
      obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
      rw [fibreIncl_mk, fibreIncl_mk, insertPoint_mk_onePoint]
      exact congrArg (Smash.mk w') (twistMap_mk hy₀' b _ y')

/-- **The class along `θ` of the class of a map** `g : S^A ∧ K → S^B ∧ S⁰` is the class of the map
`h : S^A ∧ Y → S^B ∧ Y'` with `h(a ∧ y) = b ∧ y'` for `θ(y) = k ∧ y'` and `g(a ∧ k) = b ∧ 1`. -/
theorem cap_classOfMap {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base}
    {g : PointedEquivariantMap G (RepSuspension G A hk₀)
      (RepSuspension G B (ZeroSphere.fix.{u} G)) Smash.base Smash.base}
    {h : PointedEquivariantMap G (RepSuspension G A hy₀) (RepSuspension G B hy₀') Smash.base
      Smash.base}
    (H : ∀ a y, ∃ k y' b, θ.1 y = Smash.mk k y' ∧
      g.1 (Smash.mk a k) = Smash.mk b (Sum.inl PUnit.unit) ∧
        h.1 (Smash.mk a y) = Smash.mk b y') :
    cap hy₀ θ (classOfMap (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) g) =
      classOfMap (suspBase A hy₀) (suspBase B hy₀') h := by
  refine (cap_stableClass hy₀ θ _).trans ?_
  refine congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_ext _ fun w a y ↦ ?_)
  obtain ⟨k, y', b, h1, h2, h3⟩ := H a y
  refine (capMap_mk _ h1 w a).trans ?_
  refine (congrArg (fun z ↦ fibreIncl hy₀' y' (Smash.mk w z)) h2).trans ?_
  exact (fibreIncl_mk hy₀' y' w b).trans (congrArg (Smash.mk w) h3).symm

end StableClasses

end TopComb
