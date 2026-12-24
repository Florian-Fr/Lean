module

public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups
public import TopComb.TransformationGroups.UniversalTwistedQuotient
public import Mathlib.CategoryTheory.Equivalence

/-!
# Bundles over free `Γ`-spaces

Let `B` be a numerable principal `Γ`-space, `Γ` a compact Lie group, and let `G` be a Hausdorff
topological group. The assignment `(E → B) ↦ (E/Γ → B/Γ)` is an equivalence from the category of
numerable `(Γ, G)`-bundles over `B` (`EquivariantPrincipalBundle Γ G B`) to the category of
numerable principal `G`-bundles over `B/Γ` (`NumerablePrincipalBundle G (B/Γ)`):
`isEquivalence_orbitBundleFunctor`. This is (8.22), Exercise 9 (i), of T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987). An inverse sends `q : D → B/Γ` to the bundle over `B` induced by the
orbit map (`EquivariantPrincipalBundle.ofOrbit`).

The morphisms in both categories are the bundle maps over the identity of the base.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function CategoryTheory

namespace TopComb

universe uΓ uG u v

open TwistedBundle MilnorJoin

/-! ### The two categories -/

/-- A numerable principal `G`-bundle over `C`. -/
structure NumerablePrincipalBundle (G : Type uG) [Group G] [TopologicalSpace G] (C : Type v)
    [TopologicalSpace C] where
  /-- The total space. -/
  Total : Type u
  [topology : TopologicalSpace Total]
  [action : MulAction G Total]
  [continuousSMul : ContinuousSMul G Total]
  /-- The bundle projection. -/
  proj : Total → C
  charts : HasEquivariantCharts G proj
  numerable : IsNumerablePrincipal G Total

attribute [instance] NumerablePrincipalBundle.topology NumerablePrincipalBundle.action
  NumerablePrincipalBundle.continuousSMul

namespace NumerablePrincipalBundle

variable {G : Type uG} [Group G] [TopologicalSpace G] {C : Type v} [TopologicalSpace C]

/-- A bundle map over the identity of the base. -/
@[ext]
structure Hom (D D' : NumerablePrincipalBundle.{uG, u, v} G C) where
  /-- The map of the total spaces. -/
  toMap : C(D.Total, D'.Total)
  map_smul : ∀ (g : G) x, toMap (g • x) = g • toMap x
  proj_eq : ∀ x, D'.proj (toMap x) = D.proj x

instance : Category (NumerablePrincipalBundle.{uG, u, v} G C) where
  Hom := Hom
  id D := ⟨.id _, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toMap.comp f.toMap,
    fun a x => (congrArg g.toMap (f.map_smul a x)).trans (g.map_smul a _),
    fun x => (g.proj_eq _).trans (f.proj_eq x)⟩

@[ext]
theorem hom_ext {D D' : NumerablePrincipalBundle.{uG, u, v} G C} {f g : D ⟶ D'}
    (h : ∀ x, f.toMap x = g.toMap x) : f = g :=
  Hom.ext (ContinuousMap.ext h)

@[simp]
theorem comp_toMap {D D' D'' : NumerablePrincipalBundle.{uG, u, v} G C} (f : D ⟶ D') (g : D' ⟶ D'')
    (x : D.Total) : (f ≫ g).toMap x = g.toMap (f.toMap x) := rfl

@[simp]
theorem id_toMap (D : NumerablePrincipalBundle.{uG, u, v} G C) (x : D.Total) :
    Hom.toMap (𝟙 D) x = x := rfl

/-- An equivariant homeomorphism over the base is an isomorphism of bundles. -/
def isoOfHomeomorph {D D' : NumerablePrincipalBundle.{uG, u, v} G C} (e : D.Total ≃ₜ D'.Total)
    (he : ∀ (g : G) x, e (g • x) = g • e x) (hp : ∀ x, D'.proj (e x) = D.proj x) : D ≅ D' where
  hom := ⟨⟨e, e.continuous⟩, he, hp⟩
  inv := ⟨⟨e.symm, e.symm.continuous⟩,
    fun g x => e.injective ((e.apply_symm_apply _).trans
      ((he _ _).trans (congrArg (g • ·) (e.apply_symm_apply x))).symm),
    fun x => (hp _).symm.trans (congrArg D'.proj (e.apply_symm_apply x))⟩
  hom_inv_id := hom_ext fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext fun x => e.apply_symm_apply x

end NumerablePrincipalBundle

/-- A numerable `(Γ, G)`-bundle over the `Γ`-space `B`. -/
structure EquivariantPrincipalBundle (Γ : Type uΓ) (G : Type uG) [Group Γ] [Group G]
    [TopologicalSpace Γ] [TopologicalSpace G] (B : Type v) [TopologicalSpace B]
    [MulAction Γ B] where
  /-- The total space. -/
  Total : Type u
  [topology : TopologicalSpace Total]
  [structureAction : MulAction G Total]
  [action : MulAction Γ Total]
  /-- The bundle projection. -/
  proj : Total → B
  isBundle : IsTwistedBundle (1 : Γ →* MulAut G) proj
  numerable : isBundle.IsNumerable

attribute [instance] EquivariantPrincipalBundle.topology EquivariantPrincipalBundle.structureAction
  EquivariantPrincipalBundle.action

namespace EquivariantPrincipalBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {B : Type v} [TopologicalSpace B] [MulAction Γ B]

/-- A bundle map over the identity of the base. -/
@[ext]
structure Hom (E E' : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B) where
  /-- The map of the total spaces. -/
  toMap : C(E.Total, E'.Total)
  map_smul : ∀ (g : G) x, toMap (g • x) = g • toMap x
  map_act : ∀ (γ : Γ) x, toMap (γ • x) = γ • toMap x
  proj_eq : ∀ x, E'.proj (toMap x) = E.proj x

instance : Category (EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B) where
  Hom := Hom
  id E := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toMap.comp f.toMap,
    fun a x => (congrArg g.toMap (f.map_smul a x)).trans (g.map_smul a _),
    fun a x => (congrArg g.toMap (f.map_act a x)).trans (g.map_act a _),
    fun x => (g.proj_eq _).trans (f.proj_eq x)⟩

@[ext]
theorem hom_ext {E E' : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B} {f g : E ⟶ E'}
    (h : ∀ x, f.toMap x = g.toMap x) : f = g :=
  Hom.ext (ContinuousMap.ext h)

/-! ### The orbit functor -/

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]

/-- **The bundle `E/Γ → B/Γ`** of a numerable `(Γ, G)`-bundle `E → B` over a numerable principal
`Γ`-space. -/
def orbitBundle (hB : IsNumerablePrincipal Γ B)
    (E : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B) :
    NumerablePrincipalBundle.{uG, u, v} G (orbitRel.Quotient Γ B) :=
  letI := quotientAction E.isBundle
  haveI := continuous_quotientAction E.isBundle
  have hn := (quotient_numerable E.isBundle E.numerable hB).1
  { Total := orbitRel.Quotient Γ E.Total
    proj := onOrbits ⟨E.proj, E.isBundle.principal.continuous_proj⟩ E.isBundle.proj_smul
    charts := (hasEquivariantCharts_of_numerable hn).congrBase (quotientBase E.isBundle) fun x => by
      induction x using Quotient.inductionOn with | h x => rfl
    numerable := hn }

/-- **The functor `(E → B) ↦ (E/Γ → B/Γ)`** from numerable `(Γ, G)`-bundles over the numerable
principal `Γ`-space `B` to numerable principal `G`-bundles over `B/Γ`. -/
def orbitBundleFunctor (hB : IsNumerablePrincipal Γ B) :
    EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B ⥤
      NumerablePrincipalBundle.{uG, u, v} G (orbitRel.Quotient Γ B) where
  obj := orbitBundle hB
  map {E E'} f := ⟨onOrbits f.toMap f.map_act, by
      rintro g ⟨x⟩
      exact congrArg (Quotient.mk (orbitRel Γ E'.Total)) (f.map_smul g x), by
      rintro ⟨x⟩
      exact congrArg (Quotient.mk (orbitRel Γ B)) (f.proj_eq x)⟩
  map_id E := NumerablePrincipalBundle.hom_ext (by rintro ⟨x⟩; rfl)
  map_comp f g := NumerablePrincipalBundle.hom_ext (by rintro ⟨x⟩; rfl)

omit [IsTopologicalGroup G] [CompactSpace Γ] in
/-- The orbit map of the total space of a `(Γ, G)`-bundle over a numerable principal `Γ`-space is a
principal `Γ`-bundle. -/
theorem hasEquivariantCharts_orbitMap (hB : IsNumerablePrincipal Γ B)
    (E : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B) :
    HasEquivariantCharts Γ (Quotient.mk (orbitRel Γ E.Total)) :=
  have := E.isBundle.continuous_total
  hasEquivariantCharts_of_numerable
    (hB.comap ⟨E.proj, E.isBundle.principal.continuous_proj⟩ E.isBundle.proj_smul)

omit [IsTopologicalGroup G] [CompactSpace Γ] in
/-- A `(Γ, G)`-bundle over a numerable principal `Γ`-space is determined by its orbit bundle: points
of `E` correspond to pairs of a point of `E/Γ` and a point of `B` over the same orbit. -/
theorem exists_orbitPullbackHomeomorph [ContinuousSMul Γ B] (hB : IsNumerablePrincipal Γ B)
    (E : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B) :
    ∃ e : E.Total ≃ₜ {z : orbitRel.Quotient Γ E.Total × B //
        onOrbits ⟨E.proj, E.isBundle.principal.continuous_proj⟩ E.isBundle.proj_smul z.1 =
          Quotient.mk (orbitRel Γ B) z.2},
      ∀ x, (e x).1 = (Quotient.mk _ x, E.proj x) := by
  let f := onOrbits ⟨E.proj, E.isBundle.principal.continuous_proj⟩ E.isBundle.proj_smul
  obtain ⟨Φ, h1, h2⟩ := (hasEquivariantCharts_of_numerable hB).isHomeomorph_toInducedBundle
    (hasEquivariantCharts_orbitMap hB E) f.continuous
    ⟨⟨E.proj, E.isBundle.principal.continuous_proj⟩, E.isBundle.proj_smul⟩ fun _ => rfl
  exact ⟨h2.homeomorph, fun x => Prod.ext (h1 x).1 (h1 x).2⟩

/-! ### The induced bundle over `B` -/

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- The trivial subgroup is a graph subgroup, for a compact Lie group `Γ` and a Hausdorff group
`G`. -/
theorem bot_mem_graphFamily [CompactSpace Γ] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) :
    (⊥ : Subgroup (G ⋊[(1 : Γ →* MulAut G)] Γ)) ∈ graphFamily 1 := by
  have : T2Space Γ := hΓ.1
  let t : TwistedCocycle (1 : Γ →* MulAut G) ⊥ := ⟨fun _ => 1, continuous_const, fun a b => by simp⟩
  have ht : t.graph = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 ?_
    rintro _ ⟨a, rfl⟩
    have ha : (a : Γ) = 1 := Subgroup.mem_bot.1 a.2
    exact SemidirectProduct.ext inv_one ha
  rw [← ht]
  exact graph_mem hΓ continuous_snd (by simp) t

omit [CompactSpace Γ] [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
/-- A space with commuting actions of `G` and `Γ`, a `Γ`-invariant `G`-map to a numerable principal
`G`-space and a `G`-invariant `Γ`-map to a numerable principal `Γ`-space is numerable for the
trivial subgroup of `G × Γ`. -/
theorem isFamilyNumerable_bot_of_maps {T D : Type*} [TopologicalSpace T] [TopologicalSpace D]
    [MulAction (G ⋊[(1 : Γ →* MulAut G)] Γ) T] [MulAction G D] (hD : IsNumerablePrincipal G D)
    (hB : IsNumerablePrincipal Γ B) (f : C(T, D)) (k : C(T, B))
    (hf : ∀ (a : G ⋊[(1 : Γ →* MulAut G)] Γ) x, f (a • x) = a.left • f x)
    (hk : ∀ (a : G ⋊[(1 : Γ →* MulAut G)] Γ) x, k (a • x) = a.right • k x) :
    IsFamilyNumerable ({⊥} : Set (Subgroup (G ⋊[(1 : Γ →* MulAut G)] Γ))) T := by
  obtain ⟨l, hl⟩ := hD
  obtain ⟨m, hm⟩ := hB
  have hl' (a : G ⋊[(1 : Γ →* MulAut G)] Γ) x : l (f (a • x)) = a.left • l (f x) := by rw [hf, hl]
  have hm' (a : G ⋊[(1 : Γ →* MulAut G)] Γ) x : m (k (a • x)) = a.right • m (k x) := by rw [hk, hm]
  let w (j : ℕ × ℕ) : C(T, ℝ) := ⟨fun x => (l (f x)).weight j.1 * (m (k x)).weight j.2,
    ((continuous_weight j.1).comp (l.continuous.comp f.continuous)).mul
      ((continuous_weight j.2).comp (m.continuous.comp k.continuous))⟩
  have hw j (a : G ⋊[(1 : Γ →* MulAut G)] Γ) x : w j (a • x) = w j x := by
    change (l (f (a • x))).weight j.1 * (m (k (a • x))).weight j.2 = _
    rw [hl', hm']
    rfl
  have h1 j (x : posSet (w j) (hw j)) : 0 < (l (f x)).weight j.1 :=
    pos_of_mul_pos_left x.2 ((m (k x)).nonneg _)
  have h2 j (x : posSet (w j) (hw j)) : 0 < (m (k x)).weight j.2 :=
    pos_of_mul_pos_right x.2 ((l (f x)).nonneg _)
  refine isFamilyNumerable_of_hasSum w (fun j x => mul_nonneg ((l (f x)).nonneg _)
    ((m (k x)).nonneg _)) (fun x => ?_) hw (H := fun _ => ⊥) (fun _ => rfl) fun j =>
      ⟨⟨fun x => ((⟨(l (f x)).label j.1 (h1 j x), (m (k x)).label j.2 (h2 j x)⟩ :
        G ⋊[(1 : Γ →* MulAut G)] Γ) : _ ⧸ (⊥ : Subgroup _)), ?_⟩, fun a x => ?_⟩
  · have := (l (f x)).sum.mul (m (k x)).sum ((l (f x)).sum.summable.mul_of_nonneg
      (m (k x)).sum.summable (l (f x)).nonneg (m (k x)).nonneg)
    rwa [one_mul] at this
  · refine QuotientGroup.continuous_mk.comp (continuous_mk ?_ ?_)
    · exact (continuous_label j.1).comp (f := fun x : posSet (w j) (hw j) =>
        (⟨l (f x), h1 j x⟩ : {z : MilnorJoin G // 0 < z.weight j.1}))
        ((l.continuous.comp (f.continuous.comp continuous_subtype_val)).subtype_mk _)
    · exact (continuous_label j.2).comp (f := fun x : posSet (w j) (hw j) =>
        (⟨m (k x), h2 j x⟩ : {z : MilnorJoin Γ // 0 < z.weight j.2}))
        ((m.continuous.comp (k.continuous.comp continuous_subtype_val)).subtype_mk _)
  · have e1 (z : MilnorJoin G) (hz : z = a.left • l (f x)) (h : 0 < z.weight j.1) :
        z.label j.1 h = a.left * (l (f x)).label j.1 (h1 j x) := by
      subst hz
      rfl
    have e2 (z : MilnorJoin Γ) (hz : z = a.right • m (k x)) (h : 0 < z.weight j.2) :
        z.label j.2 h = a.right * (m (k x)).label j.2 (h2 j x) := by
      subst hz
      rfl
    refine congrArg (QuotientGroup.mk (s := (⊥ : Subgroup (G ⋊[(1 : Γ →* MulAut G)] Γ)))) ?_
    exact SemidirectProduct.ext (e1 _ (hl' a x) _) (e2 _ (hm' a x) _)

section OfOrbit

variable [ContinuousSMul Γ B] [T2Space G]

/-- **The bundle over `B` induced from a bundle `D → B/Γ`** by the orbit map: the space of the pairs
`(b, d)` over the same orbit, with `G` acting on `d` and `Γ` acting on `b`. -/
def ofOrbit (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hB : IsNumerablePrincipal Γ B)
    (D : NumerablePrincipalBundle.{uG, max u v, v} G (orbitRel.Quotient Γ B)) :
    EquivariantPrincipalBundle.{uΓ, uG, max u v, v} Γ G B :=
  letI := InducedBundle.mulAction (f := (Quotient.mk (orbitRel Γ B) : B → orbitRel.Quotient Γ B))
    D.charts.proj_smul
  letI : MulAction Γ (InducedBundle D.proj (Quotient.mk (orbitRel Γ B))) :=
    { smul := fun γ z => ⟨(γ • z.1.1, z.1.2),
        (Quotient.sound (mem_orbit z.1.1 γ)).trans z.2⟩
      one_smul := fun z => Subtype.ext (Prod.ext (one_smul Γ z.1.1) rfl)
      mul_smul := fun γ δ z => Subtype.ext (Prod.ext (mul_smul γ δ z.1.1) rfl) }
  have hG : ContinuousSMul G (InducedBundle D.proj (Quotient.mk (orbitRel Γ B))) :=
    ⟨((InducedBundle.continuous_proj.comp continuous_snd).prodMk
      (continuous_fst.smul (InducedBundle.continuous_toTotal.comp continuous_snd))).subtype_mk _⟩
  have hΓ' : ContinuousSMul Γ (InducedBundle D.proj (Quotient.mk (orbitRel Γ B))) :=
    ⟨((continuous_fst.smul (InducedBundle.continuous_proj.comp continuous_snd)).prodMk
      (InducedBundle.continuous_toTotal.comp continuous_snd)).subtype_mk _⟩
  have h : IsTwistedBundle (1 : Γ →* MulAut G)
      (InducedBundle.proj : InducedBundle D.proj (Quotient.mk (orbitRel Γ B)) → B) :=
    { continuous_aut := continuous_snd
      principal := D.charts.inducedBundle continuous_quotient_mk'
      continuous_fiber := hG
      continuous_total := hΓ'
      continuous_base := inferInstance
      proj_smul := fun _ _ => rfl
      twist := fun _ _ _ => rfl }
  { Total := InducedBundle D.proj (Quotient.mk (orbitRel Γ B))
    proj := InducedBundle.proj
    isBundle := h
    numerable := by
      let := h.action
      refine h.isNumerable_iff_isFamilyNumerable.2 (IsFamilyNumerable.mono ?_
        (isFamilyNumerable_bot_of_maps D.numerable hB
          ⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩
          ⟨InducedBundle.proj, InducedBundle.continuous_proj⟩ (fun _ _ => rfl) fun _ _ => rfl))
      exact singleton_subset_iff.2 (bot_mem_graphFamily hΓ) }

/-- The orbit bundle of the induced bundle is the given bundle. -/
theorem nonempty_iso_orbitBundle_ofOrbit (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hB : IsNumerablePrincipal Γ B)
    (D : NumerablePrincipalBundle.{uG, max u v, v} G (orbitRel.Quotient Γ B)) :
    Nonempty (orbitBundle hB (ofOrbit.{uΓ, uG, u, v} hΓ hB D) ≅ D) := by
  let := InducedBundle.mulAction (f := D.proj) (hasEquivariantCharts_of_numerable hB).proj_smul
  have hπ := (hasEquivariantCharts_of_numerable hB).inducedBundle D.charts.continuous_proj
  let s : (ofOrbit.{uΓ, uG, u, v} hΓ hB D).Total ≃ₜ
      InducedBundle (Quotient.mk (orbitRel Γ B)) D.proj :=
    (Homeomorph.prodComm B D.Total).subtype fun z => eq_comm
  have hq : IsOpenQuotientMap (InducedBundle.proj ∘ s) :=
    hπ.isOpenQuotientMap.comp s.isOpenQuotientMap
  let e := orbitHomeomorphOfIsQuotientMap (G := Γ) hq.isQuotientMap (fun _ _ => rfl) fun x y h => by
    obtain ⟨γ, hγ⟩ := hπ.exists_smul_eq h
    exact ⟨γ, s.injective hγ⟩
  refine ⟨NumerablePrincipalBundle.isoOfHomeomorph e ?_ ?_⟩
  · rintro g ⟨x⟩
    rfl
  · rintro ⟨x⟩
    exact x.2.symm

/-- **Bundles over a free `Γ`-space** (tom Dieck, *Transformation Groups*, (8.22), Exercise 9 (i)).
Let `B` be a numerable principal `Γ`-space, `Γ` a compact Lie group. Then
`(E → B) ↦ (E/Γ → B/Γ)` is an equivalence between the category of numerable `(Γ, G)`-bundles over
`B` and the category of numerable principal `G`-bundles over `B/Γ`. -/
theorem isEquivalence_orbitBundleFunctor (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hB : IsNumerablePrincipal Γ B) :
    (orbitBundleFunctor.{uΓ, uG, max u v, v} (G := G) hB).IsEquivalence where
  faithful := ⟨fun {E E' f f'} hff => hom_ext fun x => by
    have h1 : (Quotient.mk _ (f.toMap x) : orbitRel.Quotient Γ E'.Total) =
        Quotient.mk _ (f'.toMap x) :=
      congrArg (fun k => NumerablePrincipalBundle.Hom.toMap k (Quotient.mk _ x)) hff
    obtain ⟨e, he⟩ := exists_orbitPullbackHomeomorph hB E'
    refine e.injective (Subtype.ext ?_)
    rw [he, he, h1, f.proj_eq, f'.proj_eq]⟩
  full := ⟨fun {E E'} k => by
    let := quotientAction E'.isBundle
    obtain ⟨e, he⟩ := exists_orbitPullbackHomeomorph hB E'
    have hk (x : E.Total) := k.proj_eq (Quotient.mk _ x)
    let f : C(E.Total, E'.Total) := ⟨fun x => e.symm ⟨(k.toMap (Quotient.mk _ x), E.proj x), hk x⟩,
      e.symm.continuous.comp (((k.toMap.continuous.comp continuous_quotient_mk').prodMk
        E.isBundle.principal.continuous_proj).subtype_mk _)⟩
    have hf (x : E.Total) :
        ((Quotient.mk _ (f x) : orbitRel.Quotient Γ E'.Total), E'.proj (f x)) =
          (k.toMap (Quotient.mk _ x), E.proj x) := by
      rw [← he]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hext {y y' : E'.Total} (h1 : (Quotient.mk _ y : orbitRel.Quotient Γ E'.Total) =
        Quotient.mk _ y') (h2 : E'.proj y = E'.proj y') : y = y' :=
      e.injective (Subtype.ext (by rw [he, he, h1, h2]))
    refine ⟨⟨f, fun g x => hext ?_ ?_, fun γ x => hext ?_ ?_, fun x => congrArg Prod.snd (hf x)⟩,
      NumerablePrincipalBundle.hom_ext ?_⟩
    · refine (congrArg Prod.fst (hf (g • x))).trans ((k.map_smul g (Quotient.mk _ x)).trans ?_)
      exact congrArg (g • ·) (congrArg Prod.fst (hf x)).symm
    · rw [E'.isBundle.principal.proj_smul]
      exact (congrArg Prod.snd (hf (g • x))).trans ((E.isBundle.principal.proj_smul g x).trans
        (congrArg Prod.snd (hf x)).symm)
    · refine (congrArg Prod.fst (hf (γ • x))).trans (Eq.trans ?_
        ((congrArg Prod.fst (hf x)).symm.trans (Quotient.sound (mem_orbit (f x) γ)).symm))
      exact congrArg k.toMap (Quotient.sound (mem_orbit x γ))
    · rw [E'.isBundle.proj_smul]
      exact (congrArg Prod.snd (hf (γ • x))).trans ((E.isBundle.proj_smul γ x).trans
        (congrArg (γ • ·) (congrArg Prod.snd (hf x)).symm))
    · rintro ⟨x⟩
      exact congrArg Prod.fst (hf x)⟩
  essSurj := ⟨fun D => ⟨ofOrbit.{uΓ, uG, u, v} hΓ hB D, nonempty_iso_orbitBundle_ofOrbit hΓ hB D⟩⟩

end OfOrbit

end EquivariantPrincipalBundle

end TopComb
