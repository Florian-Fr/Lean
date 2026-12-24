module

public import TopComb.TransformationGroups.VectorBundle.Equivariant
public import TopComb.TransformationGroups.StructureBundle
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivariant vector bundles over free `G`-spaces

Let `p : X → B` be a principal `G`-bundle, that is, `X` is a free `G`-space and `p` has equivariant
charts `G × U ≅ p⁻¹(U)` (`TopComb.HasEquivariantCharts`); for instance, `B` is the orbit space of a
locally trivial free `G`-space. The orbit space `E/G` of a `G`-vector bundle `E` over `X` is a
vector bundle over `B` (`EquivariantVectorBundle.orbitBundle`, `orbitBundleHomeomorph`), `E` is the
pull-back of `E/G` (`EquivariantVectorBundle.isoPullbackOrbitBundle`), and `E ↦ E/G` is an
equivalence from the category of `G`-vector bundles over `X` to the category of vector bundles
over `B` (`EquivariantVectorBundle.isEquivalence_orbitFunctor`). This is T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Proposition I.(9.4).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction

namespace TopComb

universe u u' v w t

open LinearBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {B : Type u'} [TopologicalSpace B]

/-! ### Pull-backs along invariant maps -/

namespace TopVectorBundle

section InvariantPullback

variable [ContinuousSMul G X] (p : C(X, B)) (hp : ∀ (g : G) x, p (g • x) = p x)

/-- The pull-back `p*D` of a vector bundle `D` over `B` along a `G`-invariant map `p : X → B`, as a
`G`-vector bundle over `X`: `g (x, d) = (g x, d)`. -/
def invariantPullback (D : TopVectorBundle.{u', v, w} 𝕜 B) :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G X where
  toTopVectorBundle := D.pullback p
  mulAction :=
    { smul := fun g e => D.toPullback p (g • e.proj) (D.pullbackMap p e) (hp g e.proj).symm
      one_smul := fun e => pullback_total_ext (one_smul G e.proj) (D.pullbackMap_toPullback p _ _ _)
      mul_smul := fun g h e => pullback_total_ext (mul_smul g h e.proj)
        ((D.pullbackMap_toPullback p _ _ _).trans
          ((D.pullbackMap_toPullback p _ _ (hp g _).symm).trans
            (D.pullbackMap_toPullback p _ _ (hp h _).symm)).symm) }
  continuousSMul := by
    refine @ContinuousSMul.mk _ _ (_) _ _ (continuous_pullback_iff.2 ⟨?_, ?_⟩)
    · exact continuous_fst.smul ((D.pullback p).continuous_proj.comp continuous_snd)
    · exact ((D.continuous_pullbackMap p).comp continuous_snd).congr fun q =>
        (D.pullbackMap_toPullback p _ _ _).symm
  linearAt_smul g x := by
    refine linearAt_pullback (fun _ => rfl) ?_
    rw [hp]
    exact (D.linearEquivAt_pullbackMap p x).linearAt.congr fun v => D.pullbackMap_toPullback p _ _ _

/-- The map `p*D → D`. -/
def invariantPullbackMap (D : TopVectorBundle.{u', v, w} 𝕜 B)
    (e : (D.invariantPullback p hp).Total) : D.Total :=
  D.pullbackMap p e

variable (D : TopVectorBundle.{u', v, w} 𝕜 B)

theorem invariantPullbackMap_smul (g : G) (e : (D.invariantPullback p hp).Total) :
    D.invariantPullbackMap p hp (g • e) = D.invariantPullbackMap p hp e :=
  D.pullbackMap_toPullback p _ _ _

theorem continuous_invariantPullbackMap : Continuous (D.invariantPullbackMap p hp) :=
  D.continuous_pullbackMap p

@[simp]
theorem proj_invariantPullbackMap (e : (D.invariantPullback p hp).Total) :
    (D.invariantPullbackMap p hp e).proj = p e.proj :=
  rfl

theorem linearEquivAt_invariantPullbackMap (x : X) :
    LinearEquivAt 𝕜 (D.invariantPullbackMap p hp) x (p x) :=
  D.linearEquivAt_pullbackMap p x

variable {p hp D} in
theorem invariantPullback_ext {e e' : (D.invariantPullback p hp).Total} (h : e.proj = e'.proj)
    (h' : D.invariantPullbackMap p hp e = D.invariantPullbackMap p hp e') : e = e' :=
  pullback_total_ext h h'

variable (𝕜) in
/-- The functor `D ↦ p*D` from vector bundles over `B` to `G`-vector bundles over `X`. -/
def invariantPullbackFunctor :
    TopVectorBundle.{u', v, w} 𝕜 B ⥤ EquivariantVectorBundle.{u, v, w, t} 𝕜 G X where
  obj D := D.invariantPullback p hp
  map {D D'} f :=
    { toHom := Hom.pullback p f
      total_smul := fun g e => invariantPullback_ext (p := p) (hp := hp) (D := D') rfl (by
        rw [invariantPullbackMap_smul]
        exact congrArg (Hom.total f) (D.invariantPullbackMap_smul p hp g e)) }

theorem invariantPullbackMap_total {D D' : TopVectorBundle.{u', v, w} 𝕜 B} (f : D ⟶ D')
    (e : (D.invariantPullback p hp).Total) :
    D'.invariantPullbackMap p hp (EquivariantVectorBundle.total
      ((invariantPullbackFunctor 𝕜 p hp).map f) e) =
        Hom.total f (D.invariantPullbackMap p hp e) :=
  rfl

variable {p} in
/-- An invariant bundle map `T : E → D` over `p` which is an isomorphism on each fibre exhibits `E`
as `p*D`. -/
def isoInvariantPullback {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (T : E.Total → D.Total) (hT : Continuous T) (h : ∀ x, LinearEquivAt 𝕜 T x (p x))
    (hG : ∀ (g : G) (e : E.Total), T (g • e) = T e) : E ≅ D.invariantPullback p hp :=
  EquivariantVectorBundle.isoMk
    (fun e => D.toPullback p e.proj (T e) (h e.proj).linearAt.proj)
    (continuous_pullback_iff.2 ⟨E.continuous_proj, by simpa using hT⟩)
    (fun x => linearEquivAt_pullback (fun _ => rfl)
      ((h x).congr fun _ => D.pullbackMap_toPullback p _ _ _))
    fun g e => invariantPullback_ext (E.proj_smul g e)
      ((D.pullbackMap_toPullback p _ _ _).trans ((hG g e).trans
        ((D.invariantPullbackMap_smul p hp g _).trans (D.pullbackMap_toPullback p _ _ _)).symm))

theorem invariantPullbackMap_isoInvariantPullback {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (T : E.Total → D.Total) (hT : Continuous T) (h : ∀ x, LinearEquivAt 𝕜 T x (p x))
    (hG : ∀ (g : G) (e : E.Total), T (g • e) = T e) (e : E.Total) :
    D.invariantPullbackMap p hp (EquivariantVectorBundle.total
      (isoInvariantPullback hp D T hT h hG).hom e) = T e := by
  refine (congrArg (D.invariantPullbackMap p hp)
    (EquivariantVectorBundle.total_isoMk_hom _ _ _ _ e)).trans ?_
  exact D.pullbackMap_toPullback p _ _ _

end InvariantPullback

end TopVectorBundle

namespace EquivariantVectorBundle

/-! ### The bundle `E/G` -/

variable {p : X → B} (h : HasEquivariantCharts G p)

section OrbitBundle

/-- A chosen point of `X` over `b`. -/
def basePoint (b : B) : X :=
  surjInv h.surjective b

theorem proj_basePoint (b : B) : p (basePoint h b) = b :=
  surjInv_eq h.surjective b

/-- The element of `G` which moves `x` to the chosen point of its orbit. -/
def moveToBase (x : X) : G :=
  (h.exists_smul_eq (proj_basePoint h (p x)).symm).choose

theorem moveToBase_smul (x : X) : moveToBase h x • x = basePoint h (p x) :=
  (h.exists_smul_eq (proj_basePoint h (p x)).symm).choose_spec

variable (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The fibre of `E/G` over `b`: the fibre of `E` over the chosen point of `p⁻¹(b)`. -/
abbrev OrbitFiber (b : B) : Type v :=
  E.Fiber (basePoint h b)

/-- The map `E → E/G`. -/
def orbitMk (e : E.Total) : LinearBundle.Total (E.OrbitFiber h) :=
  E.toTopVectorBundle.pullbackMk (basePoint h) (p e.proj) (moveToBase h e.proj • e)
    (by rw [proj_smul, moveToBase_smul])

/-- The map from the family of the `OrbitFiber h b` to `E`. -/
def orbitLift (d : LinearBundle.Total (E.OrbitFiber h)) : E.Total :=
  E.toTopVectorBundle.pullbackLift (basePoint h) d

omit [CompleteSpace 𝕜] in
theorem proj_orbitMk (e : E.Total) : (E.orbitMk h e).proj = p e.proj :=
  rfl

omit [CompleteSpace 𝕜] in
theorem proj_orbitLift (d : LinearBundle.Total (E.OrbitFiber h)) :
    (E.orbitLift h d).proj = basePoint h d.proj :=
  rfl

omit [CompleteSpace 𝕜] in
theorem orbitLift_orbitMk (e : E.Total) :
    E.orbitLift h (E.orbitMk h e) = moveToBase h e.proj • e :=
  E.pullbackLift_pullbackMk _ _ _ _

variable {h E} in
omit [CompleteSpace 𝕜] in
theorem orbit_ext {d d' : LinearBundle.Total (E.OrbitFiber h)}
    (hd : E.orbitLift h d = E.orbitLift h d') : d = d' :=
  TopVectorBundle.pullback_ext (by
    have := congrArg (fun e : E.Total => p e.proj) hd
    simpa only [proj_orbitLift, proj_basePoint] using this) hd

include h in
omit [CompleteSpace 𝕜] in
/-- The points of a free `G`-space over `x` in one orbit of `E` are equal. -/
theorem eq_of_smul_eq {e e' : E.Total} {g : G} (hg : g • e = e') (hp : e.proj = e'.proj) :
    e = e' := by
  have h1 : g • e.proj = e.proj := by rw [← proj_smul, hg, hp]
  rw [h.eq_one_of_smul_eq h1, one_smul] at hg
  exact hg

omit [CompleteSpace 𝕜] in
theorem orbitMk_smul (g : G) (e : E.Total) : E.orbitMk h (g • e) = E.orbitMk h e := by
  refine orbit_ext ?_
  rw [orbitLift_orbitMk, orbitLift_orbitMk]
  refine E.eq_of_smul_eq h (g := moveToBase h e.proj * g⁻¹ * (moveToBase h (g • e).proj)⁻¹) ?_ ?_
  · simp [mul_smul]
  · simp only [proj_smul, moveToBase_smul, h.proj_smul]

omit [CompleteSpace 𝕜] in
theorem orbitMk_eq_iff {e e' : E.Total} : E.orbitMk h e = E.orbitMk h e' ↔ ∃ g : G, g • e = e' := by
  constructor
  · intro he
    have := congrArg (E.orbitLift h) he
    rw [orbitLift_orbitMk, orbitLift_orbitMk] at this
    exact ⟨(moveToBase h e'.proj)⁻¹ * moveToBase h e.proj, by rw [mul_smul, this, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact (E.orbitMk_smul h g e).symm

omit [CompleteSpace 𝕜] in
/-- The value of `E → E/G` at a point over a chosen point. -/
theorem orbitMk_orbitLift (d : LinearBundle.Total (E.OrbitFiber h)) :
    E.orbitMk h (E.orbitLift h d) = d := by
  refine orbit_ext ?_
  rw [orbitLift_orbitMk]
  refine (E.eq_of_smul_eq h (g := (moveToBase h (E.orbitLift h d).proj)) rfl ?_).symm
  rw [proj_smul, moveToBase_smul, proj_orbitLift, proj_basePoint h]

omit [CompleteSpace 𝕜] in
/-- The map `E → E/G` is a linear isomorphism on each fibre. -/
theorem linearEquivAt_orbitMk (x : X) : LinearEquivAt 𝕜 (E.orbitMk h) x (p x) := by
  obtain ⟨L, hL⟩ := E.linearEquivAt_smul_of_eq (moveToBase_smul h x)
  exact ⟨L, fun v => orbit_ext ((E.orbitLift_orbitMk h _).trans (hL v))⟩

/-- The quotient topology of `E` on the total space of `E/G`. -/
abbrev orbitTopology : TopologicalSpace (LinearBundle.Total (E.OrbitFiber h)) :=
  .coinduced (E.orbitMk h) inferInstance

omit [CompleteSpace 𝕜] in
theorem isQuotientMap_orbitMk :
    letI := E.orbitTopology h
    IsQuotientMap (E.orbitMk h) :=
  letI := E.orbitTopology h
  ⟨⟨rfl⟩, fun d => ⟨_, E.orbitMk_orbitLift h d⟩⟩

variable [IsTopologicalGroup G]

theorem orbit_trivialization (b : B) :
    letI := E.orbitTopology h
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit (E.OrbitFiber h))), b ∈ e.baseSet ∧
      ∀ c ∈ e.baseSet, IsLinearMap 𝕜 fun v : E.OrbitFiber h c => (e ⟨c, v⟩).2 := by
  classical
  let _ := E.orbitTopology h
  have hq : IsQuotientMap (E.orbitMk h) := E.isQuotientMap_orbitMk h
  have hπ : Continuous (π Unit (E.OrbitFiber h)) :=
    hq.continuous_iff.2 (h.continuous_proj.comp E.continuous_proj)
  obtain ⟨φ, hφ, hb⟩ := h.exists_chart b
  -- the local section `b ↦ φ(1, b)` and the coordinate `φ(k, b) ↦ k`
  let σ : B → X := fun c => if hc : c ∈ φ.base then φ (1, ⟨c, hc⟩) else basePoint h c
  have hσ : ContinuousOn σ φ.base := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (φ.continuous_apply.comp ((continuous_const (y := (1 : G))).prodMk
      continuous_id)).congr fun c => by simp [σ]
  let κ : X → G := fun x => if hx : p x ∈ φ.base then (φ.inv x hx).1 else 1
  have hκσ : ∀ x, p x ∈ φ.base → κ x • σ (p x) = x := fun x hx => by
    simp only [κ, σ, hx, dite_true]
    rw [← hφ, mul_one]
    conv_rhs => rw [← φ.apply_inv x hx]
    congr 1
    exact Prod.ext rfl (Subtype.ext (φ.coe_inv_snd x hx).symm)
  have hκc : ContinuousOn κ (p ⁻¹' φ.base) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_fst.comp φ.continuous_inv).congr fun x => ?_
    have hx : p (x : X) ∈ φ.base := x.2
    simp [κ, hx]
  -- the lift `[e] ↦ κ(p e)⁻¹ e` over the local section
  let T : LinearBundle.Total (E.OrbitFiber h) → E.Total := fun d =>
    (κ (E.orbitLift h d).proj)⁻¹ • E.orbitLift h d
  have hκp : ∀ x, p x ∈ φ.base → (κ x)⁻¹ • x = σ (p x) := fun x hx => by
    rw [inv_smul_eq_iff, hκσ x hx]
  have hTq : ∀ e : E.Total, p e.proj ∈ φ.base →
      T (E.orbitMk h e) = (κ e.proj)⁻¹ • e := fun e he => by
    change (κ (E.orbitLift h (E.orbitMk h e)).proj)⁻¹ • E.orbitLift h (E.orbitMk h e) = _
    rw [orbitLift_orbitMk, proj_smul]
    refine E.eq_of_smul_eq h (g := (κ e.proj)⁻¹ * (moveToBase h e.proj)⁻¹ *
      κ (moveToBase h e.proj • e.proj)) ?_ ?_
    · simp [mul_smul]
    · rw [proj_smul, proj_smul, proj_smul, hκp _ he, hκp _ (by rwa [h.proj_smul]), h.proj_smul]
  refine TopVectorBundle.exists_trivialization_of_model hπ E.toTopVectorBundle φ.isOpen_base
    hσ (T := T) ?_ (S := fun q => E.orbitMk h q.2) ?_ (fun c hc => ?_) hb
  · rw [hq.continuousOn_isOpen_iff (φ.isOpen_base.preimage hπ)]
    refine ContinuousOn.congr ?_ fun e he => hTq e he
    have h1 : ContinuousOn (fun e : E.Total => κ e.proj) {e | p e.proj ∈ φ.base} :=
      hκc.comp E.continuous_proj.continuousOn fun e he => he
    exact h1.inv.smul continuousOn_id
  · exact (hq.continuous.comp continuous_snd).continuousOn
  · have h1 : p (basePoint h c) ∈ φ.base := by rwa [proj_basePoint h]
    have h2 : p (σ c) = c := by
      simp only [σ, hc, dite_true]
      exact φ.proj_apply _
    obtain ⟨L, hL⟩ := E.linearEquivAt_smul_of_eq (g := (κ (basePoint h c))⁻¹)
      (x := basePoint h c) (y := σ c) (by rw [hκp _ h1, proj_basePoint h])
    refine ⟨L, hL, fun w => ?_⟩
    have h3 := hL (L.symm w)
    rw [L.apply_symm_apply] at h3
    change E.orbitMk h ⟨σ c, w⟩ = _
    rw [← h3]
    refine (E.orbitMk_smul h _ _).trans ?_
    exact E.orbitMk_orbitLift h ⟨c, L.symm w⟩

/-- **The orbit bundle** `E/G → B` of a `G`-vector bundle `E` over a principal `G`-bundle
`p : X → B` (tom Dieck, *Transformation Groups*, p. 68). -/
def orbitBundle : TopVectorBundle.{u', v, w} 𝕜 B where
  Fiber := E.OrbitFiber h
  topologicalSpace := E.orbitTopology h
  exists_trivialization := E.orbit_trivialization h

/-- The quotient map `E → E/G`. -/
def toOrbitBundle (e : E.Total) : (E.orbitBundle h).Total :=
  E.orbitMk h e

theorem isQuotientMap_toOrbitBundle : IsQuotientMap (E.toOrbitBundle h) :=
  E.isQuotientMap_orbitMk h

@[simp]
theorem proj_toOrbitBundle (e : E.Total) : (E.toOrbitBundle h e).proj = p e.proj :=
  rfl

@[simp]
theorem toOrbitBundle_smul (g : G) (e : E.Total) :
    E.toOrbitBundle h (g • e) = E.toOrbitBundle h e :=
  E.orbitMk_smul h g e

theorem toOrbitBundle_eq_iff {e e' : E.Total} :
    E.toOrbitBundle h e = E.toOrbitBundle h e' ↔ ∃ g : G, g • e = e' :=
  E.orbitMk_eq_iff h

/-- The quotient map `E → E/G` is a linear isomorphism on each fibre. -/
theorem linearEquivAt_toOrbitBundle (x : X) : LinearEquivAt 𝕜 (E.toOrbitBundle h) x (p x) :=
  E.linearEquivAt_orbitMk h x

/-- The total space of `E/G` is the orbit space of the total space of `E`. -/
def orbitBundleHomeomorph : orbitRel.Quotient G E.Total ≃ₜ (E.orbitBundle h).Total :=
  orbitHomeomorphOfIsQuotientMap (E.isQuotientMap_toOrbitBundle h) (E.toOrbitBundle_smul h)
    fun _ _ he => (E.toOrbitBundle_eq_iff h).1 he

theorem orbitBundleHomeomorph_mk (e : E.Total) :
    E.orbitBundleHomeomorph h (Quotient.mk _ e) = E.toOrbitBundle h e :=
  rfl

end OrbitBundle

/-! ### The equivalence -/

section OrbitFunctor

variable [IsTopologicalGroup G] {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

theorem eq_of_toOrbitBundle_eq {e e' : E.Total} (hq : E.toOrbitBundle h e = E.toOrbitBundle h e')
    (hp : e.proj = e'.proj) : e = e' :=
  let ⟨_, hg⟩ := (E.toOrbitBundle_eq_iff h).1 hq
  E.eq_of_smul_eq h hg hp

/-- The map `E/G → F/G` of total spaces defined by a morphism `E → F`. -/
def orbitTotal (a : E ⟶ F) (d : (E.orbitBundle h).Total) : (F.orbitBundle h).Total :=
  F.toOrbitBundle h (total a (E.orbitLift h d))

theorem orbitTotal_mk (a : E ⟶ F) (e : E.Total) :
    orbitTotal h a (E.toOrbitBundle h e) = F.toOrbitBundle h (total a e) := by
  change F.toOrbitBundle h (total a (E.orbitLift h (E.orbitMk h e))) = _
  rw [orbitLift_orbitMk, total_smul, toOrbitBundle_smul]

theorem continuous_orbitTotal (a : E ⟶ F) : Continuous (orbitTotal h a) :=
  (E.isQuotientMap_toOrbitBundle h).continuous_iff.2
    (((F.isQuotientMap_toOrbitBundle h).continuous.comp (continuous_total a)).congr fun e =>
      (orbitTotal_mk h a e).symm)

theorem linearAt_orbitTotal (a : E ⟶ F) (b : B) : LinearAt 𝕜 (orbitTotal h a) b b := by
  have h1 := (F.linearEquivAt_toOrbitBundle h (basePoint h b)).linearAt.comp
    (linearAt_total a (basePoint h b))
  rw [proj_basePoint h b] at h1
  exact h1

variable (𝕜) in
/-- **The orbit functor** `E ↦ E/G` from `G`-vector bundles over `X` to vector bundles over `B`, for
a principal `G`-bundle `p : X → B`. -/
def orbitFunctor :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G X ⥤ TopVectorBundle.{u', v, w} 𝕜 B where
  obj E := E.orbitBundle h
  map a := .ofLinearAt (orbitTotal h a) (continuous_orbitTotal h a) (linearAt_orbitTotal h a)
  map_id E := by
    ext1 d
    obtain ⟨e, rfl⟩ := (E.isQuotientMap_toOrbitBundle h).surjective d
    exact (TopVectorBundle.Hom.total_ofLinearAt ..).trans (orbitTotal_mk h (𝟙 E) e)
  map_comp {E F D} a b := by
    ext1 d
    obtain ⟨e, rfl⟩ := (E.isQuotientMap_toOrbitBundle h).surjective d
    rw [TopVectorBundle.total_comp]
    refine (TopVectorBundle.Hom.total_ofLinearAt ..).trans ((orbitTotal_mk h (a ≫ b) e).trans ?_)
    refine Eq.trans ?_ (congrArg _ (TopVectorBundle.Hom.total_ofLinearAt ..).symm)
    rw [orbitTotal_mk]
    refine Eq.trans ?_ (TopVectorBundle.Hom.total_ofLinearAt ..).symm
    rw [orbitTotal_mk, total_comp]

theorem orbitFunctor_map_toOrbitBundle (a : E ⟶ F) (e : E.Total) :
    TopVectorBundle.Hom.total ((orbitFunctor 𝕜 h).map a) (E.toOrbitBundle h e) =
      F.toOrbitBundle h (total a e) :=
  (TopVectorBundle.Hom.total_ofLinearAt (orbitTotal h a) (continuous_orbitTotal h a)
    (linearAt_orbitTotal h a) (E.toOrbitBundle h e)).trans (orbitTotal_mk h a e)

variable [ContinuousSMul G X]

variable (E) in
/-- `E` is induced from `E/G` along `p` (tom Dieck, *Transformation Groups*, p. 68). -/
def isoPullbackOrbitBundle :
    E ≅ (E.orbitBundle h).invariantPullback ⟨p, h.continuous_proj⟩ h.proj_smul :=
  TopVectorBundle.isoInvariantPullback (p := ⟨p, h.continuous_proj⟩) h.proj_smul
    (E.orbitBundle h) (E.toOrbitBundle h) (E.isQuotientMap_toOrbitBundle h).continuous
    (E.linearEquivAt_toOrbitBundle h) (E.toOrbitBundle_smul h)

theorem invariantPullbackMap_isoPullbackOrbitBundle (e : E.Total) :
    (E.orbitBundle h).invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul
      (total (E.isoPullbackOrbitBundle h).hom e) = E.toOrbitBundle h e :=
  TopVectorBundle.invariantPullbackMap_isoInvariantPullback ..

/-- `(p*D)/G ≅ D` for a vector bundle `D` over `B`. -/
def orbitInvariantPullbackIso (D : TopVectorBundle.{u', v, w} 𝕜 B) :
    (D.invariantPullback (G := G) ⟨p, h.continuous_proj⟩ h.proj_smul).orbitBundle h ≅ D :=
  TopVectorBundle.isoMk
    (fun d => D.invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul (orbitLift h _ d))
    ((isQuotientMap_toOrbitBundle h _).continuous_iff.2
      ((D.continuous_invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul).congr fun e => by
        change _ = D.invariantPullbackMap _ _ (orbitLift h _ (orbitMk h _ e))
        rw [orbitLift_orbitMk, TopVectorBundle.invariantPullbackMap_smul]))
    fun b => by
      have h1 := D.linearEquivAt_invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul
        (basePoint h b)
      change LinearEquivAt 𝕜 _ _ (p (basePoint h b)) at h1
      rw [proj_basePoint h b] at h1
      exact h1

omit [ContinuousSMul G X] in
theorem faithful_orbitFunctor : (orbitFunctor.{u, u', v, w, t} 𝕜 h).Faithful where
  map_injective {E F a b} hab := by
    ext1 e
    refine eq_of_toOrbitBundle_eq h ?_ rfl
    rw [← orbitFunctor_map_toOrbitBundle, hab, orbitFunctor_map_toOrbitBundle]

theorem full_orbitFunctor : (orbitFunctor.{u, u', v, w, t} 𝕜 h).Full where
  map_surjective {E F} ψ := by
    let pc : C(X, B) := ⟨p, h.continuous_proj⟩
    let ψ' : (E.orbitBundle h).invariantPullback pc h.proj_smul ⟶
      (F.orbitBundle h).invariantPullback pc h.proj_smul :=
        (TopVectorBundle.invariantPullbackFunctor 𝕜 pc h.proj_smul).map ψ
    let a : E ⟶ F := (E.isoPullbackOrbitBundle h).hom ≫ ψ' ≫ (F.isoPullbackOrbitBundle h).inv
    refine ⟨a, ?_⟩
    ext1 d
    obtain ⟨e, rfl⟩ := (E.isQuotientMap_toOrbitBundle h).surjective d
    rw [orbitFunctor_map_toOrbitBundle, ← invariantPullbackMap_isoPullbackOrbitBundle]
    simp only [a, total_comp, total_hom_inv]
    refine (TopVectorBundle.invariantPullbackMap_total pc h.proj_smul ψ _).trans ?_
    exact congrArg _ (E.invariantPullbackMap_isoPullbackOrbitBundle h e)

/-- **Equivariant vector bundles over free `G`-spaces** (tom Dieck, *Transformation Groups*,
Proposition I.(9.4)): for a principal `G`-bundle `p : X → B`, the functor `E ↦ E/G` is an
equivalence from the category of `G`-vector bundles over `X` to the category of vector bundles
over `B`. -/
theorem isEquivalence_orbitFunctor : (orbitFunctor.{u, u', v, w, t} 𝕜 h).IsEquivalence where
  faithful := faithful_orbitFunctor h
  full := full_orbitFunctor h
  essSurj := ⟨fun D => ⟨_, ⟨orbitInvariantPullbackIso h D⟩⟩⟩

end OrbitFunctor

end EquivariantVectorBundle

end TopComb
