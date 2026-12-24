module

public import TopComb.Hocolim.UniversalBundle

/-!
# The Borel construction as a homotopy colimit

Let a group `G` act on a space `X` by continuous maps. The homotopy colimit of the diagram of the
action over `BG` is the Borel construction `(X × EG) / G`. The comparison map
`TopComb.borelMap : X × EG → hocolim D` takes `(x, z)`, for a point `z` of the simplex `(e₀, …, eₙ)`
of `EG`, to the point given by `z` and by `e₀ x` in the product of the image of the simplex in `BG`
with `X`. Its fibers are the orbits of the diagonal action (`TopComb.borelMap_eq_iff`), and the
induced bijection `TopComb.borelEquiv` has a continuous inverse. If `X` is locally compact, then it
is a homeomorphism (`TopComb.borelHomeomorph`); the condition ensures that the product topology on
`X × EG` is the topology glued from the products of `X` with simplices.

For a point `X` the homotopy colimit is `BG`, so that `BG` is the orbit space of `EG`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Examples 15.9 (6), 15.11 (6).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Topology Convexity TopComb.GluingData TopComb.ArrowPicture
open TopComb.TrispDiagram

open scoped Simplicial

namespace TopComb

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The morphism between two vertices of a simplex of `BG` that comes from the simplex
`(e₀, …, eₙ)` of `EG` is the action of `eⱼ eᵢ⁻¹`. -/
theorem along_quotientChain {n : ℕ} (e : Fin (n + 1) → G) {i j : Fin (n + 1)} (h : i ≤ j)
    {v w : (ofGroup G).nerve.Simplex 0}
    (hv : vertex (S := (ofGroup G).nerve) (quotientChain e) i = v)
    (hw : vertex (S := (ofGroup G).nerve) (quotientChain e) j = w) (x : X) :
    (actionTrispDiagram G X).along (n := n) (quotientChain e) h hv hw x =
      ((e j * (e i)⁻¹) • x : X) := by
  subst hv hw
  obtain rfl | h := h.eq_or_lt
  · rw [mul_inv_cancel, one_smul]
    exact ConcreteCategory.congr_hom ((actionTrispDiagram G X).along_self (n := n)
      (quotientChain e) h rfl rfl) x
  · refine (ConcreteCategory.congr_hom ((actionTrispDiagram G X).along_of_lt (n := n)
      (quotientChain e) h rfl rfl) x).trans ?_
    exact ConcreteCategory.congr_hom
      ((actionDiagram G X).edgeMap_edge (quotientChain e) h rfl rfl) x

/-- The point of the homotopy colimit given by a point of `X` and by a point of a simplex of
`EG`. -/
def borelPoint (x : X) {n : ℕ} (e : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) :
    hocolim (actionTrispDiagram G X) :=
  hocolimPoint (actionTrispDiagram G X) (n := n) (quotientChain e) t (e 0 • x : X)

theorem borelPoint_face (x : X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (e : Fin (n + 1) → G)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    borelPoint x (fun i => e (f.toOrderHom i)) t = borelPoint x e (t.map f.toOrderHom) := by
  have h := hocolimPoint_map (actionTrispDiagram G X) (faceHom f) (quotientChain e) t (e 0 • x : X)
  rw [operator_faceHom] at h
  refine Eq.trans ?_ h
  refine congrArg (hocolimPoint (actionTrispDiagram G X) (n := m)
    (quotientChain fun i => e (f.toOrderHom i)) t) ?_
  have hx : e (f.toOrderHom 0) • x = (e (f.toOrderHom 0) * (e 0)⁻¹) • e 0 • x := by
    rw [smul_smul, inv_mul_cancel_right]
  exact hx.trans (along_quotientChain (X := X) e _ _ _ (e 0 • x)).symm

/-- The comparison map for a fixed point of `X`. -/
def borelAt (x : X) : (universalGluing G).Space ⟶ hocolim (actionTrispDiagram G X) :=
  spaceDesc (fun n (e : Fin (n + 1) → G) => ⟨borelPoint x e,
    (continuous_hocolimPoint (actionTrispDiagram G X) (n := n) (quotientChain e)).comp
      (continuous_id.prodMk continuous_const)⟩)
    fun _ _ f _ e t => borelPoint_face x f e t

/-- **The comparison map** from `X × EG` to the homotopy colimit of the diagram of the action. -/
def borelMap (p : X × UniversalSpace G) : hocolim (actionTrispDiagram G X) := borelAt p.1 p.2

theorem borelMap_point (x : X) {n : ℕ} (e : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) :
    borelMap (x, point (S := universalGluing G) (n := n) e t) = borelPoint x e t :=
  spaceDesc_point _ _ _ _

/-! ### The fibers of the comparison map -/

theorem borelMap_smul (h : G) (p : X × UniversalSpace G) : borelMap (h • p) = borelMap p := by
  obtain ⟨x, z⟩ := p
  obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
  refine (congrArg (fun z => borelMap (h • x, z)) (smul_universalPoint h (n := n) e t)).trans ?_
  refine (borelMap_point _ _ _).trans (Eq.trans ?_ (borelMap_point _ _ _).symm)
  have hc : quotientChain (fun i => e i * h⁻¹) = quotientChain e :=
    quotientChain_eq_iff.mpr fun i => by group
  have hx : (e 0 * h⁻¹) • h • x = e 0 • x := by rw [smul_smul, inv_mul_cancel_right]
  change hocolimPoint (actionTrispDiagram G X) (n := n) (quotientChain fun i => e i * h⁻¹) t
    ((e 0 * h⁻¹) • h • x : X) = _
  rw [hx]
  exact congrArg (fun c : (ofGroup G).Chain n =>
    hocolimPoint (actionTrispDiagram G X) (n := n) c t (e 0 • x : X)) hc

/-- The points of `X × EG` with the same image differ by an element of `G`. -/
theorem exists_smul_eq_of_borelMap_eq {p q : X × UniversalSpace G} (h : borelMap p = borelMap q) :
    ∃ g : G, g • q = p := by
  obtain ⟨x, z⟩ := p
  obtain ⟨y, w⟩ := q
  obtain ⟨n, e, t, ht, rfl⟩ := FatRealization.exists_isInterior_point
    (X := (universalGluing G).discrete) z
  obtain ⟨m, e', s, hs, rfl⟩ := FatRealization.exists_isInterior_point
    (X := (universalGluing G).discrete) w
  have h' : borelPoint x e t = borelPoint y e' s :=
    (borelMap_point x (n := n) e t).symm.trans (h.trans (borelMap_point y (n := m) e' s))
  obtain rfl : n = m := congrArg Sigma.fst (FatRealization.point_injective_of_isInterior
    (X := (actionTrispDiagram G X).total) ht hs h')
  obtain ⟨hx, rfl⟩ := FatRealization.eq_of_point_eq
    (X := (actionTrispDiagram G X).total) ht hs h'
  have hc : quotientChain (G := G) e = quotientChain e' := congrArg Sigma.fst hx
  have hy : (e 0 • x : X) = e' 0 • y := congrArg (fun p : (actionTrispDiagram G X).total.obj
    (op ⦋n⦌ₛ) => (show X from p.2)) hx
  have key := quotientChain_eq_iff.mp hc
  refine ⟨(e 0)⁻¹ * e' 0, Prod.ext ?_ ?_⟩
  · change ((e 0)⁻¹ * e' 0) • y = x
    rw [mul_smul, ← hy, inv_smul_smul]
  · refine (smul_universalPoint _ (n := n) e' t).trans ?_
    refine congrArg (fun e : Fin (n + 1) → G => point (S := universalGluing G) (n := n) e t) ?_
    funext i
    have := key i
    calc e' i * ((e 0)⁻¹ * e' 0)⁻¹ = e' i * (e' 0)⁻¹ * e 0 := by group
      _ = e i := by rw [← this]; group

/-- **The fibers of the comparison map are the orbits of the diagonal action.** -/
theorem borelMap_eq_iff {p q : X × UniversalSpace G} :
    borelMap p = borelMap q ↔ MulAction.orbitRel G (X × UniversalSpace G) p q :=
  ⟨exists_smul_eq_of_borelMap_eq, fun ⟨g, hg⟩ => hg ▸ borelMap_smul g q⟩

theorem borelMap_surjective :
    Function.Surjective (borelMap : X × UniversalSpace G → hocolim (actionTrispDiagram G X)) := by
  intro z
  obtain ⟨n, c, t, x, rfl⟩ := exists_hocolimPoint (actionTrispDiagram G X) z
  obtain ⟨e, he, rfl⟩ := exists_quotientChain c
  refine ⟨(x, point (S := universalGluing G) (n := n) e t), (borelMap_point _ _ _).trans ?_⟩
  refine congrArg (hocolimPoint (actionTrispDiagram G X) (n := n) (quotientChain e) t) ?_
  exact (congrArg (· • (show X from x)) he).trans (one_smul G _)

/-! ### Topology -/

variable (G X) in
/-- The products of `X` with the simplices of `EG`. -/
abbrev BorelPrePoint : Type u :=
  Σ p : (Σ n : ℕ, Fin (n + 1) → G), X × StdSimplex ℝ (Fin (p.1 + 1))

/-- The map from the products of `X` with the simplices of `EG` to the products from which the
homotopy colimit is glued. -/
def borelCover (p : BorelPrePoint G X) : HocolimPrePoint (actionTrispDiagram G X) :=
  ⟨⟨p.1.1, quotientChain p.1.2⟩, p.2.2, (p.1.2 0 • p.2.1 : X)⟩

theorem isQuotientMap_borelCover :
    IsQuotientMap (borelCover : BorelPrePoint G X → HocolimPrePoint (actionTrispDiagram G X)) := by
  have hc : ∀ p : (Σ n : ℕ, Fin (n + 1) → G), IsOpenEmbedding fun q : X × StdSimplex ℝ
      (Fin (p.1 + 1)) => (borelCover ⟨p, q⟩ : HocolimPrePoint (actionTrispDiagram G X)) := by
    intro p
    let φ : X × StdSimplex ℝ (Fin (p.1 + 1)) ≃ₜ StdSimplex ℝ (Fin (p.1 + 1)) × X :=
      (Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.smul (p.2 0)))
    exact (IsOpenEmbedding.sigmaMk (σ := fun s : (Σ n : ℕ, (ofGroup G).nerve.Simplex n) =>
      StdSimplex ℝ (Fin (s.1 + 1)) × (actionTrispDiagram G X).obj (vertex s.2 0))
      (i := ⟨p.1, quotientChain p.2⟩)).comp φ.isOpenEmbedding
  refine IsOpenMap.isQuotientMap (isOpenMap_sigma.mpr fun p => (hc p).isOpenMap)
    (continuous_sigma fun p => (hc p).continuous) ?_
  rintro ⟨⟨n, c⟩, t, x⟩
  obtain ⟨e, he, rfl⟩ := exists_quotientChain c
  refine ⟨⟨⟨n, e⟩, x, t⟩, ?_⟩
  exact congrArg (fun x : X => (⟨⟨n, quotientChain e⟩, t, x⟩ :
    HocolimPrePoint (actionTrispDiagram G X))) ((congrArg (· • (show X from x)) he).trans
      (one_smul G _))

/-- The map from the products of `X` with the simplices of `EG` to `X × EG`. -/
def borelGlue (p : BorelPrePoint G X) : X × UniversalSpace G :=
  (p.2.1, point (S := universalGluing G) (n := p.1.1) p.1.2 p.2.2)

omit [Group G] [MulAction G X] [ContinuousConstSMul G X] in
theorem continuous_borelGlue : Continuous (borelGlue : BorelPrePoint G X → X × UniversalSpace G) :=
  continuous_sigma fun p => continuous_fst.prodMk
    ((continuous_point (S := universalGluing G) (n := p.1) p.2).comp continuous_snd)

theorem borelMap_borelGlue (p : BorelPrePoint G X) :
    borelMap (borelGlue p) = hocolimPoint (actionTrispDiagram G X) (borelCover p).1.2
      (borelCover p).2.1 (borelCover p).2.2 := borelMap_point _ _ _

theorem isQuotientMap_borelMap_comp :
    IsQuotientMap ((borelMap : X × UniversalSpace G → _) ∘ borelGlue) :=
  (funext borelMap_borelGlue : (borelMap : X × UniversalSpace G → _) ∘ borelGlue = _) ▸
    (isQuotientMap_hocolimPoint (actionTrispDiagram G X)).comp isQuotientMap_borelCover

/-- The space of `EG` is the quotient of the disjoint union of its simplices. -/
theorem isQuotientMap_spacePoint (S : GluingData.{u}) :
    IsQuotientMap fun p : (Σ s : (Σ n : ℕ, S.Simplex n), StdSimplex ℝ (Fin (s.1 + 1))) =>
      point p.1.2 p.2 := by
  refine isQuotientMap_iff_isClosed.mpr ⟨fun z => ?_, fun A => ?_⟩
  · obtain ⟨n, s, t, h⟩ := exists_point z
    exact ⟨⟨⟨n, s⟩, t⟩, h⟩
  · rw [space_isClosed_iff, isClosed_sigma_iff]
    exact ⟨fun h p => h p.1 p.2, fun h n s => h ⟨n, s⟩⟩

/-- For a locally compact space `X` the comparison map is continuous. -/
theorem continuous_borelMap [LocallyCompactSpace X] :
    Continuous (borelMap : X × UniversalSpace G → hocolim (actionTrispDiagram G X)) := by
  refine (isQuotientMap_spacePoint (universalGluing G)).continuous_lift_prod_right ?_
  rw [← (Homeomorph.prodComm _ _).comp_continuous_iff',
    ← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff', continuous_sigma_iff]
  intro p
  exact isQuotientMap_borelMap_comp.continuous.comp
    ((continuous_sigmaMk (σ := fun p : (Σ n : ℕ, Fin (n + 1) → G) =>
      X × StdSimplex ℝ (Fin (p.1 + 1))) (i := p)).comp continuous_swap)

variable (G X)

/-- **The Borel construction and the homotopy colimit have the same points**: the comparison map
induces a bijection from the orbits of `X × EG` to the homotopy colimit. -/
def borelEquiv : MulAction.orbitRel.Quotient G (X × UniversalSpace G) ≃
    hocolim (actionTrispDiagram G X) :=
  Equiv.ofBijective (Quotient.lift (s := MulAction.orbitRel G (X × UniversalSpace G)) borelMap
    fun _ _ h => borelMap_eq_iff.mpr h)
    ⟨by
      intro a b
      induction a, b using Quotient.inductionOn₂ with
      | h p q => exact fun h => Quotient.sound (borelMap_eq_iff.mp h),
    fun z => by
      obtain ⟨p, rfl⟩ := borelMap_surjective z
      exact ⟨Quotient.mk _ p, rfl⟩⟩

@[simp]
theorem borelEquiv_mk (p : X × UniversalSpace G) :
    borelEquiv G X (Quotient.mk (MulAction.orbitRel G (X × UniversalSpace G)) p) = borelMap p := rfl

/-- The map from the homotopy colimit to the Borel construction is continuous for every space
`X`. -/
theorem continuous_borelEquiv_symm : Continuous (borelEquiv G X).symm := by
  rw [isQuotientMap_borelMap_comp.continuous_iff]
  have h : (borelEquiv G X).symm ∘ (borelMap ∘ borelGlue) =
      fun p : BorelPrePoint G X =>
        Quotient.mk (MulAction.orbitRel G (X × UniversalSpace G)) (borelGlue p) :=
    funext fun p => (borelEquiv G X).symm_apply_eq.mpr (borelEquiv_mk G X _).symm
  rw [h]
  exact continuous_quot_mk.comp continuous_borelGlue

/-- **The homotopy colimit of the diagram of an action of `G` on a locally compact space `X` is the
Borel construction** `(X × EG) / G`. -/
def borelHomeomorph [LocallyCompactSpace X] :
    MulAction.orbitRel.Quotient G (X × UniversalSpace G) ≃ₜ hocolim (actionTrispDiagram G X) where
  toEquiv := borelEquiv G X
  continuous_toFun := Continuous.quotient_lift continuous_borelMap _
  continuous_invFun := continuous_borelEquiv_symm G X

/-! ### The projections -/

variable {G X}

/-- **The base projection** of the Borel construction is induced by the projection
`X × EG → EG`. -/
theorem baseProjection_borelMap (p : X × UniversalSpace G) :
    baseProjection (actionTrispDiagram G X) (borelMap p) =
      spaceMap (universalProjection G) p.2 := by
  obtain ⟨x, z⟩ := p
  obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
  refine (congrArg _ (borelMap_point x (n := n) e t)).trans ?_
  refine (baseProjection_hocolimPoint _ _ _ _).trans ?_
  exact (spaceMap_point (universalProjection G) (n := n) e t).symm

/-- **The fiber projection** of the Borel construction is induced by the projection
`X × EG → X`. -/
theorem fiberProjection_borelMap (p : X × UniversalSpace G) :
    colimActionHomeomorph G X (fiberProjection (actionTrispDiagram G X) (borelMap p)) =
      Quotient.mk (MulAction.orbitRel G X) p.1 := by
  obtain ⟨x, z⟩ := p
  obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
  refine (congrArg _ ((congrArg _ (borelMap_point x (n := n) e t)).trans
    (fiberProjection_hocolimPoint _ _ _ _))).trans ?_
  exact Quotient.sound (s := MulAction.orbitRel G X) ⟨e 0, rfl⟩

/-! ### The classifying space -/

variable (G)

theorem isQuotientMap_universalProjection :
    IsQuotientMap (spaceMap (universalProjection G)) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨fun z => ?_, fun A => ?_⟩
  · obtain ⟨n, c, t, rfl⟩ := exists_point z
    obtain ⟨e, -, rfl⟩ := exists_quotientChain c
    exact ⟨_, spaceMap_point (universalProjection G) (n := n) e t⟩
  · refine ⟨fun h => h.preimage (spaceMap (universalProjection G)).hom.continuous, fun h => ?_⟩
    refine space_isClosed_iff.mpr fun n c => ?_
    obtain ⟨e, -, rfl⟩ := exists_quotientChain c
    refine (congrArg IsClosed (Set.ext fun t => ?_)).mp (space_isClosed_iff.mp h n e)
    exact iff_of_eq (congrArg (· ∈ A) (spaceMap_point (universalProjection G) (n := n) e t))

instance (v : (ofGroup G).nerve.Simplex 0) :
    Unique ((actionTrispDiagram G PUnit.{u + 1}).obj v) := inferInstanceAs (Unique PUnit)

/-- The fibers of the map `EG → BG` are the orbits of `G`. -/
theorem universalProjection_eq_iff {z w : UniversalSpace G} :
    spaceMap (universalProjection G) z = spaceMap (universalProjection G) w ↔
      MulAction.orbitRel G (UniversalSpace G) z w := by
  constructor
  · intro h
    have h₁ : baseProjection (actionTrispDiagram G PUnit.{u + 1}) (borelMap (PUnit.unit, z)) =
        baseProjection _ (borelMap (PUnit.unit, w)) :=
      (baseProjection_borelMap _).trans
        (h.trans (baseProjection_borelMap (X := PUnit.{u + 1}) (PUnit.unit, w)).symm)
    have h₂ := (pointHocolimHomeomorph (actionTrispDiagram G PUnit.{u + 1})).injective h₁
    obtain ⟨g, hg⟩ := exists_smul_eq_of_borelMap_eq h₂
    exact ⟨g, congrArg Prod.snd hg⟩
  · rintro ⟨g, rfl⟩
    have h := congrArg (baseProjection (actionTrispDiagram G PUnit.{u + 1}))
      (borelMap_smul g (PUnit.unit, w))
    exact (baseProjection_borelMap (G := G) (X := PUnit.{u + 1}) _).symm.trans
      (h.trans (baseProjection_borelMap _))

/-- The points of the space of `BG` are the orbits of the space of `EG`. -/
def orbitUniversalEquiv :
    MulAction.orbitRel.Quotient G (UniversalSpace G) ≃ (ofGroup G).nerve.Space :=
  Equiv.ofBijective (Quotient.lift (s := MulAction.orbitRel G (UniversalSpace G))
    (spaceMap (universalProjection G)) fun _ _ h => (universalProjection_eq_iff G).mpr h)
    ⟨by
      intro a b
      induction a, b using Quotient.inductionOn₂ with
      | h p q => exact fun h => Quotient.sound ((universalProjection_eq_iff G).mp h),
    fun z => by
      obtain ⟨p, rfl⟩ := (isQuotientMap_universalProjection G).surjective z
      exact ⟨Quotient.mk _ p, rfl⟩⟩

theorem orbitUniversalEquiv_symm_projection (z : UniversalSpace G) :
    (orbitUniversalEquiv G).symm (spaceMap (universalProjection G) z) =
      Quotient.mk (MulAction.orbitRel G (UniversalSpace G)) z :=
  (orbitUniversalEquiv G).symm_apply_eq.mpr rfl

/-- **The space of `BG` is the orbit space of the space of `EG`.** -/
def orbitUniversalHomeomorph :
    MulAction.orbitRel.Quotient G (UniversalSpace G) ≃ₜ (ofGroup G).nerve.Space where
  toEquiv := orbitUniversalEquiv G
  continuous_toFun := Continuous.quotient_lift (spaceMap (universalProjection G)).hom.continuous _
  continuous_invFun := (isQuotientMap_universalProjection G).continuous_iff.mpr
    ((continuous_quot_mk (r := MulAction.orbitRel G (UniversalSpace G))).congr fun z =>
      (orbitUniversalEquiv_symm_projection G z).symm)

end TopComb
