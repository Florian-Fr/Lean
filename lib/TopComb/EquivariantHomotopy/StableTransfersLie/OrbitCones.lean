module

public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitTransfers
public import TopComb.EquivariantHomotopy.StablePairs.ConeRetraction
public import TopComb.EquivariantHomotopy.StableSplittingLie.ConeInjective
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedAlong

/-!
# The mapping cone of `G/U × (X, A)` as an induced space

Let `U` be a subgroup of a compact group `G` and let `(X, A)` be a pair of `G`-spaces with the
mapping cone `C(X, A) = C(A⁺ → X⁺)`. The mapping cone of the pair `G/U × (X, A)` is a model of the
induced space `G₊ ∧_U C(X, A)`; the map `C(X, A) → C(G/U × (X, A))` is `z ↦ (eU, z)`.

* `TopComb.PointedInduced.shear`: the map `G/U × X → G₊ ∧_U X`, `(g U, x) ↦ [g, g⁻¹ x]`, for a
  pointed `G`-space `X`.
* `TopComb.PointedEquivariantMap.isInduced_of_slices`: a criterion for models of the induced space
  in terms of maps `G/U × X → Z`.
* `TopComb.GTopPair.orbitConeMap U P`: the `U`-map `C(X, A) → C(G/U × (X, A))`.
* `TopComb.GTopPair.isInduced_orbitConeMap`: it is a model of the induced space.

This is used for the groups `h^U(X, A) = h(G/U × (X, A))` of T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, IV.10, p. 285.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval TauCeti

universe u

namespace TopComb

/-! ### The shear map -/

section Shear

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)
  {X Z : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Z] [MulAction G Z]
  {z₀ : Z}

namespace PointedInduced

variable (x₀) in
/-- The function `G/U × X → G₊ ∧_U X`, `(g U, x) ↦ [g, g⁻¹ x]`, for a pointed `G`-space `X`. -/
def shear (c : G ⧸ U) (x : X) : PointedInduced (H := U) x₀ :=
  Quotient.liftOn' c (fun g ↦ mk g (g⁻¹ • x)) fun g g' h ↦ by
    have h1 : g' = g * ((⟨g⁻¹ * g', QuotientGroup.leftRel_apply.1 h⟩ : U) : G) :=
      (mul_inv_cancel_left g g').symm
    change (mk g (g⁻¹ • x) : PointedInduced (H := U) x₀) = mk g' (g'⁻¹ • x)
    refine Eq.trans ?_ (congrArg (fun a ↦ (mk a (g'⁻¹ • x) : PointedInduced (H := U) x₀)) h1.symm)
    rw [mk_mul_smul]
    refine congrArg (mk g) ?_
    change _ = (g⁻¹ * g') • g'⁻¹ • x
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] in
theorem shear_mk (g : G) (x : X) : shear U x₀ (g : G ⧸ U) x = mk g (g⁻¹ • x) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] in
theorem shear_smul (g : G) (c : G ⧸ U) (x : X) :
    shear U x₀ (g • c) (g • x) = g • shear U x₀ c x := by
  induction c using QuotientGroup.induction_on with
  | H k =>
    refine (shear_mk U (g * k) (g • x)).trans (Eq.trans ?_ (smul_mk g k (k⁻¹ • x)).symm)
    rw [mul_inv_rev, mul_smul, inv_smul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] in
theorem shear_basepoint (hx₀ : ∀ g : G, g • x₀ = x₀) (c : G ⧸ U) : shear U x₀ c x₀ = base := by
  induction c using QuotientGroup.induction_on with
  | H k => rw [shear_mk, hx₀, mk_basepoint]

theorem continuous_shear [ContinuousSMul G X] :
    Continuous fun p : (G ⧸ U) × X ↦ shear U x₀ p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ U) (id : X → X)) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap .id
  refine hq.isQuotientMap.continuous_iff.2 ?_
  exact Collapse.continuous_mk.comp (TwistedProduct.continuous_mk'.comp
    (continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd)))

end PointedInduced

/-- **A criterion for models of the induced space**: let `ι_c : X → Z`, `c ∈ G/U`, be functions with
`g ι_c(x) = ι_{gc}(g x)` whose images cover `Z`, and let `r : Z → G₊ ∧_U X` be a pointed `G`-map
with `r(ι_{gU}(x)) = [g, g⁻¹ x]`. Then a pointed `U`-map `η : X → Z` with `η = ι_{eU}` is a model
of the induced space of `X`. -/
theorem PointedEquivariantMap.isInduced_of_slices [ContinuousSMul G Z]
    (hz₀ : ∀ g : G, g • z₀ = z₀) (η : PointedEquivariantMap U X Z x₀ z₀) (ι : G ⧸ U → X → Z)
    (hη : ∀ x, η.1 x = ι ((1 : G) : G ⧸ U) x) (hι : ∀ (g : G) c x, g • ι c x = ι (g • c) (g • x))
    (hs : ∀ z, ∃ c x, ι c x = z)
    (r : PointedEquivariantMap G Z (PointedInduced (H := U) x₀) z₀ PointedInduced.base)
    (hr : ∀ c x, r.1 (ι c x) = PointedInduced.shear U x₀ c x) : η.IsInduced hz₀ := by
  have h1 : ∀ (g : G) (x : X), g • η.1 x = ι (g : G ⧸ U) (g • x) := fun g x ↦ by
    rw [hη, hι]
    exact congrArg (fun c ↦ ι c (g • x)) (congrArg QuotientGroup.mk (mul_one g))
  refine ⟨r, Subtype.ext (EquivariantMap.ext fun w ↦ ?_),
    Subtype.ext (EquivariantMap.ext fun z ↦ ?_)⟩
  · obtain ⟨⟨g, x⟩, rfl⟩ := PointedInduced.exists_mk_eq w
    refine (congrArg r.1 ((PointedInduced.extend_apply hz₀ η g x).trans (h1 g x))).trans
      ((hr _ _).trans ?_)
    rw [PointedInduced.shear_mk, inv_smul_smul]
    rfl
  · obtain ⟨c, x, rfl⟩ := hs z
    induction c using QuotientGroup.induction_on with
    | H g =>
      refine (congrArg (PointedInduced.extend hz₀ η).1 (hr _ _)).trans ?_
      refine (PointedInduced.extend_apply hz₀ η g (g⁻¹ • x)).trans ((h1 _ _).trans ?_)
      rw [smul_inv_smul]
      rfl

end Shear

/-! ### The mapping cone of a pair -/

namespace GTopPair

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

omit [LocallyCompactSpace G] in
theorem continuousSMul_addBasepoint (Y : Type u) [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] : ContinuousSMul G (addBasepoint Y : PointedGSpace.{u} G) :=
  AddBasepoint.continuousSMul

/-- A locally compact group acts continuously on the mapping cone of a pair. -/
instance continuousSMul_coneSpace (P : GTopPair G) : ContinuousSMul G P.coneSpace :=
  have := continuousSMul_addBasepoint (G := G) P.sub
  have := continuousSMul_addBasepoint (G := G) P.carrier
  MappingCone.continuousSMul (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt (map P.plusIncl)

open StablePairs

section Points

variable {G : Type u} [Group G] [TopologicalSpace G] {P : GTopPair G}

variable {B : Type*} [TopologicalSpace B] [MulAction G B] {b₀ : B}

/-- **Pointed `G`-maps on the mapping cone of a pair** `(X, A)`: a map `q : X → B` and a homotopy
`p : A × [0, 1] → B` from the constant map to `q` give a map on the mapping cone. -/
def pairConeDesc (hb₀ : ∀ g : G, g • b₀ = b₀) (p : P.sub → I → B) (q : P.carrier → B)
    (hp : Continuous fun z : P.sub × I ↦ p z.1 z.2) (hq : Continuous q)
    (h0 : ∀ a, p a 0 = b₀) (h1 : ∀ a, p a 1 = q a.1)
    (hpG : ∀ (g : G) a t, p (g • a) t = g • p a t) (hqG : ∀ (g : G) x, q (g • x) = g • q x) :
    PointedEquivariantMap G P.coneSpace B P.coneSpace.pt b₀ :=
  MappingCone.desc (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt (map P.plusIncl)
    (fun a t ↦ a.elim (fun a ↦ p a t) fun _ ↦ b₀) (fun y ↦ y.elim q fun _ ↦ b₀)
    (fun a ↦ by rcases a with a | a; exacts [h0 a, rfl]) (fun _ ↦ rfl)
    (fun a ↦ by rcases a with a | a; exacts [h1 a, rfl])
    ((continuous_prod_plus (W := I) (F := fun z : I × AddBasepoint P.sub ↦
      z.2.elim (fun a ↦ p a z.1) fun _ ↦ b₀) (hp.comp continuous_swap) continuous_const).comp
        continuous_swap)
    (hq.sumElim continuous_const)
    (fun g a t ↦ by rcases a with a | a; exacts [hpG g a t, (hb₀ g).symm])
    (fun g y ↦ by rcases y with y | y; exacts [hqG g y, (hb₀ g).symm]) rfl

end Points

section Slices

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : SubgroupSpace G) (P : GTopPair G)

/-- The map `A⁺ → (G/U × A)⁺`, `a ↦ (c, a)`, for `c ∈ G/U`. -/
def plusSlice (c : G ⧸ U.toSubgroup) (a : AddBasepoint P.sub) : AddBasepoint (orbitProd U P).sub :=
  Sum.map (fun a : P.sub ↦ ⟨(c, a.1), .inr a.2⟩) id a

omit [CompactSpace G] in
theorem continuous_plusSlice (c : G ⧸ U.toSubgroup) : Continuous (plusSlice U P c) :=
  ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).sumMap continuous_id

/-- The map `C(X, A) → C(G/U × (X, A))`, `z ↦ (c, z)`, for `c ∈ G/U`. -/
def coneSlice (c : G ⧸ U.toSubgroup) : P.coneSpace → (orbitProd U P).coneSpace :=
  MappingCone.lift (addBasepoint P.sub : PointedGSpace.{0} G).smul_pt (map P.plusIncl)
    (fun a t ↦ conePoint (orbitProd U P).plusIncl (plusSlice U P c a) t)
    (fun y ↦ (map (coneIncl (orbitProd U P).plusIncl)).1 (Sum.map (fun x ↦ (c, x)) id y))
    (fun _ ↦ conePoint_zero _ _) (fun _ ↦ conePoint_pt _ _) fun a ↦
      (conePoint_one _ _).trans (congrArg (map (coneIncl (orbitProd U P).plusIncl)).1 (by
        rcases a with a | a <;> rfl))

omit [CompactSpace G] in
theorem coneSlice_conePt (c : G ⧸ U.toSubgroup) (a : P.sub) (t : I) :
    coneSlice U P c (conePt P a t) = conePt (orbitProd U P) ⟨(c, a.1), .inr a.2⟩ t := rfl

omit [CompactSpace G] in
theorem coneSlice_spacePt (c : G ⧸ U.toSubgroup) (x : P.carrier) :
    coneSlice U P c (spacePt P x) = spacePt (orbitProd U P) (c, x) := rfl

omit [CompactSpace G] in
theorem coneSlice_pt (c : G ⧸ U.toSubgroup) :
    coneSlice U P c P.coneSpace.pt = (orbitProd U P).coneSpace.pt := rfl

omit [CompactSpace G] in
theorem continuous_coneSlice (c : G ⧸ U.toSubgroup) : Continuous (coneSlice U P c) :=
  MappingCone.continuous_lift _ _ _ _ _
    ((continuous_conePoint (orbitProd U P).plusIncl).comp
      (f := fun p : AddBasepoint P.sub × I ↦ (plusSlice U P c p.1, p.2))
        (((continuous_plusSlice U P c).comp continuous_fst).prodMk continuous_snd))
    ((map (coneIncl (orbitProd U P).plusIncl)).1.continuous.comp
      ((continuous_const.prodMk continuous_id).sumMap continuous_id))

omit [CompactSpace G] in
theorem smul_coneSlice (g : G) (c : G ⧸ U.toSubgroup) (z : P.coneSpace) :
    g • coneSlice U P c z = coneSlice U P (g • c) (g • z) := by
  induction z using cone_induction with
  | h₁ a t => rfl
  | h₂ x => rfl
  | h₃ =>
    rw [P.coneSpace.smul_pt, coneSlice_pt, coneSlice_pt, (orbitProd U P).coneSpace.smul_pt]

/-- **The `U`-map `C(X, A) → C(G/U × (X, A))`**, `z ↦ (eU, z)`. -/
def orbitConeMap : PointedEquivariantMap U.toSubgroup P.coneSpace (orbitProd U P).coneSpace
    P.coneSpace.pt (orbitProd U P).coneSpace.pt :=
  ⟨⟨⟨coneSlice U P ((1 : G) : G ⧸ U.toSubgroup), continuous_coneSlice U P _⟩, fun u z ↦ by
    have h : (u : G) • ((1 : G) : G ⧸ U.toSubgroup) = ((1 : G) : G ⧸ U.toSubgroup) := by
      refine QuotientGroup.eq.2 ?_
      change ((u : G) * 1)⁻¹ * 1 ∈ U.toSubgroup
      rw [mul_one, mul_one]
      exact U.toSubgroup.inv_mem u.2
    exact ((smul_coneSlice U P (u : G) _ z).trans
      (congrArg (fun c ↦ coneSlice U P c ((u : G) • z)) h)).symm⟩, rfl⟩

omit [CompactSpace G] in
theorem orbitConeMap_apply (z : P.coneSpace) :
    (orbitConeMap U P).1 z = coneSlice U P ((1 : G) : G ⧸ U.toSubgroup) z := rfl

/-- The `G`-map `C(G/U × (X, A)) → G₊ ∧_U C(X, A)`, `(g U, z) ↦ [g, g⁻¹ z]`. -/
def orbitConeShear : PointedEquivariantMap G (orbitProd U P).coneSpace
    (PointedInduced (H := U.toSubgroup) P.coneSpace.pt) (orbitProd U P).coneSpace.pt
      PointedInduced.base :=
  pairConeDesc (P := orbitProd U P) PointedInduced.smul_base
    (fun b t ↦ PointedInduced.shear U.toSubgroup P.coneSpace.pt b.1.1
      (conePt P ⟨b.1.2, b.2.resolve_left id⟩ t))
    (fun b ↦ PointedInduced.shear U.toSubgroup P.coneSpace.pt b.1 (spacePt P b.2))
    ((PointedInduced.continuous_shear U.toSubgroup (x₀ := P.coneSpace.pt)).comp
      (f := fun p : (orbitProd U P).sub × I ↦
        (p.1.1.1, conePt P ⟨p.1.1.2, p.1.2.resolve_left id⟩ p.2))
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_conePt P).comp (((continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd))))
    ((PointedInduced.continuous_shear U.toSubgroup (x₀ := P.coneSpace.pt)).comp
      (continuous_fst.prodMk ((continuous_spacePt P).comp continuous_snd)))
    (fun _ ↦ (congrArg _ (conePt_zero P _)).trans
      (PointedInduced.shear_basepoint _ P.coneSpace.smul_pt _))
    (fun _ ↦ congrArg _ (conePt_one P _))
    (fun g b t ↦ PointedInduced.shear_smul U.toSubgroup g b.1.1
      (conePt P ⟨b.1.2, b.2.resolve_left id⟩ t))
    fun g b ↦ PointedInduced.shear_smul U.toSubgroup g b.1 (spacePt P b.2)

theorem orbitConeShear_coneSlice (c : G ⧸ U.toSubgroup) (z : P.coneSpace) :
    (orbitConeShear U P).1 (coneSlice U P c z) =
      PointedInduced.shear U.toSubgroup P.coneSpace.pt c z := by
  induction z using cone_induction with
  | h₁ a t => rfl
  | h₂ x => rfl
  | h₃ => exact (PointedInduced.shear_basepoint _ P.coneSpace.smul_pt c).symm

omit [CompactSpace G] in
/-- Each point of the mapping cone of `G/U × (X, A)` is of the form `(c, z)`. -/
theorem exists_coneSlice_eq (z : (orbitProd U P).coneSpace) : ∃ c x, coneSlice U P c x = z := by
  induction z using cone_induction with
  | h₁ a t => exact ⟨a.1.1, conePt P ⟨a.1.2, a.2.resolve_left id⟩ t, rfl⟩
  | h₂ x => exact ⟨x.1, spacePt P x.2, rfl⟩
  | h₃ => exact ⟨((1 : G) : G ⧸ U.toSubgroup), P.coneSpace.pt, rfl⟩

/-- **The mapping cone of `G/U × (X, A)` is a model of the induced space** `G₊ ∧_U C(X, A)`. -/
theorem isInduced_orbitConeMap :
    (orbitConeMap U P).IsInduced (orbitProd U P).coneSpace.smul_pt :=
  PointedEquivariantMap.isInduced_of_slices U.toSubgroup _ _ (coneSlice U P)
    (orbitConeMap_apply U P) (smul_coneSlice U P) (exists_coneSlice_eq U P) (orbitConeShear U P)
    (orbitConeShear_coneSlice U P)

/-! ### Naturality -/

variable {U P}

omit [CompactSpace G] in
/-- The map `C(X, A) → C(G/U × (X, A))` is natural in `(X, A)`. -/
theorem coneSpaceMap_orbitConeMap {Q : GTopPair G} (f : P ⟶ Q) (z : P.coneSpace) :
    (map (coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f))).1 ((orbitConeMap U P).1 z) =
      (orbitConeMap U Q).1 ((map (coneSpaceMap f)).1 z) := by
  induction z using cone_induction with
  | h₁ a t => rfl
  | h₂ x => rfl
  | h₃ => rfl

omit [CompactSpace G] in
/-- The maps `C(X, A) → C(G/U × (X, A))` are compatible with `G/K → G/U` for `K ⊆ U`. -/
theorem coneSpaceMap_orbitProdMap_orbitConeMap {K : SubgroupSpace G}
    (hKU : K.toSubgroup ≤ U.toSubgroup) (z : P.coneSpace) :
    (map (coneSpaceMap (orbitProdMap hKU P))).1 ((orbitConeMap K P).1 z) =
      (orbitConeMap U P).1 z := by
  induction z using cone_induction with
  | h₁ a t => rfl
  | h₂ x => rfl
  | h₃ => rfl

omit [CompactSpace G] in
/-- The maps `C(X, A) → C(G/U × (X, A))` are compatible with the maps of a morphism of pairs. -/
theorem res_coneSpaceMap_comp_orbitConeMap (U : SubgroupSpace G)
    {P Q : GTopPair G} (f : P ⟶ Q) :
    ((map (coneSpaceMap (prodMap (𝟙 (ofSpace (G ⧸ U.toSubgroup))) f))).res U.toSubgroup).comp
        (orbitConeMap U P) =
      (orbitConeMap U Q).comp ((map (coneSpaceMap f)).res U.toSubgroup) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ coneSpaceMap_orbitConeMap f z)

end Slices

end GTopPair

end TopComb
