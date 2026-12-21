module

public import TopComb.TransformationGroups.Homogeneous
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Group

/-!
# Orbit categories

The categories of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.10
(pp. 72–74), for a topological group `G` and a `G`-space `X`. Objects are indexed by closed
subgroups `H` of `G`; the `G`-map `G/H → G/K`, `u H ↦ u g⁻¹ K`, for `g H g⁻¹ ⊆ K`, is
`homogeneousMap H K g` (the book's `σ(g⁻¹)`).

* `OrbitCat G`: the orbit category `Or(G)` of the homogeneous spaces `G/H` and their `G`-maps;
  `OrbitCat.nonempty_iso_iff`: `G/H ≅ G/K` exactly when `H` and `K` are conjugate;
  `OrbitCat.restrict 𝔉`: the full subcategory `Or(G, 𝔉)`.
* `OrbitOver G X`: the orbit category `Or(G, X)` over `X`, objects the `G`-maps `x : G/H → X`;
  `fixedPointEquiv`: `G`-maps `G/H → X` are the points of `X^H`; `OrbitOver.isIso_iff`: a morphism
  is an isomorphism exactly when the underlying map of homogeneous spaces is one;
  `OrbitOver.comp_homogeneousMap_eq_iff`: `x ∘ σ(n⁻¹) = x` exactly when `n x(eH) = x(eH)`.
* `OrbitComponent G X`: the component category `π₀(G, X)`, objects `G`-homotopy classes
  `[x] : G/H → X`; `homotopyClassesEquiv`: these are the path components of `X^H`.
* `Transport G X`: the transport category `Tr(G, X)`, morphisms `g` with `g H g⁻¹ ⊆ K` and
  `y σ(g⁻¹) = x`, composed by multiplication; the functor `Transport.toOrbitOver`;
  `Transport.isIso_iff`: the automorphisms of `x` are the `g ∈ N H` with `g x(eH) = x(eH)`.
* `ComponentTransport G X`: the category `Tr₀(G, X)` and the functor to `π₀(G, X)`;
  `ComponentTransport.exists_hom_iff`: `y σ(g⁻¹) ≃ x` exactly when `g⁻¹ y(eK)` and `x(eH)` lie in
  one path component of `X^H`.
* `ComponentQuotient G X`: the category `Q₀(G, X)`, morphisms the homomorphisms `h ↦ g h g⁻¹` for
  morphisms `g` of `Tr₀(G, X)`; `conj_eq_conj_iff`: `g₁` and `g₂` induce the same homomorphism on
  `H` exactly when `g₂⁻¹ g₁` centralizes `H`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction

namespace TopComb

variable (G : Type*) [Group G] [TopologicalSpace G]

/-! ### Homogeneous maps -/

section Homogeneous

variable {G} [IsTopologicalGroup G] {H K L : Subgroup G}

theorem homogeneousMap_one (h₁ : ∀ h ∈ H, 1 * h * 1⁻¹ ∈ H) :
    homogeneousMap H H 1 h₁ = EquivariantMap.id G (G ⧸ H) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g => simp

theorem homogeneousMap_mul {a b : G} (ha : ∀ k ∈ K, a * k * a⁻¹ ∈ L)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ K) (hab : ∀ h ∈ H, a * b * h * (a * b)⁻¹ ∈ L) :
    homogeneousMap H L (a * b) hab = (homogeneousMap K L a ha).comp (homogeneousMap H K b hb) := by
  ext q
  exact (homogeneousMap_homogeneousMap ha hb q).symm

theorem homogeneousMap_one_apply (h₁ : ∀ h ∈ H, 1 * h * 1⁻¹ ∈ H) (q : G ⧸ H) :
    homogeneousMap H H 1 h₁ q = q := by
  rw [homogeneousMap_one]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem one_conj_mem (h : G) (hh : h ∈ H) : 1 * h * 1⁻¹ ∈ H := by
  simpa using hh

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mul_conj_mem {a b : G} (ha : ∀ k ∈ K, a * k * a⁻¹ ∈ L)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ K) (h : G) (hh : h ∈ H) : a * b * h * (a * b)⁻¹ ∈ L := by
  simpa [mul_assoc] using ha _ (hb h hh)

end Homogeneous

/-! ### The orbit category `Or(G)` -/

/-- An object `G/H` of the orbit category `Or(G)`: a closed subgroup `H` of `G` (tom Dieck,
*Transformation Groups*, (10.1)). -/
@[ext]
structure OrbitCat where
  /-- The subgroup `H` of the homogeneous space `G/H`. -/
  sub : Subgroup G
  isClosed_sub : IsClosed (sub : Set G)

namespace OrbitCat

variable {G}

/-- **The orbit category `Or(G)`** (tom Dieck, *Transformation Groups*, (10.1)): the homogeneous
spaces `G/H` and the `G`-maps between them. -/
instance : Category (OrbitCat G) where
  Hom H K := EquivariantMap G (G ⧸ H.sub) (G ⧸ K.sub)
  id _ := EquivariantMap.id G _
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A `G`-map as a morphism of `Or(G)`. -/
def ofMap {H K : OrbitCat G} (f : EquivariantMap G (G ⧸ H.sub) (G ⧸ K.sub)) : H ⟶ K :=
  f

/-- The `G`-map of a morphism of `Or(G)`. -/
def toMap {H K : OrbitCat G} (f : H ⟶ K) : EquivariantMap G (G ⧸ H.sub) (G ⧸ K.sub) :=
  f

@[simp]
theorem toMap_ofMap {H K : OrbitCat G} (f : EquivariantMap G (G ⧸ H.sub) (G ⧸ K.sub)) :
    toMap (ofMap f) = f :=
  rfl

@[simp]
theorem toMap_comp {H K L : OrbitCat G} (f : H ⟶ K) (g : K ⟶ L) :
    toMap (f ≫ g) = (toMap g).comp (toMap f) :=
  rfl

@[simp]
theorem toMap_id (H : OrbitCat G) : toMap (𝟙 H) = EquivariantMap.id G _ :=
  rfl

@[ext]
theorem hom_ext {H K : OrbitCat G} {f g : H ⟶ K} (h : ∀ q, toMap f q = toMap g q) : f = g :=
  EquivariantMap.ext h

variable [IsTopologicalGroup G]

/-- The isomorphism `G/H ≅ G/K` of `Or(G)` given by `u H ↦ u g⁻¹ K` for `g H g⁻¹ = K`. -/
def isoOfConj (H K : OrbitCat G) (g : G) (hg : ∀ h, h ∈ H.sub ↔ g * h * g⁻¹ ∈ K.sub) :
    H ≅ K where
  hom := ofMap (homogeneousMap H.sub K.sub g fun h hh => (hg h).1 hh)
  inv := ofMap (homogeneousMap K.sub H.sub g⁻¹ fun k hk => (hg _).2 (by simpa [mul_assoc]))
  hom_inv_id := hom_ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H u =>
      rw [toMap_comp]
      simp [toMap, ofMap, mul_assoc]
      rfl
  inv_hom_id := hom_ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H u =>
      rw [toMap_comp]
      simp [toMap, ofMap, mul_assoc]
      rfl

/-- **Isomorphic objects of `Or(G)`** (tom Dieck, *Transformation Groups*, (10.1)): `G/H` and
`G/K` are isomorphic exactly when `H` and `K` are conjugate. -/
theorem nonempty_iso_iff (H K : OrbitCat G) :
    Nonempty (H ≅ K) ↔ ∃ g : G, ∀ h, h ∈ H.sub ↔ g * h * g⁻¹ ∈ K.sub := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨g, hg⟩ => ⟨isoOfConj H K g hg⟩⟩
  obtain ⟨a, ha, hσ⟩ := exists_eq_homogeneousMap (toMap e.hom)
  obtain ⟨b, hb, hτ⟩ := exists_eq_homogeneousMap (toMap e.inv)
  have h1 := congrArg (fun f => toMap f ((1 : G) : G ⧸ H.sub)) e.hom_inv_id
  simp only [toMap_comp, toMap_id, EquivariantMap.comp_apply, EquivariantMap.id_apply, hσ,
    hτ, homogeneousMap_mk, one_mul] at h1
  have hba : b * a ∈ H.sub := by
    simpa [mul_assoc] using QuotientGroup.eq.1 h1
  refine ⟨a, fun h => ⟨ha h, fun hk => ?_⟩⟩
  have := H.sub.mul_mem (H.sub.mul_mem (H.sub.inv_mem hba) (hb _ hk)) hba
  simpa [mul_assoc] using this

/-- The full subcategory `Or(G, 𝔉)` of `Or(G)` of the `G/H` with `H ∈ 𝔉` (tom Dieck,
*Transformation Groups*, (10.1)). -/
abbrev restrict (F : Set (Subgroup G)) : Type _ :=
  ObjectProperty.FullSubcategory fun H : OrbitCat G => H.sub ∈ F

end OrbitCat

/-! ### `G`-maps out of homogeneous spaces -/

section FixedPoints

variable {G} {X : Type*} [TopologicalSpace X] [MulAction G X]

theorem apply_mk_eq_smul (H : Subgroup G) (x : EquivariantMap G (G ⧸ H) X) (g : G) :
    x (g : G ⧸ H) = g • x ((1 : G) : G ⧸ H) := by
  rw [← x.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **`G`-maps `G/H → X` are points of `X^H`** (tom Dieck, *Transformation Groups*, (3.8), as
used in (10.2)): `x ↦ x(eH)`, with inverse `a ↦ (g H ↦ g a)`. -/
def fixedPointEquiv (H : Subgroup G) :
    EquivariantMap G (G ⧸ H) X ≃ {a : X // ∀ h ∈ H, h • a = a} where
  toFun x := ⟨x ((1 : G) : G ⧸ H), fun h hh => by
    rw [← x.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    congr 1
    exact QuotientGroup.eq.2 (by simpa using hh)⟩
  invFun a := ⟨⟨Quotient.lift (fun g : G => g • (a : X)) fun g g' hgg' => by
      obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, g' = g * h :=
        ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.1 hgg', by simp⟩
      simp only [mul_smul, a.2 h hh],
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 (continuous_id.smul continuous_const)⟩,
    fun g q => by
      induction q using QuotientGroup.induction_on with
      | H u => simp [mul_smul]⟩
  left_inv x := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H u =>
      change u • x ((1 : G) : G ⧸ H) = x (u : G ⧸ H)
      rw [← x.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  right_inv a := Subtype.ext (one_smul G (a : X))

omit [IsTopologicalGroup G] in
@[simp]
theorem fixedPointEquiv_apply (H : Subgroup G) (x : EquivariantMap G (G ⧸ H) X) :
    (fixedPointEquiv H x : X) = x ((1 : G) : G ⧸ H) :=
  rfl

/-- **Homotopy classes of `G`-maps `G/H → X` are path components of `X^H`** (tom Dieck,
*Transformation Groups*, (10.3)): two `G`-maps are `G`-homotopic exactly when their values at
`eH` are joined by a path in `X^H`. -/
theorem equivariantHomotopic_iff_joined (H : Subgroup G) (x y : EquivariantMap G (G ⧸ H) X) :
    EquivariantHomotopic x y ↔ Joined (fixedPointEquiv H x) (fixedPointEquiv H y) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨⟨fun t => ⟨F (t, ((1 : G) : G ⧸ H)), fun h hh => ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · have h1 := F.prop' t h ((1 : G) : G ⧸ H)
      have h2 : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        exact QuotientGroup.eq.2 (by simpa using hh)
      rw [h2] at h1
      exact h1.symm
    · exact (F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    · exact Subtype.ext (F.apply_zero _)
    · exact Subtype.ext (F.apply_one _)
  · rintro ⟨γ⟩
    have hQ : IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
        (QuotientGroup.mk : G → G ⧸ H)) :=
      (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
    let F : unitInterval × (G ⧸ H) → X := fun z => Quotient.liftOn z.2
      (fun g : G => g • ((γ z.1 : _) : X)) fun g g' hgg' => by
        obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, g' = g * h :=
          ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.1 hgg', by simp⟩
        simp only [mul_smul, (γ z.1).2 h hh]
    have hF : Continuous F := by
      rw [hQ.continuous_iff]
      exact continuous_snd.smul (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
    refine ⟨⟨⟨⟨F, hF⟩, fun q => ?_, fun q => ?_⟩, fun t g q => ?_⟩⟩
    · induction q using QuotientGroup.induction_on with
      | H u => simp [F, apply_mk_eq_smul H x u]
    · induction q using QuotientGroup.induction_on with
      | H u => simp [F, apply_mk_eq_smul H y u]
    · induction q using QuotientGroup.induction_on with
      | H u =>
        change (g * u) • ((γ t : _) : X) = g • (u • ((γ t : _) : X))
        rw [mul_smul]

/-- **Objects of `π₀(G, X)`** (tom Dieck, *Transformation Groups*, (10.3)): `G`-homotopy classes
of `G`-maps `G/H → X` correspond to the path components of `X^H`. -/
def homotopyClassesEquiv (H : Subgroup G) :
    EquivariantHomotopyClasses G (G ⧸ H) X ≃ ZerothHomotopy {a : X // ∀ h ∈ H, h • a = a} :=
  Quotient.congr (fixedPointEquiv H) fun x y => equivariantHomotopic_iff_joined H x y

@[simp]
theorem homotopyClassesEquiv_mk (H : Subgroup G) (x : EquivariantMap G (G ⧸ H) X) :
    homotopyClassesEquiv H (EquivariantHomotopyClasses.mk x) =
      Quotient.mk _ (fixedPointEquiv H x) :=
  rfl

end FixedPoints

/-! ### The orbit category `Or(G, X)` over a `G`-space -/

variable (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- An object of the orbit category `Or(G, X)` over `X`: a `G`-map `x : G/H → X` (tom Dieck,
*Transformation Groups*, (10.2)). -/
@[ext]
structure OrbitOver where
  /-- The subgroup `H`. -/
  sub : Subgroup G
  isClosed_sub : IsClosed (sub : Set G)
  /-- The `G`-map `x : G/H → X`. -/
  map : EquivariantMap G (G ⧸ sub) X

namespace OrbitOver

variable {G X}

/-- **The orbit category `Or(G, X)` over `X`** (tom Dieck, *Transformation Groups*, (10.2)): a
morphism from `x : G/H → X` to `y : G/K → X` is a `G`-map `σ : G/H → G/K` with `y σ = x`. -/
instance : Category (OrbitOver G X) where
  Hom x y := {σ : EquivariantMap G (G ⧸ x.sub) (G ⧸ y.sub) // y.map.comp σ = x.map}
  id x := ⟨EquivariantMap.id G _, EquivariantMap.comp_id _⟩
  comp σ τ := ⟨τ.1.comp σ.1, by rw [← EquivariantMap.comp_assoc, τ.2, σ.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem hom_ext {x y : OrbitOver G X} {σ τ : x ⟶ y} (h : ∀ q, σ.1 q = τ.1 q) : σ = τ :=
  Subtype.ext (EquivariantMap.ext h)

/-- The forgetful functor `Or(G, X) → Or(G)`, `x : G/H → X ↦ G/H`. -/
def forget : OrbitOver G X ⥤ OrbitCat G where
  obj x := ⟨x.sub, x.isClosed_sub⟩
  map σ := OrbitCat.ofMap σ.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Isomorphisms of `Or(G, X)`** (tom Dieck, *Transformation Groups*, (10.2)): a morphism
`σ : x → y` is an isomorphism exactly when `σ : G/H → G/K` is an isomorphism of `Or(G)`. -/
theorem isIso_iff {x y : OrbitOver G X} (σ : x ⟶ y) : IsIso σ ↔ IsIso (forget.map σ) := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  let τ : y ⟶ x := ⟨OrbitCat.toMap (inv (forget.map σ)), EquivariantMap.ext fun q => by
    have h1 : σ.1 (OrbitCat.toMap (inv (forget.map σ)) q) = q :=
      DFunLike.congr_fun (congrArg OrbitCat.toMap (IsIso.inv_hom_id (forget.map σ))) q
    change x.map (OrbitCat.toMap (inv (forget.map σ)) q) = y.map q
    rw [← σ.2]
    exact congrArg y.map h1⟩
  refine ⟨τ, hom_ext fun q => ?_, hom_ext fun q => ?_⟩
  · exact DFunLike.congr_fun (congrArg OrbitCat.toMap (IsIso.hom_inv_id (forget.map σ))) q
  · exact DFunLike.congr_fun (congrArg OrbitCat.toMap (IsIso.inv_hom_id (forget.map σ))) q

variable [IsTopologicalGroup G] [ContinuousSMul G X]

omit [ContinuousSMul G X] in
/-- **Endomorphisms of `x` in `Or(G, X)`** (tom Dieck, *Transformation Groups*, (10.2)): for
`n H n⁻¹ ⊆ H`, the map `σ(n⁻¹) : u H ↦ u n⁻¹ H` is an endomorphism of `x : G/H → X` exactly when
`n` fixes `x(eH) ∈ X^H`. With `homogeneousMap_eq_iff` and `OrbitCat.nonempty_iso_iff`, the
automorphism group of `x` is the isotropy group of `x(eH)` in `N H / H`. -/
theorem comp_homogeneousMap_eq_iff (x : OrbitOver G X) (n : G)
    (hn : ∀ h ∈ x.sub, n * h * n⁻¹ ∈ x.sub) :
    x.map.comp (homogeneousMap x.sub x.sub n hn) = x.map ↔
      n • x.map ((1 : G) : G ⧸ x.sub) = x.map ((1 : G) : G ⧸ x.sub) := by
  constructor
  · intro h
    have := DFunLike.congr_fun h ((1 : G) : G ⧸ x.sub)
    rw [EquivariantMap.comp_apply, homogeneousMap_mk, one_mul, apply_mk_eq_smul] at this
    exact (inv_smul_eq_iff.1 this).symm
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with
    | H u =>
      have h' : n⁻¹ • x.map ((1 : G) : G ⧸ x.sub) = x.map ((1 : G) : G ⧸ x.sub) :=
        inv_smul_eq_iff.2 h.symm
      rw [EquivariantMap.comp_apply, homogeneousMap_mk, apply_mk_eq_smul x.sub x.map (u * n⁻¹),
        apply_mk_eq_smul x.sub x.map u, mul_smul, h']

end OrbitOver

/-! ### The component category `π₀(G, X)` -/

/-- An object of the component category `π₀(G, X)`: a `G`-homotopy class `[x]` of `G`-maps
`G/H → X` (tom Dieck, *Transformation Groups*, (10.3)). -/
@[ext]
structure OrbitComponent where
  /-- The subgroup `H`. -/
  sub : Subgroup G
  isClosed_sub : IsClosed (sub : Set G)
  /-- The `G`-homotopy class `[x]`. -/
  cls : EquivariantHomotopyClasses G (G ⧸ sub) X

namespace OrbitComponent

variable {G X}

/-- **The component category `π₀(G, X)`** (tom Dieck, *Transformation Groups*, (10.3)): a
morphism from `[x] : G/H → X` to `[y] : G/K → X` is a `G`-map `σ : G/H → G/K` with
`y σ ≃ x`. -/
instance : Category (OrbitComponent G X) where
  Hom x y := {σ : EquivariantMap G (G ⧸ x.sub) (G ⧸ y.sub) //
    EquivariantHomotopyClasses.precomp σ y.cls = x.cls}
  id x := ⟨EquivariantMap.id G _, EquivariantHomotopyClasses.precomp_id _⟩
  comp σ τ := ⟨τ.1.comp σ.1, by
    rw [EquivariantHomotopyClasses.precomp_comp, τ.2, σ.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end OrbitComponent

/-! ### The transport category `Tr(G, X)` -/

/-- The objects of the transport category `Tr(G, X)` are those of `Or(G, X)` (tom Dieck,
*Transformation Groups*, (10.4)). -/
def Transport : Type _ :=
  OrbitOver G X

namespace Transport

variable {G X} [IsTopologicalGroup G]

/-- **The transport category `Tr(G, X)`** (tom Dieck, *Transformation Groups*, (10.4)): a
morphism from `x : G/H → X` to `y : G/K → X` is an element `g ∈ G` with `g H g⁻¹ ⊆ K` and
`y σ(g⁻¹) = x`, where `σ(g⁻¹)(u H) = u g⁻¹ K`; composition is multiplication. -/
instance : Category (Transport G X) where
  Hom x y := {g : G // ∃ hg : ∀ h ∈ OrbitOver.sub x, g * h * g⁻¹ ∈ OrbitOver.sub y,
    (OrbitOver.map y).comp (homogeneousMap _ _ g hg) = OrbitOver.map x}
  id x := ⟨1, one_conj_mem, by rw [homogeneousMap_one one_conj_mem]; rfl⟩
  comp {x y z} g h := ⟨h.1 * g.1, mul_conj_mem h.2.1 g.2.1, by
    obtain ⟨g, hg, hgx⟩ := g
    obtain ⟨h, hh, hhy⟩ := h
    rw [homogeneousMap_mul hh hg (mul_conj_mem hh hg), ← EquivariantMap.comp_assoc, hhy, hgx]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

/-- The functor `Tr(G, X) → Or(G, X)`, the identity on objects and `g ↦ σ(g⁻¹)` on morphisms
(tom Dieck, *Transformation Groups*, (10.4)). -/
def toOrbitOver : Transport G X ⥤ OrbitOver G X where
  obj x := x
  map g := ⟨homogeneousMap _ _ g.1 g.2.1, g.2.2⟩
  map_id _ := OrbitOver.hom_ext fun q => homogeneousMap_one_apply one_conj_mem q
  map_comp g h := OrbitOver.hom_ext fun q =>
    (homogeneousMap_homogeneousMap h.2.1 g.2.1 q).symm

/-- **Automorphisms in `Tr(G, X)`** (tom Dieck, *Transformation Groups*, (10.4)): an
endomorphism `g` of `x : G/H → X` is an automorphism exactly when `g ∈ N H`; the automorphism
group of `x` is `{g ∈ N H | g x(eH) = x(eH)}`. -/
theorem isIso_iff {x : Transport G X} (g : x ⟶ x) :
    IsIso g ↔ g.1 ∈ Subgroup.normalizer (OrbitOver.sub x : Set G) ∧
      g.1 • (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) =
        (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) := by
  obtain ⟨g, hg, hgx⟩ := g
  have hfix := (OrbitOver.comp_homogeneousMap_eq_iff (G := G) (X := X) x g hg).1 hgx
  constructor
  · intro hiso
    refine ⟨Subgroup.mem_normalizer_iff.2 fun h => ⟨hg h, fun hh => ?_⟩, hfix⟩
    obtain ⟨⟨g', hg', _⟩, h1, _⟩ := hiso.out
    have hgg' : g' * g = 1 := congrArg Subtype.val h1
    have hg'eq : g' = g⁻¹ := eq_inv_of_mul_eq_one_left hgg'
    subst hg'eq
    simpa [mul_assoc] using hg' _ hh
  · rintro ⟨hn, -⟩
    have hg' : ∀ h ∈ OrbitOver.sub x, g⁻¹ * h * g⁻¹⁻¹ ∈ OrbitOver.sub x := fun h hh => by
      rw [Subgroup.mem_normalizer_iff] at hn
      exact (hn _).2 (by simpa [mul_assoc] using hh)
    have hfix' : g⁻¹ • (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) =
        (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) := by
      rw [inv_smul_eq_iff, hfix]
    exact ⟨⟨⟨g⁻¹, hg', (OrbitOver.comp_homogeneousMap_eq_iff (G := G) (X := X) x _ hg').2 hfix'⟩,
      Subtype.ext (inv_mul_cancel g), Subtype.ext (mul_inv_cancel g)⟩⟩

end Transport

/-! ### The component transport category `Tr₀(G, X)` -/

/-- The objects of the component transport category `Tr₀(G, X)` are those of `π₀(G, X)` (tom
Dieck, *Transformation Groups*, (10.5)). -/
def ComponentTransport : Type _ :=
  OrbitComponent G X

namespace ComponentTransport

variable {G X} [IsTopologicalGroup G]

/-- **The component transport category `Tr₀(G, X)`** (tom Dieck, *Transformation Groups*,
(10.5)): a morphism from `[x] : G/H → X` to `[y] : G/K → X` is an element `g ∈ G` with
`g H g⁻¹ ⊆ K` and `y σ(g⁻¹) ≃ x`; composition is multiplication. -/
instance : Category (ComponentTransport G X) where
  Hom x y := {g : G // ∃ hg : ∀ h ∈ OrbitComponent.sub x, g * h * g⁻¹ ∈ OrbitComponent.sub y,
    EquivariantHomotopyClasses.precomp (homogeneousMap _ _ g hg) (OrbitComponent.cls y) =
      OrbitComponent.cls x}
  id x := ⟨1, one_conj_mem, by
    rw [homogeneousMap_one one_conj_mem, EquivariantHomotopyClasses.precomp_id]⟩
  comp {x y z} g h := ⟨h.1 * g.1, mul_conj_mem h.2.1 g.2.1, by
    obtain ⟨g, hg, hgx⟩ := g
    obtain ⟨h, hh, hhy⟩ := h
    rw [homogeneousMap_mul hh hg (mul_conj_mem hh hg), EquivariantHomotopyClasses.precomp_comp,
      hhy, hgx]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

/-- The functor `Tr₀(G, X) → π₀(G, X)`, `g ↦ σ(g⁻¹)` (tom Dieck, *Transformation Groups*,
(10.5)). -/
def toOrbitComponent : ComponentTransport G X ⥤ OrbitComponent G X where
  obj x := x
  map g := ⟨homogeneousMap _ _ g.1 g.2.1, g.2.2⟩
  map_id _ := Subtype.ext (homogeneousMap_one one_conj_mem)
  map_comp g h := Subtype.ext (homogeneousMap_mul h.2.1 g.2.1 (mul_conj_mem h.2.1 g.2.1))

variable [ContinuousSMul G X]

/-- **Morphisms of `Tr₀(G, X)` by components** (tom Dieck, *Transformation Groups*, (10.5)): for
`G`-maps `x : G/H → X`, `y : G/K → X` and `g H g⁻¹ ⊆ K`, `y σ(g⁻¹) ≃ x` exactly when
`g⁻¹ y(eK)` and `x(eH)` lie in one path component of `X^H`; that is, left translation by `g⁻¹`
maps the component `d` of `y(eK)` in `X^K` into the component `c` of `x(eH)` in `X^H` (the book's
`g c ⊃ d`). -/
theorem precomp_eq_iff {H K : Subgroup G} (x : EquivariantMap G (G ⧸ H) X)
    (y : EquivariantMap G (G ⧸ K) X) (g : G) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ K) :
    EquivariantHomotopyClasses.precomp (homogeneousMap H K g hg)
        (EquivariantHomotopyClasses.mk y) = EquivariantHomotopyClasses.mk x ↔
      Joined (fixedPointEquiv H (y.comp (homogeneousMap H K g hg))) (fixedPointEquiv H x) := by
  rw [EquivariantHomotopyClasses.precomp_mk, EquivariantHomotopyClasses.mk_eq_mk_iff,
    equivariantHomotopic_iff_joined]

theorem fixedPointEquiv_comp_homogeneousMap {H K : Subgroup G} (y : EquivariantMap G (G ⧸ K) X)
    (g : G) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ K) :
    (fixedPointEquiv H (y.comp (homogeneousMap H K g hg)) : X) =
      g⁻¹ • y ((1 : G) : G ⧸ K) := by
  rw [fixedPointEquiv_apply, EquivariantMap.comp_apply, homogeneousMap_mk, one_mul,
    apply_mk_eq_smul]

end ComponentTransport

/-! ### The component category `Q₀(G, X)` -/

/-- **Conjugations agreeing on a subgroup** (tom Dieck, *Transformation Groups*, (10.6)): `g₁`
and `g₂` induce the same homomorphism `h ↦ g h g⁻¹` on `H` exactly when `g₂⁻¹ g₁` lies in the
centralizer `C(H)`. -/
theorem conj_eq_conj_iff {G : Type*} [Group G] (H : Subgroup G) (g₁ g₂ : G) :
    (∀ h ∈ H, g₁ * h * g₁⁻¹ = g₂ * h * g₂⁻¹) ↔
      g₂⁻¹ * g₁ ∈ Subgroup.centralizer (H : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun h _ => ?_
  constructor
  · intro e
    calc h * (g₂⁻¹ * g₁) = g₂⁻¹ * (g₂ * h * g₂⁻¹) * g₁ := by group
      _ = g₂⁻¹ * (g₁ * h * g₁⁻¹) * g₁ := by rw [e]
      _ = g₂⁻¹ * g₁ * h := by group
  · intro e
    calc g₁ * h * g₁⁻¹ = g₂ * ((g₂⁻¹ * g₁) * h) * g₁⁻¹ := by group
      _ = g₂ * (h * (g₂⁻¹ * g₁)) * g₁⁻¹ := by rw [e]
      _ = g₂ * h * g₂⁻¹ := by group

/-- The objects of the component category `Q₀(G, X)` are those of `Tr₀(G, X)` (tom Dieck,
*Transformation Groups*, (10.6)). -/
def ComponentQuotient : Type _ :=
  OrbitComponent G X

namespace ComponentQuotient

variable {G X} [IsTopologicalGroup G]

/-- **The component category `Q₀(G, X)`** (tom Dieck, *Transformation Groups*, (10.6)): a
morphism from `(H, c)` to `(K, d)` is a homomorphism `H → K` of the form `h ↦ g h g⁻¹` for a
morphism `g` of `Tr₀(G, X)`. -/
instance : Category (ComponentQuotient G X) where
  Hom x y := {φ : OrbitComponent.sub x →* OrbitComponent.sub y //
    ∃ g : (show ComponentTransport G X from x) ⟶ (show ComponentTransport G X from y),
      ∀ h, (φ h : G) = g.1 * h * g.1⁻¹}
  id x := ⟨MonoidHom.id _, 𝟙 (show ComponentTransport G X from x), fun h => by
    change (h : G) = (1 : G) * h * (1 : G)⁻¹
    simp⟩
  comp {x y z} φ ψ := ⟨ψ.1.comp φ.1, by
    obtain ⟨φ, g, hg⟩ := φ
    obtain ⟨ψ, h, hh⟩ := ψ
    refine ⟨g ≫ h, fun k => ?_⟩
    change ((ψ (φ k) : _) : G) = (h.1 * g.1) * k * (h.1 * g.1)⁻¹
    rw [hh, hg]
    group⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The quotient functor `Tr₀(G, X) → Q₀(G, X)`, `g ↦ (h ↦ g h g⁻¹)` (tom Dieck, *Transformation
Groups*, (10.6)). -/
def ofComponentTransport : ComponentTransport G X ⥤ ComponentQuotient G X where
  obj x := x
  map {x y} g := ⟨{ toFun := fun h => ⟨g.1 * h * g.1⁻¹, g.2.1 h h.2⟩
                    map_one' := Subtype.ext (by simp)
                    map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }, g,
    fun h => rfl⟩
  map_id x := Subtype.ext (MonoidHom.ext fun h => Subtype.ext (by
    change (1 : G) * h * 1⁻¹ = h
    simp))
  map_comp g h := Subtype.ext (MonoidHom.ext fun k => Subtype.ext (by
    change h.1 * g.1 * k * (h.1 * g.1)⁻¹ = h.1 * (g.1 * k * g.1⁻¹) * h.1⁻¹
    group))

end ComponentQuotient

end TopComb
