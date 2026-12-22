module

public import TopComb.TransformationGroups.FrameBundle
public import TopComb.TransformationGroups.StraighteningCylinder
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.OrthogonalSpaceOver

/-!
# The bundle of mapping cylinders

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
the Tube Theorem V.4.2 (p. 243). Let `G` be a compact group, `H ⊆ K` closed subgroups and `M_π`
the mapping cylinder of the projection `π : G/H → G/K`. A `G`-space `W` over `I × B` with cross
sections over the sets `I × U` (`U ⊆ B` open) whose isotropy groups are `K` over `0 × U` and `H`
elsewhere is a bundle over `B` with fiber `M_π` and structure group `Homeo_I^G(M_π)`, and hence
`W ≅ M_π ×_T Y` for the frame bundle `Y` (`TopComb.FrameBundle`).

* `TopComb.IsOrbitSection.exists_homeomorph`: two `G`-spaces with cross sections over the same
  space with the same isotropy groups are equivariantly homeomorphic (Corollary I.3.4).
* `TopComb.exists_cylinderChart`: a `G`-space over `I × U` with a cross section with isotropy
  groups `H` and `K` is equivalent to `M_π × U` over `I × U`.
* `TopComb.isStructureBundle_cylinderCharts`: the equivariant charts `M_π × U ≅ W|U` over
  `I × U` form a bundle with fiber `M_π` and structure group `Homeo_I^G(M_π)`.
* `TopComb.exists_cylinderFrame`: `W ≅ M_π ×_T Y` for the frame bundle `Y`.

The height `M_π → I` of `TauCeti.MappingCylinder` puts the base `G/K` at height `1`; the
coordinate `t` of the book on `I × B` is `1 - height` (`unitInterval.symm`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder

/-! ### Equivariant homeomorphisms from cross sections -/

section Sections

variable (G : Type*) [Group G] {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
  [MulAction G W]

/-- **Cross sections of an orbit map.** A map `c : Z → W` is a cross section of the `G`-invariant
map `r : W → Z` meeting every orbit: `r ∘ c = id` and `w ∈ G c(r(w))` for every `w`. -/
structure IsOrbitSection (r : C(W, Z)) (c : C(Z, W)) : Prop where
  map_smul : ∀ (g : G) (w : W), r (g • w) = r w
  retract : ∀ z, r (c z) = z
  exists_smul : ∀ w, ∃ g : G, g • c (r w) = w

variable {G} [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W]
  {W' : Type*} [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']
  {r : C(W, Z)} {c : C(Z, W)} {r' : C(W', Z)} {c' : C(Z, W')}

/-- **Equivariant maps from cross sections** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary I.3.4 (p. 40)). If `c` and `c'` are cross sections of `G`-spaces over the same
space `Z` with `G_{c(z)} ⊆ G_{c'(z)}`, there is an equivariant map `ψ` with `ψ ∘ c = c'`. -/
theorem IsOrbitSection.exists_equivariant [T2Space W] (h : IsOrbitSection G r c)
    (hstab : ∀ z, stabilizer G (c z) ≤ stabilizer G (c' z)) :
    ∃ ψ : C(W, W'), (∀ (g : G) (w : W), ψ (g • w) = g • ψ w) ∧ ∀ z, ψ (c z) = c' z := by
  set C : Set W := {w | c (r w) = w}
  have hC : IsClosed C := isClosed_eq (c.continuous.comp r.continuous) continuous_id
  have hcC : ∀ z, c z ∈ C := fun z => by
    change c (r (c z)) = c z
    rw [h.retract]
  have hCs : ∀ x : W, ∃! y, y ∈ C ∧ y ∈ orbit G x := fun x => by
    obtain ⟨g, hg⟩ := h.exists_smul x
    refine ⟨c (r x), ⟨hcC _, g⁻¹, inv_smul_eq_iff.2 hg.symm⟩, fun y ⟨hy, k, hk⟩ => ?_⟩
    have hy' : c (r y) = y := hy
    rw [← hy', ← hk, h.map_smul]
  have hφ : ∀ y : C, stabilizer G (y : W) ≤ stabilizer G ((c'.comp r).restrict C y) := fun y => by
    have hy : c (r y) = y := y.2
    have := hstab (r y)
    rwa [hy] at this
  obtain ⟨ψ, ⟨hψG, hψC⟩, -⟩ :=
    existsUnique_equivariant_extension_of_section hC hCs ((c'.comp r).restrict C) hφ
  refine ⟨ψ, hψG, fun z => ?_⟩
  have := hψC ⟨c z, hcC z⟩
  rw [this]
  change c' (r (c z)) = c' z
  rw [h.retract]

/-- **Equivariant homeomorphisms from cross sections** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary I.3.4 (p. 40)). If `c` and `c'` are cross sections of Hausdorff
`G`-spaces `W`, `W'` over the same space `Z` with `G_{c(z)} = G_{c'(z)}`, there is an equivariant
homeomorphism `Θ : W ≅ W'` over `Z` with `Θ ∘ c = c'`. -/
theorem IsOrbitSection.exists_homeomorph [T2Space W] [T2Space W'] (h : IsOrbitSection G r c)
    (h' : IsOrbitSection G r' c') (hstab : ∀ z, stabilizer G (c z) = stabilizer G (c' z)) :
    ∃ Θ : W ≃ₜ W', (∀ (g : G) (w : W), Θ (g • w) = g • Θ w) ∧ (∀ z, Θ (c z) = c' z) ∧
      ∀ w, r' (Θ w) = r w := by
  obtain ⟨ψ, hψG, hψc⟩ := h.exists_equivariant fun z => (hstab z).le
  obtain ⟨ψ', hψ'G, hψ'c⟩ := h'.exists_equivariant fun z => (hstab z).ge
  have h1 : ∀ w, ψ' (ψ w) = w := fun w => by
    obtain ⟨g, hg⟩ := h.exists_smul w
    rw [← hg, hψG, hψc, hψ'G, hψ'c]
  have h2 : ∀ w, ψ (ψ' w) = w := fun w => by
    obtain ⟨g, hg⟩ := h'.exists_smul w
    rw [← hg, hψ'G, hψ'c, hψG, hψc]
  refine ⟨⟨⟨ψ, ψ', h1, h2⟩, ψ.continuous, ψ'.continuous⟩, hψG, hψc, fun w => ?_⟩
  obtain ⟨g, hg⟩ := h.exists_smul w
  change r' (ψ w) = r w
  rw [← hg, hψG, hψc, h'.map_smul, h'.retract, h.map_smul, h.retract]

end Sections

/-! ### Actions on the first factor -/

section FstAction

variable (G : Type*) [Group G] (X U : Type*) [MulAction G X]

/-- `G` acting on the first factor of `X × U`. -/
@[instance_reducible] def prodFstMulAction : MulAction G (X × U) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g k p := Prod.ext (mul_smul g k p.1) rfl

attribute [local instance] prodFstMulAction

variable {G X U}

theorem prodFst_smul (g : G) (p : X × U) : g • p = (g • p.1, p.2) :=
  rfl

theorem stabilizer_prodFst (x : X) (u : U) : stabilizer G (x, u) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, prodFst_smul, Prod.ext_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

theorem continuousSMul_prodFst [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace U]
    [ContinuousSMul G X] : ContinuousSMul G (X × U) :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)⟩

end FstAction

/-! ### The local model `M_π × U` -/

section Model

attribute [local instance] prodFstMulAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (hHK : H ≤ K) {U : Type*} [TopologicalSpace U]

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- The height and the base point `M_π × U → I × U`. -/
def cylinderRetraction : C(Mπ × U, I × U) :=
  (height π₀).prodMap (ContinuousMap.id U)

/-- The cross section `(t, u) ↦ ([t, H], u)` of `M_π × U → I × U`. -/
def cylinderSection : C(I × U, Mπ × U) :=
  (mkCyl π₀ |>.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I ((1 : G) : G ⧸ H))))
    |>.prodMap (ContinuousMap.id U)

omit [IsTopologicalGroup G] in
theorem cylinderSection_apply (z : I × U) :
    cylinderSection hHK z = (mkCyl π₀ (z.1, ((1 : G) : G ⧸ H)), z.2) :=
  rfl

theorem isOrbitSection_cylinderSection :
    IsOrbitSection G (cylinderRetraction hHK (U := U)) (cylinderSection hHK) where
  map_smul g p := by
    change (height π₀ (g • p.1), p.2) = (height π₀ p.1, p.2)
    rw [height_smul]
  retract z := by
    change (height π₀ (mkCyl π₀ (z.1, _)), z.2) = z
    rw [height_mkCyl]
  exists_smul p := by
    obtain ⟨t, g, hm⟩ := exists_mkCyl_eq hHK p.1
    refine ⟨g, Prod.ext ?_ (rfl : p.2 = p.2)⟩
    change g • mkCyl π₀ (height π₀ p.1, _) = p.1
    rw [← hm, height_mkCyl, MappingCylinder.smul_mkCyl]
    change mkCyl π₀ (t, g • ((1 : G) : G ⧸ H)) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem stabilizer_cylinderSection (z : I × U) :
    stabilizer G (cylinderSection hHK z) = if z.1 = 1 then K else H := by
  rw [cylinderSection_apply, stabilizer_prodFst]
  split_ifs with h
  · rw [h, mkCyl_one, stabilizer_mkBase]
    exact stabilizer_quotient K
  · rw [stabilizer_mkCyl hHK (lt_of_le_of_ne z.1.2.2 fun h' => h (Subtype.ext h')),
      stabilizer_quotient]

variable [CompactSpace G] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W] [T2Space U]

include hH hK in
/-- **Local equivalences with `M_π × U`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243), by Corollary I.3.4). Let `G` be compact, `H ⊆ K` closed,
and let `W` be a Hausdorff `G`-space with an invariant map `r : W → I × U` and a cross section `c`
of `r` meeting every orbit, with isotropy groups `K` at height `1` and `H` elsewhere. Then there
is an equivariant homeomorphism `Θ : M_π × U ≅ W` over `I × U` (height and base point) with
`Θ([t, H], u) = c(t, u)`. -/
theorem exists_cylinderChart {r : C(W, I × U)} {c : C(I × U, W)} (hc : IsOrbitSection G r c)
    (hcH : ∀ z : I × U, z.1 ≠ 1 → stabilizer G (c z) = H)
    (hcK : ∀ u, stabilizer G (c (1, u)) = K) :
    ∃ Θ : Mπ × U ≃ₜ W, (∀ (g : G) (m : Mπ) (u : U), Θ (g • m, u) = g • Θ (m, u)) ∧
      (∀ (m : Mπ) (u : U), r (Θ (m, u)) = (height π₀ m, u)) ∧
      ∀ z : I × U, Θ (mkCyl π₀ (z.1, ((1 : G) : G ⧸ H)), z.2) = c z := by
  have := continuousSMul_prodFst (G := G) (X := Mπ) (U := U)
  have := t2Space_cylinder (hHK := hHK) hH hK
  obtain ⟨Θ, hΘG, hΘc, hΘr⟩ := (isOrbitSection_cylinderSection hHK).exists_homeomorph hc fun z => by
    rw [stabilizer_cylinderSection]
    split_ifs with h
    · rw [← hcK z.2, ← h]
    · rw [hcH z h]
  exact ⟨Θ, fun g m u => hΘG g (m, u), fun m u => hΘr (m, u), hΘc⟩

end Model

/-! ### The bundle with fiber `M_π` -/

section Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (hHK : H ≤ K) {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [MulAction G W]
  {ω : I × B → OrbitType G} (s : SpaceOver ω W)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- The projection `W → B` of a `G`-space over `I × B`. -/
def cylinderProj (w : W) : B :=
  (s.proj w).2

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem continuous_cylinderProj : Continuous (cylinderProj s) :=
  continuous_snd.comp s.continuous_proj

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cylinderProj_smul (g : G) (w : W) : cylinderProj s (g • w) = cylinderProj s w := by
  rw [cylinderProj, cylinderProj, s.proj_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Points over the same point of the orbit space lie in the same orbit. -/
theorem SpaceOver.exists_smul_eq_of_proj_eq {w w' : W} (h : s.proj w = s.proj w') :
    ∃ g : G, g • w = w' :=
  Quotient.exact (s.homeo.injective h).symm

/-- **The charts of the bundle of mapping cylinders** (Bredon, *Introduction to Compact
Transformation Groups*, p. 243): the equivariant charts `φ : M_π × U ≅ p⁻¹(U)` of `p : W → B`
over `I × U`, with `s(φ(m, u)) = (1 - height(m), u)`. -/
def cylinderCharts : Set (BundleChart Mπ (cylinderProj s)) :=
  {φ | (∀ (g : G) (m : Mπ) (u : φ.base), φ (g • m, u) = g • φ (m, u)) ∧
    ∀ (m : Mπ) (u : φ.base), (s.proj (φ (m, u))).1 = σ (height π₀ m)}

variable {hHK s}

omit [IsTopologicalGroup G] in
theorem mem_base_cylinderTransition {φ ψ : BundleChart Mπ (cylinderProj s)}
    (h : φ.base = ψ.base) (m : Mπ) (u : ψ.base) :
    cylinderProj s (φ (m, inclusion h.ge u)) ∈ ψ.base :=
  (φ.proj_apply (m, inclusion h.ge u)).symm ▸ u.2

omit [IsTopologicalGroup G] in
theorem mem_base_cylinderTransition' {φ ψ : BundleChart Mπ (cylinderProj s)}
    (h : φ.base = ψ.base) (m : Mπ) (u : ψ.base) :
    cylinderProj s (ψ (m, u)) ∈ φ.base :=
  (ψ.proj_apply (m, u)).symm ▸ h.ge u.2

omit [IsTopologicalGroup G] in
theorem apply_inv_cylinderTransition {φ ψ : BundleChart Mπ (cylinderProj s)}
    (h : φ.base = ψ.base) (m : Mπ) (u : ψ.base) :
    ψ ((ψ.inv (φ (m, inclusion h.ge u)) (mem_base_cylinderTransition h m u)).1, u) =
      φ (m, inclusion h.ge u) :=
  ψ.apply_inv_fst _ _ u (φ.proj_apply (m, inclusion h.ge u)).symm

/-- The transition `m ↦ pr₁ ψ⁻¹(φ(m, u))` between two charts of the bundle of mapping cylinders
over the same set, as an element of `Homeo_I^G(M_π)`. -/
def cylinderTransitionHomeomorph {φ ψ : BundleChart Mπ (cylinderProj s)}
    (h : φ.base = ψ.base) (u : ψ.base) : Mπ ≃ₜ Mπ where
  toFun m := (ψ.inv (φ (m, inclusion h.ge u)) (mem_base_cylinderTransition h m u)).1
  invFun m := (φ.inv (ψ (m, u)) (mem_base_cylinderTransition' h m u)).1
  left_inv m := congrArg Prod.fst ((φ.inv_eq_iff _).2
    (ψ.apply_inv_fst _ _ u (φ.proj_apply (m, inclusion h.ge u)).symm).symm)
  right_inv m := congrArg Prod.fst ((ψ.inv_eq_iff _).2
    (φ.apply_inv_fst _ _ (inclusion h.ge u) (ψ.proj_apply (m, u)).symm).symm)
  continuous_toFun := continuous_fst.comp (ψ.continuous_inv.comp
    (f := fun m => (⟨φ (m, inclusion h.ge u), mem_base_cylinderTransition h m u⟩ :
      ↥(cylinderProj s ⁻¹' ψ.base)))
    ((φ.continuous_apply.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
  continuous_invFun := continuous_fst.comp (φ.continuous_inv.comp
    (f := fun m => (⟨ψ (m, u), mem_base_cylinderTransition' h m u⟩ : ↥(cylinderProj s ⁻¹' φ.base)))
    ((ψ.continuous_apply.comp (continuous_id.prodMk continuous_const)).subtype_mk _))

theorem cylinderTransitionHomeomorph_mem {φ ψ : BundleChart Mπ (cylinderProj s)}
    (hφ : φ ∈ cylinderCharts hHK s)
    (hψ : ψ ∈ cylinderCharts hHK s) (h : φ.base = ψ.base) (u : ψ.base) :
    cylinderTransitionHomeomorph h u ∈ straighteningGroup hHK := by
  rw [mem_equivariantHomeomorphOver]
  refine ⟨fun g m => ?_, fun m => ?_⟩
  · change (ψ.inv (φ (g • m, inclusion h.ge u)) _).1 = g • (ψ.inv (φ (m, inclusion h.ge u)) _).1
    refine congrArg Prod.fst ((ψ.inv_eq_iff (z := (g • _, u)) _).2 ?_)
    rw [hφ.1, hψ.1, apply_inv_cylinderTransition h m u]
  · change height π₀ (ψ.inv (φ (m, inclusion h.ge u)) _).1 = height π₀ m
    have h1 := hψ.2 (ψ.inv (φ (m, inclusion h.ge u)) (mem_base_cylinderTransition h m u)).1 u
    rw [apply_inv_cylinderTransition h m u, hφ.2] at h1
    rw [← symm_inj, h1]

/-- The transition function `U → Homeo_I^G(M_π)` between two charts of the bundle of mapping
cylinders over the same set `U`. -/
def cylinderTransition {φ ψ : BundleChart Mπ (cylinderProj s)}
    (hφ : φ ∈ cylinderCharts hHK s) (hψ : ψ ∈ cylinderCharts hHK s)
    (h : φ.base = ψ.base) : C(ψ.base, straighteningGroup hHK) where
  toFun u := ⟨cylinderTransitionHomeomorph h u, cylinderTransitionHomeomorph_mem hφ hψ h u⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_homeomorph_iff.2 ?_) _
    let c : C(ψ.base, C(Mπ, Mπ)) := ContinuousMap.curry
      ⟨fun q : ψ.base × Mπ =>
          (ψ.inv (φ (q.2, inclusion h.ge q.1)) (mem_base_cylinderTransition h q.2 q.1)).1,
        continuous_fst.comp (ψ.continuous_inv.comp
          (f := fun q : ψ.base × Mπ => (⟨φ (q.2, inclusion h.ge q.1),
            mem_base_cylinderTransition h q.2 q.1⟩ : ↥(cylinderProj s ⁻¹' ψ.base)))
          ((φ.continuous_apply.comp (continuous_snd.prodMk
            ((continuous_inclusion h.ge).comp continuous_fst))).subtype_mk _))⟩
    exact c.continuous.congr fun u => ContinuousMap.ext fun m => rfl

theorem cylinderTransition_spec {φ ψ : BundleChart Mπ (cylinderProj s)}
    (hφ : φ ∈ cylinderCharts hHK s) (hψ : ψ ∈ cylinderCharts hHK s)
    (h : φ.base = ψ.base) (m : Mπ) (u : ψ.base) :
    ψ (m, u) = φ ((cylinderTransition hφ hψ h u)⁻¹ • m, inclusion h.ge u) :=
  (φ.apply_inv_fst _ _ (inclusion h.ge u) (ψ.proj_apply (m, u)).symm).symm

variable (hHK s)

/-- **The bundle of mapping cylinders** (Bredon, *Introduction to Compact Transformation Groups*,
p. 243). If every point of `B` lies in the domain of a chart of `cylinderCharts`, then
`p : W → B` is a bundle with fiber `M_π` and structure group `Homeo_I^G(M_π)` (acting on the
right through inverses), with the charts `cylinderCharts`. -/
theorem isStructureBundle_cylinderCharts
    (hloc : ∀ b : B, ∃ φ ∈ cylinderCharts hHK s, b ∈ φ.base) :
    IsStructureBundle (fun (m : Mπ) (t : straighteningGroup hHK) => t⁻¹ • m) (cylinderProj s)
      (cylinderCharts hHK s) where
  continuous_proj := continuous_cylinderProj s
  exists_mem := hloc
  restrict_mem _ hφ _ _ _ := ⟨fun g m _ => hφ.1 g m _, fun m _ => hφ.2 m _⟩
  exists_transition _ hφ _ hψ h :=
    ⟨cylinderTransition hφ hψ h, fun m u => cylinderTransition_spec hφ hψ h m u⟩

/-! ### Charts from cross sections -/

variable (H K) in
/-- **Local cross sections with isotropy groups `H` and `K`** of a `G`-space `W` over `I × B`:
every point of `B` has an open neighborhood `U` with a cross section `c : I × U → W` of the
projection whose isotropy groups are `K` over `0 × U` and `H` over `(0, 1] × U`. -/
def HasCylinderSections : Prop :=
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : C(I × U, W),
    (∀ z : I × U, s.proj (c z) = (z.1, (z.2 : B))) ∧
    (∀ z : I × U, z.1 ≠ 0 → stabilizer G (c z) = H) ∧ ∀ u, stabilizer G (c (0, u)) = K

variable [CompactSpace G] [ContinuousSMul G W] [T2Space W]

include s in
omit [IsTopologicalGroup G] in
/-- The base of a Hausdorff `G`-space over `I × B`, `G` compact, is Hausdorff. -/
theorem t2Space_of_spaceOver : T2Space B :=
  have : T2Space (orbitRel.Quotient G W) := t2Space_orbitRel_quotient
  have : T2Space (I × B) := s.homeo.symm.isEmbedding.t2Space
  (isEmbedding_prodMkRight (0 : I)).t2Space

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W]
  [T2Space W] in
/-- The part `p⁻¹(U)` of `W` over a set `U ⊆ B`, as an invariant set. -/
def cylinderRestrict (U : Set B) : SubMulAction G W where
  carrier := cylinderProj s ⁻¹' U
  smul_mem' g w hw := by
    rw [mem_preimage, cylinderProj_smul]
    exact hw

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

include hH hK in
/-- **Charts from cross sections** (Bredon, *Introduction to Compact Transformation Groups*,
p. 243, by Corollary I.3.4). A cross section `c : I × U → W` of the projection over an open set
`U ⊆ B`, with isotropy groups `K` over `0 × U` and `H` elsewhere, defines a chart of
`cylinderCharts` over `U`. -/
theorem exists_mem_cylinderCharts {U : Set B} (hU : IsOpen U) (c : C(I × U, W))
    (hcs : ∀ z : I × U, s.proj (c z) = (z.1, (z.2 : B)))
    (hcH : ∀ z : I × U, z.1 ≠ 0 → stabilizer G (c z) = H)
    (hcK : ∀ u, stabilizer G (c (0, u)) = K) :
    ∃ φ ∈ cylinderCharts hHK s, φ.base = U := by
  have : T2Space B := t2Space_of_spaceOver s
  let P := cylinderRestrict s U
  have : ContinuousSMul G P := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hsP : Continuous fun w : P => s.proj w := s.continuous_proj.comp continuous_subtype_val
  let r : C(P, I × U) := ⟨fun w => (σ (s.proj w).1, ⟨(s.proj w).2, w.2⟩),
    (continuous_symm.comp (continuous_fst.comp hsP)).prodMk
      ((continuous_snd.comp hsP).subtype_mk _)⟩
  have hcU : ∀ z : I × U, cylinderProj s (c (σ z.1, z.2)) ∈ U := fun z => by
    change (s.proj (c (σ z.1, z.2))).2 ∈ U
    rw [hcs]
    exact z.2.2
  let c' : C(I × U, P) := ⟨fun z => ⟨c (σ z.1, z.2), hcU z⟩,
    (c.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hc' : IsOrbitSection G r c' := by
    refine ⟨fun g w => ?_, fun z => ?_, fun w => ?_⟩
    · have h := s.proj_smul g (w : W)
      exact Prod.ext (congrArg (fun q => σ q.1) h) (Subtype.ext (congrArg Prod.snd h))
    · have h := hcs (σ z.1, z.2)
      exact Prod.ext ((congrArg (fun q => σ q.1) h).trans (symm_symm z.1))
        (Subtype.ext (congrArg Prod.snd h))
    · have h : s.proj (c' (r w)) = s.proj w := by
        change s.proj (c (σ (σ (s.proj w).1), ⟨(s.proj w).2, w.2⟩)) = s.proj w
        rw [hcs, symm_symm]
      obtain ⟨g, hg⟩ := SpaceOver.exists_smul_eq_of_proj_eq s h
      exact ⟨g, Subtype.ext hg⟩
  have hstab : ∀ z, stabilizer G (c' z) = stabilizer G (c (σ z.1, z.2)) := fun z =>
    SubMulAction.stabilizer_of_subMul (c' z)
  obtain ⟨Θ, hΘG, hΘr, -⟩ := exists_cylinderChart hHK hH hK hc'
    (fun z hz => by
      rw [hstab]
      refine hcH _ fun h0 => hz ?_
      change σ z.1 = 0 at h0
      rw [← symm_symm z.1, h0, symm_zero])
    (fun u => by rw [hstab, symm_one]; exact hcK u)
  refine ⟨BundleChart.mk U hU Θ fun z => congrArg (fun q => (q.2 : B)) (hΘr z.1 z.2),
    ⟨fun g m u => congrArg Subtype.val (hΘG g m u), fun m u => ?_⟩, rfl⟩
  have h := congrArg Prod.fst (hΘr m u)
  change σ (s.proj (Θ (m, u))).1 = height π₀ m at h
  change (s.proj (Θ (m, u))).1 = σ (height π₀ m)
  rw [← h, symm_symm]

include hH hK in
/-- **The bundle of mapping cylinders** (Bredon, *Introduction to Compact Transformation Groups*,
p. 243). Let `G` be compact, `H ⊆ K` closed, and let `W` be a Hausdorff `G`-space over `I × B`
with local cross sections with isotropy groups `K` over `0 × B` and `H` elsewhere. Then
`p : W → B` is a bundle with fiber `M_π` and structure group `T = Homeo_I^G(M_π)`. -/
theorem isStructureBundle_cylinderCharts_of_hasCylinderSections (hs : HasCylinderSections H K s) :
    IsStructureBundle (fun (m : Mπ) (t : straighteningGroup hHK) => t⁻¹ • m) (cylinderProj s)
      (cylinderCharts hHK s) :=
  isStructureBundle_cylinderCharts hHK s fun b => by
    obtain ⟨U, hU, hb, c, hcs, hcH, hcK⟩ := hs b
    obtain ⟨φ, hφ, rfl⟩ := exists_mem_cylinderCharts hHK s hH hK hU c hcs hcH hcK
    exact ⟨φ, hφ, hb⟩

/-! ### The frame bundle -/

omit [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- A frame of the bundle of mapping cylinders lies over `I × B` as `M_π` lies over `I`. -/
theorem proj_cylinderFrame (y : FrameBundle (straighteningGroup hHK) (cylinderCharts hHK s))
    (m : Mπ) : s.proj (FrameBundle.frame y m) = (σ (height π₀ m), FrameBundle.proj y) := by
  refine Prod.ext ?_ (FrameBundle.proj_frame y m)
  refine FrameBundle.comp_frame (d := fun w => (s.proj w).1) (c := fun m => σ (height π₀ m))
    (fun _ (hφ : _ ∈ cylinderCharts hHK s) m u => hφ.2 m u) (fun t m => ?_) y m
  change σ (height π₀ ((t : Mπ ≃ₜ Mπ) m)) = σ (height π₀ m)
  rw [(mem_equivariantHomeomorphOver.1 t.2).2 m]

omit [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- The frames of the bundle of mapping cylinders are equivariant. -/
theorem cylinderFrame_smul (y : FrameBundle (straighteningGroup hHK) (cylinderCharts hHK s))
    (g : G) (m : Mπ) : FrameBundle.frame y (g • m) = g • FrameBundle.frame y m :=
  FrameBundle.frame_smul_left (fun _ (hφ : _ ∈ cylinderCharts hHK s) g m u => hφ.1 g m u)
    (fun g t m => (mem_equivariantHomeomorphOver.1 t.2).1 g m) y g m

include hH hK in
/-- **`W ≅ M_π ×_T Y`** (Bredon, *Introduction to Compact Transformation Groups*, p. 243). Let `G`
be compact, `H ⊆ K` closed, and let `W` be a Hausdorff `G`-space over `I × B` with local cross
sections with isotropy groups `K` over `0 × B` and `H` elsewhere. Let `T = Homeo_I^G(M_π)` and let
`Y → B` be the frame bundle of `W → B`. Then `Y → B` is a principal `T`-bundle, and
`[m, y] ↦ y(m)` is a homeomorphism `M_π ×_T Y ≅ W`, equivariant and over `I × B`
(`[m, y] ↦ (1 - height(m), b)` for `y` over `b`). -/
theorem exists_cylinderFrame (hs : HasCylinderSections H K s) :
    HasEquivariantCharts (straighteningGroup hHK)
        (frameProj (straighteningGroup hHK) (cylinderCharts hHK s)) ∧
      ∃ e : BalancedProduct (straighteningGroup hHK) Mπ
          (FrameBundle (straighteningGroup hHK) (cylinderCharts hHK s)) ≃ₜ W,
        ∀ (m : Mπ) (y : FrameBundle (straighteningGroup hHK) (cylinderCharts hHK s)),
          e (BalancedProduct.mk _ m y) = FrameBundle.frame y m ∧
          (∀ g : G, e (BalancedProduct.mk _ (g • m) y) = g • e (BalancedProduct.mk _ m y)) ∧
          s.proj (e (BalancedProduct.mk _ m y)) = (σ (height π₀ m), FrameBundle.proj y) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  have hΦ := isStructureBundle_cylinderCharts_of_hasCylinderSections hHK s hH hK hs
  have hT := isEmbedding_actionMap_homeomorphSubgroup (straighteningGroup hHK)
  refine ⟨hasEquivariantCharts_frameBundle hΦ hT, frameEquiv hΦ, fun m y =>
    ⟨frameEquiv_mk hΦ m y, fun g => ?_, ?_⟩⟩
  · rw [frameEquiv_mk, frameEquiv_mk, cylinderFrame_smul]
  · rw [frameEquiv_mk, proj_cylinderFrame]

end Bundle

end TopComb
