module

public import TopComb.TransformationGroups.EquivariantHomeomorphGroup
public import TopComb.TransformationGroups.CodimensionOneCompact
public import TopComb.Cech.MappingCylinder

/-!
# The mapping cylinder `M_π` and the group `Homeo_I^G(M_π)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.4
(pp. 238–239). For closed subgroups `H ⊆ K` of a compact group `G`, `M_π` is the mapping cylinder
of the canonical map `π : G/H → G/K` (`TauCeti.MappingCylinder`, the cylinder `I × G/H` glued to
`G/K` along `(1, x) ↦ π x`; the book's parameter `t` of `I = M_π*` is `1 - height`). The group
`Homeo_I^G(M_π)` of equivariant self-homeomorphisms over `I` is
`TopComb.straighteningGroup hHK`, a subgroup of `M_π ≃ₜ M_π` with the compact-open topology.

General facts on mapping cylinders `M_f` of `f : X → Y`:
* `TopComb.MappingCylinder.raise`: the map `([s, x], w) ↦ [max s w, x]`, fixing the base;
* `TopComb.MappingCylinder.cylCoord`: the coordinate in `X` of a point of height `< 1`, continuous
  on the open set of such points;
* `TopComb.MappingCylinder.nhds_mkBase`: for compact `X` and Hausdorff `Y`, the neighbourhoods of a
  point `y` of the base are the preimages of the neighbourhoods of `(1, y)` under
  `(height, proj) : M_f → I × Y`.

For `M_π`:
* `TopComb.straighteningHom`: the action of `N(H) ∩ N(K)` on `M_π` by right translations, a
  homomorphism into `Homeo_I^G(M_π)` with kernel `H` (`TopComb.straighteningHom_ker`);
* `TopComb.straightSections`: the cross sections `σ : I → M_π` of the orbit map with isotropy
  group `H` over `[0, 1)` and `K` at `1`, with the compact-open topology;
* `TopComb.sectionHomeomorph`: **the cross-section model** (p. 239): `φ ↦ φ ∘ J`, `J` the cross
  section of identity cosets, is a homeomorphism from `Homeo_I^G(M_π)` onto the space of these
  cross sections; its inverse sends `σ` to the map `[t, g H] ↦ g σ(t)` (Theorem I.3.4).
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

namespace MappingCylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-! ### Raising points of a mapping cylinder -/

variable (f) in
/-- The map raising every point of the cylinder to height at least `w` and fixing the base. -/
def raiseAt (w : I) : C(TauCeti.MappingCylinder f, TauCeti.MappingCylinder f) :=
  lift ((mkCyl f).comp ⟨fun q : I × X => (max q.1 w, q.2), by fun_prop⟩) (mkBase f) fun x => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, max_eq_left le_one', mkCyl_one]

theorem raiseAt_mkCyl (w : I) (p : I × X) : raiseAt f w (mkCyl f p) = mkCyl f (max p.1 w, p.2) :=
  lift_mkCyl _ p

theorem raiseAt_mkBase (w : I) (y : Y) : raiseAt f w (mkBase f y) = mkBase f y :=
  lift_mkBase _ y

variable (f) in
/-- **Raising points of a mapping cylinder**: `(w, [s, x]) ↦ [max s w, x]`, fixing the base, as a
map of `I × M_f`. -/
def raise : C(I × TauCeti.MappingCylinder f, TauCeti.MappingCylinder f) where
  toFun p := raiseAt f p.1 p.2
  continuous_toFun := by
    refine (TauCeti.MappingCylinder.continuous_prod_iff (Z := I)).2 ⟨?_, ?_⟩
    · simp only [raiseAt_mkCyl]
      exact (mkCyl f).continuous.comp
        (((continuous_fst.comp continuous_snd).max continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))
    · simp only [raiseAt_mkBase]
      exact (mkBase f).continuous.comp continuous_snd

@[simp]
theorem raise_mkCyl (w : I) (p : I × X) : raise f (w, mkCyl f p) = mkCyl f (max p.1 w, p.2) :=
  raiseAt_mkCyl w p

@[simp]
theorem raise_mkBase (w : I) (y : Y) : raise f (w, mkBase f y) = mkBase f y :=
  raiseAt_mkBase w y

theorem height_raise (w : I) (m : TauCeti.MappingCylinder f) :
    height f (raise f (w, m)) = max (height f m) w := by
  induction m using ind with
  | cyl q => rw [raise_mkCyl, height_mkCyl, height_mkCyl]
  | base y => rw [raise_mkBase, height_mkBase, max_eq_left le_one']

theorem proj_raise (w : I) (m : TauCeti.MappingCylinder f) :
    proj f (raise f (w, m)) = proj f m := by
  induction m using ind with
  | cyl q => rw [raise_mkCyl, proj_mkCyl, proj_mkCyl]
  | base y => rw [raise_mkBase]

/-- Raising a point to a height below its own height does not move it. -/
theorem raise_of_le {w : I} {m : TauCeti.MappingCylinder f} (h : w ≤ height f m) :
    raise f (w, m) = m := by
  induction m using ind with
  | cyl q =>
    rw [height_mkCyl] at h
    rw [raise_mkCyl, max_eq_left h]
  | base y => rw [raise_mkBase]

/-! ### The open part of a mapping cylinder -/

theorem isOpen_height_lt_one :
    IsOpen {m : TauCeti.MappingCylinder f | (height f m : ℝ) < 1} :=
  isOpen_lt (continuous_subtype_val.comp (height f).continuous) continuous_const

theorem height_lt_one_of_mkCyl {u : I} (hu : (u : ℝ) < 1) (x : X) :
    (height f (mkCyl f (u, x)) : ℝ) < 1 := by
  rwa [height_mkCyl]

variable [Nonempty X]

open scoped Classical in
variable (f) in
/-- The coordinate in `X` of a point `[s, x]` of the mapping cylinder with `s < 1` (an arbitrary
point of `X` for the points of the base). -/
def cylCoord (m : TauCeti.MappingCylinder f) : X :=
  if h : ∃ x, (height f m : ℝ) < 1 ∧ mkCyl f (height f m, x) = m then h.choose
  else Classical.arbitrary X

theorem cylCoord_mkCyl {u : I} (hu : (u : ℝ) < 1) (x : X) : cylCoord f (mkCyl f (u, x)) = x := by
  have h : ∃ x', (height f (mkCyl f (u, x)) : ℝ) < 1 ∧
      mkCyl f (height f (mkCyl f (u, x)), x') = mkCyl f (u, x) :=
    ⟨x, height_lt_one_of_mkCyl hu x, by rw [height_mkCyl]⟩
  rw [cylCoord, dite_eq_left h]
  exact congrArg Prod.snd (eq_of_mkCyl_eq hu h.choose_spec.2)

theorem mkCyl_height_cylCoord {m : TauCeti.MappingCylinder f} (hm : (height f m : ℝ) < 1) :
    mkCyl f (height f m, cylCoord f m) = m := by
  rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨⟨u, x⟩, hp, rfl⟩
  · rw [height_mkBase] at hm
    exact absurd hm (by simp)
  · rw [height_mkCyl, cylCoord_mkCyl hp]

theorem proj_eq_cylCoord {m : TauCeti.MappingCylinder f} (hm : (height f m : ℝ) < 1) :
    proj f m = f (cylCoord f m) := by
  conv_lhs => rw [← mkCyl_height_cylCoord hm]
  rw [proj_mkCyl]

/-- The coordinate is continuous on the open part of the cylinder. -/
theorem continuousOn_cylCoord :
    ContinuousOn (cylCoord f) {m : TauCeti.MappingCylinder f | (height f m : ℝ) < 1} := by
  rw [continuousOn_open_iff isOpen_height_lt_one]
  intro t ht
  have : {m : TauCeti.MappingCylinder f | (height f m : ℝ) < 1} ∩ cylCoord f ⁻¹' t =
      mkCyl f '' ({p : I × X | (p.1 : ℝ) < 1} ∩ Prod.snd ⁻¹' t) := by
    ext m
    constructor
    · rintro ⟨hm, hmt⟩
      exact ⟨(height f m, cylCoord f m), ⟨hm, hmt⟩, mkCyl_height_cylCoord hm⟩
    · rintro ⟨⟨u, x⟩, ⟨hp, hpt⟩, rfl⟩
      exact ⟨height_lt_one_of_mkCyl hp x, by
        rw [mem_preimage, cylCoord_mkCyl hp]
        exact hpt⟩
  rw [this]
  exact isOpen_image_mkCyl (isOpen_lt_one.inter (ht.preimage continuous_snd)) fun p hp => hp.1

/-! ### Neighbourhoods of the base -/

omit [Nonempty X] in
/-- **Neighbourhoods of points of the base.** For compact `X` and Hausdorff `Y`, a neighbourhood
of a point `y` of the base of `M_f` contains the points `m` with `height m` near `1` and
`proj m` near `y`. -/
theorem nhds_mkBase [CompactSpace X] [T2Space Y] (y : Y) :
    𝓝 (mkBase f y) =
      comap (fun m : TauCeti.MappingCylinder f => (height f m, proj f m)) (𝓝 (1, y)) := by
  refine le_antisymm ?_ ?_
  · have h := (((height f).continuous.prodMk (proj f).continuous).tendsto (mkBase f y))
    rw [height_mkBase, proj_mkBase] at h
    exact h.le_comap
  intro O hO
  obtain ⟨O', hO'O, hO', hyO'⟩ := mem_nhds_iff.1 hO
  have hc : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage f.continuous).isCompact
  have hsub : ({1} : Set I) ×ˢ (f ⁻¹' {y}) ⊆ mkCyl f ⁻¹' O' := by
    rintro ⟨u, x⟩ ⟨hu, hx⟩
    obtain rfl : u = 1 := hu
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [mem_preimage, mkCyl_one, hx]
    exact hyO'
  obtain ⟨a, N, ha, hN, h1a, hyN, haN⟩ := generalized_tube_lemma isCompact_singleton hc
    (hO'.preimage (mkCyl f).continuous) hsub
  have hW : IsOpen ((f '' Nᶜ)ᶜ ∩ mkBase f ⁻¹' O') :=
    (hN.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl.inter
      (hO'.preimage (mkBase f).continuous)
  refine ⟨a ×ˢ ((f '' Nᶜ)ᶜ ∩ mkBase f ⁻¹' O'),
    prod_mem_nhds (ha.mem_nhds (h1a rfl)) (hW.mem_nhds ⟨?_, hyO'⟩), ?_⟩
  · rintro ⟨x, hx, hfx⟩
    exact hx (hyN hfx)
  · intro m hm
    apply hO'O
    obtain ⟨hma, hmN, hmO⟩ := hm
    rcases eq_mkBase_or_eq_mkCyl m with ⟨z, rfl⟩ | ⟨⟨u, x⟩, -, rfl⟩
    · simpa only [mem_preimage, proj_mkBase] using hmO
    · have hmN' : proj f (mkCyl f (u, x)) ∈ (f '' Nᶜ)ᶜ := hmN
      have hma' : height f (mkCyl f (u, x)) ∈ a := hma
      rw [proj_mkCyl] at hmN'
      rw [height_mkCyl] at hma'
      have hx : x ∈ N := by
        by_contra hx
        exact hmN' ⟨x, hx, rfl⟩
      exact haN ⟨hma', hx⟩

end MappingCylinder

open MappingCylinder

/-! ### Fixed cosets -/

section Fixed

variable {G : Type*} [Group G]

/-- The cosets `g H` fixed by `H`, that is, `N(H)/H ⊆ G/H`. -/
def fixedCosets (H : Subgroup G) : Set (G ⧸ H) := {x | ∀ h ∈ H, h • x = x}

theorem mk_mem_fixedCosets_iff_conj {H : Subgroup G} {g : G} :
    (g : G ⧸ H) ∈ fixedCosets H ↔ ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
  have key : ∀ h : G, h • (g : G ⧸ H) = g ↔ g⁻¹ * h⁻¹ * g ∈ H := fun h => by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    simp [mul_assoc]
  constructor
  · intro hg h hh
    simpa using (key h⁻¹).1 (hg _ (H.inv_mem hh))
  · intro hg h hh
    exact (key h).2 (hg _ (H.inv_mem hh))

/-- The isotropy group of `g H` is `H` exactly when `g ∈ N(H)`. -/
theorem stabilizer_mk_eq_iff {H : Subgroup G} {g : G} :
    stabilizer G (g : G ⧸ H) = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  have hmem : ∀ k : G, k ∈ stabilizer G (g : G ⧸ H) ↔ g⁻¹ * k * g ∈ H := fun k => by
    rw [mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      ← H.inv_mem_iff]
    simp [mul_assoc]
  constructor
  · intro h
    rw [Subgroup.mem_normalizer_iff]
    intro k
    have := hmem (g * k * g⁻¹)
    rw [h] at this
    rw [this]
    simp [mul_assoc]
  · intro hg
    ext k
    rw [hmem]
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) k)
    rw [inv_inv] at this
    exact this.symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- For closed `H` in a compact group, the coset `g H` is fixed by `H` exactly when `g ∈ N(H)`
(Proposition 0.1.9). -/
theorem mk_mem_fixedCosets_iff {H : Subgroup G} (hH : IsClosed (H : Set G)) {g : G} :
    (g : G ⧸ H) ∈ fixedCosets H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [mk_mem_fixedCosets_iff_conj, ← Subgroup.inv_mem_iff,
    mem_normalizer_iff_forall_conj_mem hH, inv_inv]

theorem stabilizer_eq_of_mem_fixedCosets {H : Subgroup G} (hH : IsClosed (H : Set G))
    {x : G ⧸ H} (hx : x ∈ fixedCosets H) : stabilizer G x = H := by
  induction x using QuotientGroup.induction_on with
  | H g => exact stabilizer_mk_eq_iff.2 ((mk_mem_fixedCosets_iff hH).1 hx)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem mem_fixedCosets_of_stabilizer_eq {H : Subgroup G} {x : G ⧸ H}
    (hx : stabilizer G x = H) : x ∈ fixedCosets H := fun h hh => by
  rw [← hx] at hh
  exact hh

omit [CompactSpace G] in
theorem isClosed_fixedCosets {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed (fixedCosets H) := by
  have : IsClosed (H : Set G) := hH
  have : fixedCosets H = ⋂ h ∈ H, {x : G ⧸ H | h • x = x} := by
    ext x
    simp [fixedCosets]
  rw [this]
  exact isClosed_biInter fun h _ =>
    isClosed_eq (continuous_const_smul h) continuous_id

end Fixed

/-! ### The mapping cylinder `M_π` -/

section Cylinder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (hHK : H ≤ K)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- **The group `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact Transformation Groups*,
Section V.4, p. 238): the equivariant self-homeomorphisms of the mapping cylinder `M_π` of
`π : G/H → G/K` over `I`, that is, commuting with the height `M_π → I`. -/
abbrev straighteningGroup : Subgroup (Mπ ≃ₜ Mπ) :=
  equivariantHomeomorphOver G (height π₀)

theorem stabilizer_mkCyl {u : I} (hu : (u : ℝ) < 1) (x : G ⧸ H) :
    stabilizer G (mkCyl π₀ (u, x)) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, MappingCylinder.smul_mkCyl]
  exact ⟨fun h => congrArg Prod.snd (eq_of_mkCyl_eq hu h), fun h => by rw [h]⟩

theorem stabilizer_mkBase (y : G ⧸ K) : stabilizer G (mkBase π₀ y) = stabilizer G y := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, MappingCylinder.smul_mkBase, mkBase_inj]

/-- The height is invariant under `G`. -/
theorem height_smul (g : G) (m : Mπ) : height π₀ (g • m) = height π₀ m := by
  induction m using ind with
  | cyl q => rw [MappingCylinder.smul_mkCyl, height_mkCyl, height_mkCyl]
  | base y => rw [MappingCylinder.smul_mkBase, height_mkBase, height_mkBase]

/-- Points of `M_π` of the same height lie in the same orbit. -/
theorem exists_smul_eq_of_height_eq {m m' : Mπ} (h : height π₀ m = height π₀ m') :
    ∃ g : G, g • m = m' := by
  obtain ⟨t, a, rfl⟩ := exists_mkCyl_eq hHK m
  obtain ⟨t', b, rfl⟩ := exists_mkCyl_eq hHK m'
  rw [height_mkCyl, height_mkCyl] at h
  subst h
  refine ⟨b * a⁻¹, ?_⟩
  rw [MappingCylinder.smul_mkCyl, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]

/-! ### The action of `N(H) ∩ N(K)` -/

/-- Right translation by `n ∈ N(H) ∩ N(K)` on `M_π`: `[t, g H] ↦ [t, g n⁻¹ H]`,
`g K ↦ g n⁻¹ K`. -/
def cylinderTranslate (n : G) (hnH : n ∈ Subgroup.normalizer (H : Set G))
    (hnK : n ∈ Subgroup.normalizer (K : Set G)) : C(Mπ, Mπ) :=
  lift ((mkCyl π₀).comp ((ContinuousMap.id I).prodMap
      (homogeneousMap H H n (conj_mem_of_mem_normalizer H hnH)).toContinuousMap))
    ((mkBase π₀).comp (homogeneousMap K K n (conj_mem_of_mem_normalizer K hnK)).toContinuousMap)
    fun x => by
      induction x using QuotientGroup.induction_on with
      | H g =>
        change mkCyl π₀ (1, homogeneousMap H H n _ (g : G ⧸ H)) = _
        rw [mkCyl_one]
        rfl

@[simp]
theorem cylinderTranslate_mkCyl (n : G) (hnH : n ∈ Subgroup.normalizer (H : Set G))
    (hnK : n ∈ Subgroup.normalizer (K : Set G)) (t : I) (g : G) :
    cylinderTranslate hHK n hnH hnK (mkCyl π₀ (t, (g : G ⧸ H))) =
      mkCyl π₀ (t, ((g * n⁻¹ : G) : G ⧸ H)) :=
  lift_mkCyl _ _

@[simp]
theorem cylinderTranslate_mkBase (n : G) (hnH : n ∈ Subgroup.normalizer (H : Set G))
    (hnK : n ∈ Subgroup.normalizer (K : Set G)) (g : G) :
    cylinderTranslate hHK n hnH hnK (mkBase π₀ (g : G ⧸ K)) = mkBase π₀ ((g * n⁻¹ : G) : G ⧸ K) :=
  lift_mkBase _ _

theorem cylinderTranslate_mul (n n' : G) (hnH : n ∈ Subgroup.normalizer (H : Set G))
    (hnK : n ∈ Subgroup.normalizer (K : Set G)) (hnH' : n' ∈ Subgroup.normalizer (H : Set G))
    (hnK' : n' ∈ Subgroup.normalizer (K : Set G)) (m : Mπ) :
    cylinderTranslate hHK (n * n') (Subgroup.mul_mem _ hnH hnH') (Subgroup.mul_mem _ hnK hnK') m =
      cylinderTranslate hHK n hnH hnK (cylinderTranslate hHK n' hnH' hnK' m) := by
  obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
  simp only [cylinderTranslate_mkCyl, mul_inv_rev, mul_assoc]

theorem cylinderTranslate_one (m : Mπ) :
    cylinderTranslate hHK 1 (Subgroup.one_mem _) (Subgroup.one_mem _) m = m := by
  obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
  simp only [cylinderTranslate_mkCyl, inv_one, mul_one]

/-- Right translation by `n ∈ N(H) ∩ N(K)` on `M_π`, as a homeomorphism. -/
def cylinderTranslateHomeomorph
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) : Mπ ≃ₜ Mπ where
  toFun := cylinderTranslate hHK n (Subgroup.mem_inf.1 n.2).1 (Subgroup.mem_inf.1 n.2).2
  invFun := cylinderTranslate hHK (n⁻¹ : G) (Subgroup.inv_mem _ (Subgroup.mem_inf.1 n.2).1)
    (Subgroup.inv_mem _ (Subgroup.mem_inf.1 n.2).2)
  left_inv m := by
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    simp only [cylinderTranslate_mkCyl, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  right_inv m := by
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    simp only [cylinderTranslate_mkCyl, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  continuous_toFun :=
    (cylinderTranslate hHK n (Subgroup.mem_inf.1 n.2).1 (Subgroup.mem_inf.1 n.2).2).continuous
  continuous_invFun :=
    (cylinderTranslate hHK (n⁻¹ : G) (Subgroup.inv_mem _ (Subgroup.mem_inf.1 n.2).1)
      (Subgroup.inv_mem _ (Subgroup.mem_inf.1 n.2).2)).continuous

theorem cylinderTranslateHomeomorph_apply
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (m : Mπ) :
    cylinderTranslateHomeomorph hHK n m =
      cylinderTranslate hHK n (Subgroup.mem_inf.1 n.2).1 (Subgroup.mem_inf.1 n.2).2 m :=
  rfl

theorem cylinderTranslateHomeomorph_mem
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    cylinderTranslateHomeomorph hHK n ∈ straighteningGroup hHK := by
  refine ⟨fun g m => ?_, fun m => ?_⟩
  · obtain ⟨t, a, rfl⟩ := exists_mkCyl_eq hHK m
    simp only [cylinderTranslateHomeomorph_apply, MappingCylinder.smul_mkCyl,
      MulAction.Quotient.smul_mk, smul_eq_mul, cylinderTranslate_mkCyl, mul_assoc]
  · obtain ⟨t, a, rfl⟩ := exists_mkCyl_eq hHK m
    simp only [cylinderTranslateHomeomorph_apply, cylinderTranslate_mkCyl, height_mkCyl]

/-- **The action of `N(H) ∩ N(K)` on `M_π`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 238): `n` acts by right translation `R_n` on `G/H` and on `G/K`, giving a homomorphism
`N(H) ∩ N(K) → Homeo_I^G(M_π)` with kernel `H` (`straighteningHom_ker`), hence a monomorphism of
`[N(H) ∩ N(K)]/H` into `Homeo_I^G(M_π)`. -/
def straighteningHom :
    ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) →*
      straighteningGroup hHK where
  toFun n := ⟨cylinderTranslateHomeomorph hHK n, cylinderTranslateHomeomorph_mem hHK n⟩
  map_one' := Subtype.ext (Homeomorph.ext fun m => cylinderTranslate_one hHK m)
  map_mul' n n' := Subtype.ext (Homeomorph.ext fun m =>
    cylinderTranslate_mul hHK n n' (Subgroup.mem_inf.1 n.2).1 (Subgroup.mem_inf.1 n.2).2
      (Subgroup.mem_inf.1 n'.2).1 (Subgroup.mem_inf.1 n'.2).2 m)

@[simp]
theorem straighteningHom_apply_mkCyl
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (t : I) (g : G) :
    (straighteningHom hHK n).1 (mkCyl π₀ (t, (g : G ⧸ H))) =
      mkCyl π₀ (t, ((g * (n : G)⁻¹ : G) : G ⧸ H)) :=
  cylinderTranslate_mkCyl hHK _ _ _ t g

@[simp]
theorem straighteningHom_apply_mkBase
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (g : G) :
    (straighteningHom hHK n).1 (mkBase π₀ (g : G ⧸ K)) = mkBase π₀ ((g * (n : G)⁻¹ : G) : G ⧸ K) :=
  cylinderTranslate_mkBase hHK _ _ _ g

/-- The kernel of the action of `N(H) ∩ N(K)` on `M_π` is `H`. -/
theorem straighteningHom_ker :
    (straighteningHom hHK).ker =
      H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hn
    have := congrArg (fun φ : straighteningGroup hHK => φ.1 (mkCyl π₀ (0, ((1 : G) : G ⧸ H)))) hn
    simp only [straighteningHom_apply_mkCyl, one_mul, OneMemClass.coe_one,
      Homeomorph.one_apply] at this
    have h2 := congrArg Prod.snd (eq_of_mkCyl_eq (by simp) this)
    simpa using QuotientGroup.eq.1 h2
  · intro hn
    refine Subtype.ext (Homeomorph.ext fun m => ?_)
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    rw [straighteningHom_apply_mkCyl]
    change mkCyl π₀ (t, ((g * (n : G)⁻¹ : G) : G ⧸ H)) = mkCyl π₀ (t, (g : G ⧸ H))
    congr 2
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using H.inv_mem hn)

/-! ### Cross sections -/

/-- The points of `M_π` with isotropy group `H` (at height `< 1`) or `K` (on the base): the
points `[t, n H]`, `n ∈ N(H)`, and `n K`, `n ∈ N(K)`. -/
def straightPoints : Set Mπ :=
  {m | ((height π₀ m : ℝ) < 1 → stabilizer G m = H) ∧ (height π₀ m = 1 → stabilizer G m = K)}

/-- **The cross sections `τ : I → M_π`** of the orbit map with isotropy group `H` over `[0, 1)`
and `K` at `1` (Bredon, *Introduction to Compact Transformation Groups*, p. 239), with the
compact-open topology of `C(I, M_π)`. -/
def straightSections : Set C(I, Mπ) :=
  {τ | ∀ u, height π₀ (τ u) = u ∧ τ u ∈ straightPoints hHK}

theorem mem_straightSections {τ : C(I, Mπ)} :
    τ ∈ straightSections hHK ↔ ∀ u, height π₀ (τ u) = u ∧ τ u ∈ straightPoints hHK :=
  Iff.rfl

/-- The cross section `J` of identity cosets: `J(t) = [t, H]`. -/
def identitySection : C(I, Mπ) :=
  (mkCyl π₀).comp ⟨fun u => (u, ((1 : G) : G ⧸ H)), by fun_prop⟩

omit [IsTopologicalGroup G] in
@[simp]
theorem identitySection_apply (u : I) :
    identitySection hHK u = mkCyl π₀ (u, ((1 : G) : G ⧸ H)) :=
  rfl

theorem stabilizer_identitySection_one :
    stabilizer G (identitySection hHK 1) = K := by
  rw [identitySection_apply, mkCyl_one, stabilizer_mkBase]
  exact stabilizer_mk_eq_iff.2 (Subgroup.one_mem _) |>.trans rfl

theorem identitySection_mem : identitySection hHK ∈ straightSections hHK := by
  refine (mem_straightSections hHK).2 fun u => ?_
  refine ⟨height_mkCyl _, fun hu => ?_, fun hu => ?_⟩
  · rw [identitySection_apply, height_mkCyl] at hu
    rw [identitySection_apply, stabilizer_mkCyl hHK hu]
    exact stabilizer_mk_eq_iff.2 (Subgroup.one_mem _)
  · rw [identitySection_apply, height_mkCyl] at hu
    obtain rfl : u = 1 := hu
    exact stabilizer_identitySection_one hHK

/-- An equivariant map preserves isotropy groups when it is injective. -/
theorem stabilizer_apply_of_mem {φ : Mπ ≃ₜ Mπ} (hφ : φ ∈ equivariantHomeomorphSubgroup G Mπ)
    (m : Mπ) : stabilizer G (φ m) = stabilizer G m := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hφ g m]
  exact φ.injective.eq_iff

/-- The cross section `φ ∘ J` of an element `φ` of `Homeo_I^G(M_π)`. -/
theorem comp_identitySection_mem {φ : Mπ ≃ₜ Mπ} (hφ : φ ∈ straighteningGroup hHK) :
    (φ : C(Mπ, Mπ)).comp (identitySection hHK) ∈ straightSections hHK := by
  refine (mem_straightSections hHK).2 fun u => ?_
  have hu := identitySection_mem hHK u
  have hs := stabilizer_apply_of_mem hHK hφ.1 (identitySection hHK u)
  have hh : height π₀ (φ (identitySection hHK u)) = height π₀ (identitySection hHK u) := hφ.2 _
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
  refine ⟨hh.trans hu.1, fun h => ?_, fun h => ?_⟩
  · rw [hs]
    exact hu.2.1 (hh ▸ h)
  · rw [hs]
    exact hu.2.2 (hh ▸ h)

variable [CompactSpace G]

section Sweep

variable {hHK} {τ : C(I, TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)}
  (hτ : τ ∈ straightSections hHK)
include hτ

omit [CompactSpace G] in
theorem le_stabilizer_of_mem_straightSections (u : I) : H ≤ stabilizer G (τ u) := by
  by_cases hu : (u : ℝ) < 1
  · rw [(hτ u).2.1 (by rw [(hτ u).1]; exact hu)]
  · have h1 : u = 1 := le_antisymm le_one' (not_lt.1 (by simpa using hu))
    rw [(hτ u).2.2 ((hτ u).1.trans h1)]
    exact hHK

omit [CompactSpace G] in
theorem stabilizer_one_of_mem_straightSections : stabilizer G (τ 1) = K :=
  (hτ 1).2.2 (hτ 1).1

omit [CompactSpace G] in
theorem stabilizer_of_mem_straightSections (u : I) (hu : u ≠ 1) : stabilizer G (τ u) = H :=
  (hτ u).2.1 (by rw [(hτ u).1]; exact unitInterval.lt_one_iff_ne_one.2 hu)

/-- The map `[t, g H] ↦ g τ(t)` of a cross section (Theorem I.3.4). -/
def sectionMap : C(Mπ, Mπ) :=
  sweepMap hHK τ (le_stabilizer_of_mem_straightSections hτ)
    (stabilizer_one_of_mem_straightSections hτ)

@[simp]
theorem sectionMap_mkCyl (t : I) (g : G) :
    sectionMap hτ (mkCyl π₀ (t, (g : G ⧸ H))) = g • τ t :=
  sweepMap_mkCyl _ _ _ _ t g

theorem sectionMap_smul (g : G) (m : Mπ) : sectionMap hτ (g • m) = g • sectionMap hτ m :=
  sweepMap_smul _ _ _ _ g m

theorem height_sectionMap (m : Mπ) : height π₀ (sectionMap hτ m) = height π₀ m := by
  obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
  rw [sectionMap_mkCyl, height_smul, (hτ t).1, height_mkCyl]

theorem bijective_sectionMap : Bijective (sectionMap hτ) := by
  refine ⟨sweepMap_injective hHK τ _ _ (fun s t hst => ?_) (stabilizer_of_mem_straightSections hτ),
    fun m => ?_⟩
  · obtain ⟨g, hg⟩ := Quotient.exact hst
    have := congrArg (height π₀) hg
    rw [height_smul, (hτ s).1, (hτ t).1] at this
    exact this.symm
  · obtain ⟨g, hg⟩ := exists_smul_eq_of_height_eq hHK
      (((hτ (height π₀ m)).1).trans rfl : height π₀ (τ (height π₀ m)) = height π₀ m)
    exact ⟨mkCyl π₀ (height π₀ m, (g : G ⧸ H)), by rw [sectionMap_mkCyl, hg]⟩

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

omit hτ [CompactSpace G] in
include hH hK in
theorem t2Space_cylinder : T2Space Mπ := by
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  infer_instance

/-- The equivariant homeomorphism `[t, g H] ↦ g τ(t)` of a cross section. -/
def sectionToHomeomorph : Mπ ≃ₜ Mπ :=
  haveI := MappingCylinder.compactSpace π₀
  haveI := t2Space_cylinder hH hK
  (equivariantHomeomorphOfBijective (sectionMap hτ) (bijective_sectionMap hτ)
    (sectionMap_smul hτ)).toHomeomorph

@[simp]
theorem sectionToHomeomorph_apply (m : Mπ) : sectionToHomeomorph hτ hH hK m = sectionMap hτ m :=
  rfl

theorem sectionToHomeomorph_mem : sectionToHomeomorph hτ hH hK ∈ straighteningGroup hHK :=
  ⟨sectionMap_smul hτ, height_sectionMap hτ⟩

end Sweep

/-! ### The cross-section model -/

section Model

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

/-- The cross section `φ ∘ J` of an element of `Homeo_I^G(M_π)`. -/
def toStraightSection (φ : straighteningGroup hHK) : straightSections hHK :=
  ⟨(φ.1 : C(Mπ, Mπ)).comp (identitySection hHK), comp_identitySection_mem hHK φ.2⟩

omit [CompactSpace G] in
theorem continuous_toStraightSection : Continuous (toStraightSection hHK) :=
  ((ContinuousMap.continuous_precomp (identitySection hHK)).comp
    (continuous_homeomorph_toContinuousMap.comp continuous_subtype_val)).subtype_mk _

/-- The element `[t, g H] ↦ g σ(t)` of `Homeo_I^G(M_π)` of a cross section `σ`. -/
def ofStraightSection (τ : straightSections hHK) : straighteningGroup hHK :=
  ⟨sectionToHomeomorph τ.2 hH hK, sectionToHomeomorph_mem τ.2 hH hK⟩

/-- The map `(t, g) ↦ [t, g H]`. -/
def cylinderQuotientMap : C(I × G, Mπ) :=
  (mkCyl π₀).comp ⟨fun p => (p.1, (p.2 : G ⧸ H)), by fun_prop⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem surjective_cylinderQuotientMap : Surjective (cylinderQuotientMap hHK) := by
  intro m
  obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
  exact ⟨(t, g), rfl⟩

theorem continuous_ofStraightSection : Continuous (ofStraightSection hHK hH hK) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  refine Continuous.subtype_mk ?_ _
  rw [continuous_homeomorph_iff, ContinuousMap.continuous_compactOpen]
  intro C hC U hU
  -- the maps `(t, g) ↦ g σ(t)`
  let Λ : straightSections hHK → C(I × G, Mπ) := fun τ =>
    ⟨fun p => p.2 • τ.1 p.1, continuous_snd.smul (τ.1.continuous.comp continuous_fst)⟩
  have hΛ : Continuous Λ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_snd.comp continuous_snd).smul (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
  have hC' : IsCompact (cylinderQuotientMap hHK ⁻¹' C) :=
    (hC.isClosed.preimage (cylinderQuotientMap hHK).continuous).isCompact
  have : {τ : straightSections hHK |
      MapsTo ((ofStraightSection hHK hH hK τ : Mπ ≃ₜ Mπ) : C(Mπ, Mπ)) C U} =
      Λ ⁻¹' {F | MapsTo F (cylinderQuotientMap hHK ⁻¹' C) U} := by
    ext τ
    simp only [mem_ofPred_eq, mem_preimage]
    constructor
    · intro h p hp
      have := h hp
      simpa [ofStraightSection, cylinderQuotientMap, Λ] using this
    · intro h m hm
      obtain ⟨p, rfl⟩ := surjective_cylinderQuotientMap hHK m
      have := h hm
      simpa [ofStraightSection, cylinderQuotientMap, Λ] using this
  have h2 := (ContinuousMap.isOpen_setOfPred_mapsTo hC' hU).preimage hΛ
  rw [← this] at h2
  exact h2

/-- **The cross-section model of `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 239). For a compact group `G` and closed subgroups `H ⊆ K`, the map
`φ ↦ φ ∘ J`, `J(t) = [t, H]`, is a homeomorphism from `Homeo_I^G(M_π)` onto the space of cross
sections `σ : I → M_π` with isotropy group `H` over `[0, 1)` and `K` at `1`, with the
compact-open topologies; the inverse sends `σ` to `[t, g H] ↦ g σ(t)` (Theorem I.3.4). -/
def sectionHomeomorph : straighteningGroup hHK ≃ₜ straightSections hHK where
  toFun := toStraightSection hHK
  invFun := ofStraightSection hHK hH hK
  left_inv φ := by
    refine Subtype.ext (Homeomorph.ext fun m => ?_)
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    change sectionMap _ _ = _
    rw [sectionMap_mkCyl]
    change g • φ.1 (identitySection hHK t) = _
    rw [← φ.2.1 g, identitySection_apply, MappingCylinder.smul_mkCyl,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  right_inv τ := by
    refine Subtype.ext (ContinuousMap.ext fun u => ?_)
    change sectionMap _ (identitySection hHK u) = _
    rw [identitySection_apply, sectionMap_mkCyl, one_smul]
  continuous_toFun := continuous_toStraightSection hHK
  continuous_invFun := continuous_ofStraightSection hHK hH hK

@[simp]
theorem sectionHomeomorph_apply_apply (φ : straighteningGroup hHK) (u : I) :
    (sectionHomeomorph hHK hH hK φ : C(I, Mπ)) u = φ.1 (identitySection hHK u) :=
  rfl

@[simp]
theorem sectionHomeomorph_symm_apply_mkCyl (τ : straightSections hHK) (t : I) (g : G) :
    ((sectionHomeomorph hHK hH hK).symm τ).1 (mkCyl π₀ (t, (g : G ⧸ H))) = g • τ.1 t :=
  sectionMap_mkCyl τ.2 t g

end Model

end Cylinder

end TopComb
