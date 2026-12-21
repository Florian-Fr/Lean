module

public import TopComb.GCW.Basic
public import TopComb.GCW.Adjunction
public import TopComb.TransformationGroups.SliceTheorem
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Fixed point sets of `G`-CW complexes

T. tom Dieck, *Transformation Groups*, Section II.1:

* **Exercise II.1.17.5**: for a subgroup `H`, the fixed point set `(Y ∪_f X)^H` of an attaching
  space of `G`-spaces is obtained from `Y^H` by attaching `X^H` along `f^H`
  (`TopComb.AdjunctionSpace.isClosedEmbedding_fixedMap`, `range_fixedMap`): the canonical map
  `Y^H ∪_{f^H} X^H → Y ∪_f X` is a closed embedding onto the fixed points, when `A`, `X^H` and
  `Y^H` are closed.
* **II(1.14)**: for a compact group `G` (a compact Lie group in the book), a closed subgroup `H`
  and a relative `G`-complex `(C, D)` in a Hausdorff `G`-space, `(C^H, D^H)` is a relative
  complex for the normalizer `NH`, with skeleta `X_n^H` (`TopComb.RelGCWComplex.fixedPoints`).
  On `X^H` the subgroup `H` acts trivially, so this is the book's `WH`-complex with
  `WH = NH/H`. The proof needs that `NH` has finitely many orbits on each `(G/K)^H`, which holds
  for compact Lie groups (Bredon, Corollary II.5.7,
  `TopComb.finite_orbitRel_fixedPointsNormalizer_of_lieGroup`); this is the hypothesis of
  `fixedPoints`, and `fixedPointsOfLieGroup` supplies it.

The `n`-cells of `X^H` come from the `n`-cells `G/K_j × Dⁿ` of `X`: `(G/K_j)^H × Dⁿ` is the disjoint
union, over the finitely many `NH`-orbits `NH • g K_j` in `(G/K_j)^H`, of the cells
`NH/(NH ∩ g K_j g⁻¹) × Dⁿ` with characteristic map `x ↦ g • φ_j x` (`GCellAttachment.fixedPoints`).
A subset of `X_n^H` is closed when its preimages in `G × Dⁿ` are; such a preimage is the union of
its part over `∂Dⁿ` and of the images of the preimages in `NH × K_j × Dⁿ` under
`(m, k, x) ↦ (m g k, x)`, compact by compactness of `G`, one for each orbit.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped ContDiff

namespace TopComb

universe u v w

/-! ### Exercise II.1.17.5: fixed points of attaching spaces -/

namespace AdjunctionSpace

/-- The subset `A^H = A ∩ X^H` of `X^H`. -/
def fixedBase {X : Type u} (H : Type w) [Group H] [MulAction H X] (A : Set X) :
    Set (fixedPoints H X) :=
  {x | (x : X) ∈ A}

variable {X : Type u} {Y : Type v} {A : Set X} {f : A → Y}
  {H : Type w} [Group H] [MulAction H X] [MulAction H Y]

/-- The map `f^H : A^H → Y^H`. -/
def fixedGluing (h : IsEquivariantGluing H A f) : fixedBase H A → fixedPoints H Y :=
  fun a ↦ ⟨f ⟨a.1.1, a.2⟩, fun k ↦ by
    have := h.map_smul k ⟨a.1.1, a.2⟩
    rw [← this]
    congr 2
    exact a.1.2 k⟩

variable (h : IsEquivariantGluing H A f)

/-- The canonical map `Y^H ∪_{f^H} X^H → Y ∪_f X`. -/
def fixedMap : AdjunctionSpace (fixedBase H A) (fixedGluing h) → AdjunctionSpace A f :=
  Quot.lift (Sum.elim (fun x ↦ inl (x : X)) fun y ↦ inr (y : Y)) (by
    rintro _ _ ⟨a⟩
    exact inl_coe (f := f) ⟨a.1.1, a.2⟩)

@[simp] theorem fixedMap_inl (x : fixedPoints H X) :
    fixedMap h (inl x) = inl (x : X) := rfl

@[simp] theorem fixedMap_inr (y : fixedPoints H Y) :
    fixedMap h (inr y) = inr (y : Y) := rfl

/-- Every point of `Y^H ∪_{f^H} X^H` is the image of a point of `X^H ∖ A` or of `Y^H`. -/
theorem fixed_inl_or_inr (z : AdjunctionSpace (fixedBase H A) (fixedGluing h)) :
    (∃ x : fixedPoints H X, (x : X) ∉ A ∧ inl x = z) ∨ ∃ y, inr y = z := by
  rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : (x : X) ∈ A
    · exact .inr ⟨_, (inl_coe (f := fixedGluing h) ⟨x, hx⟩).symm⟩
    · exact .inl ⟨x, hx, rfl⟩
  · exact .inr ⟨y, rfl⟩

theorem fixedMap_injective : Function.Injective (fixedMap h) := by
  intro z z' hzz
  rcases fixed_inl_or_inr h z with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases fixed_inl_or_inr h z' with ⟨x', hx', rfl⟩ | ⟨y', rfl⟩
  · simp only [fixedMap_inl] at hzz
    rw [Subtype.ext ((inl_eq_inl_iff hx).1 hzz)]
  · exact absurd hzz (inl_ne_inr hx _)
  · exact absurd hzz.symm (inl_ne_inr hx' _)
  · rw [Subtype.ext (inr_injective hzz)]

theorem range_fixedMap :
    letI := mulAction h
    range (fixedMap h) = fixedPoints H (AdjunctionSpace A f) := by
  let := mulAction h
  ext z
  constructor
  · rintro ⟨z, rfl⟩ k
    rcases fixed_inl_or_inr h z with ⟨x, -, rfl⟩ | ⟨y, rfl⟩
    · rw [fixedMap_inl, smul_inl, x.2 k]
    · rw [fixedMap_inr, smul_inr, y.2 k]
  · intro hz
    rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ A
      · rw [inl_eq_inr_of_mem hx] at hz ⊢
        refine ⟨inr ⟨_, fun k ↦ inr_injective (f := f) ?_⟩, rfl⟩
        rw [← smul_inr h, hz k]
      · refine ⟨inl ⟨x, fun k ↦ ?_⟩, rfl⟩
        have hk := hz k
        rw [smul_inl] at hk
        exact (inl_eq_inl_iff fun h' ↦ hx (by simpa using h.smul_mem k⁻¹ _ h')).1 hk
    · exact ⟨inr ⟨y, fun k ↦ inr_injective (f := f) (by rw [← smul_inr h, hz k])⟩, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_fixedMap : Continuous (fixedMap h) :=
  continuous_quot_lift _ ((continuous_inl.comp continuous_subtype_val).sumElim
    (continuous_inr.comp continuous_subtype_val))

/-- **Exercise II.1.17.5.** For closed `A`, `X^H`, `Y^H` and continuous `f`, the canonical map
`Y^H ∪_{f^H} X^H → Y ∪_f X` is a closed embedding; its range is `(Y ∪_f X)^H`
(`range_fixedMap`). -/
theorem isClosedEmbedding_fixedMap (hA : IsClosed A) (hf : Continuous f)
    (hX : IsClosed (fixedPoints H X)) (hY : IsClosed (fixedPoints H Y)) :
    IsClosedEmbedding (fixedMap h) := by
  refine .of_continuous_injective_isClosedMap (continuous_fixedMap h) (fixedMap_injective h)
    fun S hS ↦ ?_
  rw [isClosed_iff] at hS ⊢
  set T : Set Y := (↑) '' (inr ⁻¹' S : Set (fixedPoints H Y))
  have hT : IsClosed T := hY.isClosedMap_subtype_val _ hS.2
  have hr : inr ⁻¹' (fixedMap h '' S) = T := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rcases fixed_inl_or_inr h z with ⟨x, hx, rfl⟩ | ⟨y', rfl⟩
      · exact absurd hzy (inl_ne_inr hx _)
      · exact ⟨y', hz, inr_injective hzy⟩
    · rintro ⟨y', hy', rfl⟩
      exact ⟨_, hy', rfl⟩
  refine ⟨?_, hr ▸ hT⟩
  have hl : inl ⁻¹' (fixedMap h '' S) =
      (↑) '' (inl ⁻¹' S : Set (fixedPoints H X)) ∪ (↑) '' (f ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      by_cases hxA : x ∈ A
      · refine .inr ⟨⟨x, hxA⟩, ?_, rfl⟩
        rw [← hr]
        exact ⟨z, hz, hzx.trans (inl_eq_inr_of_mem hxA)⟩
      · rcases fixed_inl_or_inr h z with ⟨x', -, rfl⟩ | ⟨y', rfl⟩
        · exact .inl ⟨x', hz, ((inl_eq_inl_iff hxA).1 hzx.symm).symm⟩
        · exact absurd hzx.symm (inl_ne_inr hxA _)
    · rintro (⟨x', hx', rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨_, hx', rfl⟩
      · rw [← hr] at ha
        obtain ⟨z, hz, hza⟩ := ha
        exact ⟨z, hz, hza.trans (inl_coe a).symm⟩
  rw [hl]
  exact (hX.isClosedMap_subtype_val _ hS.1).union
    (hA.isClosedMap_subtype_val _ (hT.preimage hf))

end AdjunctionSpace

/-! ### Fixed points of the cells -/

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The fixed point set `X^H` is invariant under the normalizer of `H`. -/
theorem smul_mem_fixedPoints_subgroup_of_mem_normalizer {H : Subgroup G} {m : G}
    (hm : m ∈ Subgroup.normalizer (H : Set G)) {x : X} (hx : x ∈ fixedPoints H X) :
    m • x ∈ fixedPoints H X := by
  intro k
  have hk : m⁻¹ * k * m ∈ H := (Subgroup.mem_normalizer_iff''.1 hm k).1 k.2
  change (k : G) • m • x = m • x
  calc (k : G) • m • x = m • ((m⁻¹ * k * m) • x) := by
        rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = m • x := by rw [show (m⁻¹ * k * m) • x = x from hx ⟨_, hk⟩]

/-- The fixed point set of a subgroup acting continuously on a Hausdorff space is closed. -/
theorem isClosed_fixedPoints_of_subgroup [ContinuousSMul G X] [T2Space X] (H : Subgroup G) :
    IsClosed (fixedPoints H X) := by
  have : fixedPoints H X = ⋂ k : H, {x : X | (k : G) • x = x} := by
    ext x
    simp [mem_fixedPoints, Subgroup.smul_def]
  rw [this]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_const_smul _) continuous_id

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n) (H : Subgroup G)

/-- The orbits of the normalizer `NH` on `(G/K_j)^H`, for the cell `G/K_j × Dⁿ`. -/
abbrev FixedOrbit (j : c.ι) : Type v :=
  orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H (c.isotropy j))

/-- A representative `g ∈ G` of an orbit of `NH` on `(G/K_j)^H`: `g K_j` lies in the orbit. -/
def fixedRep {j : c.ι} (o : c.FixedOrbit H j) : G :=
  ((Quotient.out o : fixedPointsNormalizer H (c.isotropy j)) : G ⧸ c.isotropy j).out

theorem mk_fixedRep {j : c.ι} (o : c.FixedOrbit H j) :
    (c.fixedRep H o : G ⧸ c.isotropy j) = (Quotient.out o : fixedPointsNormalizer H _) :=
  QuotientGroup.out_eq' _

theorem fixedRep_conj_mem {j : c.ι} (o : c.FixedOrbit H j) {k : G} (hk : k ∈ H) :
    (c.fixedRep H o)⁻¹ * k * c.fixedRep H o ∈ c.isotropy j := by
  have h := (Quotient.out o : fixedPointsNormalizer H (c.isotropy j)).2
  rw [← mk_fixedRep] at h
  exact (mem_fixedPointsNormalizer_mk_iff _).1 h k hk

/-- A coset `g K_j` fixed by `H` is `m g_o k` for the representative `g_o` of its orbit. -/
theorem exists_eq_mul_fixedRep_mul {j : c.ι} {g : G}
    (hg : (g : G ⧸ c.isotropy j) ∈ fixedPointsNormalizer H (c.isotropy j)) :
    ∃ o : c.FixedOrbit H j, ∃ m : Subgroup.normalizer (H : Set G), ∃ k ∈ c.isotropy j,
      g = m * c.fixedRep H o * k := by
  set q : fixedPointsNormalizer H (c.isotropy j) := ⟨_, hg⟩
  refine ⟨Quotient.mk _ q, ?_⟩
  obtain ⟨m, hm⟩ : Quotient.out (Quotient.mk (orbitRel _ _) q) ∈
      orbit (Subgroup.normalizer (H : Set G)) q :=
    Quotient.mk_out (s := orbitRel _ _) q
  have hm' := congrArg Subtype.val hm
  change (m : G) • (g : G ⧸ c.isotropy j) = ((Quotient.out (Quotient.mk (orbitRel _ _) q) :
    fixedPointsNormalizer H (c.isotropy j)) : G ⧸ c.isotropy j) at hm'
  rw [← mk_fixedRep, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hm'
  refine ⟨m⁻¹, (c.fixedRep H (Quotient.mk _ q))⁻¹ * (m * g), ?_, ?_⟩
  · simpa [mul_assoc] using (c.isotropy j).inv_mem hm'
  · simp [mul_assoc]

/-- `g • φ_j x` is fixed by `H` for the representatives `g` of the orbits on `(G/K_j)^H`. -/
theorem fixedRep_smul_charMap_mem {j : c.ι} (o : c.FixedOrbit H j) (x : CubeDisk n) :
    c.fixedRep H o • c.charMap j x ∈ fixedPoints H X := by
  intro k
  change (k : G) • c.fixedRep H o • c.charMap j x = c.fixedRep H o • c.charMap j x
  set g := c.fixedRep H o
  calc (k : G) • g • c.charMap j x = g • ((g⁻¹ * k * g) • c.charMap j x) := by
        rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = g • c.charMap j x := by rw [c.smul_charMap j _ (c.fixedRep_conj_mem H o k.2)]

/-- A point `g • φ_j x` of an open cell is fixed by `H` exactly when `g K_j ∈ (G/K_j)^H`. -/
theorem mem_fixedPointsNormalizer_of_smul_charMap_mem {j : c.ι} {g : G} {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ < 1) (h : g • c.charMap j x ∈ fixedPoints H X) :
    (g : G ⧸ c.isotropy j) ∈ fixedPointsNormalizer H (c.isotropy j) := by
  refine (mem_fixedPointsNormalizer_mk_iff _).2 fun k hk ↦ ?_
  have h1 : (k⁻¹ * g) • c.charMap j x = g • c.charMap j x := by
    rw [mul_smul]
    exact h ⟨k⁻¹, H.inv_mem hk⟩
  have := (c.injective hx hx h1).2.2
  simpa [mul_assoc] using this

variable [ContinuousSMul G X] [IsTopologicalGroup G]

/-- **The cells of the fixed point set.** If `B` is obtained from `A` by attaching cells
`G/K_j × Dⁿ` and the normalizer `NH` has finitely many orbits on each `(G/K_j)^H`, then for a
compact group `G`, `B^H` is obtained from `A^H` by attaching the cells `NH/(NH ∩ g K_j g⁻¹) × Dⁿ`,
one for each orbit `NH • g K_j` in `(G/K_j)^H`, with characteristic maps `x ↦ g • φ_j x` (tom
Dieck, proof of II(1.14)). -/
def fixedPoints [CompactSpace G] [T2Space G] (hH : IsClosed (H : Set G))
    (hfin : ∀ j, Finite (c.FixedOrbit H j)) :
    GCellAttachment.{u, v, max v w} (Subgroup.normalizer (H : Set G))
      (A ∩ MulAction.fixedPoints H X) (B ∩ MulAction.fixedPoints H X) n where
  ι := Σ j, c.FixedOrbit H j
  isotropy p := (c.isotropy p.1).comap
    ((MulAut.conj (c.fixedRep H p.2)⁻¹).toMonoidHom.comp (Subgroup.normalizer (H : Set G)).subtype)
  isClosed_isotropy p := by
    have : (((c.isotropy p.1).comap ((MulAut.conj (c.fixedRep H p.2)⁻¹).toMonoidHom.comp
        (Subgroup.normalizer (H : Set G)).subtype) : Subgroup _) : Set _) =
        (fun m : Subgroup.normalizer (H : Set G) ↦
          (c.fixedRep H p.2)⁻¹ * (m : G) * c.fixedRep H p.2) ⁻¹' (c.isotropy p.1 : Set G) := by
      ext m
      simp
    rw [this]
    exact (c.isClosed_isotropy p.1).preimage (by fun_prop)
  charMap p := ⟨fun x ↦ c.fixedRep H p.2 • c.charMap p.1 x, by fun_prop⟩
  smul_charMap p m hm x := by
    have hm' : (c.fixedRep H p.2)⁻¹ * m * c.fixedRep H p.2 ∈ c.isotropy p.1 := by simpa using hm
    change (m : G) • c.fixedRep H p.2 • c.charMap p.1 x = c.fixedRep H p.2 • c.charMap p.1 x
    conv_rhs => rw [← c.smul_charMap p.1 _ hm' x]
    rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  subset := inter_subset_inter_left _ c.subset
  smul_mem_base m a ha :=
    ⟨c.smul_mem_base m a ha.1, smul_mem_fixedPoints_subgroup_of_mem_normalizer m.2 ha.2⟩
  smul_charMap_mem p m x := by
    refine ⟨?_, smul_mem_fixedPoints_subgroup_of_mem_normalizer m.2 (c.fixedRep_smul_charMap_mem H p.2 x)⟩
    change (m : G) • c.fixedRep H p.2 • c.charMap p.1 x ∈ B
    rw [smul_smul]
    exact c.smul_charMap_mem _ _ x
  charMap_mem_base p x hx :=
    ⟨c.smul_mem_base _ _ (c.charMap_mem_base p.1 x hx), c.fixedRep_smul_charMap_mem H p.2 x⟩
  charMap_notMem_base p x hx h :=
    hx.ne ((c.smul_charMap_mem_base_iff p.1 _ x).1 h.1)
  injective {p p' m m' x x'} hx hx' h := by
    obtain ⟨j, o⟩ := p
    obtain ⟨j', o'⟩ := p'
    change (m : G) • c.fixedRep H o • c.charMap j x = (m' : G) • c.fixedRep H o' • c.charMap j' x'
      at h
    rw [smul_smul, smul_smul] at h
    obtain ⟨rfl, rfl, hk⟩ := c.injective hx hx' h
    have ho : o = o' := by
      rw [← Quotient.out_eq o, ← Quotient.out_eq o']
      refine Quotient.sound ⟨m⁻¹ * m', Subtype.ext ?_⟩
      change ((m⁻¹ * m' : Subgroup.normalizer (H : Set G)) : G) •
        ((Quotient.out o' : fixedPointsNormalizer H _) : G ⧸ c.isotropy j) =
          ((Quotient.out o : fixedPointsNormalizer H _) : G ⧸ c.isotropy j)
      rw [← mk_fixedRep, ← mk_fixedRep, MulAction.Quotient.smul_mk, smul_eq_mul,
        QuotientGroup.eq]
      simpa [mul_assoc] using (c.isotropy j).inv_mem hk
    subst ho
    refine ⟨rfl, rfl, ?_⟩
    simpa [mul_assoc] using hk
  exists_eq y hy hyA := by
    have hyA' : y ∉ A := fun h ↦ hyA ⟨h, hy.2⟩
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy.1 hyA'
    obtain ⟨o, m, k, hk, rfl⟩ := c.exists_eq_mul_fixedRep_mul H
      (c.mem_fixedPointsNormalizer_of_smul_charMap_mem H hx hy.2)
    refine ⟨⟨j, o⟩, m, x, hx, ?_⟩
    change (m : G) • c.fixedRep H o • c.charMap j x = _
    rw [mul_smul, mul_smul, c.smul_charMap j k hk]
  isClosed_of S hS hSA hS' := by
    have hSX : S ⊆ MulAction.fixedPoints H X := fun y hy ↦ (hS hy).2
    have hN : IsClosed (Subgroup.normalizer (H : Set G) : Set G) := Subgroup.isClosed_normalizer hH
    have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
      isCompact_iff_compactSpace.1 hN.isCompact
    refine c.isClosed_of S (fun y hy ↦ (hS hy).1) ?_ fun j ↦ ?_
    · have : S ∩ A = S ∩ (A ∩ MulAction.fixedPoints H X) := by
        ext y
        exact ⟨fun h ↦ ⟨h.1, h.2, hSX h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
      rwa [this]
    have : CompactSpace (c.isotropy j) :=
      isCompact_iff_compactSpace.1 (c.isClosed_isotropy j).isCompact
    have hset : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} =
        {p : G × CubeDisk n | ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖ = 1 ∧
          p.1 • c.charMap j p.2 ∈ S ∩ (A ∩ MulAction.fixedPoints H X)} ∪
        ⋃ o : c.FixedOrbit H j,
          (fun r : Subgroup.normalizer (H : Set G) × (c.isotropy j × CubeDisk n) ↦
            (((r.1 : G) * c.fixedRep H o * (r.2.1 : G), r.2.2) : G × CubeDisk n)) ''
            {r | (r.1 : G) • c.fixedRep H o • c.charMap j r.2.2 ∈ S} := by
      ext ⟨g, x⟩
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_image, Prod.mk.injEq]
      constructor
      · intro hgx
        rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
        · right
          obtain ⟨o, m, k, hk, rfl⟩ := c.exists_eq_mul_fixedRep_mul H
            (c.mem_fixedPointsNormalizer_of_smul_charMap_mem H hx (hSX hgx))
          refine ⟨o, (m, ⟨k, hk⟩, x), ?_, rfl, rfl⟩
          rwa [mul_smul, mul_smul, c.smul_charMap j k hk] at hgx
        · exact .inl ⟨hx, hgx, (c.smul_charMap_mem_base_iff j g x).2 hx, hSX hgx⟩
      · rintro (⟨-, h, -⟩ | ⟨o, ⟨m, k, x'⟩, hmem, rfl, rfl⟩)
        · exact h
        · change ((m : G) * c.fixedRep H o * k) • c.charMap j x' ∈ S
          rwa [mul_smul, mul_smul, c.smul_charMap j k k.2]
    rw [hset]
    refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun o ↦ ?_)
    · exact (isClosed_eq (by fun_prop) continuous_const).inter (hSA.preimage (by fun_prop))
    · refine (IsCompact.image (IsClosed.isCompact ?_) (by fun_prop)).isClosed
      exact (hS' ⟨j, o⟩).preimage (by fun_prop : Continuous fun r :
        Subgroup.normalizer (H : Set G) × (c.isotropy j × CubeDisk n) ↦ (r.1, r.2.2))

end GCellAttachment

namespace RelGCWComplex

variable [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space X]
  {C D : Set X} (K : RelGCWComplex G C D) (H : Subgroup G)

/-- **tom Dieck II(1.14)**, for a compact group `G` whose closed subgroup `H` has the property
that its normalizer `NH` has finitely many orbits on `(G/L)^H` for every closed subgroup `L` (true
for compact Lie groups, `fixedPointsOfLieGroup`): `(C^H, D^H)` is a relative `NH`-complex with
skeleta `X_n^H`. The subgroup `H` acts trivially on `C^H`; this is the book's `WH`-complex. -/
@[simps]
def fixedPoints (hH : IsClosed (H : Set G))
    (hfin : ∀ L : Subgroup G, IsClosed (L : Set G) →
      Finite (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H L))) :
    RelGCWComplex (Subgroup.normalizer (H : Set G)) (C ∩ MulAction.fixedPoints H X)
      (D ∩ MulAction.fixedPoints H X) where
  skeletonLT n := K.skeletonLT n ∩ MulAction.fixedPoints H X
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n := ((K.cells n).fixedPoints H hH
    fun j ↦ hfin _ ((K.cells n).isClosed_isotropy j)).isGCellAttachment
  isClosed_base := K.isClosed_base.inter (isClosed_fixedPoints_of_subgroup H)
  iUnion_skeletonLT := by rw [← iUnion_inter, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    refine K.isClosed_of_inter S (hS.trans inter_subset_left) fun n ↦ ?_
    have : S ∩ K.skeletonLT n = S ∩ (K.skeletonLT n ∩ MulAction.fixedPoints H X) := by
      ext y
      exact ⟨fun hy ↦ ⟨hy.1, hy.2, (hS hy.1).2⟩, fun hy ↦ ⟨hy.1, hy.2.1⟩⟩
    rw [this]
    exact h n

end RelGCWComplex

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [ChartedSpace M G]
  [LieGroup I ∞ G] [CompactSpace G] [ContinuousSMul G X] [T2Space X]

/-- **tom Dieck II(1.14).** For a compact Lie group `G`, a closed subgroup `H` and a relative
`G`-complex `(C, D)` in a Hausdorff `G`-space, `(C^H, D^H)` is a relative `NH`-complex with
skeleta `X_n^H` (`H` acting trivially: a `WH`-complex). -/
def RelGCWComplex.fixedPointsOfLieGroup {C D : Set X} (K : RelGCWComplex G C D) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    RelGCWComplex (Subgroup.normalizer (H : Set G)) (C ∩ MulAction.fixedPoints H X)
      (D ∩ MulAction.fixedPoints H X) :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  K.fixedPoints H hH fun _ hL ↦ finite_orbitRel_fixedPointsNormalizer_of_lieGroup I hH hL

theorem RelGCWComplex.fixedPointsOfLieGroup_skeletonLT {C D : Set X} (K : RelGCWComplex G C D)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (n : ℕ) :
    (K.fixedPointsOfLieGroup I hH).skeletonLT n = K.skeletonLT n ∩ MulAction.fixedPoints H X :=
  rfl

end Lie

end TopComb
