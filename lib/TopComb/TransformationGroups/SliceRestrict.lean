module

public import TopComb.TransformationGroups.TubesSlices

/-!
# Restricting slices

Constructions on slices used in the proofs of Lemma II.6.1 and Theorem II.7.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), where the isotropy group
`G_x` acts on a part of a slice `S` at `x` whose orbit space is an interval or a product
`U × [a, b]`.

* `IsSlice.inter_isOpen`, `IsSlice.inter_preimage`: a slice intersected with a `G_x`-invariant
  open set containing `x`, for example the preimage of an open set of the orbit space, is a slice;
* `IsSlice.exists_subset_nhds`: there are slices inside every neighbourhood of `x`;
* `IsSlice.isOpen_image_quotient_mk`: the orbits meeting a slice form an open set of `X/G`;
* `sliceOver`: the part `S ∩ π⁻¹(A)` of an invariant set `S` over a set `A` of the orbit space
  `X/G`;
* `IsSlice.sliceOverOrbitHomeomorph`: the orbit space `(S ∩ π⁻¹(A)) / G_x` is homeomorphic to
  `A` when every orbit in `A` meets `S`. This restricts the identification `S / G_x ≅ G(S) / G` of
  Proposition II.4.7 (`IsSlice.isOpenEmbedding_orbitQuotientMap`);
* `IsSlice.exists_section_of_sliceOver`: a section of `S ∩ π⁻¹(A) → (S ∩ π⁻¹(A)) / G_x` gives
  a section of `X → X/G` over `A`;
* `IsSlice.twistedSliceOverHomeomorph`: `[g, s] ↦ g • s` is a homeomorphism
  `G ×_{G_x} (S ∩ π⁻¹(A)) ≅ π⁻¹(A)`;
* `TwistedProduct.prodHomeomorph`: `G ×_H A ≅ (G ×_H T) × J` for an `H`-equivariant
  homeomorphism `A ≅ T × J`, with `H` acting trivially on `J`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function

namespace TopComb

open TwistedProduct

/-! ### The part of an invariant set over a set of the orbit space -/

section SliceOver

variable {G X : Type*} [Group G] [MulAction G X]

/-- The part `T ∩ π⁻¹(A)` of an `H`-invariant set `T` over a set `A` of the orbit space `X/G`, as
an `H`-invariant set. -/
def sliceOver {H : Subgroup G} (T : SubMulAction H X) (A : Set (orbitRel.Quotient G X)) :
    SubMulAction H X where
  carrier := (T : Set X) ∩ Quotient.mk (orbitRel G X) ⁻¹' A
  smul_mem' h y hy := by
    refine ⟨T.smul_mem h hy.1, ?_⟩
    have : (Quotient.mk (orbitRel G X) ((h : G) • y)) = Quotient.mk _ y :=
      Quotient.sound ⟨(h : G), rfl⟩
    change Quotient.mk (orbitRel G X) ((h : G) • y) ∈ A
    rw [this]
    exact hy.2

theorem mem_sliceOver {H : Subgroup G} {T : SubMulAction H X} {A : Set (orbitRel.Quotient G X)}
    {y : X} : y ∈ sliceOver T A ↔ y ∈ T ∧ Quotient.mk (orbitRel G X) y ∈ A :=
  Iff.rfl

/-- The saturation of `T ∩ π⁻¹(A)` is `π⁻¹(A)` when every orbit in `A` meets `T`. -/
theorem univ_smul_sliceOver {H : Subgroup G} (T : SubMulAction H X)
    {A : Set (orbitRel.Quotient G X)} (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X)) :
    (univ : Set G) • (sliceOver T A : Set X) = Quotient.mk (orbitRel G X) ⁻¹' A := by
  ext y
  rw [mem_univ_smul_iff]
  constructor
  · rintro ⟨g, hg⟩
    have : Quotient.mk (orbitRel G X) (g⁻¹ • y) = Quotient.mk _ y := Quotient.sound ⟨g⁻¹, rfl⟩
    rw [mem_preimage, ← this]
    exact hg.2
  · intro hy
    obtain ⟨t, ht, hty⟩ := hA hy
    obtain ⟨g, hg⟩ := Quotient.exact hty
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv, show g • y = t from hg]
    exact ⟨ht, by rw [mem_preimage, hty]; exact hy⟩

/-- The points of an `H`-invariant set `T` lying in a set `W`. -/
theorem image_val_preimage_val {H : Subgroup G} (T : SubMulAction H X) (W : Set X) :
    Subtype.val '' (Subtype.val ⁻¹' W : Set T) = (T : Set X) ∩ W := by
  ext y
  constructor
  · rintro ⟨⟨y, hy⟩, hyW, rfl⟩
    exact ⟨hy, hyW⟩
  · rintro ⟨hy, hyW⟩
    exact ⟨⟨y, hy⟩, hyW, rfl⟩

end SliceOver

section Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X] {x : X}

/-! ### Shrinking slices -/

/-- **Shrinking a slice**: the intersection of a slice `S` at `x` with a `G_x`-invariant open set
`W ∋ x` is a slice at `x`. -/
theorem IsSlice.inter_isOpen {S : Set X} (hS : IsSlice G x S) {W : Set X} (hW : IsOpen W)
    (hxW : x ∈ W) (hWx : ∀ h ∈ stabilizer G x, ∀ w ∈ W, h • w ∈ W) : IsSlice G x (S ∩ W) := by
  obtain ⟨h1, -, h3, h4⟩ := (isSlice_iff hS.mem).mp hS
  refine (isSlice_iff (S := S ∩ W) ⟨hS.mem, hxW⟩).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hcl
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
    have hyS : y ∈ S := h1 y (mem_univ_smul_iff.mpr ⟨g, hg.1⟩)
      (closure_mono inter_subset_left hcl)
    have hgx : g ∈ stabilizer G x := h4 g _ hg.1 (by rwa [smul_inv_smul])
    refine ⟨hyS, ?_⟩
    have := hWx g hgx _ hg.2
    rwa [smul_inv_smul] at this
  · let T := subMulActionOfSMulSubset (stabilizer G x) S hS.2.1.subset
    have hT : IsSlice G x (T : Set X) := hS
    have := hT.isOpen_univ_smul T (hW.preimage continuous_subtype_val)
    rwa [image_val_preimage_val] at this
  · exact fun h hh s hs => ⟨h3 h hh s hs.1, hWx h hh s hs.2⟩
  · exact fun g s hs hgs => h4 g s hs.1 hgs.1

/-- **Shrinking a slice over an open set of the orbit space**: for a slice `S` at `x` and an open
set `V` of `X/G` containing the orbit of `x`, `S ∩ π⁻¹(V)` is a slice at `x`. -/
theorem IsSlice.inter_preimage {S : Set X} (hS : IsSlice G x S)
    {V : Set (orbitRel.Quotient G X)} (hV : IsOpen V) (hxV : Quotient.mk (orbitRel G X) x ∈ V) :
    IsSlice G x (S ∩ Quotient.mk (orbitRel G X) ⁻¹' V) := by
  refine hS.inter_isOpen (hV.preimage continuous_quotient_mk') hxV fun h _ w hw => ?_
  have : Quotient.mk (orbitRel G X) (h • w) = Quotient.mk _ w := Quotient.sound ⟨h, rfl⟩
  rw [mem_preimage, this]
  exact hw

/-- **Slices inside a neighbourhood**: for a slice `S` at `x` and a neighbourhood `U` of `x`,
there is a slice at `x` contained in `S ∩ U`. It is `S ∩ W` for the open set `W` of points whose
`G_x`-orbit lies in an open neighbourhood of `x` inside `U`, as in the proof of Corollary II.6.4
of Bredon, *Introduction to Compact Transformation Groups*. -/
theorem IsSlice.exists_subset_nhds {S : Set X} (hS : IsSlice G x S) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ S' ⊆ S ∩ U, IsSlice G x S' := by
  obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.mp hU
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)).isCompact
  set W : Set X := {y | ∀ h : stabilizer G x, h • y ∈ U'}
  have hW : IsOpen W := TauCeti.isOpen_setOf_forall_smul_mem hU'
  have hxW : x ∈ W := fun h => by
    change (h : G) • x ∈ U'
    rw [show (h : G) • x = x from h.2]
    exact hxU'
  refine ⟨S ∩ W, fun y hy => ⟨hy.1, hU'U ?_⟩, hS.inter_isOpen hW hxW fun h hh w hw k => ?_⟩
  · simpa using hy.2 1
  · have h' := hw (k * ⟨h, hh⟩)
    rw [mul_smul] at h'
    exact h'

/-- The orbits meeting a slice form an open set of the orbit space. -/
theorem IsSlice.isOpen_image_quotient_mk {S : Set X} (hS : IsSlice G x S) :
    IsOpen (Quotient.mk (orbitRel G X) '' S) := by
  obtain ⟨-, h2, -, -⟩ := (isSlice_iff hS.mem).mp hS
  have : Quotient.mk (orbitRel G X) '' S = Quotient.mk (orbitRel G X) '' ((univ : Set G) • S) := by
    refine Subset.antisymm (image_mono (subset_saturation S)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
    exact ⟨g⁻¹ • y, hg, Quotient.sound ⟨g⁻¹, rfl⟩⟩
  rw [this]
  exact isOpenMap_quotient_mk'_mul _ h2

/-! ### The part of a slice over a set of the orbit space -/

/-- For a slice `T` at `x`, the map `[g, s] ↦ g • s` on `G ×_{G_x} (T ∩ π⁻¹(A))` is an
embedding. -/
theorem IsSlice.isEmbedding_twistedSMul_sliceOver (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) (A : Set (orbitRel.Quotient G X)) :
    IsEmbedding (twistedSMul (sliceOver T A)) := by
  obtain ⟨h1, -, -, -⟩ := (isSlice_iff hT.mem).mp hT
  refine isEmbedding_twistedSMul (isClosed_preimage_saturation_iff.mpr fun y hy hcl => ?_)
    fun g s hgs => hT.mem_stabilizer s.2.1 hgs.1
  obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
  refine ⟨h1 y (mem_univ_smul_iff.mpr ⟨g, hg.1⟩) (closure_mono inter_subset_left hcl), ?_⟩
  have : Quotient.mk (orbitRel G X) (g⁻¹ • y) = Quotient.mk _ y := Quotient.sound ⟨g⁻¹, rfl⟩
  rw [mem_preimage, ← this]
  exact hg.2

/-- **The tube over a part of a slice**: for a slice `T` at `x` and a set `A` of `X/G` all of
whose orbits meet `T`, the map `[g, s] ↦ g • s` is a homeomorphism
`G ×_{G_x} (T ∩ π⁻¹(A)) ≅ π⁻¹(A)` (from Proposition II.3.2 and Definition II.4.1 of Bredon,
*Introduction to Compact Transformation Groups*). -/
def IsSlice.twistedSliceOverHomeomorph (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X)) :
    TwistedProduct (stabilizer G x) (sliceOver T A) ≃ₜ
      (Quotient.mk (orbitRel G X) ⁻¹' A : Set X) :=
  (hT.isEmbedding_twistedSMul_sliceOver T A).toHomeomorph.trans
    (Homeomorph.setCongr ((range_twistedSMul _).trans (univ_smul_sliceOver T hA)))

@[simp]
theorem IsSlice.coe_twistedSliceOverHomeomorph (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X))
    (z : TwistedProduct (stabilizer G x) (sliceOver T A)) :
    (hT.twistedSliceOverHomeomorph T hA z : X) = twistedSMul (sliceOver T A) z :=
  rfl

theorem IsSlice.twistedSliceOverHomeomorph_smul (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X)) (g : G)
    (z : TwistedProduct (stabilizer G x) (sliceOver T A)) :
    (hT.twistedSliceOverHomeomorph T hA (g • z) : X) =
      g • (hT.twistedSliceOverHomeomorph T hA z : X) :=
  twistedSMul_smul _ g z

/-- The map `(T ∩ π⁻¹(A)) / G_x → A`, `G_x(s) ↦ G(s)`. -/
def sliceOverOrbitMap (T : SubMulAction (stabilizer G x) X) (A : Set (orbitRel.Quotient G X)) :
    orbitRel.Quotient (stabilizer G x) (sliceOver T A) → A :=
  Quotient.lift (fun s : sliceOver T A => (⟨Quotient.mk (orbitRel G X) (s : X), s.2.2⟩ : A))
    fun a b hab => by
      obtain ⟨h, rfl⟩ := hab
      exact Subtype.ext (Quotient.sound ⟨(h : G), rfl⟩)

/-- **The orbit space of the part of a slice over a set of the orbit space**: for a slice `T` at
`x` and a set `A` of `X/G` all of whose orbits meet `T`, the map `(T ∩ π⁻¹(A)) / G_x → A`,
`G_x(s) ↦ G(s)`, is a homeomorphism. This restricts `S / G_x ≅ G(S) / G` (Proposition II.4.7 of
Bredon, *Introduction to Compact Transformation Groups*). -/
def IsSlice.sliceOverOrbitHomeomorph (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X)) :
    orbitRel.Quotient (stabilizer G x) (sliceOver T A) ≃ₜ A := by
  have hinj : Injective (sliceOverOrbitMap T A) := by
    intro q₁ q₂
    induction q₁ using Quotient.inductionOn with
    | h s₁ =>
    induction q₂ using Quotient.inductionOn with
    | h s₂ =>
    intro h12
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h12)
    have hg' : g • (s₂ : X) = s₁ := hg
    have hgx : g ∈ stabilizer G x := hT.mem_stabilizer s₂.2.1 (by rw [hg']; exact s₁.2.1)
    exact Quotient.sound ⟨⟨g, hgx⟩, Subtype.ext hg'⟩
  have hsurj : Surjective (sliceOverOrbitMap T A) := by
    rintro ⟨a, ha⟩
    obtain ⟨t, ht, rfl⟩ := hA ha
    exact ⟨Quotient.mk _ ⟨t, ht, ha⟩, rfl⟩
  refine (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _).quotient_lift _) ?_
  intro U hU
  obtain ⟨U', hU', hpre⟩ := isOpen_induced_iff.mp (hU.preimage continuous_quotient_mk')
  set W : Set X := (univ : Set G) • ((T : Set X) ∩ U')
  have hW : IsOpen W := by
    have := hT.isOpen_univ_smul T (hU'.preimage continuous_subtype_val)
    rwa [image_val_preimage_val] at this
  have heq : (Equiv.ofBijective _ ⟨hinj, hsurj⟩) '' U =
      Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) '' W) := by
    ext ⟨q, hq⟩
    constructor
    · rintro ⟨u, hu, hqu⟩
      induction u using Quotient.inductionOn with
      | h s =>
      have hsU' : (s : X) ∈ U' := by
        exact (Set.ext_iff.mp hpre s).mpr hu
      refine ⟨s, subset_saturation _ ⟨s.2.1, hsU'⟩, ?_⟩
      exact congrArg Subtype.val hqu
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨g, hgT, hgU'⟩ := mem_univ_smul_iff.mp hy
      have hπ : Quotient.mk (orbitRel G X) (g⁻¹ • y) = Quotient.mk _ y :=
        Quotient.sound ⟨g⁻¹, rfl⟩
      let s : sliceOver T A := ⟨g⁻¹ • y, hgT, by rw [mem_preimage, hπ]; exact hq⟩
      exact ⟨Quotient.mk _ s, (Set.ext_iff.mp hpre s).mp hgU', Subtype.ext hπ⟩
  rw [heq]
  exact (isOpenMap_quotient_mk'_mul _ hW).preimage continuous_subtype_val

omit [CompactSpace G] [T1Space X] in
@[simp]
theorem IsSlice.coe_sliceOverOrbitHomeomorph_mk (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X)) (s : sliceOver T A) :
    (hT.sliceOverOrbitHomeomorph T hA (Quotient.mk _ s) : orbitRel.Quotient G X) =
      Quotient.mk (orbitRel G X) (s : X) :=
  rfl

omit [CompactSpace G] [T1Space X] in
/-- **Local sections from sections over a part of a slice**: for a slice `T` at `x` and a set
`A` of `X/G` all of whose orbits meet `T`, a section of the orbit map of the `G_x`-space
`T ∩ π⁻¹(A)` gives a section of the orbit map `X → X/G` over `A`, with values in `T`. This is
the step from the `G_x`-action on a slice to the `G`-action in the proof of Lemma II.6.1 of
Bredon, *Introduction to Compact Transformation Groups*. -/
theorem IsSlice.exists_section_of_sliceOver (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {A : Set (orbitRel.Quotient G X)}
    (hA : A ⊆ Quotient.mk (orbitRel G X) '' (T : Set X))
    (σ : C(orbitRel.Quotient (stabilizer G x) (sliceOver T A), sliceOver T A))
    (hσ : ∀ q, Quotient.mk _ (σ q) = q) :
    ∃ σ' : C(A, X), (∀ a, Quotient.mk (orbitRel G X) (σ' a) = a) ∧ ∀ a, σ' a ∈ T := by
  let e := hT.sliceOverOrbitHomeomorph T hA
  refine ⟨⟨fun a => (σ (e.symm a) : X), continuous_subtype_val.comp
    (σ.continuous.comp e.symm.continuous)⟩, fun a => ?_, fun a => (σ (e.symm a)).2.1⟩
  have h1 := hT.coe_sliceOverOrbitHomeomorph_mk T hA (σ (e.symm a))
  rw [hσ, e.apply_symm_apply] at h1
  exact h1.symm

end Topology

/-! ### Twisted products with a trivial factor -/

namespace TwistedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {A T J : Type*} [MulAction H A] [MulAction H T] [TopologicalSpace A] [TopologicalSpace T]
  [TopologicalSpace J] [ContinuousConstSMul H T]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousConstSMul H T] in
/-- The classes `[g h, ψ⁻¹(t, j)] = [g, ψ⁻¹(h t, j)]` for an `H`-equivariant homeomorphism
`ψ : A ≅ T × J`, with `H` acting trivially on `J`. -/
theorem mk_mul_symm (ψ : A ≃ₜ T × J)
    (hψ : ∀ (h : H) (a : A), ψ (h • a) = (h • (ψ a).1, (ψ a).2)) (j : J) (g : G) (h : H)
    (t : T) : (mk (g * h) (ψ.symm (t, j)) : TwistedProduct H A) = mk g (ψ.symm (h • t, j)) := by
  rw [mk_mul_smul]
  congr 1
  apply ψ.injective
  rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]

/-- **Twisted products with a trivial factor**: an `H`-equivariant homeomorphism `A ≅ T × J`,
with `H` acting trivially on `J`, gives a homeomorphism `G ×_H A ≅ (G ×_H T) × J`,
`[g, a] ↦ ([g, a₁], a₂)`, equivariant for `G` acting on the first factor (as in Part A of the
proof of Theorem II.7.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
def prodHomeomorph (ψ : A ≃ₜ T × J)
    (hψ : ∀ (h : H) (a : A), ψ (h • a) = (h • (ψ a).1, (ψ a).2)) :
    TwistedProduct H A ≃ₜ TwistedProduct H T × J where
  toFun := lift (fun g a => (mk g (ψ a).1, (ψ a).2)) fun g h a => by
    rw [hψ, mk_mul_smul]
  invFun p := lift (fun g t => (mk g (ψ.symm (t, p.2)) : TwistedProduct H A))
    (mk_mul_symm ψ hψ p.2) p.1
  left_inv := ind fun g a => by simp
  right_inv := fun ⟨z, j⟩ => by
    induction z using ind with
    | hp g t => simp
  continuous_toFun := continuous_lift
    ((continuous_mk'.comp (continuous_fst.prodMk
      (continuous_fst.comp (ψ.continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp (ψ.continuous.comp continuous_snd)))
  continuous_invFun := by
    refine (isOpenQuotientMap_mk'.prodMap (IsOpenQuotientMap.id (X := J))).isQuotientMap
      |>.continuous_iff.mpr ?_
    have : (fun p : TwistedProduct H T × J => lift (fun g t =>
        (mk g (ψ.symm (t, p.2)) : TwistedProduct H A)) (mk_mul_symm ψ hψ p.2) p.1) ∘
          Prod.map mk' id =
        fun q : (G × T) × J => (mk q.1.1 (ψ.symm (q.1.2, q.2)) : TwistedProduct H A) :=
      funext fun q => lift_mk (H := H)
        (fun g t => (mk g (ψ.symm (t, q.2)) : TwistedProduct H A)) (mk_mul_symm ψ hψ q.2)
        q.1.1 q.1.2
    rw [this]
    exact continuous_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
      (ψ.symm.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

@[simp]
theorem prodHomeomorph_mk (ψ : A ≃ₜ T × J)
    (hψ : ∀ (h : H) (a : A), ψ (h • a) = (h • (ψ a).1, (ψ a).2)) (g : G) (a : A) :
    prodHomeomorph ψ hψ (mk g a) = (mk g (ψ a).1, (ψ a).2) :=
  lift_mk (fun g a => ((mk g (ψ a).1 : TwistedProduct H T), (ψ a).2)) (fun g h a => by
    rw [hψ, mk_mul_smul]) g a

theorem prodHomeomorph_smul (ψ : A ≃ₜ T × J)
    (hψ : ∀ (h : H) (a : A), ψ (h • a) = (h • (ψ a).1, (ψ a).2)) (g : G)
    (z : TwistedProduct H A) :
    prodHomeomorph ψ hψ (g • z) = (g • (prodHomeomorph ψ hψ z).1, (prodHomeomorph ψ hψ z).2) := by
  induction z using ind with
  | hp g' a => simp

end TwistedProduct

end TopComb
