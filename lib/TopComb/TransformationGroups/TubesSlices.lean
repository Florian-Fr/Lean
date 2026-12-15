module

public import TopComb.TransformationGroups.TwistedProduct
public import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Tubes and slices

Tubes and slices of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Chapter II, Section 4, without their existence (Section II.5).

For a subgroup `H` of `G` and an `H`-space `A`, a tube about an orbit `P` of type `G/H` is an
equivariant open embedding `φ : G ×_H A → X` whose image contains `P` (`IsTube`). A set `S`
containing `x` and invariant under the isotropy group `G_x` is a slice at `x` (`IsSlice`) if
`[g, s] ↦ g • s` is a tube `G ×_{G_x} S → X` about `G(x)`. These are Bredon's slices for
arbitrary actions; the open slices of free actions in `TopComb.GroupGenus` are a different
notion.

* `isSlice_of_isTube`, `IsSlice.exists_retraction`, `isSlice_of_retraction`: the three
  characterizations of slices (Theorem II.4.2 of the book);
* `IsSlice.smul`: translates of slices are slices (Corollary II.4.3);
* `isSlice_iff`: slices are the sets satisfying four point-set conditions (Theorem II.4.4);
* `IsTube.comp`: a tube about an orbit in the slice of a tube gives a tube (Theorem II.4.5);
* `IsSlice.trans`: a slice in a slice is a slice (Corollary II.4.6);
* `IsSlice.isOpenEmbedding_orbitQuotientMap`: `S / G_x → X / G` is a homeomorphism onto the
  open set `G(S) / G` (Proposition II.4.7).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function

namespace TopComb

open TopComb.TwistedProduct

variable {G X : Type*} [Group G] [MulAction G X]

/-! ### Definitions -/

/-- The orbit `P` has type `G/H`: `P = G(x)` for a point `x` whose isotropy group is conjugate to
`H` (Bredon, *Introduction to Compact Transformation Groups*, Section I.4). -/
def IsOrbitOfType (P : Set X) (H : Subgroup G) : Prop :=
  ∃ x : X, P = orbit G x ∧ ∃ g : G, stabilizer G x = H.map (MulAut.conj g).toMonoidHom

theorem isOrbitOfType_orbit_stabilizer (x : X) : IsOrbitOfType (orbit G x) (stabilizer G x) :=
  ⟨x, rfl, 1, by ext; simp⟩

/-- A tube about an orbit `P` of type `G/H` (Bredon, *Introduction to Compact Transformation
Groups*, Section II.4): a `G`-equivariant embedding `φ : G ×_H A → X` onto an open neighborhood
of `P`. -/
structure IsTube [TopologicalSpace G] [TopologicalSpace X] {H : Subgroup G} {A : Type*}
    [TopologicalSpace A] [MulAction H A] (φ : TwistedProduct H A → X) (P : Set X) : Prop where
  isOrbitOfType : IsOrbitOfType P H
  equivariant : ∀ (g : G) (z : TwistedProduct H A), φ (g • z) = g • φ z
  isOpenEmbedding : IsOpenEmbedding φ
  subset_range : P ⊆ range φ

/-- A set `S` with `H • S ⊆ S`, as an `H`-invariant set. -/
def subMulActionOfSMulSubset (H : Subgroup G) (S : Set X) (hS : (H : Set G) • S ⊆ S) :
    SubMulAction H X where
  carrier := S
  smul_mem' h _ hs := hS (smul_mem_smul h.2 hs)

/-- A slice at `x` (Definition II.4.1 of Bredon, *Introduction to Compact Transformation
Groups*): a set `S ∋ x` with `G_x(S) = S` such that `G ×_{G_x} S → X`, `[g, s] ↦ g • s`, is a tube
about `G(x)`. -/
def IsSlice (G : Type*) [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X] (x : X)
    (S : Set X) : Prop :=
  x ∈ S ∧ ∃ hS : ((stabilizer G x : Subgroup G) : Set G) • S = S,
    IsTube (twistedSMul (subMulActionOfSMulSubset (stabilizer G x) S hS.subset)) (orbit G x)

/-- The saturation `G(S)` of a set, as a `G`-invariant set. -/
def saturation (G : Type*) [Group G] [MulAction G X] (S : Set X) : SubMulAction G X where
  carrier := (univ : Set G) • S
  smul_mem' g y hy := by
    obtain ⟨g', hg'⟩ := mem_univ_smul_iff.mp hy
    exact mem_univ_smul_iff.mpr ⟨g * g', by rwa [mul_inv_rev, mul_smul, inv_smul_smul]⟩

theorem coe_saturation (S : Set X) : (saturation G S : Set X) = (univ : Set G) • S :=
  rfl

theorem subset_saturation (S : Set X) : S ⊆ (univ : Set G) • S := fun s hs =>
  mem_univ_smul_iff.mpr ⟨1, by simpa using hs⟩

/-! ### Elementwise conditions -/

theorem smul_eq_iff_forall {H : Subgroup G} {S : Set X} :
    (H : Set G) • S = S ↔ ∀ h ∈ H, ∀ s ∈ S, h • s ∈ S := by
  constructor
  · intro hS h hh s hs
    exact hS ▸ smul_mem_smul hh hs
  · intro hS
    refine Subset.antisymm ?_ fun s hs => ⟨1, H.one_mem, s, hs, one_smul G s⟩
    rintro _ ⟨h, hh, s, hs, rfl⟩
    exact hS h hh s hs

theorem nonempty_inter_iff_forall {S : Set X} {g : G} {H : Subgroup G} :
    ((g • S ∩ S).Nonempty → g ∈ H) ↔ ∀ s ∈ S, g • s ∈ S → g ∈ H := by
  constructor
  · intro h s hs hgs
    exact h ⟨g • s, smul_mem_smul_set hs, hgs⟩
  · rintro h ⟨_, ⟨s, hs, rfl⟩, hgs⟩
    exact h s hs hgs

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- `S` is closed in `G(S)` exactly when every point of `G(S)` in the closure of `S` lies in `S`. -/
theorem isClosed_preimage_saturation_iff {S : Set X} :
    IsClosed (((↑) : ↥((univ : Set G) • S) → X) ⁻¹' S) ↔
      ∀ y ∈ (univ : Set G) • S, y ∈ closure S → y ∈ S := by
  rw [isClosed_preimage_val, inter_eq_right.mpr (subset_saturation S)]
  exact ⟨fun h y hy hc => h ⟨hy, hc⟩, fun h y hy => h y hy.1 hy.2⟩

/-! ### Slices -/

variable {x : X} {S : Set X}

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem IsSlice.mem (h : IsSlice G x S) : x ∈ S :=
  h.1

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem IsSlice.smul_mem (h : IsSlice G x S) {g : G} (hg : g ∈ stabilizer G x) {s : X}
    (hs : s ∈ S) : g • s ∈ S :=
  smul_eq_iff_forall.mp h.2.1 g hg s hs

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The tube of a slice, for the slice given as an invariant set. -/
theorem IsSlice.isTube (T : SubMulAction (stabilizer G x) X) (h : IsSlice G x (T : Set X)) :
    IsTube (twistedSMul T) (orbit G x) := by
  obtain ⟨_, _, ht⟩ := h
  exact ht

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- Elements of `G` carrying a point of a slice into the slice fix `x`. -/
theorem IsSlice.mem_stabilizer (h : IsSlice G x S) {g : G} {s : X} (hs : s ∈ S)
    (hgs : g • s ∈ S) : g ∈ stabilizer G x := by
  obtain ⟨-, hS, ht⟩ := h
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
  have := ht.isOpenEmbedding.injective (a₁ := (mk g ⟨s, hs⟩ : TwistedProduct _ T))
    (a₂ := mk 1 ⟨g • s, hgs⟩) (by simp)
  obtain ⟨k, hk, -⟩ := mk_eq_mk_iff.mp this
  have : g = (k : G)⁻¹ := eq_inv_of_mul_eq_one_left hk.symm
  rw [this]
  exact (stabilizer G x).inv_mem k.2

/-- A tube `φ : G ×_{G_x} A → X` about `G(x)` makes `S = φ[e, A]` a slice at `x` when `x ∈ S`
(Theorem II.4.2, (i) ⇒ (ii), of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem isSlice_of_isTube [T1Space X] {A : Type*} [TopologicalSpace A]
    [MulAction (stabilizer G x) A] [ContinuousSMul (stabilizer G x) A]
    {φ : TwistedProduct (stabilizer G x) A → X} (hφ : IsTube φ (orbit G x))
    (hS : range (fun a => φ (mk 1 a)) = S) (hx : x ∈ S) : IsSlice G x S := by
  set β : A → X := fun a => φ (mk 1 a) with hβdef
  have hβeq : ∀ (h : stabilizer G x) a, β (h • a) = h • β a := fun h a => by
    simp only [hβdef, mk_one_smul, hφ.equivariant]
    rfl
  have hβ : IsEmbedding β := hφ.isOpenEmbedding.isEmbedding.comp
    (isClosedEmbedding_mk_one
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).isEmbedding
  have hinv : ((stabilizer G x : Subgroup G) : Set G) • S = S := by
    refine smul_eq_iff_forall.mpr fun h hh s hs => ?_
    rw [← hS] at hs ⊢
    obtain ⟨a, rfl⟩ := hs
    exact ⟨(⟨h, hh⟩ : stabilizer G x) • a, hβeq _ a⟩
  set T := subMulActionOfSMulSubset (stabilizer G x) S hinv.subset
  have hmem : ∀ a, β a ∈ T := fun a => by
    change β a ∈ S
    rw [← hS]
    exact mem_range_self a
  let β' : A → T := fun a => ⟨β a, hmem a⟩
  have hβ' : IsHomeomorph β' := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hβ.codRestrict _ hmem, ?_⟩
    rintro ⟨s, hs⟩
    have hs' : s ∈ range β := by rw [hS]; exact hs
    obtain ⟨a, rfl⟩ := hs'
    exact ⟨a, rfl⟩
  have hβ'eq : ∀ (h : stabilizer G x) a, β' (h • a) = h • β' a := fun h a =>
    Subtype.ext (hβeq h a)
  let E := mapHomeomorph (hβ'.homeomorph β') hβ'eq
  have hE : ∀ z, twistedSMul T (E z) = φ z := ind fun g a => by
    rw [show E (mk g a) = mk g (β' a) from map_mk _ _ g a, twistedSMul_mk,
      mk_eq_smul_mk_one g a, hφ.equivariant]
  have hσ : twistedSMul T = φ ∘ E.symm := by
    funext z
    rw [comp_apply, ← hE, E.apply_symm_apply]
  refine ⟨hx, hinv, hφ.isOrbitOfType, twistedSMul_smul T, ?_, ?_⟩
  · rw [hσ]
    exact hφ.isOpenEmbedding.comp E.symm.isOpenEmbedding
  · rw [hσ, range_comp, E.symm.range_coe, image_univ]
    exact hφ.subset_range

/-- A slice at `x` gives an equivariant retraction `f : G(S) → G(x)` with `f⁻¹(x) = S`
(Theorem II.4.2, (ii) ⇒ (iii), of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem IsSlice.exists_retraction (h : IsSlice G x S) :
    ∃ f : C(saturation G S, orbit G x), (∀ (g : G) (y : saturation G S), f (g • y) = g • f y) ∧
      (∀ (y : saturation G S) (hy : (y : X) ∈ orbit G x), f y = ⟨y, hy⟩) ∧
      ∀ y : saturation G S, f y = ⟨x, mem_orbit_self x⟩ ↔ (y : X) ∈ S := by
  obtain ⟨hx, hS, ht⟩ := h
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
  have hrange : range (twistedSMul T) = (univ : Set G) • S := TwistedProduct.range_twistedSMul T
  let e := ht.isOpenEmbedding.isEmbedding.toHomeomorph
  let r : saturation G S → TwistedProduct (stabilizer G x) T := fun y =>
    e.symm ⟨y, by rw [hrange]; exact y.2⟩
  have hr : Continuous r := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hσr : ∀ y, twistedSMul T (r y) = y := fun y => by
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(y : X), by rw [hrange]; exact y.2⟩)
    rw [IsEmbedding.toHomeomorph_apply_coe] at h1
    exact h1
  have hrσ : ∀ z (y : saturation G S), twistedSMul T z = y → r y = z := fun z y hzy =>
    ht.isOpenEmbedding.injective (by rw [hσr, hzy])
  let ρ : TwistedProduct (stabilizer G x) T → orbit G x :=
    lift (fun g _ => ⟨g • x, mem_orbit x g⟩) fun g k _ => by
      ext
      simp only
      rw [mul_smul, show (k : G) • x = x from k.2]
  have hρ : Continuous ρ :=
    continuous_lift ((continuous_fst.smul continuous_const).subtype_mk _)
  have hρmk : ∀ (g : G) (s : T), ρ (mk g s) = ⟨g • x, mem_orbit x g⟩ := fun g s => lift_mk _ _ _ _
  refine ⟨⟨ρ ∘ r, hρ.comp hr⟩, fun g y => ?_, fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨g', s, hgs⟩ := mk_surjective (r y)
    have hy : twistedSMul T (mk g' s) = y := by rw [hgs, hσr]
    have : r (g • y) = mk (g * g') s := hrσ _ _ (by
      rw [← smul_mk, twistedSMul_smul, hy]
      rfl)
    simp only [ContinuousMap.coe_mk, comp_apply, this, ← hgs, hρmk]
    ext
    simp [mul_smul]
  · obtain ⟨g', hg'⟩ := hy
    have : r y = mk g' ⟨x, hx⟩ := hrσ _ _ (by rw [twistedSMul_mk]; exact hg')
    simp only [ContinuousMap.coe_mk, comp_apply, this, hρmk]
    ext
    exact hg'
  · simp only [ContinuousMap.coe_mk, comp_apply]
    constructor
    · intro hf
      obtain ⟨g', s, hgs⟩ := mk_surjective (r y)
      have hy : g' • (s : X) = y := by rw [← twistedSMul_mk, hgs, hσr]
      rw [← hgs, hρmk] at hf
      have hg : g' ∈ stabilizer G x := congrArg Subtype.val hf
      rw [← hy]
      exact smul_eq_iff_forall.mp hS g' hg s s.2
    · intro hyS
      have : r y = mk 1 ⟨y, hyS⟩ := hrσ _ _ (by simp)
      rw [this, hρmk]
      ext
      simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem isClosed_of_retraction [T1Space X] (f : C(saturation G S, orbit G x))
    (hfS : ∀ y : saturation G S, f y = ⟨x, mem_orbit_self x⟩ ↔ (y : X) ∈ S) :
    IsClosed (((↑) : ↥((univ : Set G) • S) → X) ⁻¹' S) := by
  have h : IsClosed (f ⁻¹' {⟨x, mem_orbit_self x⟩}) := isClosed_singleton.preimage f.continuous
  have heq : (f ⁻¹' {⟨x, mem_orbit_self x⟩} : Set (saturation G S)) =
      {y : saturation G S | (y : X) ∈ S} := by
    ext y
    exact hfS y
  rw [heq] at h
  exact h

/-- An open saturation `G(S)` with an equivariant map `f : G(S) → G(x)` with `f⁻¹(x) = S` makes
`S` a slice at `x`, for a compact group `G` (Theorem II.4.2, (iii) ⇒ (ii), of Bredon,
*Introduction to Compact Transformation Groups*). -/
theorem isSlice_of_retraction [CompactSpace G] [T1Space X] (hx : x ∈ S)
    (hopen : IsOpen ((univ : Set G) • S)) (f : C(saturation G S, orbit G x))
    (hf : ∀ (g : G) (y : saturation G S), f (g • y) = g • f y)
    (hfS : ∀ y : saturation G S, f y = ⟨x, mem_orbit_self x⟩ ↔ (y : X) ∈ S) : IsSlice G x S := by
  have key : ∀ (g : G) (s : X) (hs : s ∈ S), f (g • ⟨s, subset_saturation S hs⟩) =
      ⟨g • x, mem_orbit x g⟩ := fun g s hs => by
    rw [hf, (hfS ⟨s, subset_saturation S hs⟩).mpr hs]
    rfl
  have hS : ((stabilizer G x : Subgroup G) : Set G) • S = S := by
    refine smul_eq_iff_forall.mpr fun h hh s hs => ?_
    have := (hfS (h • ⟨s, subset_saturation S hs⟩)).mp (by
      rw [key h s hs]
      ext
      exact hh)
    exact this
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
  have hinj : ∀ (g : G) (s : T), g • (s : X) ∈ T → g ∈ stabilizer G x := fun g s hgs => by
    have := (hfS (g • (⟨(s : X), subset_saturation S s.2⟩ : saturation G S))).mpr hgs
    rw [key g s s.2] at this
    exact congrArg Subtype.val this
  refine ⟨hx, hS, isOrbitOfType_orbit_stabilizer x, twistedSMul_smul T,
    ⟨isEmbedding_twistedSMul (isClosed_of_retraction f hfS) hinj, ?_⟩, ?_⟩
  · rw [TwistedProduct.range_twistedSMul]
    exact hopen
  · rintro _ ⟨g, rfl⟩
    exact ⟨mk g ⟨x, hx⟩, twistedSMul_mk _ _ _⟩

/-- Slices are the sets satisfying four point-set conditions, in elementwise form (Theorem
II.4.4 of Bredon, *Introduction to Compact Transformation Groups*): `S` is closed in `G(S)`,
`G(S)` is open, `S` is `G_x`-invariant, and `g • s ∈ S` for some `s ∈ S` forces `g ∈ G_x`. -/
theorem isSlice_iff [CompactSpace G] [T1Space X] (hx : x ∈ S) :
    IsSlice G x S ↔ (∀ y ∈ (univ : Set G) • S, y ∈ closure S → y ∈ S) ∧
      IsOpen ((univ : Set G) • S) ∧ (∀ h ∈ stabilizer G x, ∀ s ∈ S, h • s ∈ S) ∧
      ∀ (g : G), ∀ s ∈ S, g • s ∈ S → g ∈ stabilizer G x := by
  constructor
  · intro h
    obtain ⟨f, -, -, hfS⟩ := h.exists_retraction
    refine ⟨isClosed_preimage_saturation_iff.mp (isClosed_of_retraction f hfS), ?_,
      fun _ hh _ hs => h.smul_mem hh hs, fun _ _ hs hgs => h.mem_stabilizer hs hgs⟩
    obtain ⟨-, hS, ht⟩ := h
    have := ht.isOpenEmbedding.isOpen_range
    rwa [TwistedProduct.range_twistedSMul] at this
  · rintro ⟨h1, h2, h3, h4⟩
    have hS : ((stabilizer G x : Subgroup G) : Set G) • S = S := smul_eq_iff_forall.mpr h3
    set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
    refine ⟨hx, hS, isOrbitOfType_orbit_stabilizer x, twistedSMul_smul T,
      ⟨isEmbedding_twistedSMul (isClosed_preimage_saturation_iff.mpr h1)
        fun g s hgs => h4 g s s.2 hgs, ?_⟩, ?_⟩
    · rw [TwistedProduct.range_twistedSMul]
      exact h2
    · rintro _ ⟨g, rfl⟩
      exact ⟨mk g ⟨x, hx⟩, twistedSMul_mk _ _ _⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem univ_smul_smul_set (g : G) (S : Set X) :
    (univ : Set G) • (g • S) = (univ : Set G) • S := by
  ext y
  simp only [mem_univ_smul_iff, mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k * g, by rwa [mul_inv_rev, mul_smul]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k * g⁻¹, by rwa [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]⟩

/-- A translate of a slice is a slice: `g • S` is a slice at `g • x` (Corollary II.4.3 of Bredon,
*Introduction to Compact Transformation Groups*). -/
theorem IsSlice.smul [CompactSpace G] [T1Space X] (h : IsSlice G x S) (g : G) :
    IsSlice G (g • x) (g • S) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff h.mem).mp h
  have hconj : ∀ k : G, k ∈ stabilizer G (g • x) ↔ g⁻¹ * k * g ∈ stabilizer G x := fun k => by
    simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  refine (isSlice_iff (smul_mem_smul_set h.mem)).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hcl
    rw [univ_smul_smul_set] at hy
    rw [closure_smul, mem_smul_set_iff_inv_smul_mem] at hcl
    rw [mem_smul_set_iff_inv_smul_mem]
    exact h1 _ ((saturation G S).smul_mem g⁻¹ hy) hcl
  · rw [univ_smul_smul_set]
    exact h2
  · rintro k hk _ ⟨s, hs, rfl⟩
    rw [mem_smul_set_iff_inv_smul_mem, ← mul_smul, ← mul_smul]
    exact h3 _ ((hconj k).mp hk) s hs
  · rintro k _ ⟨s, hs, rfl⟩ hks
    rw [mem_smul_set_iff_inv_smul_mem, ← mul_smul, ← mul_smul] at hks
    exact (hconj k).mpr (h4 _ s hs hks)

/-- The saturation of an open subset of a slice is open. -/
theorem IsSlice.isOpen_univ_smul (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {W : Set T} (hW : IsOpen W) :
    IsOpen ((univ : Set G) • (Subtype.val '' W)) := by
  have ht := hT.isTube T
  have : (univ : Set G) • (Subtype.val '' W) = twistedSMul T '' (mk' '' (univ ×ˢ W)) := by
    ext y
    rw [mem_univ_smul_iff]
    constructor
    · rintro ⟨g, w, hw, hwy⟩
      refine ⟨mk g w, ⟨(g, w), ⟨mem_univ g, hw⟩, rfl⟩, ?_⟩
      rw [twistedSMul_mk, hwy, smul_inv_smul]
    · rintro ⟨_, ⟨⟨g, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
      exact ⟨g, w, hw, by simp [mk']⟩
  rw [this]
  exact ht.isOpenEmbedding.isOpenMap _
    (isOpenQuotientMap_mk'.isOpenMap _ (isOpen_univ.prod hW))

/-- A slice `S'` at `s` for the `G_x`-space `S`, where `S` is a slice at `x`, is a slice at `s`
for the `G`-space `X` (Corollary II.4.6 of Bredon, *Introduction to Compact Transformation
Groups*). -/
theorem IsSlice.trans [CompactSpace G] [T1Space X] (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) {s : T} {S' : Set T} (hS' : IsSlice (stabilizer G x) s S') :
    IsSlice G (s : X) (Subtype.val '' S') := by
  have : CompactSpace (stabilizer G x) :=
    isCompact_iff_compactSpace.mp
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)).isCompact
  obtain ⟨c1, -, -, c4⟩ := (isSlice_iff hT.mem).mp hT
  obtain ⟨c1', c2', c3', c4'⟩ := (isSlice_iff hS'.mem).mp hS'
  refine (isSlice_iff (G := G) (S := Subtype.val '' S') ⟨s, hS'.mem, rfl⟩).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hcl
    obtain ⟨g, t, ht, hty⟩ := mem_univ_smul_iff.mp hy
    have hyg : y = g • (t : X) := by rw [hty, smul_inv_smul]
    have hyT : y ∈ T := c1 y (mem_univ_smul_iff (G := G) |>.mpr ⟨g, by rw [← hty]; exact t.2⟩)
      (closure_mono (image_subset_iff.mpr fun t _ => t.2) hcl)
    have hg : g ∈ stabilizer G x := c4 g t t.2 (hyg ▸ hyT)
    have hmem : (⟨y, hyT⟩ : T) ∈ (univ : Set (stabilizer G x)) • S' :=
      mem_univ_smul_iff.mpr ⟨⟨g, hg⟩, by
        have : ((⟨g, hg⟩ : stabilizer G x)⁻¹ • (⟨y, hyT⟩ : T) : T) = t := Subtype.ext (by
          change g⁻¹ • y = (t : X)
          rw [hty])
        rw [this]
        exact ht⟩
    exact ⟨_, c1' _ hmem (closure_subtype.mpr hcl), rfl⟩
  · have : (univ : Set G) • (Subtype.val '' S') =
        (univ : Set G) • (Subtype.val '' ((univ : Set (stabilizer G x)) • S')) := by
      ext y
      simp only [mem_univ_smul_iff]
      constructor
      · rintro ⟨g, t, ht, hty⟩
        exact ⟨g, t, mem_univ_smul_iff.mpr ⟨1, by simpa using ht⟩, hty⟩
      · rintro ⟨g, w, hw, hwy⟩
        obtain ⟨h, hh⟩ := mem_univ_smul_iff.mp hw
        refine ⟨g * h, h⁻¹ • w, hh, ?_⟩
        rw [mul_inv_rev, mul_smul, ← hwy]
        rfl
    rw [this]
    exact hT.isOpen_univ_smul T c2'
  · rintro h hh _ ⟨t, ht, rfl⟩
    have hhx : h ∈ stabilizer G x := c4 h s s.2 (by
      rw [show h • (s : X) = s from hh]
      exact s.2)
    have hhs : (⟨h, hhx⟩ : stabilizer G x) ∈ stabilizer (stabilizer G x) s :=
      Subtype.ext hh
    exact ⟨_, c3' _ hhs t ht, rfl⟩
  · rintro g _ ⟨t, ht, rfl⟩ ⟨t', ht', htt'⟩
    have hg : g ∈ stabilizer G x := c4 g t t.2 (by rw [← htt']; exact t'.2)
    have := c4' ⟨g, hg⟩ t ht (by
      convert ht' using 1
      exact Subtype.ext htt'.symm)
    exact congrArg Subtype.val this

end Topology

/-! ### Orbit spaces of slices -/

/-- The map `S / H → X / G`, `H(s) ↦ G(s)`, for an `H`-invariant set `S`. -/
def orbitQuotientMap (H : Subgroup G) (T : SubMulAction H X) :
    orbitRel.Quotient H T → orbitRel.Quotient G X :=
  Quotient.map' Subtype.val fun _ b hab => by
    obtain ⟨h, rfl⟩ := hab
    exact ⟨(h : G), rfl⟩

theorem orbitQuotientMap_mk (H : Subgroup G) (T : SubMulAction H X) (t : T) :
    orbitQuotientMap H T (Quotient.mk _ t) = Quotient.mk _ (t : X) :=
  rfl

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]
  {x : X}

/-- For a slice `S` at `x`, the map `S / G_x → X / G` is a homeomorphism onto the open set
`G(S) / G` (Proposition II.4.7 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem IsSlice.isOpenEmbedding_orbitQuotientMap (T : SubMulAction (stabilizer G x) X)
    (hT : IsSlice G x (T : Set X)) :
    IsOpenEmbedding (orbitQuotientMap (stabilizer G x) T) ∧
      range (orbitQuotientMap (stabilizer G x) T) =
        Quotient.mk (orbitRel G X) '' ((univ : Set G) • (T : Set X)) := by
  have hπ : ∀ (g : G) (y : X), (Quotient.mk (orbitRel G X) (g • y)) = Quotient.mk _ y :=
    fun g y => Quotient.sound ⟨g, rfl⟩
  have hinj : Injective (orbitQuotientMap (stabilizer G x) T) := by
    intro q₁ q₂
    induction q₁ using Quotient.inductionOn with
    | h t₁ =>
    induction q₂ using Quotient.inductionOn with
    | h t₂ =>
    intro h12
    obtain ⟨g, hg⟩ := Quotient.exact h12
    have hg' : g • (t₂ : X) = t₁ := hg
    have hgx : g ∈ stabilizer G x := hT.mem_stabilizer t₂.2 (by rw [hg']; exact t₁.2)
    exact Quotient.sound ⟨⟨g, hgx⟩, Subtype.ext hg'⟩
  have hopen : IsOpenMap (orbitQuotientMap (stabilizer G x) T) := by
    intro V hV
    set W : Set T := Quotient.mk _ ⁻¹' V
    have hW : IsOpen W := hV.preimage continuous_quotient_mk'
    have : orbitQuotientMap (stabilizer G x) T '' V =
        Quotient.mk (orbitRel G X) '' ((univ : Set G) • (Subtype.val '' W)) := by
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        induction v using Quotient.inductionOn with
        | h t => exact ⟨t, mem_univ_smul_iff.mpr ⟨1, by simpa [W] using hv⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨g, t, ht, hty⟩ := mem_univ_smul_iff.mp hy
        refine ⟨Quotient.mk _ t, ht, ?_⟩
        rw [orbitQuotientMap_mk, hty, hπ]
    rw [this]
    exact isOpenMap_quotient_mk'_mul _ (hT.isOpen_univ_smul T hW)
  refine ⟨.of_continuous_injective_isOpenMap
    (continuous_subtype_val.quotient_map' _) hinj hopen, ?_⟩
  ext q
  constructor
  · rintro ⟨v, rfl⟩
    induction v using Quotient.inductionOn with
    | h t => exact ⟨t, subset_saturation _ t.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
    exact ⟨Quotient.mk _ ⟨_, hg⟩, by rw [orbitQuotientMap_mk, hπ]⟩

end Topology

/-! ### Composition of tubes -/

section Comp

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

omit [ContinuousSMul G X] in
/-- Tubes compose: for a tube `φ : G ×_H A → X`, a point `a ∈ A` and a tube
`ψ : H ×_K B → A` about `H(a)`, the composition `G ×_K B ≅ G ×_H (H ×_K B) → G ×_H A → X` is a
tube about `G(φ[e, a])` (Theorem II.4.5 of Bredon, *Introduction to Compact Transformation
Groups*). -/
theorem IsTube.comp {H K : Subgroup G} (hKH : K ≤ H) {A B : Type*} [TopologicalSpace A]
    [MulAction H A] [ContinuousSMul H A] [TopologicalSpace B] [MulAction K B]
    [ContinuousSMul K B] {φ : TwistedProduct H A → X} {P : Set X} (hφ : IsTube φ P) (a : A) :
    letI := subgroupOfMulAction B hKH
    ∀ (ψ : TwistedProduct (K.subgroupOf H) B → A) (hψ : IsTube ψ (orbit H a)),
      IsTube (φ ∘ map ψ hψ.equivariant ∘ subgroupHomeomorph B hKH)
        (orbit G (φ (TwistedProduct.mk 1 a))) := by
  let _ := subgroupOfMulAction B hKH
  intro ψ hψ
  have : ContinuousConstSMul (K.subgroupOf H) B :=
    ⟨fun k => continuous_const_smul (Subgroup.subgroupOfEquivOfLe hKH k)⟩
  have hmap : IsOpenEmbedding (map ψ hψ.equivariant) :=
    .of_continuous_injective_isOpenMap (continuous_map hψ.isOpenEmbedding.continuous)
      (map_injective hψ.isOpenEmbedding.injective) (isOpenMap_map hψ.isOpenEmbedding.isOpenMap)
  refine ⟨?_, fun g z => ?_, hφ.isOpenEmbedding.comp
    (hmap.comp (subgroupHomeomorph B hKH).isOpenEmbedding), ?_⟩
  · refine ⟨φ (TwistedProduct.mk 1 a), rfl, ?_⟩
    obtain ⟨a', ha', h, hh⟩ := hψ.isOrbitOfType
    have ha : a ∈ orbit H a' := ha' ▸ mem_orbit_self a
    obtain ⟨h', hh'⟩ := ha
    have hstab : stabilizer G (φ (TwistedProduct.mk 1 a)) = (stabilizer H a).map H.subtype := by
      rw [← stabilizer_mk_one]
      ext g
      simp only [mem_stabilizer_iff]
      constructor
      · intro hg
        apply hφ.isOpenEmbedding.injective
        rw [hφ.equivariant, hg]
      · intro hg
        rw [← hφ.equivariant, hg]
    have hh'' : h' • a' = a := hh'
    refine ⟨h' * h, ?_⟩
    rw [hstab, ← hh'', stabilizer_smul_eq_stabilizer_map_conj, hh]
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, Subgroup.subtype_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [mul_assoc]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, hKH hk⟩, hk, rfl⟩, rfl⟩, by simp [mul_assoc]⟩
  · simp only [comp_apply, subgroupHomeomorph_smul, TwistedProduct.map_smul, hφ.equivariant]
  · rintro _ ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := hψ.subset_range (mem_orbit_self a)
    refine ⟨g • (subgroupHomeomorph B hKH).symm (TwistedProduct.mk 1 w), ?_⟩
    simp only [comp_apply, subgroupHomeomorph_smul, Homeomorph.apply_symm_apply,
      TwistedProduct.map_smul, map_mk, hw, hφ.equivariant]

end Comp

end TopComb
