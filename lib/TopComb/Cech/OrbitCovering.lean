module

public import TopComb.Cech.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-!
# The covering `𝒰_G` of the orbit space

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 135. Let `𝒰` be a
`G`-covering of `X` and `π : X → X/G` the orbit map (`X/G` is
`MulAction.orbitRel.Quotient G X`, with the quotient topology).

* `Cech.GCovering.orbitSet 𝒰 o`: the member `U* = π(U)` of `𝒰_G` for the orbit `o` of a
  vertex `U`; `𝒰_G` is indexed by the orbits `𝒰/G` of the vertices (two orbits may give the same
  set). The sets cover `X/G` (`iUnion_orbitSet`) and are open for continuous actions
  (`isOpen_orbitSet`).
* `Cech.GCovering.orbitNerve 𝒰`: the nerve `K(𝒰_G)` of the indexed covering, a complex on
  `𝒰/G`.
* `Cech.GCovering.nerve_quotient_eq_orbitNerve`: `K(𝒰)/G = K(𝒰_G)` for every `G`-covering, with
  the quotient complex `AbstractSimplicialComplex.quotient` (faces: the images of faces). The
  book states this for regular coverings (Proposition III.6.2), where its orbit complex of
  simplices is this quotient: for regular `𝒰` two faces with the same image are translates
  (`Cech.GCovering.exists_smul_eq_of_image_eq`).
* `Cech.GCovering.orbitComap 𝒲`: the `G`-covering `π⁻¹𝒲` of `X` for a covering `𝒲` of `X/G`;
  `(π⁻¹𝒲)_G = 𝒲` (`range_orbitSet_orbitComap`, `injective_orbitSet_orbitComap`).
-/

noncomputable section

open Set Finset AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The image of a translate in the orbit space. -/
theorem image_mk_smul_set (g : G) (S : Set X) :
    Quotient.mk (MulAction.orbitRel G X) '' (g • S) =
      Quotient.mk (MulAction.orbitRel G X) '' S := by
  ext q
  simp only [mem_image, mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g))).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, ⟨x, hx, rfl⟩, Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit x g))⟩

variable (𝒰 : GCovering G X)

/-- **The members `U* = π(U)` of `𝒰_G`** (Bredon, p. 135), indexed by the orbits of the vertices
of `K(𝒰)`. -/
def orbitSet : MulAction.orbitRel.Quotient G 𝒰.Vertex → Set (MulAction.orbitRel.Quotient G X) :=
  Quotient.lift (fun V : 𝒰.Vertex => Quotient.mk (MulAction.orbitRel G X) '' V.val) <| by
    intro V W h
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    exact image_mk_smul_set g W.val

variable {𝒰}

@[simp]
theorem orbitSet_mk (V : 𝒰.Vertex) :
    𝒰.orbitSet (Quotient.mk _ V) = Quotient.mk (MulAction.orbitRel G X) '' V.val :=
  rfl

/-- The sets `U*` are nonempty. -/
theorem orbitSet_nonempty (o : MulAction.orbitRel.Quotient G 𝒰.Vertex) :
    (𝒰.orbitSet o).Nonempty :=
  Quotient.inductionOn o fun V => V.nonempty.image _

/-- The sets `U*` cover `X/G`. -/
theorem iUnion_orbitSet : ⋃ o, 𝒰.orbitSet o = univ := by
  refine eq_univ_of_forall fun q => Quotient.inductionOn q fun x => ?_
  obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
  exact mem_iUnion.mpr ⟨Quotient.mk _ ⟨U, hU, ⟨x, hxU⟩⟩, x, hxU, rfl⟩

/-- The sets `U*` are open for a continuous action. -/
theorem isOpen_orbitSet [ContinuousConstSMul G X] (o : MulAction.orbitRel.Quotient G 𝒰.Vertex) :
    IsOpen (𝒰.orbitSet o) :=
  Quotient.inductionOn o fun V => isOpenMap_quotient_mk'_mul _ (𝒰.isOpen V.val V.mem)

variable (𝒰)

/-- **The nerve `K(𝒰_G)`** (Bredon, p. 135) of the covering `𝒰_G` of `X/G`, indexed by the orbits
of vertices: a face is a finite nonempty set of orbits whose sets `U*` have a common point. -/
def orbitNerve : AbstractSimplicialComplex (MulAction.orbitRel.Quotient G 𝒰.Vertex) :=
  AbstractSimplicialComplex.nerve 𝒰.orbitSet orbitSet_nonempty

variable {𝒰}

theorem mem_orbitNerve {s : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)} :
    s ∈ 𝒰.orbitNerve ↔ s.Nonempty ∧ (⋂ o ∈ s, 𝒰.orbitSet o).Nonempty :=
  mem_nerve_iff

/-- **`K(𝒰)/G = K(𝒰_G)`** (Bredon, Proposition III.6.2, p. 135, for every `G`-covering): the
images in `𝒰/G` of the faces of `K(𝒰)` are the faces of the nerve of `𝒰_G`. A point `π x`
common to the sets `U*ᵢ` lifts to a point `x` common to translates `gᵢ Uᵢ`. -/
theorem nerve_quotient_eq_orbitNerve : 𝒰.nerve.quotient G = 𝒰.orbitNerve := by
  classical
  ext s
  change s ∈ 𝒰.nerve.quotient G ↔ s ∈ 𝒰.orbitNerve
  rw [mem_quotient_iff, mem_orbitNerve]
  constructor
  · rintro ⟨σ, ⟨hσ, x, hx⟩, hσs⟩
    have hs : s.Nonempty :=
      Finset.coe_nonempty.mp (hσs ▸ (Finset.coe_nonempty.mpr hσ).image _)
    refine ⟨hs, Quotient.mk _ x, mem_iInter₂.mpr fun o ho => ?_⟩
    obtain ⟨V, hV, rfl⟩ : o ∈ Quotient.mk _ '' (σ : Set 𝒰.Vertex) := hσs ▸ ho
    exact ⟨x, mem_iInter₂.mp hx V hV, rfl⟩
  · rintro ⟨hs, z, hz⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    -- lift each orbit in `s` to a vertex containing `x`
    have hlift : ∀ o ∈ s, ∃ V : 𝒰.Vertex, x ∈ V.val ∧ Quotient.mk _ V = o := by
      intro o ho
      induction o using Quotient.inductionOn with
      | h W =>
        obtain ⟨y, hyW, hy⟩ := mem_iInter₂.mp hz _ ho
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hy.symm)
        refine ⟨g • W, ⟨y, hyW, hg⟩, Quotient.sound ?_⟩
        exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit W g)
    have : Nonempty 𝒰.Vertex :=
      let ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
      ⟨⟨U, hU, x, hxU⟩⟩
    choose! f hfx hfo using hlift
    refine ⟨s.image f, ⟨Finset.image_nonempty.mpr hs, x, mem_iInter₂.mpr fun V hV => ?_⟩, ?_⟩
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hV
      exact hfx o ho
    · ext o
      simp only [Finset.coe_image, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨o', ho', rfl⟩, rfl⟩
        rw [hfo o' ho']
        exact ho'
      · intro ho
        exact ⟨f o, ⟨o, ho, rfl⟩, hfo o ho⟩

/-- For a regular `G`-covering, two faces of `K(𝒰)` with the same image in `K(𝒰_G)` are
translates of each other: the faces of `K(𝒰_G)` correspond to the orbits of faces of `K(𝒰)`
(Bredon, p. 135). -/
theorem exists_smul_eq_of_image_eq [DecidableEq (MulAction.orbitRel.Quotient G 𝒰.Vertex)]
    (h : 𝒰.IsRegular) {s t : Finset 𝒰.Vertex} (hs : s ∈ 𝒰.nerve) (ht : t ∈ 𝒰.nerve)
    (hst : s.image (orbitQuotMk G) = t.image (orbitQuotMk G)) :
    ∃ g : G, s.image (g • ·) = t :=
  (h.conditionB ⊤).exists_smul_eq_of_image_eq hs ht hst

section Comap

omit [TopologicalSpace X] in
/-- Preimages of sets of the orbit space are invariant. -/
theorem smul_preimage_mk (g : G) (W : Set (MulAction.orbitRel.Quotient G X)) :
    g • (Quotient.mk (MulAction.orbitRel G X) ⁻¹' W) =
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' W := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage]
  have h : Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x) = Quotient.mk _ x :=
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g⁻¹))
  rw [h]

variable (𝒲 : Covering (MulAction.orbitRel.Quotient G X))

/-- **The `G`-covering `π⁻¹𝒲`** of `X` for a covering `𝒲` of the orbit space (Bredon, p. 135):
its members are invariant. -/
def orbitComap : GCovering G X where
  sets := (Quotient.mk (MulAction.orbitRel G X) ⁻¹' ·) '' 𝒲.sets
  isOpen := by
    rintro _ ⟨W, hW, rfl⟩
    exact (𝒲.isOpen W hW).preimage continuous_quotient_mk'
  sUnion_eq := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨W, hW, hxW⟩ := 𝒲.exists_mem (Quotient.mk _ x)
    exact mem_sUnion.mpr ⟨_, ⟨W, hW, rfl⟩, hxW⟩
  smul_mem := by
    rintro g _ ⟨W, hW, rfl⟩
    exact ⟨W, hW, (smul_preimage_mk g W).symm⟩
  eq_of_inter := by
    rintro g _ ⟨W, -, rfl⟩ -
    exact smul_preimage_mk g W

variable {𝒲}

/-- The set of `(π⁻¹𝒲)_G` indexed by the orbit of `π⁻¹ W` is `W`. -/
theorem orbitSet_orbitComap_mk {V : (orbitComap 𝒲).Vertex}
    {W : Set (MulAction.orbitRel.Quotient G X)}
    (hVW : Quotient.mk (MulAction.orbitRel G X) ⁻¹' W = V.val) :
    (orbitComap 𝒲).orbitSet (Quotient.mk _ V) = W := by
  rw [orbitSet_mk, ← hVW, image_preimage_eq W Quotient.mk_surjective]

/-- **`(π⁻¹𝒲)_G = 𝒲`** (Bredon, p. 135): the sets of `(π⁻¹𝒲)_G` are the nonempty members of
`𝒲`. -/
theorem range_orbitSet_orbitComap :
    range (orbitComap 𝒲).orbitSet = {W ∈ 𝒲.sets | W.Nonempty} := by
  ext W
  constructor
  · rintro ⟨o, rfl⟩
    induction o using Quotient.inductionOn with
    | h V =>
      obtain ⟨W', hW', hVW⟩ := V.mem
      rw [orbitSet_orbitComap_mk hVW]
      exact ⟨hW', orbitSet_orbitComap_mk hVW ▸ orbitSet_nonempty (Quotient.mk _ V)⟩
  · rintro ⟨hW, hne⟩
    let V : (orbitComap 𝒲).Vertex :=
      ⟨_, ⟨W, hW, rfl⟩, hne.preimage Quotient.mk_surjective⟩
    exact ⟨Quotient.mk _ V, orbitSet_orbitComap_mk rfl⟩

/-- Each nonempty member of `𝒲` occurs once in `(π⁻¹𝒲)_G`. -/
theorem injective_orbitSet_orbitComap : Function.Injective (orbitComap 𝒲).orbitSet := by
  intro o o'
  induction o using Quotient.inductionOn with
  | h V =>
    induction o' using Quotient.inductionOn with
    | h V' =>
      intro h
      obtain ⟨W, -, hVW⟩ := V.mem
      obtain ⟨W', -, hVW'⟩ := V'.mem
      rw [orbitSet_orbitComap_mk hVW, orbitSet_orbitComap_mk hVW'] at h
      have hV : V = V' := Vertex.ext (by rw [← hVW, ← hVW', h])
      rw [hV]

end Comap

end GCovering

end TopComb.Cech
