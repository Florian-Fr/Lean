module

public import TopComb.Cech.Basic

@[expose] public section

/-!
# Image coverings

Bredon, *Introduction to Compact Transformation Groups*, p. 134. Let `w : W → Set X` be a family
of open sets covering a `G`-space `X`, indexed by the vertices of a simplicial `G`-complex `L`,
equivariant (`w (g • v) = g • w v`) and such that a finite set of indices whose members have a
common point is a face of `L`. The book's example is the covering `k⁻¹L` of `X` by the inverse
images of the open vertex stars under an equivariant map `k : X → |L|`.

* `Cech.GCovering.imageCover`: the self-indexed covering `{w v} \ {∅}`. It is a `G`-covering as
  soon as a member meeting its translate equals it; this holds when `L` satisfies condition (A′)
  (`Cech.GCovering.imageCover_primitive_of_conditionA'`).
* `Cech.GCovering.isRegular_imageCover`: the covering is regular when the action on `L` is
  regular ("(A′) and (B) pass from `L` to the nerve", p. 134). Distinct indices may have the
  same member; the proof chooses one index for each member of a face of the nerve.
* `Cech.GCovering.dimLE_imageCover`, `Cech.GCovering.locallyFinite_imageCover`,
  `Cech.GCovering.imageCover_refines`: the dimension of the covering is at most that of `L`,
  it is locally finite when the family is, and it refines a covering when every `w v` lies in a
  member.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech.GCovering

universe u

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X] {W : Type*}
  [MulAction G W]

omit [TopologicalSpace X] in
/-- The nonempty sets `w v` cover `X`. -/
theorem sUnion_range_diff_empty (w : W → Set X) (hcover : ∀ x, ∃ v, x ∈ w v) :
    ⋃₀ (range w \ {∅}) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨v, hv⟩ := hcover x
  exact ⟨w v, ⟨mem_range_self v, fun h => (h ▸ hv : x ∈ (∅ : Set X))⟩, hv⟩

/-- **Image coverings** (Bredon, p. 134): the self-indexed covering `{w v} \ {∅}` of `X` by the
nonempty members of an equivariant family `w` of open sets covering `X`, a `G`-covering when a
member meeting its translate equals it. -/
def imageCover (w : W → Set X) (hopen : ∀ v, IsOpen (w v)) (hcover : ∀ x, ∃ v, x ∈ w v)
    (hsmul : ∀ (g : G) (v : W), w (g • v) = g • w v)
    (hprim : ∀ (g : G) (v : W), (w v ∩ w (g • v)).Nonempty → w (g • v) = w v) :
    GCovering G X where
  sets := range w \ {∅}
  isOpen := by
    rintro _ ⟨⟨v, rfl⟩, -⟩
    exact hopen v
  sUnion_eq := sUnion_range_diff_empty w hcover
  smul_mem := by
    rintro g _ ⟨⟨v, rfl⟩, hne⟩
    refine ⟨⟨g • v, hsmul g v⟩, fun h => hne ?_⟩
    have h' : g • w v = ∅ := h
    rw [mem_singleton_iff, ← smul_set_eq_empty (a := g), h']
  eq_of_inter := by
    rintro g _ ⟨⟨v, rfl⟩, -⟩ h
    rw [← hsmul]
    exact hprim g v (by rwa [hsmul])

variable {w : W → Set X} {hopen : ∀ v, IsOpen (w v)} {hcover : ∀ x, ∃ v, x ∈ w v}
  {hsmul : ∀ (g : G) (v : W), w (g • v) = g • w v}
  {hprim : ∀ (g : G) (v : W), (w v ∩ w (g • v)).Nonempty → w (g • v) = w v}

theorem mem_imageCover_sets {U : Set X} :
    U ∈ (imageCover w hopen hcover hsmul hprim).sets ↔ (∃ v, w v = U) ∧ U.Nonempty := by
  change U ∈ range w \ {∅} ↔ _
  simp only [Set.mem_sdiff, Set.mem_range, mem_singleton_iff, Set.nonempty_iff_ne_empty, ne_eq]

/-- Every vertex of an image covering is a member `w v`. -/
theorem exists_eq_of_vertex (V : (imageCover w hopen hcover hsmul hprim).Vertex) :
    ∃ v, w v = V.val :=
  (mem_imageCover_sets.mp V.mem).1

omit [MulAction G X] [TopologicalSpace X] in
/-- **Primitivity from condition (A′)**: if a finite set of indices whose members have a common
point is a face of `L` and `L` satisfies (A′), a member `w v` meeting `w (g • v)` equals it. -/
theorem imageCover_primitive_of_conditionA' {L : AbstractSimplicialComplex W}
    (hL : ∀ s : Finset W, s.Nonempty → (⋂ v ∈ s, w v).Nonempty → s ∈ L)
    (hA' : Smith.ConditionA' L G) (g : G) (v : W) (h : (w v ∩ w (g • v)).Nonempty) :
    w (g • v) = w v := by
  classical
  obtain ⟨x, hxv, hxgv⟩ := h
  have hs : ({v, g • v} : Finset W) ∈ L := by
    refine hL _ (Finset.insert_nonempty _ _) ⟨x, mem_iInter₂.mpr fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hxv
    · rw [Finset.mem_singleton.mp hu]; exact hxgv
  rw [hA' g hs v (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]

/-- A face of the nerve of an image covering has a common point. -/
theorem exists_mem_of_mem_nerve {𝒱 : GCovering G X} {s : Finset 𝒱.Vertex}
    (hs : s ∈ 𝒱.nerve) : ∃ x, ∀ V ∈ s, x ∈ V.val := by
  obtain ⟨x, hx⟩ := hs.2
  exact ⟨x, fun V hV => mem_iInter₂.mp hx V hV⟩

/-- **Faces of the nerve of an image covering come from faces of `L`**: choosing an index for
every vertex, a face of the nerve is sent injectively onto a face of `L`. -/
theorem image_choose_mem {L : AbstractSimplicialComplex W}
    (hL : ∀ s : Finset W, s.Nonempty → (⋂ v ∈ s, w v).Nonempty → s ∈ L) [DecidableEq W]
    {s : Finset (imageCover w hopen hcover hsmul hprim).Vertex}
    (hs : s ∈ (imageCover w hopen hcover hsmul hprim).nerve) :
    s.image (fun V => (exists_eq_of_vertex V).choose) ∈ L := by
  obtain ⟨x, hx⟩ := exists_mem_of_mem_nerve hs
  refine hL _ (hs.1.image _) ⟨x, mem_iInter₂.mpr fun u hu => ?_⟩
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hu
  rw [(exists_eq_of_vertex V).choose_spec]
  exact hx V hV

/-- The choice of indices is injective on the vertices. -/
theorem choose_injective :
    Function.Injective
      (fun V : (imageCover w hopen hcover hsmul hprim).Vertex => (exists_eq_of_vertex V).choose) :=
  fun V V' h => Vertex.ext (by
    rw [← (exists_eq_of_vertex V).choose_spec, ← (exists_eq_of_vertex V').choose_spec]
    exact congrArg w h)

/-- **Regularity passes to image coverings** (Bredon, p. 134): if the action on `L` is regular
and a finite set of indices whose members have a common point is a face of `L`, the image
covering is a regular `G`-covering. -/
theorem isRegular_imageCover {L : AbstractSimplicialComplex W} [Smith.IsRegularAction L G]
    (hL : ∀ s : Finset W, s.Nonempty → (⋂ v ∈ s, w v).Nonempty → s ∈ L) :
    (imageCover w hopen hcover hsmul hprim).IsRegular := by
  classical
  set 𝒱 := imageCover w hopen hcover hsmul hprim
  let σ : 𝒱.Vertex → W := fun V => (exists_eq_of_vertex V).choose
  have hσ : ∀ V, w (σ V) = V.val := fun V => (exists_eq_of_vertex V).choose_spec
  refine ⟨fun H => ?_⟩
  intro s hs t ht f hf
  have hsL : s.image σ ∈ L := image_choose_mem hL hs
  obtain ⟨y, hy⟩ := exists_mem_of_mem_nerve ht
  -- the translated indices have the common point `y`
  have htL : s.image (fun V => (f V : G) • σ V) ∈ L := by
    refine hL _ (hs.1.image _) ⟨y, mem_iInter₂.mpr fun u hu => ?_⟩
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hu
    have := hy _ (hf V hV)
    rwa [Vertex.smul_val, ← hσ V, ← hsmul] at this
  -- the elements of `H` as a function of the indices
  let f' : W → H := fun u => if h : ∃ V ∈ s, σ V = u then f h.choose else 1
  have hf' : ∀ V ∈ s, f' (σ V) = f V := by
    intro V hV
    have h : ∃ V' ∈ s, σ V' = σ V := ⟨V, hV, rfl⟩
    simp only [f', h, dite_true]
    rw [choose_injective h.choose_spec.2]
  obtain ⟨h, hh⟩ := Smith.IsRegularAction.conditionB (K := L) H hsL htL f' fun u hu => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hu
    rw [hf' V hV]
    exact Finset.mem_image_of_mem _ hV
  refine ⟨h, fun V hV => Vertex.ext ?_⟩
  have h1 := hh (σ V) (Finset.mem_image_of_mem _ hV)
  rw [hf' V hV] at h1
  change (h : G) • V.val = (f V : G) • V.val
  rw [← hσ V, ← hsmul, ← hsmul, h1]

/-- **The dimension of an image covering** is at most that of `L`. -/
theorem card_le_of_mem_nerve_imageCover {L : AbstractSimplicialComplex W}
    (hL : ∀ s : Finset W, s.Nonempty → (⋂ v ∈ s, w v).Nonempty → s ∈ L) {N : ℕ}
    (hN : ∀ t ∈ L, t.card ≤ N) {s : Finset (imageCover w hopen hcover hsmul hprim).Vertex}
    (hs : s ∈ (imageCover w hopen hcover hsmul hprim).nerve) : s.card ≤ N := by
  classical
  have := hN _ (image_choose_mem hL hs)
  rwa [Finset.card_image_of_injective _ choose_injective] at this

/-- An image covering has dimension at most `n` if `L` has. -/
theorem dimLE_imageCover {L : AbstractSimplicialComplex W}
    (hL : ∀ s : Finset W, s.Nonempty → (⋂ v ∈ s, w v).Nonempty → s ∈ L) {n : ℕ}
    (hN : ∀ t ∈ L, t.card ≤ n + 1) : (imageCover w hopen hcover hsmul hprim).DimLE n :=
  fun _ hs => card_le_of_mem_nerve_imageCover hL hN hs

/-- An image covering of a locally finite family is locally finite. -/
theorem locallyFinite_imageCover (hlf : LocallyFinite w) :
    LocallyFinite fun V : (imageCover w hopen hcover hsmul hprim).Vertex => V.val := by
  intro x
  obtain ⟨O, hO, hfin⟩ := hlf x
  refine ⟨O, hO, Set.Finite.of_finite_image ?_ (Vertex.val_injective.injOn)⟩
  refine (hfin.image w).subset ?_
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨v, hv⟩ := exists_eq_of_vertex V
  exact ⟨v, show (w v ∩ O).Nonempty by rwa [hv], hv⟩

/-- An image covering refines `𝒰` if every `w v` lies in a member of `𝒰`. -/
theorem imageCover_refines {H : Type*} [Group H] [MulAction H X] {𝒰 : GCovering H X}
    (h : ∀ v, ∃ U ∈ 𝒰.sets, w v ⊆ U) : (imageCover w hopen hcover hsmul hprim).Refines 𝒰 := by
  rintro _ ⟨⟨v, rfl⟩, -⟩
  exact h v

end TopComb.Cech.GCovering
