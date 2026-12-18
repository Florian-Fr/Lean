module

public import TopComb.Cech.Basic
public import TopComb.Dimension.Refinement
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finitistic spaces and finite-dimensional coverings

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 133. A space is
*finitistic* (`Cech.Finitistic`) if every open covering has a finite-dimensional open refinement.

* `Cech.GCovering.dimLE_of_subset_finset`, `Cech.finitistic_of_compactSpace`: finite coverings
  are finite-dimensional, compact spaces are finitistic.
* `Cech.GCovering.exists_refines_dimLE_of_coveringDimLE`, `Cech.finitistic_of_coveringDimLE`: a
  paracompact Hausdorff space of covering dimension at most `n` has refinements of dimension at
  most `n` of every covering; in particular it is finitistic.
* `Cech.Finitistic.subtype_of_isClosed`: closed subspaces of finitistic spaces are finitistic.
* `Cech.GCovering.invInter 𝒰`: for a finite group `G`, the invariant covering
  `⋂_g g𝒰 = {⋂_g g U_g}` refining `𝒰` (p. 133), with
  `dim ⋂_g g𝒰 ≤ (n + 1)^|G| − 1` when `dim 𝒰 ≤ n` (`dimLE_invInter`). Hence for finitistic `X`
  the finite-dimensional invariant coverings are cofinal
  (`Cech.Finitistic.exists_invariant_refines_dimLE`).
-/

noncomputable section

open Set Finset AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The dimension bound is monotone. -/
theorem DimLE.mono {𝒰 : GCovering G X} {m n : ℕ} (h : 𝒰.DimLE m) (hmn : m ≤ n) : 𝒰.DimLE n :=
  fun s hs => (h s hs).trans (Nat.succ_le_succ hmn)

/-- A covering whose members lie in a finite set `F` has dimension at most `|F|`. -/
theorem dimLE_of_subset_finset {𝒰 : GCovering G X} (F : Finset (Set X)) (hF : 𝒰.sets ⊆ F) :
    𝒰.DimLE F.card := by
  classical
  intro s _
  rw [← Finset.card_image_of_injective s Vertex.val_injective]
  refine (Finset.card_le_card fun U hU => ?_).trans (Nat.le_succ _)
  obtain ⟨V, -, rfl⟩ := Finset.mem_image.mp hU
  exact hF V.mem

/-- **Refinements of dimension at most `n`.** On a paracompact Hausdorff space of covering
dimension at most `n`, every open covering has an open refinement whose nerve has dimension at
most `n` (from the locally finite shrinkings of order at most `n + 1`,
`TopComb.CoveringDimLE.exists_locallyFinite_shrinking`). -/
theorem exists_refines_dimLE_of_coveringDimLE [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : CoveringDimLE X n) (𝒰 : GCovering G X) :
    ∃ 𝒱 : Covering X, 𝒱.Refines 𝒰 ∧ 𝒱.DimLE n := by
  classical
  obtain ⟨W, hWo, hWU, -, hWc, hWord⟩ := hdim.exists_locallyFinite_shrinking
    (fun i : 𝒰.sets => (i : Set X)) (fun i => 𝒰.isOpen i i.2)
    (by rw [← sUnion_eq_iUnion]; exact 𝒰.sUnion_eq)
  let 𝒱 : Covering X := ofSets (range W) (by rintro _ ⟨i, rfl⟩; exact hWo i)
    (by rw [sUnion_range]; exact hWc)
  refine ⟨𝒱, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, i.2, hWU i⟩
  · intro s ⟨_, x, hx⟩
    have hidx : ∀ V : 𝒱.Vertex, ∃ i, W i = V.val := fun V => V.mem
    choose φ hφ using hidx
    have hinj : Function.Injective φ := fun V V' h =>
      Vertex.ext (by rw [← hφ V, ← hφ V', h])
    rw [← Finset.card_image_of_injective s hinj]
    have hsub : ((s.image φ : Finset 𝒰.sets) : Set 𝒰.sets) ⊆ {i | x ∈ W i} := by
      intro i hi
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hi
      change x ∈ W (φ V)
      rw [hφ V]
      exact mem_iInter₂.mp hx V hV
    have h := (encard_le_encard hsub).trans (hWord x)
    rw [encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h

end GCovering

variable {X : Type u} [TopologicalSpace X]

/-- **Finite-dimensional spaces are finitistic** (Bredon, p. 133): a paracompact Hausdorff space
of finite covering dimension is finitistic. -/
theorem finitistic_of_coveringDimLE [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : CoveringDimLE X n) : Finitistic X := fun 𝒰 =>
  let ⟨𝒱, h𝒱, hdim𝒱⟩ := GCovering.exists_refines_dimLE_of_coveringDimLE hdim 𝒰
  ⟨𝒱, h𝒱, n, hdim𝒱⟩

/-- **Compact spaces are finitistic** (Bredon, p. 133): a finite subcovering is a
finite-dimensional refinement. -/
theorem finitistic_of_compactSpace [CompactSpace X] : Finitistic X := by
  classical
  intro 𝒰
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : 𝒰.sets => (i : Set X))
    (fun i => 𝒰.isOpen i i.2) (by rw [← sUnion_eq_iUnion, 𝒰.sUnion_eq])
  let F : Finset (Set X) := t.image (↑)
  let 𝒱 : Covering X := GCovering.ofSets F
    (fun U hU => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
      exact 𝒰.isOpen i i.2)
    (eq_univ_of_forall fun x => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_sUnion.mpr ⟨i, Finset.mem_image_of_mem _ hi, hx⟩)
  refine ⟨𝒱, fun U hU => ?_, F.card, GCovering.dimLE_of_subset_finset F subset_rfl⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
  exact ⟨i, i.2, subset_rfl⟩

/-- **Closed subspaces of finitistic spaces are finitistic.** A covering of `A` extends to the
covering of `X` by open sets meeting `A` in its members together with `X ∖ A`; a
finite-dimensional refinement of it restricts to `A`. -/
theorem Finitistic.subtype_of_isClosed (hX : Finitistic X) {A : Set X} (hA : IsClosed A) :
    Finitistic A := by
  classical
  intro 𝒰
  -- open sets of `X` cutting out the members of `𝒰`
  have hext : ∀ U : 𝒰.sets, ∃ U' : Set X, IsOpen U' ∧ (↑) ⁻¹' U' = (U : Set A) := fun U =>
    isOpen_induced_iff.mp (𝒰.isOpen U U.2)
  choose e he hAe using hext
  let 𝒮 : Set (Set X) := insert Aᶜ (range e)
  have h𝒮o : ∀ S ∈ 𝒮, IsOpen S := by
    rintro S (rfl | ⟨U, rfl⟩)
    exacts [hA.isOpen_compl, he U]
  have h𝒮c : ⋃₀ 𝒮 = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem ⟨x, hx⟩
      refine mem_sUnion.mpr ⟨e ⟨U, hU⟩, Or.inr ⟨_, rfl⟩, ?_⟩
      have : (⟨x, hx⟩ : A) ∈ (↑) ⁻¹' e ⟨U, hU⟩ := by rw [hAe]; exact hxU
      exact this
    · exact mem_sUnion.mpr ⟨Aᶜ, Or.inl rfl, hx⟩
  obtain ⟨𝒲, h𝒲, n, hn⟩ := hX (GCovering.ofSets 𝒮 h𝒮o h𝒮c)
  -- the restriction of `𝒲` to `A`, without the empty sets
  let T : Set (Set A) := {W | W.Nonempty ∧ ∃ V ∈ 𝒲.sets, (↑) ⁻¹' V = W}
  have hTo : ∀ W ∈ T, IsOpen W := by
    rintro _ ⟨-, V, hV, rfl⟩
    exact (𝒲.isOpen V hV).preimage continuous_subtype_val
  have hTc : ⋃₀ T = univ := by
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨V, hV, haV⟩ := 𝒲.exists_mem a
    exact mem_sUnion.mpr ⟨_, ⟨⟨a, haV⟩, V, hV, rfl⟩, haV⟩
  refine ⟨GCovering.ofSets T hTo hTc, ?_, n, ?_⟩
  · rintro _ ⟨hne, V, hV, rfl⟩
    obtain ⟨S, hS, hVS⟩ := h𝒲 V hV
    rcases hS with rfl | ⟨U, rfl⟩
    · obtain ⟨a, ha⟩ := hne
      exact absurd a.2 (hVS ha)
    · exact ⟨U, U.2, fun a ha => hAe U ▸ hVS ha⟩
  · intro s ⟨hs, a, ha⟩
    have hlift : ∀ W : (GCovering.ofSets T hTo hTc).Vertex, ∃ V : 𝒲.Vertex,
        (↑) ⁻¹' V.val = W.val := fun W => by
      obtain ⟨-, V, hV, hVW⟩ := W.mem
      obtain ⟨b, hb⟩ := W.nonempty
      rw [← hVW] at hb
      exact ⟨⟨V, hV, b, hb⟩, hVW⟩
    choose φ hφ using hlift
    have hinj : Function.Injective φ := fun W W' h =>
      GCovering.Vertex.ext (by rw [← hφ W, ← hφ W', h])
    rw [← Finset.card_image_of_injective s hinj]
    refine hn _ ⟨hs.image φ, a, mem_iInter₂.mpr fun V hV => ?_⟩
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hV
    have : a ∈ (↑) ⁻¹' (φ W).val := by rw [hφ W]; exact mem_iInter₂.mp ha W hW
    exact this

namespace GCovering

variable {G : Type*} [Group G] [MulAction G X] [Finite G] [ContinuousConstSMul G X]

variable (G) in
/-- **The invariant covering `⋂_g g𝒰`** (Bredon, p. 133): the sets `⋂_g g U_g` for families
`(U_g)` of members of `𝒰`. -/
def invInter {H : Type*} [Group H] [MulAction H X] (𝒰 : GCovering H X) : Covering X :=
  ofSets {W | ∃ U : G → Set X, (∀ g, U g ∈ 𝒰.sets) ∧ ⋂ g, g • U g = W}
    (by
      rintro _ ⟨U, hU, rfl⟩
      exact isOpen_iInter_of_finite fun g => (𝒰.isOpen _ (hU g)).smul g)
    (eq_univ_of_forall fun x => by
      choose U hU hxU using fun g : G => 𝒰.exists_mem (g⁻¹ • x)
      refine mem_sUnion.mpr ⟨_, ⟨U, hU, rfl⟩, mem_iInter.mpr fun g => ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem]
      exact hxU g)

variable {H : Type*} [Group H] [MulAction H X] {𝒰 : GCovering H X}

theorem mem_invInter {W : Set X} :
    W ∈ (invInter G 𝒰).sets ↔ ∃ U : G → Set X, (∀ g, U g ∈ 𝒰.sets) ∧ ⋂ g, g • U g = W :=
  Iff.rfl

/-- `⋂_g g𝒰` refines `𝒰`. -/
theorem invInter_refines : (invInter G 𝒰).Refines 𝒰 := by
  rintro _ ⟨U, hU, rfl⟩
  refine ⟨U 1, hU 1, ?_⟩
  have h := iInter_subset (fun g : G => g • U g) 1
  rwa [one_smul] at h

/-- `⋂_g g𝒰` is invariant. -/
theorem smul_mem_invInter (g : G) {W : Set X} (hW : W ∈ (invInter G 𝒰).sets) :
    g • W ∈ (invInter G 𝒰).sets := by
  obtain ⟨U, hU, rfl⟩ := hW
  refine ⟨fun k => U (g⁻¹ * k), fun k => hU _, ?_⟩
  rw [smul_set_iInter]
  exact ((Equiv.mulLeft g).iInf_congr fun i => by simp [smul_smul]).symm

/-- **The dimension of `⋂_g g𝒰`** (Bredon, p. 133): if `dim 𝒰 ≤ n`, then
`dim ⋂_g g𝒰 ≤ (n + 1)^|G| − 1`. The members of `⋂_g g𝒰` through a point `x` are determined by
families `(U_g)` with `g⁻¹ x ∈ U_g`, at most `n + 1` choices for each `g`. -/
theorem dimLE_invInter {n : ℕ} (h : 𝒰.DimLE n) :
    (invInter G 𝒰).DimLE ((n + 1) ^ Nat.card G - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rintro s ⟨hs, x, hx⟩
  -- a family `(U_g)` for each vertex of the face, as vertices of `K(𝒰)`
  have hfam : ∀ W : (invInter G 𝒰).Vertex, x ∈ W.val →
      ∃ φ : G → 𝒰.Vertex, ⋂ g, g • (φ g).val = W.val := by
    intro W hxW
    obtain ⟨U, hU, hUW⟩ := W.mem
    have hmem : ∀ g, g⁻¹ • x ∈ U g := fun g => by
      have h1 := hUW ▸ hxW
      rw [← mem_smul_set_iff_inv_smul_mem]
      exact mem_iInter.mp h1 g
    exact ⟨fun g => ⟨U g, hU g, _, hmem g⟩, hUW⟩
  have hxs : ∀ W ∈ s, x ∈ W.val := fun W hW => mem_iInter₂.mp hx W hW
  have : Nonempty 𝒰.Vertex :=
    let ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
    ⟨⟨U, hU, x, hxU⟩⟩
  choose! φ hφ using hfam
  have hinj : Set.InjOn φ s := fun W hW W' hW' h =>
    Vertex.ext (by rw [← hφ W (hxs W hW), ← hφ W' (hxs W' hW'), h])
  -- the vertices `U_g` through `g⁻¹ x`
  let T : G → Finset 𝒰.Vertex := fun g => s.image fun W => φ W g
  have hT : ∀ g, (T g).card ≤ n + 1 := fun g => by
    refine h _ ⟨hs.image _, g⁻¹ • x, mem_iInter₂.mpr fun U hU => ?_⟩
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU
    have h1 := (hφ W (hxs W hW)).symm ▸ hxs W hW
    rw [← mem_smul_set_iff_inv_smul_mem]
    exact mem_iInter.mp h1 g
  have hsub : s.image φ ⊆ Fintype.piFinset T := fun f hf => by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun g => Finset.mem_image_of_mem _ hW
  have hpow : 1 ≤ (n + 1) ^ Nat.card G := Nat.one_le_pow _ _ (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpow, ← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.prod_le_pow_card _ _ _ fun g _ => hT g

end GCovering

/-- **Finite-dimensional invariant coverings are cofinal** in a finitistic space with an action
of a finite group (Bredon, p. 133). -/
theorem Finitistic.exists_invariant_refines_dimLE (G : Type*) [Group G] [MulAction G X]
    [Finite G] [ContinuousConstSMul G X] (hX : Finitistic X) (𝒰 : Covering X) :
    ∃ 𝒱 : Covering X, 𝒱.Refines 𝒰 ∧ (∀ g : G, ∀ V ∈ 𝒱.sets, g • V ∈ 𝒱.sets) ∧
      ∃ n, 𝒱.DimLE n := by
  obtain ⟨𝒲, h𝒲, n, hn⟩ := hX 𝒰
  exact ⟨GCovering.invInter G 𝒲, GCovering.invInter_refines.trans h𝒲,
    fun g _ hV => GCovering.smul_mem_invInter g hV, _, GCovering.dimLE_invInter hn⟩

end TopComb.Cech
