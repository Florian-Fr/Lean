module

public import TopComb.Cech.Tautness

@[expose] public section

/-!
# The Čech cohomology of a preconnected space relative to a nonempty set, in degree `0`

For a preconnected space `Y` and a nonempty `B ⊆ Y`, `Ȟ⁰(Y, B; M) = 0`
(`Cech.subsingleton_cohomology_zero_of_preconnected`). Already on the nerve of every open covering
`𝒱`, a relative `0`-cocycle takes the same value on two vertices that meet, so the sets where it
takes the value of a vertex meeting `B` and where it does not are disjoint open sets covering
`Y`; the cocycle vanishes (`Cech.GCovering.subsingleton_relCohomology_zero_of_preconnected`).
-/

noncomputable section

open Set Finset CategoryTheory AbstractSimplicialComplex

namespace TopComb.Cech

universe u v

namespace GCovering

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- A `0`-cell with vertices among `V, W` is `{V}` or `{W}`. -/
theorem eq_vertex_or_eq_vertex {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (d : RealizationCell K 0) {V W : ι} (h : d.1.1 ⊆ {V, W}) :
    d = RealizationCell.vertex K V ∨ d = RealizationCell.vertex K W := by
  rw [d.eq_vertex]
  rcases Finset.mem_insert.1 (h (d.vertexEmbedding_mem 0)) with h₀ | h₀
  · exact Or.inl (by rw [h₀])
  · exact Or.inr (by rw [Finset.mem_singleton.1 h₀])

/-- **Relative `0`-cocycles on the nerve of a covering of a preconnected space vanish**: for a
nonempty `B`, `H⁰(K(𝒱), K(𝒱|B); M) = 0`. -/
theorem subsingleton_relCohomology_zero_of_preconnected [PreconnectedSpace Y] (𝒱 : Covering Y)
    {B : Set Y} (hB : B.Nonempty) :
    Subsingleton (Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M 0) := by
  classical
  set K := 𝒱.nerve
  set L := 𝒱.subnerve .rel B
  set C := Smith.relChainComplex K L R
  set D := C.linearYonedaObj R M
  suffices h : ∀ a : D.cycles 0, a = 0 by
    have : Subsingleton (D.cycles 0) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact D.isoHomologyπ₀.toLinearEquiv.toEquiv.symm.subsingleton
  intro a
  have hinj : Function.Injective (D.iCycles 0).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj ((?_ : (D.iCycles 0).hom a = 0).trans (map_zero _).symm)
  set f : C.X 0 ⟶ M := (D.iCycles 0).hom a with hf
  have hcoc : C.d 1 0 ≫ f = 0 := TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 0 1 a
  let φ : Smith.RelChain K L R 0 →ₗ[R] M := f.hom
  -- the value of the cocycle on a `0`-cell of `K`
  let g' : RealizationCell K 0 → M := fun d => φ (Smith.RelChain.proj R L 0 (Finsupp.single d 1))
  have hedge : ∀ c : RealizationCell K 1, g' (c.face 0) = g' (c.face 1) := fun c => by
    have h := congrArg (fun φ : C.X 1 ⟶ M => φ.hom (Smith.RelChain.proj R L 1
      (Finsupp.single c 1))) hcoc
    have h' : f.hom ((C.d (0 + 1) 0).hom (Smith.RelChain.proj R L 1 (Finsupp.single c 1))) = 0 :=
      h
    rw [Smith.relChainComplex_d] at h'
    change φ ((Smith.RelChain.boundary R 0 ∘ₗ Smith.RelChain.proj R L 1)
      (Finsupp.single c 1)) = 0 at h'
    replace h := h'
    rw [Smith.RelChain.boundary_comp_proj, LinearMap.comp_apply,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_sum, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, map_neg] at h
    exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h)
  let g : 𝒱.Vertex → M := fun V => g' (RealizationCell.vertex K V)
  -- vertices that meet have the same value
  have hmeet : ∀ V W : 𝒱.Vertex, (V.val ∩ W.val).Nonempty → g V = g W := fun V W hVW => by
    by_cases hne : V = W
    · rw [hne]
    have hK : ({V, W} : Finset 𝒱.Vertex) ∈ K := by
      refine mem_nerve.2 ⟨Finset.insert_nonempty _ _, ?_⟩
      obtain ⟨y, hyV, hyW⟩ := hVW
      exact ⟨y, mem_iInter₂.2 fun U hU => by
        rcases Finset.mem_insert.1 hU with rfl | hU
        · exact hyV
        · rw [Finset.mem_singleton.1 hU]
          exact hyW⟩
    let c : RealizationCell K 1 := ⟨⟨{V, W}, hK⟩, Finset.card_pair hne⟩
    have h₀ := eq_vertex_or_eq_vertex (c.face 0) (c.face_val_subset 0)
    have h₁ := eq_vertex_or_eq_vertex (c.face 1) (c.face_val_subset 1)
    have hfi : c.face 0 ≠ c.face 1 := fun h => absurd (c.face_injective h) (by decide)
    have he := hedge c
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · exact absurd (h₀.trans h₁.symm) hfi
    · rw [h₀, h₁] at he
      exact he
    · rw [h₀, h₁] at he
      exact he.symm
    · exact absurd (h₀.trans h₁.symm) hfi
  -- a vertex meeting `B` has value `0`
  obtain ⟨y₀, hy₀⟩ := hB
  obtain ⟨U₀, hU₀, hy₀U⟩ := 𝒱.exists_mem y₀
  let V₀ : 𝒱.Vertex := ⟨U₀, hU₀, y₀, hy₀U⟩
  have hV₀ : g V₀ = 0 := by
    have hL : (RealizationCell.vertex K V₀).1.1 ∈ L := by
      rw [RealizationCell.vertex_val]
      refine ⟨Finset.singleton_nonempty _, y₀, ?_, hy₀⟩
      simpa using hy₀U
    change φ (Smith.RelChain.proj R L 0 (Finsupp.single _ 1)) = 0
    rw [Smith.RelChain.proj_single_of_mem hL, map_zero]
  -- connectedness
  have hall : ∀ V : 𝒱.Vertex, g V = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨V₁, hV₁⟩ := hcon
    let S := ⋃ V : {V : 𝒱.Vertex // g V = 0}, V.1.val
    let T := ⋃ V : {V : 𝒱.Vertex // g V ≠ 0}, V.1.val
    have hS : IsOpen S := isOpen_iUnion fun V => 𝒱.isOpen _ V.1.mem
    have hT : IsOpen T := isOpen_iUnion fun V => 𝒱.isOpen _ V.1.mem
    have hcov : Set.univ ⊆ S ∪ T := fun y _ => by
      obtain ⟨U, hU, hyU⟩ := 𝒱.exists_mem y
      by_cases h : g ⟨U, hU, y, hyU⟩ = 0
      · exact Or.inl (mem_iUnion.2 ⟨⟨⟨U, hU, y, hyU⟩, h⟩, hyU⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨⟨U, hU, y, hyU⟩, h⟩, hyU⟩)
    obtain ⟨z, -, hzS, hzT⟩ := isPreconnected_univ S T hS hT hcov
      ⟨y₀, trivial, mem_iUnion.2 ⟨⟨V₀, hV₀⟩, hy₀U⟩⟩
      (let ⟨y, hy⟩ := V₁.nonempty; ⟨y, trivial, mem_iUnion.2 ⟨⟨V₁, hV₁⟩, hy⟩⟩)
    obtain ⟨⟨W₁, hW₁⟩, hz₁⟩ := mem_iUnion.1 hzS
    obtain ⟨⟨W₂, hW₂⟩, hz₂⟩ := mem_iUnion.1 hzT
    exact hW₂ ((hmeet W₂ W₁ ⟨z, hz₂, hz₁⟩).trans hW₁)
  -- the cocycle vanishes
  refine ModuleCat.hom_ext (?_ : φ = 0)
  refine Finsupp.lhom_ext fun c r => ?_
  rw [LinearMap.zero_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  have hc : Finsupp.single c (1 : R) = Smith.RelChain.proj R L 0 (Finsupp.single c.cell 1) := by
    rw [Smith.RelChain.proj_single_of_notMem c.notMem]
  rw [hc]
  have := hall (c.cell.vertexEmbedding 0)
  change g' (RealizationCell.vertex K _) = 0 at this
  rw [← c.cell.eq_vertex] at this
  change r • g' c.cell = 0
  rw [this, smul_zero]

end GCovering

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]

/-- **`Ȟ⁰(Y, B; M) = 0` for a preconnected space `Y` and a nonempty set `B`.** -/
theorem subsingleton_cohomology_zero_of_preconnected [PreconnectedSpace Y] {B : Set Y}
    (hB : B.Nonempty) (M : ModuleCat.{max u v} R) :
    Subsingleton (cohomology PUnit.{1} Y B M 0) := by
  refine ⟨fun x x' => ?_⟩
  suffices h : ∀ x : cohomology PUnit.{1} Y B M 0, x = 0 by rw [h x, h x']
  intro x
  obtain ⟨𝒱, y, rfl⟩ := exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} Y .rel B M 0) x
  have := GCovering.subsingleton_relCohomology_zero_of_preconnected M 𝒱 hB
  change Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M 0 at y
  rw [Subsingleton.elim y 0]
  exact map_zero _

end TopComb.Cech
