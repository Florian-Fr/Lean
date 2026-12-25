module

public import TopComb.Index.GroupGenusOne
public import TopComb.TransformationGroups.StructureReduction
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-!
# The genus of a free action of a compact group

Let a compact group `G` act freely on a Hausdorff space `X`. The **genus** of `X` in the sense of
A. S. Schwarz (Švarc) is the least number of open sets covering the orbit space `X / G` such that
the orbit map `p : X → X / G` is a trivial bundle with fibre `G` over each of them; see
A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55 (1966), and Section 5.2
of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(1996), p. 93.

* `TopComb.PrincipalGenus.IsTrivialOver G U`: the orbit map is a trivial bundle over `U`, that is,
  there is a homeomorphism `p⁻¹(U) ≅ U × G` over `U` (`IsHomeomorphicTrivialFiberBundle`). For free
  actions of compact groups this is equivalent to the existence of a section over `U`
  (`isTrivialOver_iff_exists_section`), of an equivariant map `p⁻¹(U) → G`
  (`isTrivialOver_iff_exists_map`), and of an equivariant homeomorphism
  (`isTrivialOver_iff_exists_equivariant`);
* `TopComb.PrincipalGenus.GenusLE G X n`, `TopComb.PrincipalGenus.genus G X`: the genus is at most
  `n`, and the genus as an element of `ℕ∞`;
* `TopComb.PrincipalGenus.GenusLE.pullback`: monotonicity under equivariant maps;
* `TopComb.PrincipalGenus.genusLE_iff_groupGenus`: for finite groups the genus is the one of
  `TopComb.GroupGenus`, defined by open slices;
* `TopComb.PrincipalGenus.GenusLE.groupGenus`: if `G`, with a subgroup `S` acting by left
  translation, has slice genus at most `c`, then the slice genus of `X` for `S` is at most `c` times
  the genus of `X`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function

namespace TopComb

section Translation

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [CompactSpace G] [T2Space X]

/-- For a free action of a compact group on a Hausdorff space the translation function
`(x, g x) ↦ g` is continuous. -/
theorem continuous_translationFunction_of_compactSpace (hfree : IsFreeAction G X) :
    Continuous (translationFunction (G := G) (E := X)) := by
  refine continuous_of_isClosed_graph ?_
  have h : (translationFunction (G := G) (E := X)).graph =
      {p : translationDomain G X × G | p.2 • (p.1 : X × X).1 = (p.1 : X × X).2} := by
    ext ⟨z, g⟩
    rw [Function.mem_graph]
    exact ⟨fun h => h ▸ translationFunction_smul z,
      fun h => translationFunction_eq (fun _ _ hx => hfree hx) h⟩
  rw [h]
  exact isClosed_eq (by fun_prop) (by fun_prop)

end Translation

namespace PrincipalGenus

variable (G : Type*) [Group G] [TopologicalSpace G]

section Definitions

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- The orbit map `p : X → X / G` is a trivial bundle with fibre `G` over `U`: there is a
homeomorphism `p⁻¹(U) ≅ U × G` over `U`. -/
def IsTrivialOver (U : Set (orbitRel.Quotient G X)) : Prop :=
  IsHomeomorphicTrivialFiberBundle G (U.restrictPreimage (Quotient.mk (orbitRel G X)))

variable (X)

/-- The orbit space `X / G` is covered by `n` open sets over which the orbit map is a trivial
bundle. -/
def GenusLE (n : ℕ) : Prop :=
  ∃ U : Fin n → Set (orbitRel.Quotient G X), (∀ i, IsOpen (U i)) ∧
    (∀ i, IsTrivialOver G (U i)) ∧ ⋃ i, U i = univ

/-- The **genus** of the action (Schwarz): the least number of open sets covering the orbit space
over which the orbit map is a trivial bundle, or `∞` if there is no finite cover of this kind. -/
def genus : ℕ∞ := ⨅ (n : ℕ) (_ : GenusLE G X n), (n : ℕ∞)

variable {X}

theorem isTrivialOver_empty : IsTrivialOver G (∅ : Set (orbitRel.Quotient G X)) :=
  ⟨⟨⟨fun x => x.2.elim, fun x => x.1.2.elim, fun x => x.2.elim, fun x => x.1.2.elim⟩,
    continuous_iff_continuousAt.2 fun x => x.2.elim,
    continuous_iff_continuousAt.2 fun x => x.1.2.elim⟩, fun x => x.2.elim⟩

variable {G}

theorem GenusLE.mono {m n : ℕ} (h : GenusLE G X m) (hmn : m ≤ n) : GenusLE G X n := by
  obtain ⟨U, hU, hT, hc⟩ := h
  refine ⟨fun i => if hi : (i : ℕ) < m then U ⟨i, hi⟩ else ∅, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hU _, isOpen_empty]
  · dsimp only
    split_ifs
    exacts [hT _, isTrivialOver_empty G]
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ q)
    refine mem_iUnion.2 ⟨⟨i, i.2.trans_le hmn⟩, ?_⟩
    simpa using hi

theorem genus_le_iff {n : ℕ} : genus G X ≤ n ↔ GenusLE G X n := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ genus G X := le_iInf₂ fun m hm => by
    by_contra hlt
    exact hn (hm.mono (by rw [not_le, Nat.cast_lt] at hlt; omega))
  have h2 := h1.trans h
  rw [Nat.cast_le] at h2
  omega

theorem genus_eq_top_iff : genus G X = ⊤ ↔ ∀ n, ¬ GenusLE G X n := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · have := genus_le_iff.2 hn
    rw [h, top_le_iff] at this
    exact ENat.natCast_ne_top n this
  · exact top_le_iff.1 (le_iInf₂ fun n hn => (h n hn).elim)

theorem genusLE_zero_iff : GenusLE G X 0 ↔ IsEmpty X := by
  constructor
  · rintro ⟨U, -, -, hc⟩
    refine ⟨fun x => ?_⟩
    have := hc ▸ mem_univ (Quotient.mk (orbitRel G X) x)
    simp at this
  · intro h
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      eq_univ_of_forall fun q => Quotient.inductionOn q fun x => h.elim x⟩

end Definitions

/-! ### Sections and equivariant maps -/

section Equivalences

variable {G}
variable [IsTopologicalGroup G] [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X] {U : Set (orbitRel.Quotient G X)}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X] in
theorem IsTrivialOver.exists_section (h : IsTrivialOver G U) :
    ∃ s : C(U, X), ∀ u, Quotient.mk (orbitRel G X) (s u) = u := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun u => (e.symm (u, 1) : X), by fun_prop⟩, fun u => ?_⟩
  have := he (e.symm (u, 1))
  rw [e.apply_symm_apply] at this
  exact (congrArg Subtype.val this).symm

omit [IsTopologicalGroup G] in
theorem exists_map_of_section (hfree : IsFreeAction G X) (s : C(U, X))
    (hs : ∀ u, Quotient.mk (orbitRel G X) (s u) = u) :
    ∃ φ : C(Quotient.mk (orbitRel G X) ⁻¹' U, G), ∀ (g : G)
      (x y : Quotient.mk (orbitRel G X) ⁻¹' U),
      (y : X) = g • (x : X) → φ y = g * φ x := by
  let b : Quotient.mk (orbitRel G X) ⁻¹' U → U := fun x => ⟨Quotient.mk _ (x : X), x.2⟩
  have hb : Continuous b := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have hm : ∀ x, (s (b x), (x : X)) ∈ translationDomain G X := fun x =>
    Quotient.exact ((hs (b x)).symm : Quotient.mk (orbitRel G X) (x : X) = _)
  refine ⟨⟨fun x => translationFunction ⟨_, hm x⟩,
    (continuous_translationFunction_of_compactSpace hfree).comp
      (((s.continuous.comp hb).prodMk continuous_subtype_val).subtype_mk _)⟩, fun g x y h => ?_⟩
  refine translationFunction_eq (fun _ _ hx => hfree hx) ?_
  have h1 : b y = b x := Subtype.ext (by
    change Quotient.mk (orbitRel G X) (y : X) = Quotient.mk (orbitRel G X) (x : X)
    rw [h]
    exact Quotient.sound (mem_orbit _ g))
  change (g * translationFunction ⟨_, hm x⟩) • s (b y) = (y : X)
  rw [h1, mul_smul, h]
  exact congrArg (g • ·) (translationFunction_smul ⟨_, hm x⟩)

omit [CompactSpace G] [T2Space X] in
theorem exists_section_of_map (φ : C(Quotient.mk (orbitRel G X) ⁻¹' U, G))
    (hφ : ∀ (g : G)
      (x y : Quotient.mk (orbitRel G X) ⁻¹' U), (y : X) = g • (x : X) → φ y = g * φ x) :
    ∃ s : C(U, X), ∀ u, Quotient.mk (orbitRel G X) (s u) = u := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) := isOpenQuotientMap_quotientMk
  let Q : C(Quotient.mk (orbitRel G X) ⁻¹' U, U) :=
    ⟨U.restrictPreimage (Quotient.mk (orbitRel G X)), (hq.restrictPreimage U).continuous⟩
  have hQ : IsQuotientMap Q := (hq.restrictPreimage U).isQuotientMap
  let r : C(Quotient.mk (orbitRel G X) ⁻¹' U, X) := ⟨fun x => (φ x)⁻¹ • (x : X), by fun_prop⟩
  have hr : Function.FactorsThrough r Q := fun x y h => by
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h : Quotient.mk (orbitRel G X) (x : X) =
      Quotient.mk (orbitRel G X) (y : X))
    change (φ x)⁻¹ • (x : X) = (φ y)⁻¹ • (y : X)
    rw [hφ g y x hg.symm, ← (hg : g • (y : X) = x), smul_smul, mul_inv_rev, inv_mul_cancel_right]
  refine ⟨hQ.lift r hr, fun u => ?_⟩
  obtain ⟨x, rfl⟩ := hQ.surjective u
  rw [show hQ.lift r hr (Q x) = r x from ContinuousMap.congr_fun (hQ.lift_comp r hr) x]
  exact Quotient.sound (mem_orbit _ _)

omit [IsTopologicalGroup G] in
/-- A section over `U` gives an equivariant homeomorphism `p⁻¹(U) ≅ U × G` over `U`. -/
theorem exists_equivariant_of_section (hfree : IsFreeAction G X) (s : C(U, X))
    (hs : ∀ u, Quotient.mk (orbitRel G X) (s u) = u) :
    ∃ e : Quotient.mk (orbitRel G X) ⁻¹' U ≃ₜ U × G,
      (∀ x, ((e x).1 : orbitRel.Quotient G X) = Quotient.mk _ (x : X)) ∧
        ∀ (g : G) (u : U) (k : G), (e.symm (u, g * k) : X) = g • (e.symm (u, k) : X) := by
  let e := (sectionChartHomeomorph (K := G) (p := Quotient.mk (orbitRel G X))
    continuous_quotient_mk' (fun k x => Quotient.sound (mem_orbit x k))
    (fun x y h => Quotient.exact h.symm) (fun _ _ h => hfree h)
    (continuous_translationFunction_of_compactSpace hfree) U s s.continuous hs)
  refine ⟨e.symm.trans (Homeomorph.prodComm _ _), fun x => rfl, fun g u k => ?_⟩
  exact mul_smul g k (s u)

omit [IsTopologicalGroup G] in
/-- For a free action of a compact group on a Hausdorff space, the orbit map is a trivial bundle
over `U` if and only if it has a section over `U`. -/
theorem isTrivialOver_iff_exists_section (hfree : IsFreeAction G X) :
    IsTrivialOver G U ↔ ∃ s : C(U, X), ∀ u, Quotient.mk (orbitRel G X) (s u) = u :=
  ⟨IsTrivialOver.exists_section, fun ⟨s, hs⟩ =>
    let ⟨e, he, _⟩ := exists_equivariant_of_section hfree s hs
    ⟨e, fun x => Subtype.ext (he x)⟩⟩

omit [IsTopologicalGroup G] in
/-- For a free action of a compact group on a Hausdorff space, the orbit map is a trivial bundle
over `U` if and only if it is a trivial principal bundle: there is a homeomorphism
`p⁻¹(U) ≅ U × G` over `U` whose inverse is equivariant for left translation on `G`. -/
theorem isTrivialOver_iff_exists_equivariant (hfree : IsFreeAction G X) :
    IsTrivialOver G U ↔ ∃ e : Quotient.mk (orbitRel G X) ⁻¹' U ≃ₜ U × G,
      (∀ x, ((e x).1 : orbitRel.Quotient G X) = Quotient.mk _ (x : X)) ∧
        ∀ (g : G) (u : U) (k : G), (e.symm (u, g * k) : X) = g • (e.symm (u, k) : X) :=
  ⟨fun h => let ⟨s, hs⟩ := h.exists_section; exists_equivariant_of_section hfree s hs,
    fun ⟨e, he, _⟩ => ⟨e, fun x => Subtype.ext (he x)⟩⟩

/-- For a free action of a compact group on a Hausdorff space, the orbit map is a trivial bundle
over `U` if and only if there is an equivariant map `p⁻¹(U) → G`. -/
theorem isTrivialOver_iff_exists_map (hfree : IsFreeAction G X) :
    IsTrivialOver G U ↔ ∃ φ : C(Quotient.mk (orbitRel G X) ⁻¹' U, G), ∀ (g : G)
      (x y : Quotient.mk (orbitRel G X) ⁻¹' U),
      (y : X) = g • (x : X) → φ y = g * φ x :=
  ⟨fun h => let ⟨s, hs⟩ := h.exists_section; exists_map_of_section hfree s hs,
    fun ⟨φ, hφ⟩ => (isTrivialOver_iff_exists_section hfree).2 (exists_section_of_map φ hφ)⟩

/-- The genus is at most `n` if and only if `X` is covered by `n` open invariant sets with
equivariant maps to `G`. -/
theorem genusLE_iff_exists_invariant_cover (hfree : IsFreeAction G X) {n : ℕ} :
    GenusLE G X n ↔ ∃ (V : Fin n → Set X) (φ : ∀ i, C(V i, G)), (∀ i, IsOpen (V i)) ∧
      (∀ i (g : G), ∀ x ∈ V i, g • x ∈ V i) ∧
      (∀ i (g : G) (x y : V i), (y : X) = g • (x : X) → φ i y = g * φ i x) ∧
      ⋃ i, V i = univ := by
  constructor
  · rintro ⟨U, hU, hT, hc⟩
    choose φ hφ using fun i => (isTrivialOver_iff_exists_map hfree).1 (hT i)
    refine ⟨fun i => Quotient.mk (orbitRel G X) ⁻¹' U i, φ, fun i =>
      (hU i).preimage continuous_quotient_mk', fun i g x hx => ?_, hφ, ?_⟩
    · rw [mem_preimage, show Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x from
        Quotient.sound (mem_orbit x g)]
      exact hx
    · rw [← preimage_iUnion, hc, preimage_univ]
  · rintro ⟨V, φ, hV, hinv, hφ, hc⟩
    have hpre : ∀ i, Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' V i) = V i :=
      fun i => by
        refine Subset.antisymm ?_ (subset_preimage_image _ _)
        rintro x ⟨y, hy, hyx⟩
        obtain ⟨g, hg⟩ := Quotient.exact hyx.symm
        exact (hg : g • y = x) ▸ hinv i g y hy
    have ho : ∀ i, IsOpen (Quotient.mk (orbitRel G X) '' V i) := fun i =>
      isOpenMap_quotient_mk'_mul _ (hV i)
    refine ⟨fun i => Quotient.mk (orbitRel G X) '' V i, ho, fun i => ?_, ?_⟩
    · refine (isTrivialOver_iff_exists_map hfree).2
        ⟨(φ i).comp ⟨fun x => ⟨x, (hpre i).subset x.2⟩, by fun_prop⟩, fun g x y h => ?_⟩
      exact hφ i g _ _ h
    · rw [← image_iUnion, hc, image_univ, range_eq_univ]
      exact Quotient.mk_surjective

/-- **Monotonicity.** An equivariant map `X → Y` into a free `G`-space gives
`genus X ≤ genus Y`. -/
theorem GenusLE.pullback {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (hfree : IsFreeAction G Y) {n : ℕ} (h : GenusLE G Y n)
    (f : EquivariantMap G X Y) : GenusLE G X n := by
  have hfX : IsFreeAction G X := fun {g x} hx => hfree (g := g) (x := f x)
    ((f.map_smul g x).symm.trans (congrArg f hx))
  obtain ⟨V, φ, hV, hinv, hφ, hc⟩ := (genusLE_iff_exists_invariant_cover hfree).1 h
  refine (genusLE_iff_exists_invariant_cover hfX).2 ⟨fun i => f ⁻¹' V i, fun i =>
    (φ i).comp ⟨fun x => ⟨f x, x.2⟩, by fun_prop⟩, fun i => (hV i).preimage f.continuous,
    fun i g x hx => ?_, fun i g x y hxy => ?_, ?_⟩
  · rw [mem_preimage, f.map_smul]
    exact hinv i g _ hx
  · exact hφ i g _ _ ((congrArg f hxy).trans (f.map_smul g x))
  · rw [← preimage_iUnion, hc, preimage_univ]

theorem genus_le_of_map {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (hfree : IsFreeAction G Y) (f : EquivariantMap G X Y) :
    genus G X ≤ genus G Y :=
  le_iInf₂ fun _ h => genus_le_iff.2 (h.pullback hfree f)

/-! ### Comparison with open slices -/

/-- If a subgroup `S`, acting on `G` by left translation, has slice genus at most `c`, then the
slice genus of `X` for the action of `S` is at most `c` times the genus of `X`. -/
theorem GenusLE.groupGenus (hfree : IsFreeAction G X) {n c : ℕ} (h : GenusLE G X n)
    (S : Subgroup G) (hS : GroupGenus.GenusLE S G c) : GroupGenus.GenusLE S X (n * c) := by
  obtain ⟨V, φ, hV, hinv, hφ, hc⟩ := (genusLE_iff_exists_invariant_cover hfree).1 h
  obtain ⟨W, hW, hWc⟩ := hS
  let T : Fin n × Fin c → Set X := fun p => Subtype.val '' (φ p.1 ⁻¹' W p.2)
  refine ⟨fun k => T (finProdFinEquiv.symm k), fun k => ⟨?_, ?_⟩, fun x => ?_⟩
  · exact (hV _).isOpenMap_subtype_val _ ((hW _).1.preimage (φ _).continuous)
  · rintro g _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    refine (hW _).2 g (φ _ x) hx ?_
    have h1 : φ _ y = (g : G) * φ _ x := hφ _ g x y hxy
    rw [mem_preimage, h1] at hy
    exact hy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
    obtain ⟨j, g, hg⟩ := hWc (φ i ⟨x, hi⟩)
    refine ⟨finProdFinEquiv (i, j), g, ?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨⟨(g : G) • x, hinv i g x hi⟩, ?_, rfl⟩
    have h1 : φ i ⟨(g : G) • x, hinv i g x hi⟩ = (g : G) * φ i ⟨x, hi⟩ := hφ i g ⟨x, hi⟩ _ rfl
    rw [mem_preimage, h1]
    exact hg

/-- For a finite (that is, compact and discrete) group the genus is the slice genus
`TopComb.GroupGenus.genus`. -/
theorem genusLE_iff_groupGenus [DiscreteTopology G] (hfree : IsFreeAction G X)
    {n : ℕ} : GenusLE G X n ↔ GroupGenus.GenusLE G X n := by
  rw [genusLE_iff_exists_invariant_cover hfree]
  constructor
  · rintro ⟨V, φ, hV, hinv, hφ, hc⟩
    refine ⟨fun i => Subtype.val '' (φ i ⁻¹' {1}), fun i => ⟨?_, ?_⟩, fun x => ?_⟩
    · exact (hV i).isOpenMap_subtype_val _ ((isOpen_discrete _).preimage (φ i).continuous)
    · rintro g _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h1 := hφ i g x y hxy
      rwa [show φ i y = 1 from hy, show φ i x = 1 from hx, mul_one, eq_comm] at h1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
      refine ⟨i, (φ i ⟨x, hi⟩)⁻¹, ⟨_, hinv i _ x hi⟩, ?_, rfl⟩
      rw [mem_preimage, hφ i _ ⟨x, hi⟩ _ rfl, inv_mul_cancel, mem_singleton_iff]
  · rw [GroupGenus.genusLE_iff_exists_invariant_cover]
    rintro ⟨U, hU, hc, hm⟩
    refine ⟨fun i => U i, fun i => (hm i).some.toContinuousMap, hU, fun i g x hx =>
      (U i).smul_mem g hx, fun i g x y h => ?_, eq_univ_of_forall fun x => mem_iUnion.2 (hc x)⟩
    obtain rfl : y = g • x := Subtype.ext h
    exact (hm i).some.map_smul g x

theorem genus_eq_groupGenus [DiscreteTopology G] (hfree : IsFreeAction G X) :
    genus G X = GroupGenus.genus G X := by
  simp only [genus, GroupGenus.genus, genusLE_iff_groupGenus hfree]

/-- A nonempty space with an action of the trivial group has genus one. -/
theorem genus_eq_one_of_subsingleton [Subsingleton G] [Nonempty X] : genus G X = 1 := by
  have hfree : IsFreeAction G X := fun {g _} _ => Subsingleton.elim g 1
  rw [genus_eq_groupGenus hfree, GroupGenus.genus_eq_one_of_subsingleton]

end Equivalences

end PrincipalGenus

end TopComb
