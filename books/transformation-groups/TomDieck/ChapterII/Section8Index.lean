module

public import TomDieck.ChapterIV.Section2Stems
public import TopComb.EquivariantHomotopy.LefschetzIndex.IndexClass

/-!
# Chapter II, Section 8: the Lefschetz–Dold index of a compact `G`-ENR

T. tom Dieck, *Transformation Groups*, pp. 156–157, for a finite group `G`.

* `TopComb.RetractionData G X V` consists of an open `G`-subset `U` of a representation `V`,
  `G`-maps `i : X → U`, `r : U → X` with `r i = id`, and a proper `G`-map `ϱ : U → [1, ∞[`
  which is equal to `1` near `i X`.
* `TopComb.RetractionData.indexMap` is the pointed `G`-map `f : S^V → V / (V ∖ U) ≅ U ∪ {∞} → S^V`
  with `f(u) = ϱ(u) (u - i r u)`.
* `ω₀ᴳ` is `TopComb.StableStem G`; the class of `f : S^V → S^V` is `TopComb.stemClass f`.
* The Lefschetz–Dold index `I(X) ∈ ω₀ᴳ` is `TopComb.lefschetzDoldIndex`.
* `TomDieck.eulerRelation G` is the equivalence relation of p. 157 on compact `G`-ENRs, and `A(G)`
  is the set of its classes.

Euler characteristics are those of integral Čech cohomology. The degree of the index map is computed
by a Lefschetz–Hopf formula for neighbourhood retractions of arbitrary compact subsets of `ℝⁿ`
(`TopComb.selfMapDegree_eq_lefschetzNumber`).
-/

@[expose] public section

noncomputable section

open Module OnePoint TopComb TopComb.Cech MulAction

namespace TomDieck

attribute [local instance] realSMulCommClass_of_complex

/-- **The Lefschetz fixed point theorem for neighbourhood retractions** (p. 157, `deg f = χ(X)`,
without a group): let `X ⊆ ℝⁿ` be compact, `n ≥ 2`, and let `r : U → X` be a retraction of an open
neighbourhood. If `f : Sⁿ → Sⁿ` has zeros only in `X` and is given on `U` by a map `F : U → ℝⁿ`
which is homotopic to `u ↦ u - r(u)` through maps without zeros outside `X`, then `f` has degree
`χ(X)`. -/
theorem degree_II_8_retraction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {X U : Set E} (hE : finrank ℝ E = n) (hn : 2 ≤ n)
    (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X))
    (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) (f : C(OnePoint E, OnePoint E)) (F : C(U, E))
    (hfF : ∀ u : U, f (u : E) = (F u : OnePoint E))
    (hf : ∀ z, f z = ((0 : E) : OnePoint E) → z ∈ ((↑) : E → OnePoint E) '' X)
    (H : F.Homotopy ⟨fun u ↦ (u : E) - r u, by fun_prop⟩)
    (hH : ∀ t, ∀ u : U, (u : E) ∉ X → H (t, u) ≠ 0) :
    selfMapDegree n f = eulerChar X ∅ :=
  selfMapDegree_eq_eulerChar hE hn hX hU hXU r hr f F hfF hf H hH

section Construction

variable {G : Type} [Group G] [Finite G] {X Y V W : Type}
  [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

omit [Finite G] in
/-- **The construction of the index map** (pp. 156–157): `f` is the pointed `G`-map `S^V → S^V` with
`f(u) = ϱ(u) (u - i r u)` for `u ∈ U` and `f(z) = ∞` for `z ∉ U`. -/
theorem index_II_8 (d : RetractionData G X V) :
    (∀ u : d.domain, d.indexMap.1 ((u : V) : OnePoint V) =
      (((d.scale u : ℝ) • ((u : V) - d.incl (d.retr u)) : V) : OnePoint V)) ∧
    (∀ v ∉ d.domain, d.indexMap.1 (v : OnePoint V) = ∞) ∧ d.indexMap.1 ∞ = ∞ :=
  ⟨fun u ↦ d.indexFun_of_mem u.2, fun _ ↦ d.indexFun_of_notMem, rfl⟩

/-- **The degrees of the index map** (p. 157): `f^H` has degree `χ(X^H)`, for each `H` with
`V^H ≠ 0`; and the degree function of the class of `f` in `ω₀ᴳ` has the value `χ(X^H)` at each
subgroup `H`, without a condition on `V`. -/
theorem degree_II_8_index (d : RetractionData G X V) (H : Subgroup G) :
    (0 < finrank ℝ (repFixed V H) →
      sphereFixedDegree d.indexMap H = eulerChar (fixedSubMulAction H X) ∅) ∧
    stemGhostHom G (stemClass d.indexMap) (OrbitType.mk H) =
      eulerChar (fixedSubMulAction H X) ∅ := by
  have h := d.stemDegree_indexMap H
  exact ⟨fun hH ↦ (stemDegree_stemClass hH _).symm.trans h, (stemGhostHom_mk _ H).trans h⟩

/-- **Independence of `V`, `U`, `i`, `r` and `ϱ`** (p. 157). -/
theorem index_II_8_independent (d : RetractionData G X V) (d' : RetractionData G X W) :
    stemClass d.indexMap = stemClass d'.indexMap :=
  stemClass_indexMap_eq d d'

/-- **The class of `f` in `ω₀ᴳ` only depends on the family of Euler characteristics** `χ(X^H)`
(p. 157), and it determines this family. -/
theorem index_II_8_euler (d : RetractionData G X V) (d' : RetractionData G Y W) :
    stemClass d.indexMap = stemClass d'.indexMap ↔ ∀ H : Subgroup G,
      eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅ :=
  stemClass_indexMap_eq_iff d d'

variable [TopologicalSpace G]

/-- **Existence of the data** (p. 156): for each compact `G`-ENR `X` there are a complex
representation `V`, an open `G`-subset `U` of `V`, and maps `i`, `r` and `ϱ` with the required
properties. -/
theorem index_II_8_exists (h : IsGENR G X) :
    ∃ M : ComplexModule G, Nonempty (RetractionData G X M.Space) :=
  exists_retractionData h

/-- **The Lefschetz–Dold index `I(X)` of a compact `G`-ENR** (p. 157): it is the class of the index
map for every choice of the data, and its degree function is `(H) ↦ χ(X^H)`. -/
theorem index_II_8_class (h : IsGENR G X) :
    (∀ d : RetractionData G X V, lefschetzDoldIndex h = stemClass d.indexMap) ∧
    ∀ H : Subgroup G, stemGhostHom G (lefschetzDoldIndex h) (OrbitType.mk H) =
      eulerChar (fixedSubMulAction H X) ∅ :=
  ⟨lefschetzDoldIndex_eq h,
    fun H ↦ (stemGhostHom_mk _ H).trans (stemDegree_lefschetzDoldIndex h H)⟩

/-- **Homotopy invariance of the index**: `G`-homotopy equivalent compact `G`-ENRs have the same
index, because their fixed point sets have the same Euler characteristics. -/
theorem index_II_8_homotopy (h : IsGENR G X) (h' : IsGENR G Y) (e : GHomotopyEquivalent G X Y) :
    lefschetzDoldIndex h = lefschetzDoldIndex h' :=
  lefschetzDoldIndex_eq_of_gHomotopyEquivalent h h' e

end Construction

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **(8.4)** (p. 157) for finite `G`: the assignment `X ↦ I(X)` of the Lefschetz–Dold index induces
a well defined bijection `I : A(G) → ω₀ᴳ`, where `A(G)` is the set of classes of compact `G`-ENRs
under `χ(X^H) = χ(Y^H)`. It carries disjoint unions to sums, cartesian products to products and the
point to `1`. -/
theorem display_II_8_4_index :
    ∃ I : Quotient (eulerRelation G) ≃ StableStem G,
      (∀ X : CompactGENR G, I (Quotient.mk _ X) = lefschetzDoldIndex X.isGENR) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.sum hG.out Y)) =
        I (Quotient.mk _ X) + I (Quotient.mk _ Y)) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.prod hG.out Y)) =
        I (Quotient.mk _ X) * I (Quotient.mk _ Y)) ∧
      I (Quotient.mk _ EulerClassGroup.point) = 1 := by
  obtain ⟨I, h₁, h₂, h₃, h₄, -⟩ := display_II_8_4_burnside (G := G)
  refine ⟨I, fun X ↦ stableStem_ext fun H ↦ ?_, h₂, h₃, h₄⟩
  rw [← stemGhostHom_mk, h₁, stemDegree_lefschetzDoldIndex]

omit [DiscreteTopology G] hG in
/-- **The index of a finite `G`-set** (pp. 156–157): for a finite `G`-set `S` with the discrete
topology, `I(S)` is the class which was constructed from disjoint balls about the points of `S`. -/
theorem index_II_8_finite (S : Type) [MulAction G S] [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] (h : IsGENR G S) : lefschetzDoldIndex h = stemIndex G S :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_lefschetzDoldIndex, stemDegree_stemIndex]
    exact (eulerChar_of_finite (fixedSubMulAction H S)).2

end TomDieck
