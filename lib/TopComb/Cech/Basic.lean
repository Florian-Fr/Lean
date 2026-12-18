module

public import TopComb.Smith.PairSequence
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

@[expose] public section

/-!
# `G`-coverings and their nerves

Bredon, *Introduction to Compact Transformation Groups*, Section III.6 (pp. 133–141). Coverings
are self-indexed, as in the book: a covering of `X` is a set of open subsets of `X` with union
`X`.

* `Cech.GCovering G X`: an open covering of a `G`-space `X` that is invariant
  (`g U` is a member with `U`) and *primitive* (`U ∩ g U ≠ ∅` implies `g U = U`), Bredon,
  p. 133. `Cech.Covering X` is `Cech.GCovering PUnit X`, an ordinary open covering.
* `Cech.GCovering.Vertex 𝒰`: the nonempty members of `𝒰`, the vertices of the nerve. The type
  carries the action of `G`, an orbit-compatible linear order on the vertices and a linear order
  on the orbits (`Smith.orbitLinearOrder`, `Smith.orbitQuotientLinearOrder`), the orders used
  by the chain complexes of `TopComb.Smith`.
* `Cech.GCovering.nerve 𝒰`: the nerve `K(𝒰)`; `G` acts simplicially with condition (A′)
  (`Cech.GCovering.conditionA'_nerve`).
* `Cech.GCovering.nerveRel 𝒰 A`: the subcomplex `K(𝒰|A)` of faces whose intersection meets `A`;
  `Cech.GCovering.nerveFull 𝒰 A`: the full subcomplex `K̄(𝒰|A)` on the vertices meeting `A`
  (p. 134).
* `Cech.GCovering.Refines`, the preorder of refinement (finer coverings are larger),
  `Cech.GCovering.IsRegular` (the action on the nerve is regular, p. 134),
  `Cech.GCovering.DimLE` (the nerve has dimension at most `n`) and `Cech.Finitistic X`: every
  open covering has a finite-dimensional open refinement (p. 133), without paracompactness in the
  definition.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

/-- **`G`-coverings** (Bredon, p. 133): an open covering `𝒰` of a `G`-space `X`, self-indexed,
that is invariant (`g U ∈ 𝒰` for `U ∈ 𝒰`) and such that `U ∩ g U ≠ ∅` implies `g U = U`. -/
structure GCovering (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] where
  /-- The members of the covering. -/
  sets : Set (Set X)
  /-- The members are open. -/
  isOpen : ∀ U ∈ sets, IsOpen U
  /-- The members cover `X`. -/
  sUnion_eq : ⋃₀ sets = univ
  /-- The covering is invariant. -/
  smul_mem : ∀ (g : G), ∀ U ∈ sets, g • U ∈ sets
  /-- A member meeting its translate equals it. -/
  eq_of_inter : ∀ (g : G), ∀ U ∈ sets, (U ∩ g • U).Nonempty → g • U = U

/-- **Open coverings**: `G`-coverings for the trivial group. -/
abbrev Covering (X : Type u) [TopologicalSpace X] :=
  GCovering PUnit.{1} X

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The trivial group acts trivially on sets, for the pointwise action (Mathlib also has the
trivial action of `PUnit` on every type, which is a different instance on `Set X`). -/
theorem punit_smul_set (c : PUnit.{1}) (U : Set X) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ Set.smulSet) c U = U :=
  Set.image_id' U

/-- An open covering from a set of open sets with union `X`. -/
def ofSets (𝒰 : Set (Set X)) (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcover : ⋃₀ 𝒰 = univ) :
    Covering X where
  sets := 𝒰
  isOpen := hopen
  sUnion_eq := hcover
  smul_mem c U hU := (punit_smul_set c U).symm ▸ hU
  eq_of_inter c U _ _ := punit_smul_set c U

@[simp]
theorem ofSets_sets (𝒰 : Set (Set X)) (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcover : ⋃₀ 𝒰 = univ) :
    (ofSets 𝒰 hopen hcover).sets = 𝒰 :=
  rfl

variable (𝒰 : GCovering G X)

/-- Every point lies in a member of the covering. -/
theorem exists_mem (x : X) : ∃ U ∈ 𝒰.sets, x ∈ U := by
  have hx : x ∈ ⋃₀ 𝒰.sets := 𝒰.sUnion_eq ▸ mem_univ x
  simpa only [mem_sUnion] using hx

/-- **Vertices of the nerve**: the nonempty members of a covering. A structure rather than a
subtype of `Set X`, so that the vertex type carries no order inherited from `⊆`. -/
@[ext]
structure Vertex where
  /-- The member. -/
  val : Set X
  /-- It is a member of the covering. -/
  mem : val ∈ 𝒰.sets
  /-- It is nonempty. -/
  nonempty : val.Nonempty

variable {𝒰}

/-- The vertex of a nonempty member. -/
abbrev Vertex.mk' {U : Set X} (hU : U ∈ 𝒰.sets) (hne : U.Nonempty) : 𝒰.Vertex :=
  ⟨U, hU, hne⟩

theorem Vertex.val_injective : Function.Injective (Vertex.val : 𝒰.Vertex → Set X) :=
  fun _ _ h => Vertex.ext h

/-- The action of `G` on the vertices. -/
instance : MulAction G 𝒰.Vertex where
  smul g V := ⟨g • V.val, 𝒰.smul_mem g _ V.mem, V.nonempty.smul_set⟩
  one_smul V := Vertex.ext (one_smul G V.val)
  mul_smul g h V := Vertex.ext (mul_smul g h V.val)

@[simp]
theorem Vertex.smul_val (g : G) (V : 𝒰.Vertex) : (g • V).val = g • V.val :=
  rfl

/-- The linear order on the orbits of vertices, `Smith.orbitQuotientLinearOrder`. -/
instance : LinearOrder (MulAction.orbitRel.Quotient G 𝒰.Vertex) :=
  Smith.orbitQuotientLinearOrder G 𝒰.Vertex

/-- The orbit-compatible linear order on the vertices, `Smith.orbitLinearOrder`. -/
instance : LinearOrder 𝒰.Vertex :=
  Smith.orbitLinearOrder G 𝒰.Vertex

instance : Smith.IsOrbitOrder G 𝒰.Vertex :=
  Smith.isOrbitOrder_orbitLinearOrder G 𝒰.Vertex

/-- A vertex meeting its translate is fixed. -/
theorem Vertex.smul_eq_of_inter {g : G} {V : 𝒰.Vertex} (h : (V.val ∩ (g • V).val).Nonempty) :
    g • V = V :=
  Vertex.ext (𝒰.eq_of_inter g V.val V.mem h)

variable (𝒰)

/-- **The nerve** `K(𝒰)` (Bredon, p. 134): the finite nonempty sets of vertices with a common
point. -/
def nerve : AbstractSimplicialComplex 𝒰.Vertex :=
  AbstractSimplicialComplex.nerve (fun V : 𝒰.Vertex => V.val) fun V => V.nonempty

variable {𝒰}

theorem mem_nerve {s : Finset 𝒰.Vertex} :
    s ∈ 𝒰.nerve ↔ s.Nonempty ∧ (⋂ V ∈ s, V.val).Nonempty :=
  Iff.rfl

/-- A point lies in the intersection of the translates of a face. -/
theorem smul_mem_iInter_map {s : Finset 𝒰.Vertex} {x : X} (hx : x ∈ ⋂ V ∈ s, V.val) (g : G) :
    g • x ∈ ⋂ W ∈ s.map ⟨(g • ·), MulAction.injective g⟩, W.val := by
  simp only [mem_iInter, Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index,
    and_imp]
  rintro _ V hV rfl
  exact smul_mem_smul_set (mem_iInter₂.mp hx V hV)

/-- `G` acts simplicially on the nerve. -/
instance : 𝒰.nerve.IsSimplicialAction G :=
  ⟨fun g _ hs => ⟨hs.1.map, _, smul_mem_iInter_map hs.2.some_mem g⟩⟩

/-- Condition (A′) holds on the nerve of a `G`-covering (Bredon, p. 134). -/
theorem conditionA'_nerve : Smith.ConditionA' 𝒰.nerve G := by
  intro g s hs v hv hgv
  obtain ⟨x, hx⟩ := hs.2
  exact Vertex.smul_eq_of_inter ⟨x, mem_iInter₂.mp hx v hv, mem_iInter₂.mp hx _ hgv⟩

variable (𝒰)

/-- **The subcomplex `K(𝒰|A)`** (Bredon, p. 134): the faces whose intersection meets `A`. -/
def nerveRel (A : Set X) : PreAbstractSimplicialComplex 𝒰.Vertex where
  faces := {s | s.Nonempty ∧ ((⋂ V ∈ s, V.val) ∩ A).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hs, x, hx, hxA⟩ =>
    ⟨hs, fun _ hts ht =>
      ⟨ht, x, mem_iInter₂.mpr fun V hV => mem_iInter₂.mp hx V (hts hV), hxA⟩⟩

/-- **The full subcomplex `K̄(𝒰|A)`** (Bredon, p. 134): the faces of `K(𝒰)` whose vertices all
meet `A`. -/
def nerveFull (A : Set X) : PreAbstractSimplicialComplex 𝒰.Vertex :=
  Smith.restrictSubcomplex 𝒰.nerve {V | (V.val ∩ A).Nonempty}

variable {𝒰}

theorem mem_nerveRel {A : Set X} {s : Finset 𝒰.Vertex} :
    s ∈ 𝒰.nerveRel A ↔ s.Nonempty ∧ ((⋂ V ∈ s, V.val) ∩ A).Nonempty :=
  Iff.rfl

theorem mem_nerveFull {A : Set X} {s : Finset 𝒰.Vertex} :
    s ∈ 𝒰.nerveFull A ↔ s ∈ 𝒰.nerve ∧ ∀ V ∈ s, (V.val ∩ A).Nonempty :=
  Iff.rfl

/-- `K(𝒰|A)` is a subcomplex of `K(𝒰)`. -/
theorem nerveRel_le (A : Set X) : 𝒰.nerveRel A ≤ 𝒰.nerve.toPreAbstractSimplicialComplex :=
  fun _ ⟨hs, x, hx, _⟩ => ⟨hs, x, hx⟩

/-- `K(𝒰|A) ⊆ K̄(𝒰|A)`. -/
theorem nerveRel_le_nerveFull (A : Set X) : 𝒰.nerveRel A ≤ 𝒰.nerveFull A :=
  fun _ ⟨hs, x, hx, hxA⟩ =>
    ⟨⟨hs, x, hx⟩, fun V hV => ⟨x, mem_iInter₂.mp hx V hV, hxA⟩⟩

/-- `K(𝒰|A)` is invariant for an invariant set `A`. -/
theorem isInvariant_nerveRel {A : Set X} (hA : ∀ g : G, g • A ⊆ A) :
    Smith.IsInvariant (𝒰.nerveRel A) G :=
  ⟨fun g _ ⟨hs, x, hx, hxA⟩ =>
    ⟨hs.map, g • x, smul_mem_iInter_map hx g, hA g (smul_mem_smul_set hxA)⟩⟩

/-- `K̄(𝒰|A)` is invariant for an invariant set `A`. -/
theorem isInvariant_nerveFull {A : Set X} (hA : ∀ g : G, g • A ⊆ A) :
    Smith.IsInvariant (𝒰.nerveFull A) G := by
  refine ⟨fun g s ⟨hs, hsA⟩ => ⟨IsSimplicialAction.smul_mem (K := 𝒰.nerve) g hs, ?_⟩⟩
  intro W hW
  obtain ⟨V, hV, rfl⟩ := Finset.mem_map.mp hW
  obtain ⟨x, hxV, hxA⟩ := hsA hV
  exact ⟨g • x, smul_mem_smul_set hxV, hA g (smul_mem_smul_set hxA)⟩

section Refinement

variable {H : Type*} [Group H] [MulAction H X]

/-- `𝒱` **refines** `𝒰`: every member of `𝒱` lies in a member of `𝒰`. The two coverings may be
coverings for different groups. -/
def Refines (𝒱 : GCovering H X) (𝒰 : GCovering G X) : Prop :=
  ∀ V ∈ 𝒱.sets, ∃ U ∈ 𝒰.sets, V ⊆ U

theorem Refines.refl (𝒰 : GCovering G X) : 𝒰.Refines 𝒰 :=
  fun U hU => ⟨U, hU, subset_rfl⟩

theorem Refines.trans {K : Type*} [Group K] [MulAction K X] {𝒲 : GCovering K X}
    {𝒱 : GCovering H X} (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) : 𝒲.Refines 𝒰 := fun W hW =>
  let ⟨V, hV, hWV⟩ := h₁ W hW
  let ⟨U, hU, hVU⟩ := h₂ V hV
  ⟨U, hU, hWV.trans hVU⟩

/-- `G`-coverings ordered by refinement: `𝒰 ≤ 𝒱` when `𝒱` refines `𝒰` (finer coverings are
larger). -/
instance : Preorder (GCovering G X) where
  le 𝒰 𝒱 := 𝒱.Refines 𝒰
  le_refl := Refines.refl
  le_trans _ _ _ h₁ h₂ := Refines.trans h₂ h₁

theorem le_iff_refines {𝒱 : GCovering G X} : 𝒰 ≤ 𝒱 ↔ 𝒱.Refines 𝒰 :=
  Iff.rfl

end Refinement

variable (𝒰)

/-- **Regular `G`-coverings** (Bredon, p. 134): the action of `G` on the nerve is regular
(Definition III.1.2). -/
def IsRegular : Prop :=
  Smith.IsRegularAction 𝒰.nerve G

/-- The nerve has **dimension at most `n`**: every face has at most `n + 1` vertices. -/
def DimLE (n : ℕ) : Prop :=
  ∀ s ∈ 𝒰.nerve, s.card ≤ n + 1

end GCovering

/-- **Finitistic spaces** (Bredon, p. 133; R. G. Swan): every open covering has an open
refinement whose nerve is finite-dimensional. Paracompactness, which the book includes, is a
separate hypothesis wherever it is used. -/
def Finitistic (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Covering X, ∃ 𝒱 : Covering X, 𝒱.Refines 𝒰 ∧ ∃ n : ℕ, 𝒱.DimLE n

end TopComb.Cech
