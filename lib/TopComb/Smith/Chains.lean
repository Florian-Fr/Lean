module

public import TopComb.Smith.GComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

@[expose] public section

/-!
# Relative and equivariant simplicial chains

The chain model of Bredon, *Introduction to Compact Transformation Groups*, Chapter III
(pp. 118–126), on TauCeti's ordered simplicial chains (`TauCeti.orderedSimplicialChainComplex`,
oriented by a linear order on the vertices).

**Relative chains.** For a complex `K` on a linearly ordered type and a subcomplex `L` (any
`PreAbstractSimplicialComplex`; only its faces in `K` matter), `Smith.RelCell K L n` are the
`n`-cells of `K` not in `L` and `Smith.RelChain K L R n` the free `R`-module on them: the chains
`C_n(K, L) = C_n(K) / C_n(L)`, realized as the complement of `C_n(L)`. The boundary
(`Smith.RelChain.boundary`) is the boundary of `K` followed by the projection
`Smith.RelChain.proj` that forgets the cells of `L`; `Smith.relChainComplex K L R` is the chain
complex. For `L = ⊥` it is TauCeti's complex (`Smith.relChainComplexBotIso`).

**Induced maps.** A simplicial map `f : K → K'` sending faces of `L` to faces of `L'` induces
`Smith.RelChain.map` and the chain map `Smith.relChainComplexMap`, functorially. Special cases:
the projection `C(K) → C(K, L)`, the action of `g : G` (`Smith.chainRep`, a representation of `G`
on each `C_n(K, L)`, and `Smith.relChainComplexSmul`), the orbit map
`π : C(K, L) → C(K/G, L/G)` (`Smith.quotientChainMap`, `Smith.quotientChainComplexMap`), and the
inclusion `C(K^G, L^G) → C(K, L)` (`Smith.fixedChainMap`, `Smith.fixedChainComplexMap`).

**Orbit-compatible orders.** The book orients the simplices so that `G` permutes them without
signs (p. 126). Here: a linear order on the vertices refining a linear order on the orbits
(`Smith.IsOrbitOrder`). Under condition (A′) the vertices of a face lie in distinct orbits, so
every `g` and the orbit map are increasing on every face (`Smith.strictMonoOn_smul`,
`Smith.strictMonoOn_mk`), and `g` sends the cell `c` to the cell `g • c` with sign `+1`
(`Smith.chainRep_single`). Such orders always exist (`Smith.orbitLinearOrder`,
`Smith.orbitQuotientLinearOrder`, `Smith.isOrbitOrder_orbitLinearOrder`).
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Relative

variable {ι : Type u}

/-- The `n`-cells of the pair `(K, L)`: the cells of `K` with `n + 1` vertices that are not faces
of `L`. -/
@[ext]
structure RelCell (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (n : ℕ) : Type u where
  /-- The underlying cell of `K`. -/
  cell : RealizationCell K n
  /-- The cell is not a face of `L`. -/
  notMem : cell.1.1 ∉ L

/-- Relative `n`-chains `C_n(K, L; R)`: finite `R`-linear combinations of the cells of `K` not
in `L`. -/
abbrev RelChain (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Semiring R] (n : ℕ) :=
  RelCell K L n →₀ R

variable {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι} {n : ℕ}

theorem RelCell.cell_injective : Function.Injective (RelCell.cell (K := K) (L := L) (n := n)) :=
  fun _ _ h => RelCell.ext h

namespace RelChain

variable (R : Type v) [Ring R]

/-- The inclusion `C_n(K, L) → C_n(K)` of chains on the cells not in `L`. -/
def incl (n : ℕ) : RelChain K L R n →ₗ[R] (RealizationCell K n →₀ R) :=
  Finsupp.lmapDomain R R RelCell.cell

variable {R} in
@[simp]
theorem incl_single (c : RelCell K L n) (r : R) : incl R n (single c r) = single c.cell r :=
  mapDomain_single

/-- The projection `C_n(K) → C_n(K, L)` forgetting the cells of `L`. -/
def proj (L : PreAbstractSimplicialComplex ι) (n : ℕ) :
    (RealizationCell K n →₀ R) →ₗ[R] RelChain K L R n :=
  Finsupp.lcomapDomain RelCell.cell RelCell.cell_injective

variable {R}

@[simp]
theorem proj_apply (x : RealizationCell K n →₀ R) (c : RelCell K L n) :
    proj R L n x c = x c.cell :=
  rfl

/-- The projection of a cell of `L` vanishes. -/
theorem proj_single_of_mem {c : RealizationCell K n} (h : c.1.1 ∈ L) (r : R) :
    proj R L n (single c r) = 0 := by
  ext d
  have hne : c ≠ d.cell := fun hc => d.notMem (hc ▸ h)
  simp [hne]

/-- The projection of a cell not in `L` is that cell. -/
theorem proj_single_of_notMem {c : RealizationCell K n} (h : c.1.1 ∉ L) (r : R) :
    proj R L n (single c r) = single ⟨c, h⟩ r := by
  ext d
  by_cases hd : d = ⟨c, h⟩
  · subst hd; simp
  · have hc : c ≠ d.cell := fun hc => hd (RelCell.ext hc.symm)
    simp [hc, Ne.symm hd]

@[simp]
theorem proj_incl (x : RelChain K L R n) : proj R L n (incl R n x) = x := by
  ext c
  exact mapDomain_apply_of_injective RelCell.cell_injective x c

/-- A linear map on `C_n(K)` vanishing on the cells of `L` factors through the projection. -/
theorem comp_incl_proj {M : Type*} [AddCommGroup M] [Module R M]
    (φ : (RealizationCell K n →₀ R) →ₗ[R] M)
    (hφ : ∀ c : RealizationCell K n, c.1.1 ∈ L → ∀ r : R, φ (single c r) = 0) :
    φ ∘ₗ incl R n ∘ₗ proj R L n = φ := by
  refine lhom_ext fun c r => ?_
  simp only [LinearMap.comp_apply]
  by_cases h : c.1.1 ∈ L
  · rw [proj_single_of_mem h, map_zero, map_zero, hφ c h r]
  · rw [proj_single_of_notMem h, incl_single]

variable [LinearOrder ι]

/-- The boundary of a cell of `L` has no cells outside `L`. -/
theorem proj_boundary_single_of_mem {c : RealizationCell K (n + 1)} (h : c.1.1 ∈ L) (r : R) :
    proj R L n (OrderedSimplicialChain.boundary R n (single c r)) = 0 := by
  rw [OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, proj_single_of_mem, smul_zero]
  refine L.isRelLowerSet_faces.mem_of_le h (RealizationCell.face_val_subset c j) ?_
  exact Finset.card_pos.mp (by rw [(c.face j).2]; omega)

variable (R) in
/-- The relative boundary `∂ : C_{n+1}(K, L) → C_n(K, L)`: the boundary in `K` followed by the
projection. -/
def boundary (n : ℕ) : RelChain K L R (n + 1) →ₗ[R] RelChain K L R n :=
  proj R L n ∘ₗ OrderedSimplicialChain.boundary R n ∘ₗ incl R (n + 1)

variable (R) in
/-- The projection `C(K) → C(K, L)` commutes with the boundaries. -/
theorem boundary_comp_proj (n : ℕ) :
    boundary (K := K) (L := L) R n ∘ₗ proj R L (n + 1) =
      proj R L n ∘ₗ OrderedSimplicialChain.boundary R n := by
  have h := comp_incl_proj (K := K) (L := L) (proj R L n ∘ₗ OrderedSimplicialChain.boundary R n)
    fun c hc r => proj_boundary_single_of_mem hc r
  simpa only [boundary, LinearMap.comp_assoc] using h

/-- The boundary of a cell of the pair: the alternating sum of its codimension-one faces, those
in `L` omitted. -/
theorem boundary_single (c : RelCell K L (n + 1)) (r : R) :
    boundary R n (single c r) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • proj R L n (single (c.cell.face j) r) := by
  simp only [boundary, LinearMap.comp_apply, incl_single,
    OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

variable (R) in
theorem boundary_boundary (n : ℕ) :
    boundary (K := K) (L := L) R n ∘ₗ boundary R (n + 1) = 0 := by
  have h := boundary_comp_proj (K := K) (L := L) R n
  calc boundary R n ∘ₗ boundary R (n + 1)
      = (boundary R n ∘ₗ proj R L (n + 1)) ∘ₗ OrderedSimplicialChain.boundary R (n + 1) ∘ₗ
          incl R (n + 2) := by simp only [boundary, LinearMap.comp_assoc]
    _ = proj R L n ∘ₗ (OrderedSimplicialChain.boundary R n ∘ₗ
          OrderedSimplicialChain.boundary R (n + 1)) ∘ₗ incl R (n + 2) := by
      rw [h]; simp only [LinearMap.comp_assoc]
    _ = 0 := by rw [OrderedSimplicialChain.boundary_boundary]; simp

end RelChain

variable [LinearOrder ι]

variable (K L) in
/-- The relative chain complex `C(K, L; R)`. -/
def relChainComplex (R : Type v) [Ring R] : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (RelChain K L R n))
    (fun n => ModuleCat.ofHom (RelChain.boundary R n)) fun n => by
      rw [← ModuleCat.ofHom_comp, RelChain.boundary_boundary]
      rfl

variable (R : Type v) [Ring R]

@[simp]
theorem relChainComplex_X (n : ℕ) :
    (relChainComplex K L R).X n = ModuleCat.of R (RelChain K L R n) :=
  rfl

@[simp]
theorem relChainComplex_d (n : ℕ) :
    (relChainComplex K L R).d (n + 1) n = ModuleCat.ofHom (RelChain.boundary R n) := by
  simp only [relChainComplex, ChainComplex.of_d]

/-- The differential of `C(K, L)`, with the identifications of its objects made explicit. -/
theorem relChainComplex_d_eq (n : ℕ) :
    (relChainComplex K L R).d (n + 1) n =
      eqToHom (relChainComplex_X R (n + 1)) ≫ ModuleCat.ofHom (RelChain.boundary R n) ≫
        eqToHom (relChainComplex_X R n).symm := by
  simp only [relChainComplex, ChainComplex.of_d]
  rfl

end Relative

section Maps

variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {K'' : AbstractSimplicialComplex τ} {L'' : PreAbstractSimplicialComplex τ}
  (R : Type v) [Ring R] {n : ℕ}

namespace RelChain

variable {R}

/-- A simplicial map sending the faces of `L` into `L'` sends every cell of `L` to chains on
cells of `L'`. -/
theorem proj_map_single_of_mem
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    {c : RealizationCell K n} (hc : c.1.1 ∈ L) (r : R) :
    proj R L' n (OrderedSimplicialChain.map R f n (single c r)) = 0 := by
  rw [OrderedSimplicialChain.map_single, map_smul]
  by_cases hinj : Function.Injective (f ∘ c.vertexEmbedding)
  · have hcK : Finset.univ.image c.vertexEmbedding ∈ K := c.image_vertexEmbedding ▸ c.1.2
    obtain ⟨d, σ, hd⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj (f.image_comp_mem hcK)
    have hdL : d.1.1 ∈ L' := by
      have himage : d.1.1 = c.1.1.image f := by
        rw [← d.image_vertexEmbedding, ← c.image_vertexEmbedding, Finset.image_image, hd]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨σ a, ha⟩⟩
      rw [himage]; exact hf hc
    rw [hd, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
      proj_single_of_mem hdL, smul_zero, smul_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero, smul_zero]

variable (R) in
/-- The map `C(K, L) → C(K', L')` induced by a simplicial map `f : K → K'` sending `L` into
`L'`: on a cell `[v₀, …, vₙ]` it is the chain of `[f v₀, …, f vₙ]`, projected. -/
def map (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (_hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (n : ℕ) : RelChain K L R n →ₗ[R] RelChain K' L' R n :=
  proj R L' n ∘ₗ OrderedSimplicialChain.map R f n ∘ₗ incl R n

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

/-- The induced map commutes with the projections from absolute chains. -/
theorem map_comp_proj :
    map R f hf n ∘ₗ proj R L n = proj R L' n ∘ₗ OrderedSimplicialChain.map R f n := by
  have h := comp_incl_proj (K := K) (L := L) (proj R L' n ∘ₗ OrderedSimplicialChain.map R f n)
    fun c hc r => proj_map_single_of_mem f hf hc r
  simpa only [map, LinearMap.comp_assoc] using h

/-- A simplicial map increasing on a cell sends it to its image cell, without sign. -/
theorem map_single_of_strictMonoOn (c : RelCell K L n)
    (hc : StrictMonoOn f (↑c.cell.1.1 : Set ι)) (r : R) :
    map R f hf n (single c r) = proj R L' n (single (c.cell.map f hc.injOn) r) := by
  simp [map, OrderedSimplicialChain.map_single_of_strictMonoOn _ c.cell hc]

/-- The induced maps commute with the relative boundaries. -/
theorem boundary_comp_map (n : ℕ) :
    boundary R n ∘ₗ map R f hf (n + 1) = map R f hf n ∘ₗ boundary R n := by
  calc boundary R n ∘ₗ map R f hf (n + 1)
      = (boundary R n ∘ₗ proj R L' (n + 1)) ∘ₗ OrderedSimplicialChain.map R f (n + 1) ∘ₗ
          incl R (n + 1) := by simp only [map, LinearMap.comp_assoc]
    _ = proj R L' n ∘ₗ (OrderedSimplicialChain.boundary R n ∘ₗ
          OrderedSimplicialChain.map R f (n + 1)) ∘ₗ incl R (n + 1) := by
      rw [boundary_comp_proj]; simp only [LinearMap.comp_assoc]
    _ = (map R f hf n ∘ₗ proj R L n) ∘ₗ OrderedSimplicialChain.boundary R n ∘ₗ
          incl R (n + 1) := by
      rw [OrderedSimplicialChain.boundary_comp_map, map_comp_proj]
      simp only [LinearMap.comp_assoc]
    _ = map R f hf n ∘ₗ boundary R n := by simp only [boundary, LinearMap.comp_assoc]

/-- The identity induces the identity. -/
@[simp]
theorem map_id (hid : ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image (PreAbstractSimplicialComplex.SimplicialMap.id
        K.toPreAbstractSimplicialComplex) ∈ L) :
    map R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) hid n =
      LinearMap.id := by
  refine lhom_ext fun c r => ?_
  simp [map, proj_single_of_notMem c.notMem]

/-- Functoriality of the induced maps. -/
theorem map_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap K'.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex) (hg : ∀ ⦃s : Finset κ⦄, s ∈ L' → s.image g ∈ L'')
    (hgf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image (g.comp f) ∈ L'') :
    map R (g.comp f) hgf n = map R g hg n ∘ₗ map R f hf n := by
  calc map R (g.comp f) hgf n
      = proj R L'' n ∘ₗ (OrderedSimplicialChain.map R g n ∘ₗ OrderedSimplicialChain.map R f n) ∘ₗ
          incl R n := by rw [map, OrderedSimplicialChain.map_comp]
    _ = (map R g hg n ∘ₗ proj R L' n) ∘ₗ OrderedSimplicialChain.map R f n ∘ₗ incl R n := by
      rw [map_comp_proj]; simp only [LinearMap.comp_assoc]
    _ = map R g hg n ∘ₗ map R f hf n := by simp only [map, LinearMap.comp_assoc]

end RelChain

/-- The chain map `C(K, L) → C(K', L')` induced by a simplicial map sending `L` into `L'`. -/
def relChainComplexMap
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') :
    relChainComplex K L R ⟶ relChainComplex K' L' R where
  f n := ModuleCat.ofHom (RelChain.map R f hf n)
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    apply ModuleCat.hom_ext
    simp only [relChainComplex_d]
    exact RelChain.boundary_comp_map f hf j

@[simp]
theorem relChainComplexMap_f
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (n : ℕ) : (relChainComplexMap R f hf).f n = ModuleCat.ofHom (RelChain.map R f hf n) :=
  rfl

end Maps

section Absolute

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]

/-- For `L = ⊥` the relative chains are the ordered chains of `K`. -/
def RelChain.botLinearEquiv (n : ℕ) :
    RelChain K (⊥ : PreAbstractSimplicialComplex ι) R n ≃ₗ[R] OrderedSimplicialChain K R n where
  toLinearMap := RelChain.incl R n
  invFun := RelChain.proj R ⊥ n
  left_inv := RelChain.proj_incl
  right_inv x := LinearMap.congr_fun (RelChain.comp_incl_proj (K := K) (L := ⊥)
    (LinearMap.id : OrderedSimplicialChain K R n →ₗ[R] _) fun _ hc => hc.elim) x

/-- For `L = ⊥` the relative boundary is the boundary of `K`. -/
theorem RelChain.incl_comp_boundary_bot (n : ℕ) :
    RelChain.incl R n ∘ₗ RelChain.boundary (K := K) (L := ⊥) R n =
      OrderedSimplicialChain.boundary R n ∘ₗ RelChain.incl R (n + 1) := by
  have h := RelChain.comp_incl_proj (K := K) (L := ⊥) (n := n)
    (LinearMap.id : OrderedSimplicialChain K R n →ₗ[R] _) fun _ hc => hc.elim
  refine lhom_ext fun c r => ?_
  simp only [LinearMap.comp_apply, RelChain.boundary, RelChain.incl_single]
  exact LinearMap.congr_fun h _

variable (K) in
/-- **The chains of `(K, ∅)` are TauCeti's ordered chains of `K`**, as chain complexes. -/
def relChainComplexBotIso :
    relChainComplex K (⊥ : PreAbstractSimplicialComplex ι) R ≅ orderedSimplicialChainComplex K R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => eqToIso (relChainComplex_X R n) ≪≫ (RelChain.botLinearEquiv R n).toModuleIso ≪≫
      eqToIso (orderedSimplicialChainComplex_X R n).symm) (by
      rintro i j (rfl : j + 1 = i)
      rw [orderedSimplicialChainComplex_d, relChainComplex_d_eq]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      congr 1
      simp only [← Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      exact (RelChain.incl_comp_boundary_bot R j).symm)

end Absolute

section OrbitOrder

/-- A linear order on the vertices is *orbit-compatible* with a linear order on the orbits if the
orbit map is monotone: the order on `V` refines the order of the orbits. With condition (A′),
every group element and the orbit map are then increasing on every face, so the action on
ordered chains permutes the cells without signs (Bredon, p. 126). -/
class IsOrbitOrder (G V : Type*) [Group G] [MulAction G V] [LinearOrder V]
    [LinearOrder (MulAction.orbitRel.Quotient G V)] : Prop where
  /-- The orbit map is monotone. -/
  monotone_mk : Monotone (orbitQuotMk G : V → MulAction.orbitRel.Quotient G V)

variable {G : Type*} {V : Type*} [Group G] [MulAction G V] [LinearOrder V]
  [LinearOrder (MulAction.orbitRel.Quotient G V)] [IsOrbitOrder G V]
  {K : AbstractSimplicialComplex V}

/-- Under (A′) the orbit map is increasing on every face. -/
theorem strictMonoOn_mk (hA : ConditionA' K G) {s : Finset V} (hs : s ∈ K) :
    StrictMonoOn (orbitQuotMk G) (s : Set V) := fun _ hv _ hw hvw =>
  lt_of_le_of_ne (IsOrbitOrder.monotone_mk (G := G) hvw.le) fun h => hvw.ne (hA.injOn_mk hs hv hw h)

/-- Under (A′) every group element is increasing on every face. -/
theorem strictMonoOn_smul (hA : ConditionA' K G) (g : G) {s : Finset V} (hs : s ∈ K) :
    StrictMonoOn (g • · : V → V) (s : Set V) := by
  intro v hv w hw hvw
  have h := strictMonoOn_mk hA hs hv hw hvw
  have hmk : ∀ x : V, orbitQuotMk G (g • x) = orbitQuotMk G x := fun x =>
    Quotient.sound (MulAction.mem_orbit x g)
  by_contra hle
  have := IsOrbitOrder.monotone_mk (G := G) (not_lt.mp hle)
  rw [hmk, hmk] at this
  exact absurd h (not_lt.mpr this)

variable (G V) in
/-- A linear order on the orbits, chosen by well-ordering. -/
@[instance_reducible]
def orbitQuotientLinearOrder : LinearOrder (MulAction.orbitRel.Quotient G V) :=
  IsWellOrder.linearOrder WellOrderingRel

variable (G V) in
/-- An orbit-compatible linear order on the vertices: orbits in the order
`Smith.orbitQuotientLinearOrder`, and a well-ordering inside each orbit. -/
@[instance_reducible]
def orbitLinearOrder : LinearOrder V :=
  letI := orbitQuotientLinearOrder G V
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  LinearOrder.lift' (fun v => toLex (orbitQuotMk G v, v)) fun v w h => by
    simpa using congrArg (fun p => (ofLex p).2) h

omit [LinearOrder V] [LinearOrder (MulAction.orbitRel.Quotient G V)] [IsOrbitOrder G V] in
variable (G V) in
/-- The orders `Smith.orbitLinearOrder` and `Smith.orbitQuotientLinearOrder` are compatible. -/
theorem isOrbitOrder_orbitLinearOrder :
    @IsOrbitOrder G V _ _ (orbitLinearOrder G V) (orbitQuotientLinearOrder G V) := by
  let _ := orbitQuotientLinearOrder G V
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  refine @IsOrbitOrder.mk G V _ _ (orbitLinearOrder G V) _ fun v w hvw => ?_
  have h : toLex (orbitQuotMk G v, v) ≤ toLex (orbitQuotMk G w, w) := hvw
  exact Prod.Lex.monotone_fst _ _ h

end OrbitOrder

section Equivariant

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {G : Type*} [Group G] [MulAction G ι] [K.IsSimplicialAction G] [IsInvariant L G] {n : ℕ}

/-- Translates of faces of an invariant subcomplex, in the `Finset.image` form. -/
theorem IsInvariant.image_smul_mem [DecidableEq ι] (g : G) {s : Finset ι} (hs : s ∈ L) :
    s.image (g • ·) ∈ L := by
  simpa [Finset.map_eq_image] using IsInvariant.smul_mem (L := L) g hs

/-- `G` moves the cells of an invariant pair. -/
instance RelCell.instSMul : SMul G (RelCell K L n) where
  smul g c :=
    ⟨⟨⟨c.cell.1.1.map ⟨(g • ·), MulAction.injective g⟩,
      IsSimplicialAction.smul_mem g c.cell.1.2⟩, by rw [Finset.card_map]; exact c.cell.2⟩,
      by rw [IsInvariant.map_smul_mem_iff]; exact c.notMem⟩

/-- The vertices of a translated cell. -/
@[simp]
theorem RelCell.smul_cell_val (g : G) (c : RelCell K L n) :
    (g • c).cell.1.1 = c.cell.1.1.map ⟨(g • ·), MulAction.injective g⟩ :=
  rfl

/-- `G` permutes the cells of an invariant pair. -/
instance RelCell.instMulAction : MulAction G (RelCell K L n) where
  one_smul c := RelCell.ext <| Subtype.ext <| Subtype.ext <| by ext; simp
  mul_smul g h c := RelCell.ext <| Subtype.ext <| Subtype.ext <| by ext; simp [mul_smul]

variable [LinearOrder ι] (R : Type v) [CommRing R]

/-- The simplicial map of `g` sends `L` into itself. -/
theorem smulSimplicialMap_mapsTo (g : G) :
    ∀ ⦃s : Finset ι⦄, s ∈ L → s.image (K.smulSimplicialMap g) ∈ L :=
  fun _ hs => IsInvariant.image_smul_mem g hs

/-- The action of `G` on the relative chains `C_n(K, L; R)`, `g [v₀, …, vₙ] = [g v₀, …, g vₙ]`
(Bredon, p. 118), as a representation. For an orbit-compatible order and a regular action it
permutes the cells without signs (`Smith.chainRep_single`). -/
def chainRep (n : ℕ) : Representation R G (RelChain K L R n) where
  toFun g := RelChain.map R (K.smulSimplicialMap g) (smulSimplicialMap_mapsTo g) n
  map_one' := by
    have h1 : K.smulSimplicialMap (1 : G) =
        PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex :=
      DFunLike.ext _ _ fun v => by simp
    simp only [h1]
    exact RelChain.map_id _
  map_mul' g h := by
    have hgh : K.smulSimplicialMap (g * h) = (K.smulSimplicialMap g).comp (K.smulSimplicialMap h) :=
      DFunLike.ext _ _ fun v => by simp [mul_smul]
    simp only [hgh, Module.End.mul_eq_comp]
    exact RelChain.map_comp _ (smulSimplicialMap_mapsTo h) _
      (smulSimplicialMap_mapsTo g) _

theorem chainRep_apply (g : G) :
    chainRep (K := K) (L := L) R n g =
      RelChain.map R (K.smulSimplicialMap g) (smulSimplicialMap_mapsTo g) n :=
  rfl

/-- Each `g` acts on `C(K, L)` by a chain map. -/
theorem boundary_comp_chainRep (g : G) (n : ℕ) :
    RelChain.boundary R n ∘ₗ chainRep (K := K) (L := L) R (n + 1) g =
      chainRep R n g ∘ₗ RelChain.boundary R n :=
  RelChain.boundary_comp_map _ (smulSimplicialMap_mapsTo g) n

/-- The chain map of `g : G` on `C(K, L)`. -/
def relChainComplexSmul (g : G) : relChainComplex K L R ⟶ relChainComplex K L R :=
  relChainComplexMap R (K.smulSimplicialMap g) (smulSimplicialMap_mapsTo g)

@[simp]
theorem relChainComplexSmul_f (g : G) (n : ℕ) :
    (relChainComplexSmul (K := K) (L := L) R g).f n = ModuleCat.ofHom (chainRep R n g) :=
  rfl

variable [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]

/-- **The action permutes cells without signs** (Bredon, p. 126): for an orbit-compatible order
and an action satisfying (A′), `g` sends the cell `c` to the cell `g • c`. -/
theorem chainRep_single (hA : ConditionA' K G) (g : G) (c : RelCell K L n) (r : R) :
    chainRep R n g (single c r) = single (g • c) r := by
  have hmono : StrictMonoOn (K.smulSimplicialMap g) (↑c.cell.1.1 : Set ι) :=
    strictMonoOn_smul hA g c.cell.1.2
  rw [chainRep_apply, RelChain.map_single_of_strictMonoOn _ _ c hmono]
  have hcell : c.cell.map (K.smulSimplicialMap g) hmono.injOn = (g • c).cell := by
    apply Subtype.ext; apply Subtype.ext
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      RelCell.smul_cell_val, Finset.map_eq_image]
    rfl
  rw [hcell, RelChain.proj_single_of_notMem (g • c).notMem]

end Equivariant


section Quotient

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] (R : Type v) [Ring R] {n : ℕ}

omit [LinearOrder ι] in
/-- The orbit map sends `L` into `L/G`. -/
theorem quotientProjSimplicialMap_mapsTo :
    ∀ ⦃s : Finset ι⦄, s ∈ L → s.image (K.quotientProjSimplicialMap G) ∈ preQuotient G L :=
  fun s hs => mem_preQuotient_iff.mpr ⟨s, hs, by rw [Finset.coe_image]; rfl⟩

/-- Under (A′) the simplicial orbit map is increasing on every face. -/
theorem strictMonoOn_quotientProj [IsOrbitOrder G ι] (hA : ConditionA' K G)
    {s : Finset ι} (hs : s ∈ K) :
    StrictMonoOn (K.quotientProjSimplicialMap G) (s : Set ι) :=
  strictMonoOn_mk hA hs

/-- The orbit map `π : C(K, L) → C(K/G, L/G)` (Bredon, p. 118). -/
def quotientChainMap (n : ℕ) :
    RelChain K L R n →ₗ[R] RelChain (K.quotient G) (preQuotient G L) R n :=
  RelChain.map R (K.quotientProjSimplicialMap G)
    quotientProjSimplicialMap_mapsTo n

/-- The orbit map `π : C(K, L) → C(K/G, L/G)` as a chain map. -/
def quotientChainComplexMap :
    relChainComplex K L R ⟶ relChainComplex (K.quotient G) (preQuotient G L) R :=
  relChainComplexMap R (K.quotientProjSimplicialMap G)
    quotientProjSimplicialMap_mapsTo

@[simp]
theorem quotientChainComplexMap_f (n : ℕ) :
    (quotientChainComplexMap (K := K) (L := L) (G := G) R).f n =
      ModuleCat.ofHom (quotientChainMap R n) :=
  rfl

/-- For an orbit-compatible order and an action satisfying (A′), `π` sends a cell to its image
cell. -/
theorem quotientChainMap_single [IsOrbitOrder G ι] (hA : ConditionA' K G) (c : RelCell K L n)
    (r : R) :
    quotientChainMap (G := G) R n (single c r) =
      RelChain.proj R (preQuotient G L) n
        (single (c.cell.map (K.quotientProjSimplicialMap G)
          (strictMonoOn_quotientProj hA c.cell.1.2).injOn) r) := by
  have hmono : StrictMonoOn (K.quotientProjSimplicialMap G) (↑c.cell.1.1 : Set ι) :=
    strictMonoOn_mk hA c.cell.1.2
  exact RelChain.map_single_of_strictMonoOn _ _ c hmono r

/-- For a regular action, an invariant `L ≤ K` and an orbit-compatible order, `π` sends a cell
of `(K, L)` to its image cell of `(K/G, L/G)`, which is not in `L/G`. -/
theorem quotientChainMap_single_of_regular [IsOrbitOrder G ι] [IsRegularAction K G]
    [IsInvariant L G] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (c : RelCell K L n) (r : R) :
    quotientChainMap (G := G) R n (single c r) =
      single ⟨c.cell.map (K.quotientProjSimplicialMap G)
        (strictMonoOn_quotientProj IsRegularAction.conditionA' c.cell.1.2).injOn, by
          rw [RealizationCell.map_face,
            TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
          exact fun h => c.notMem ((image_mem_preQuotient_iff hLK c.cell.1.2).mp h)⟩ r := by
  rw [quotientChainMap_single _ IsRegularAction.conditionA', RelChain.proj_single_of_notMem]

variable {R : Type v} [CommRing R] [K.IsSimplicialAction G] [IsInvariant L G]

variable (R) in
/-- `π ∘ g = π` on chains (Bredon, p. 119). -/
theorem quotientChainMap_comp_chainRep (g : G) (n : ℕ) :
    quotientChainMap (K := K) (L := L) (G := G) R n ∘ₗ chainRep R n g = quotientChainMap R n := by
  have h : (K.quotientProjSimplicialMap G).comp (K.smulSimplicialMap g) =
      K.quotientProjSimplicialMap G :=
    DFunLike.ext _ _ fun v => by
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
        quotientProjSimplicialMap_apply, smulSimplicialMap_apply]
      exact Quotient.sound (MulAction.mem_orbit v g)
  rw [chainRep_apply, quotientChainMap, ← RelChain.map_comp _ _ _ _
    (by rw [h]; exact quotientProjSimplicialMap_mapsTo)]
  congr 1

end Quotient

section Fixed

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} (G : Type*) [Group G] [MulAction G ι] (R : Type v) [Ring R]

variable (K) in
/-- The inclusion `K^G → K` as a simplicial map. -/
def fixedInclusion :
    PreAbstractSimplicialComplex.SimplicialMap (fixedComplex G K).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' s hs := by
    simpa [Finset.map_eq_image] using (mem_fixedComplex_iff K s).mp hs

@[simp]
theorem coe_fixedInclusion : ⇑(fixedInclusion K G) = Subtype.val :=
  rfl

theorem fixedInclusion_mapsTo ⦃s : Finset (MulAction.fixedPoints G ι)⦄
    (hs : s ∈ preFixedComplex G L) : s.image (fixedInclusion K G) ∈ L := by
  simpa [Finset.map_eq_image] using
    (PreAbstractSimplicialComplex.mem_restrict_iff_map L _ s).mp hs

/-- The inclusion `C(K^G, L^G) → C(K, L)`. -/
def fixedChainMap (n : ℕ) :
    RelChain (fixedComplex G K) (preFixedComplex G L) R n →ₗ[R] RelChain K L R n :=
  RelChain.map R (fixedInclusion K G) (fixedInclusion_mapsTo G) n

/-- The inclusion `C(K^G, L^G) → C(K, L)` as a chain map. -/
def fixedChainComplexMap :
    relChainComplex (fixedComplex G K) (preFixedComplex G L) R ⟶ relChainComplex K L R :=
  relChainComplexMap R (fixedInclusion K G) (fixedInclusion_mapsTo G)

@[simp]
theorem fixedChainComplexMap_f (n : ℕ) :
    (fixedChainComplexMap (K := K) (L := L) G R).f n = ModuleCat.ofHom (fixedChainMap G R n) :=
  rfl

/-- The inclusion sends a cell of `K^G` to the same cell of `K`, without sign. -/
theorem fixedChainMap_single {n : ℕ} (c : RelCell (fixedComplex G K) (preFixedComplex G L) n)
    (r : R) :
    fixedChainMap G R n (single c r) =
      RelChain.proj R L n (single (c.cell.map (fixedInclusion K G)
        (Subtype.val_injective.injOn)) r) := by
  have hmono : StrictMonoOn (fixedInclusion K G) (↑c.cell.1.1 : Set _) := by
    simpa using Subtype.strictMono_coe _ |>.strictMonoOn _
  exact RelChain.map_single_of_strictMonoOn _ _ c hmono r

end Fixed

end TopComb.Smith
