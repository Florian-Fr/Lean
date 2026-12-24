module

public import TopComb.Cech.Acyclic
public import TopComb.GCW.SimplicialAction
public import TopComb.Smith.GComplex
public import TopComb.TransformationGroups.ExercisesISimplicialApproximation
public import TopComb.Trisp.GeneralizedSpace
public import TopComb.Trisp.OrbitCWComplex

/-!
# Quotients of simplicial actions

Let a group `G` act on an abstract simplicial complex `K` by simplicial automorphisms. There are two
conditions on the action:

* **(S1)** `TopComb.FixesInvariantFaces K G`: an element that maps a simplex onto itself fixes the
  vertices of this simplex;
* **(S2)** `TopComb.Smith.ConditionA K G`: for every element `g` and every simplex `σ`, the element
  `g` fixes the vertices in `g σ ∩ σ`.

(S2) implies (S1) (`TopComb.Smith.ConditionA.fixesInvariantFaces`).

## Main statements

* `TopComb.SimplexOrbit K G`: the orbits of the simplices, ordered by `[σ] ≤ [τ]` if a group element
  maps `σ` into `τ`;
* `TopComb.exists_realizationOrbitCWComplex`: if `G` is finite and (S1) holds, then the orbit space
  of the realization is a CW complex; its `n`-cells are the orbits of the simplices of dimension
  `n`, the open cell of `[σ]` is the image of the open simplex `σ`, and the closed cell is the image
  of the closed simplex;
* `TopComb.quotientComplex K G`: if (S2) holds, then the orbits of the simplices, with the orbits of
  the vertices as vertices, form a generalized simplicial complex;
* `TopComb.quotientComplexHomeomorph`: its space is the orbit space of the realization.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 14.1.2.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open Convexity MulAction
open scoped Pointwise

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb

universe u v

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type v) [Group G] [MulAction G V]

/-! ### The two conditions -/

variable {K G} in
/-- Condition (S2) implies Condition (S1). -/
theorem Smith.ConditionA.fixesInvariantFaces (h : Smith.ConditionA K G) :
    FixesInvariantFaces K G := by
  intro g σ hσ hg v hv
  refine h g hσ v hv ?_
  rw [← hg] at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  exact ⟨w, hw, rfl⟩

/-! ### Orbits of simplices -/

variable [K.IsSimplicialAction G]

/-- **The orbits of the simplices** of `K`. -/
def SimplexOrbit : Type u :=
  letI := K.faceMulAction G
  orbitRel.Quotient G (Face K)

variable {K} in
/-- The orbit of a simplex. -/
def simplexOrbitMk (σ : Face K) : SimplexOrbit K G :=
  letI := K.faceMulAction G
  Quotient.mk (orbitRel G (Face K)) σ

namespace SimplexOrbit

variable {K G}

/-- The image of a simplex under a group element. -/
def translate (g : G) (σ : Face K) : Face K :=
  ⟨σ.1.map ⟨(g • ·), MulAction.injective g⟩, IsSimplicialAction.smul_mem g σ.2⟩

/-- Every orbit is the orbit of a simplex. -/
theorem mk_surjective : Function.Surjective (simplexOrbitMk G (K := K)) := Quotient.mk_surjective

/-- Two simplices lie in the same orbit if and only if a group element maps one to the other. -/
theorem mk_eq_mk_iff {σ τ : Face K} :
    simplexOrbitMk G σ = simplexOrbitMk G τ ↔ ∃ g : G, translate g τ = σ := by
  let := K.faceMulAction G
  exact Quotient.eq (r := orbitRel G (Face K))

/-- A translate of a simplex lies in the same orbit. -/
@[simp]
theorem mk_translate (g : G) (σ : Face K) :
    simplexOrbitMk G (translate g σ) = simplexOrbitMk G σ := mk_eq_mk_iff.2 ⟨g, rfl⟩

/-- The elements of a translate. -/
theorem mem_translate {g : G} {σ : Face K} {v : V} :
    v ∈ (translate g σ).1 ↔ ∃ w ∈ σ.1, g • w = v := Finset.mem_map

/-- A translate has the same number of elements. -/
@[simp]
theorem card_translate (g : G) (σ : Face K) : (translate g σ).1.card = σ.1.card :=
  Finset.card_map _

/-- The translation by a product. -/
theorem translate_mul (g h : G) (σ : Face K) :
    translate (g * h) σ = translate g (translate h σ) := by
  refine Subtype.ext (Finset.ext fun v => ?_)
  simp only [mem_translate, exists_exists_and_eq_and, mul_smul]

/-- The translation by the unit. -/
theorem translate_one (σ : Face K) : translate (1 : G) σ = σ := by
  refine Subtype.ext (Finset.ext fun v => ?_)
  simp only [mem_translate, one_smul, exists_eq_right]

/-- Translations preserve inclusions. -/
theorem translate_mono (g : G) {σ τ : Face K} (h : σ.1 ⊆ τ.1) :
    (translate g σ).1 ⊆ (translate g τ).1 := Finset.map_subset_map.2 h

/-- The number of vertices of the simplices of an orbit. -/
def card (α : SimplexOrbit K G) : ℕ :=
  letI := K.faceMulAction G
  Quotient.lift (fun σ : Face K => σ.1.card) (by
    rintro _ τ ⟨g, rfl⟩
    exact card_translate g τ) α

/-- The number of vertices of the orbit of a simplex. -/
@[simp]
theorem card_mk (σ : Face K) : (simplexOrbitMk G σ).card = σ.1.card := rfl

/-- The order of the orbits: `[σ] ≤ [τ]` if a group element maps `σ` into `τ`. -/
instance : PartialOrder (SimplexOrbit K G) where
  le α β := ∃ σ τ : Face K, simplexOrbitMk G σ = α ∧ simplexOrbitMk G τ = β ∧ σ.1 ⊆ τ.1
  le_refl α := by
    obtain ⟨σ, rfl⟩ := mk_surjective α
    exact ⟨σ, σ, rfl, rfl, subset_rfl⟩
  le_trans := by
    rintro _ _ _ ⟨σ, τ, rfl, rfl, h⟩ ⟨τ', ρ, h', rfl, h''⟩
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 h'
    exact ⟨translate g σ, ρ, mk_translate g σ, rfl, (translate_mono g h).trans h''⟩
  le_antisymm := by
    rintro _ _ ⟨σ, τ, rfl, rfl, h⟩ ⟨τ', σ', h₁, h₂, h'⟩
    have h₃ := congrArg card h₁
    have h₄ := congrArg card h₂
    rw [card_mk, card_mk] at h₃ h₄
    refine congrArg _ (Subtype.ext (Finset.eq_of_subset_of_card_le h ?_))
    rw [← h₃, ← h₄]
    exact Finset.card_le_card h'

/-- The orbit of a face of a simplex is smaller. -/
theorem mk_mono {σ τ : Face K} (h : σ.1 ⊆ τ.1) : simplexOrbitMk G σ ≤ simplexOrbitMk G τ :=
  ⟨σ, τ, rfl, rfl, h⟩

/-- An orbit is smaller than the orbit of `τ` if and only if it contains a face of `τ`. -/
theorem le_mk_iff {α : SimplexOrbit K G} {τ : Face K} :
    α ≤ simplexOrbitMk G τ ↔ ∃ σ : Face K, simplexOrbitMk G σ = α ∧ σ.1 ⊆ τ.1 := by
  constructor
  · rintro ⟨σ, τ', rfl, h, h'⟩
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 h.symm
    exact ⟨translate g σ, mk_translate g σ, translate_mono g h'⟩
  · rintro ⟨σ, rfl, h⟩
    exact mk_mono h

/-- The order of the orbits in terms of group elements. -/
theorem mk_le_mk_iff {σ τ : Face K} :
    simplexOrbitMk G σ ≤ simplexOrbitMk G τ ↔ ∃ g : G, (translate g σ).1 ⊆ τ.1 := by
  rw [le_mk_iff]
  constructor
  · rintro ⟨σ', h, h'⟩
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 h
    exact ⟨g, h'⟩
  · rintro ⟨g, h⟩
    exact ⟨_, mk_translate g σ, h⟩

instance [Finite V] : Finite (SimplexOrbit K G) := Finite.of_surjective _ mk_surjective

end SimplexOrbit

/-! ### The CW complex -/

section CW

open Topology.RelCWComplex

variable {K G}

/-- The support of a point of the realization, as a simplex. -/
def supportFace (x : K.Realization) : Face K := ⟨x.1.support, support_mem K x⟩

/-- The support of a translate of a point. -/
theorem supportFace_smul (g : G) (x : K.Realization) :
    supportFace (g • x) = SimplexOrbit.translate g (supportFace x) :=
  Subtype.ext (support_smul_realization K G g x)

/-- The translate of an open simplex. -/
theorem smul_openSimplex (g : G) (σ : Face K) :
    g • {x : K.Realization | x.1.support = σ.1} =
      {x : K.Realization | x.1.support = (SimplexOrbit.translate g σ).1} := by
  have key (g : G) (σ : Face K) (x : K.Realization) (hx : x.1.support = σ.1) :
      (g • x).1.support = (SimplexOrbit.translate g σ).1 := by
    have h : supportFace x = σ := Subtype.ext hx
    rw [← h]
    exact congrArg Subtype.val (supportFace_smul g x)
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := key g σ _ hx
    rwa [smul_inv_smul] at this
  · have := key g⁻¹ _ _ hx
    rwa [← SimplexOrbit.translate_mul, inv_mul_cancel, SimplexOrbit.translate_one] at this

/-- **The orbit space of the realization is a CW complex** if a finite group acts with
Condition (S1). The `n`-cells are the orbits of the simplices of dimension `n`; the open cell of
the orbit of `σ` is the image of the open simplex `σ`, that is, of the set of the points with
support `σ`, and the closed cell is the image of the closed simplex `σ`. -/
theorem exists_realizationOrbitCWComplex [Finite G] (h : FixesInvariantFaces K G) :
    ∃ (_ : CWComplex (univ : Set (orbitRel.Quotient G K.Realization)))
      (e : ∀ n : ℕ, {α : SimplexOrbit K G // α.card = n + 1} ≃
        cell (univ : Set (orbitRel.Quotient G K.Realization)) n),
      ∀ (n : ℕ) (σ : Face K) (hσ : σ.1.card = n + 1),
        openCell n (e n ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩) =
          Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support = σ.1} ∧
        closedCell n (e n ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩) =
          Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support ⊆ σ.1} := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let := K.realizationCWComplex
  have := K.continuousConstSMul_realization G
  have hc : IsCellularAction G (univ : Set K.Realization) := isCellularAction_realization K G h
  have : T2Space (orbitRel.Quotient G K.Realization) := Cech.t2Space_orbitRel_quotient_of_finite
  -- the orbit of the simplex of a cell
  let q (n : ℕ) (i : cell (univ : Set K.Realization) n) :
      {α : SimplexOrbit K G // α.card = n + 1} :=
    ⟨simplexOrbitMk G (realizationCellEquiv K n i).1, (realizationCellEquiv K n i).2⟩
  have hq (n : ℕ) (σ : Face K) (hσ : σ.1.card = n + 1) :
      q n ((realizationCellEquiv K n).symm ⟨σ, hσ⟩) =
        ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩ := by
    refine Subtype.ext ?_
    change simplexOrbitMk G (realizationCellEquiv K n _).1 = _
    rw [Equiv.apply_symm_apply]
  have hqs (n : ℕ) : Function.Surjective (q n) := by
    rintro ⟨α, hα⟩
    obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
    exact ⟨_, hq n σ hα⟩
  have hpq (n : ℕ) (i j : cell (univ : Set K.Realization) n) :
      hc.cellOrbit i = hc.cellOrbit j ↔ q n i = q n j := by
    obtain ⟨⟨σ, hσ⟩, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
    obtain ⟨⟨τ, hτ⟩, rfl⟩ := (realizationCellEquiv K n).symm.surjective j
    rw [hq, hq, Subtype.ext_iff, SimplexOrbit.mk_eq_mk_iff, hc.cellOrbit_eq_iff]
    refine exists_congr fun g => ?_
    have h₁ : g • openCell n ((realizationCellEquiv K n).symm ⟨τ, hτ⟩) =
        openCell n ((realizationCellEquiv K n).symm
          ⟨SimplexOrbit.translate g τ, (SimplexOrbit.card_translate g τ).trans hτ⟩) := by
      rw [openCell_realizationCellEquiv_symm, openCell_realizationCellEquiv_symm]
      exact smul_openSimplex g τ
    rw [h₁]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg Subtype.val ((realizationCellEquiv K n).symm.injective (openCell_congr n h))
    · subst h
      rfl
  refine ⟨hc.orbitCWComplex, fun n => Equiv.ofBijective
    (fun α => hc.cellOrbit (Function.surjInv (hqs n) α)) ⟨fun α β hαβ => ?_, fun z => ?_⟩,
    fun n σ hσ => ?_⟩
  · exact (Function.surjInv_eq (hqs n) α).symm.trans
      (((hpq n _ _).1 hαβ).trans (Function.surjInv_eq (hqs n) β))
  · obtain ⟨i, rfl⟩ := hc.cellOrbit_surjective z
    exact ⟨q n i, (hpq n _ _).2 (Function.surjInv_eq (hqs n) _)⟩
  · have h₁ : hc.cellOrbit (Function.surjInv (hqs n)
          ⟨simplexOrbitMk G σ, (SimplexOrbit.card_mk σ).trans hσ⟩) =
        hc.cellOrbit ((realizationCellEquiv K n).symm ⟨σ, hσ⟩) :=
      (hpq n _ _).2 ((Function.surjInv_eq (hqs n) _).trans (hq n σ hσ).symm)
    refine ⟨?_, ?_⟩
    · refine (congrArg _ h₁).trans ((hc.openCell_orbitCWComplex _).trans ?_)
      rw [openCell_realizationCellEquiv_symm]
    · refine (congrArg _ h₁).trans ((hc.closedCell_orbitCWComplex _).trans ?_)
      rw [closedCell_realizationCellEquiv_symm]

end CW

/-! ### The generalized simplicial complex -/

section Generalized

variable {K G}

omit [K.IsSimplicialAction G] in
/-- Under Condition (S2) a face of a simplex is determined by the orbits of its vertices. -/
theorem Smith.ConditionA'.eq_of_image_eq [DecidableEq (orbitRel.Quotient G V)]
    (h : Smith.ConditionA' K G) {σ σ' τ : Face K} (hσ : σ.1 ⊆ τ.1) (hσ' : σ'.1 ⊆ τ.1)
    (he : σ.1.image (orbitQuotMk G) = σ'.1.image (orbitQuotMk G)) : σ = σ' := by
  have key {ρ ρ' : Face K} (hρ : ρ.1 ⊆ τ.1) (hρ' : ρ'.1 ⊆ τ.1)
      (he : ρ.1.image (orbitQuotMk G) = ρ'.1.image (orbitQuotMk G)) : ρ.1 ⊆ ρ'.1 := by
    intro v hv
    have h₁ : orbitQuotMk G v ∈ ρ'.1.image (orbitQuotMk G) := he ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h₁
    rwa [h.injOn_mk τ.2 (hρ hv) (hρ' hw) hwv.symm]
  exact Subtype.ext ((key hσ hσ' he).antisymm (key hσ' hσ he.symm))

/-- The vertices of an orbit of simplices are the orbits of the vertices of the simplices. -/
def SimplexOrbit.vert (α : SimplexOrbit K G) : Finset (orbitRel.Quotient G V) :=
  letI := K.faceMulAction G
  letI := Classical.decEq (orbitRel.Quotient G V)
  Quotient.lift (fun σ : Face K => σ.1.image (orbitQuotMk G)) (by
    rintro _ τ ⟨g, rfl⟩
    refine Finset.ext fun z => ?_
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact ⟨w, hw, (Quotient.sound ⟨g, rfl⟩ : orbitQuotMk G (g • w) = _).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨g • w, Finset.mem_map_of_mem _ hw, Quotient.sound ⟨g, rfl⟩⟩) α

/-- An orbit of vertices is a vertex of the orbit of `σ` if and only if it contains a vertex
of `σ`. -/
theorem SimplexOrbit.mem_vert_mk {σ : Face K} {z : orbitRel.Quotient G V} :
    z ∈ (simplexOrbitMk G σ).vert ↔ ∃ v ∈ σ.1, orbitQuotMk G v = z := by
  let := Classical.decEq (orbitRel.Quotient G V)
  exact Finset.mem_image

/-- The vertices of the orbit of a simplex. -/
theorem SimplexOrbit.vert_mk [DecidableEq (orbitRel.Quotient G V)] (σ : Face K) :
    (simplexOrbitMk G σ).vert = σ.1.image (orbitQuotMk G) :=
  Finset.ext fun _ => mem_vert_mk.trans Finset.mem_image.symm

variable (K G) in
/-- **The quotient of a simplicial complex by an action with Condition (S2)** is a generalized
simplicial complex. The vertices are the orbits of the vertices, and the cells are the orbits of the
simplices. -/
def quotientComplex (h : Smith.ConditionA K G) :
    GeneralizedComplex (orbitRel.Quotient G V) where
  Cell := SimplexOrbit K G
  vert := SimplexOrbit.vert
  vert_nonempty α := by
    classical
    obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
    rw [SimplexOrbit.vert_mk]
    exact (K.isRelLowerSet_faces.prop_of_mem σ.2).image _
  vert_mono := by
    classical
    rintro _ _ ⟨σ, τ, rfl, rfl, h⟩
    rw [SimplexOrbit.vert_mk, SimplexOrbit.vert_mk]
    exact Finset.image_subset_image h
  existsUnique_face := by
    classical
    intro β s hs hsβ
    obtain ⟨τ, rfl⟩ := SimplexOrbit.mk_surjective β
    have h' := Smith.conditionA_iff_conditionA'.1 h
    have h₁ : (τ.1.filter fun v => orbitQuotMk G v ∈ s).image (orbitQuotMk G) = s := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨by rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv, fun hz => ?_⟩
      obtain ⟨v, hv, rfl⟩ := SimplexOrbit.mem_vert_mk.1 (hsβ hz)
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
    have h₂ : (τ.1.filter fun v => orbitQuotMk G v ∈ s).Nonempty := by
      rw [← h₁] at hs
      exact hs.of_image
    let σ : Face K := ⟨_, K.isRelLowerSet_faces.mem_of_le τ.2 (Finset.filter_subset _ _) h₂⟩
    refine ⟨simplexOrbitMk G σ, ⟨SimplexOrbit.mk_mono (Finset.filter_subset _ _),
      (SimplexOrbit.vert_mk σ).trans h₁⟩, ?_⟩
    rintro α ⟨hα, hα'⟩
    obtain ⟨σ', rfl, hσ'⟩ := SimplexOrbit.le_mk_iff.1 hα
    refine congrArg _ (h'.eq_of_image_eq hσ' (Finset.filter_subset _ _) ?_)
    exact (SimplexOrbit.vert_mk σ').symm.trans (hα'.trans h₁.symm)
  existsUnique_vertex z := by
    classical
    have h' := Smith.conditionA_iff_conditionA'.1 h
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    refine ⟨simplexOrbitMk G ⟨{v}, K.singleton_mem v⟩,
      (SimplexOrbit.vert_mk _).trans (Finset.image_singleton _ _), fun α hα => ?_⟩
    obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
    have h₁ {w : V} (hw : w ∈ σ.1) : orbitQuotMk G w = orbitQuotMk G v := by
      have h₂ : orbitQuotMk G w ∈ (simplexOrbitMk G σ).vert :=
        SimplexOrbit.mem_vert_mk.2 ⟨w, hw, rfl⟩
      rw [hα] at h₂
      exact Finset.mem_singleton.1 h₂
    obtain ⟨w, hw⟩ := K.isRelLowerSet_faces.prop_of_mem σ.2
    obtain ⟨g, hg⟩ := Quotient.exact (h₁ hw)
    change g • v = w at hg
    refine SimplexOrbit.mk_eq_mk_iff.2 ⟨g, Subtype.ext (Finset.ext fun u => ?_)⟩
    rw [SimplexOrbit.mem_translate]
    simp only [Finset.mem_singleton, exists_eq_left, hg]
    refine ⟨fun h => h ▸ hw, fun hu => ?_⟩
    exact h'.injOn_mk σ.2 hw hu ((h₁ hw).trans (h₁ hu).symm)

/-! ### The space of the quotient -/

variable (h : Smith.ConditionA K G)

/-- The points of the space given by a point of the simplex of `α` and a point of the simplex of a
larger orbit `β` are equal if their coordinates are equal. -/
theorem cellPoint_quotientComplex_eq {α β : (quotientComplex K G h).Cell} (hαβ : α ≤ β)
    {t : StdSimplex ℝ ((quotientComplex K G h).vert α)}
    {t' : StdSimplex ℝ ((quotientComplex K G h).vert β)}
    (ht : (t.map Subtype.val).weights = (t'.map Subtype.val).weights) :
    GeneralizedComplex.cellPoint α t = GeneralizedComplex.cellPoint β t' := by
  rw [← GeneralizedComplex.cellPoint_map hαβ]
  refine congrArg _ (StdSimplex.map_injective Subtype.val_injective ?_)
  rw [StdSimplex.map_map]
  exact StdSimplex.weights_inj.1 ht

/-- The projection from the vertices of a simplex to the vertices of its orbit. -/
def vertexProj (σ : Face K) (v : σ.1) :
    (quotientComplex K G h).vert (simplexOrbitMk G σ) :=
  ⟨orbitQuotMk G v.1, SimplexOrbit.mem_vert_mk.2 ⟨v.1, v.2, rfl⟩⟩

/-- The projection from the vertices of a simplex to the vertices of its orbit is bijective. -/
theorem vertexProj_bijective (σ : Face K) : Function.Bijective (vertexProj h σ) := by
  refine ⟨fun v w hvw => ?_, fun ⟨z, hz⟩ => ?_⟩
  · exact Subtype.ext ((Smith.conditionA_iff_conditionA'.1 h).injOn_mk σ.2 v.2 w.2
      (congrArg Subtype.val hvw))
  · obtain ⟨v, hv, rfl⟩ := SimplexOrbit.mem_vert_mk.1 hz
    exact ⟨⟨v, hv⟩, rfl⟩

/-- The image in the space of the quotient of a point of the closed simplex `σ`. -/
def simplexToQuotient (σ : Face K) (x : StandardSimplex σ.1) : (quotientComplex K G h).Space :=
  GeneralizedComplex.cellPoint (K := quotientComplex K G h) (simplexOrbitMk G σ)
    ((Finset.standardSimplexHomeomorph σ.1 x).map (vertexProj h σ))

/-- The coordinates of the image of a point of a simplex. -/
theorem weights_map_vertexProj (σ : Face K) (x : StandardSimplex σ.1) :
    (((Finset.standardSimplexHomeomorph σ.1 x).map (vertexProj h σ)).map Subtype.val).weights =
      Finsupp.mapDomain (orbitQuotMk G) x.1 := by
  have h₁ : Finsupp.mapDomain Subtype.val (Finset.standardSimplexHomeomorph σ.1 x).weights =
      x.1 := by
    rw [← Finset.standardSimplexHomeomorph_symm_val, Homeomorph.symm_apply_apply]
  rw [StdSimplex.map_map]
  refine Eq.trans ?_ (congrArg (Finsupp.mapDomain (orbitQuotMk G)) h₁)
  exact Finsupp.mapDomain_comp (v := (Finset.standardSimplexHomeomorph σ.1 x).weights)
    (f := Subtype.val) (g := orbitQuotMk G)

/-- The map from a closed simplex to the space of the quotient is continuous. -/
theorem continuous_simplexToQuotient (σ : Face K) : Continuous (simplexToQuotient h σ) :=
  (GeneralizedComplex.continuous_cellPoint _).comp
    ((StdSimplex.continuous_map ℝ _).comp (Finset.standardSimplexHomeomorph σ.1).continuous)

variable (G) in
/-- The map from the realization to the space of the quotient. -/
def toQuotientSpace (x : K.Realization) : (quotientComplex K G h).Space :=
  simplexToQuotient h (carrier K x) ⟨x.1, mem_convexHull_carrier K x⟩

/-- On the closed simplex `σ` the map to the quotient is the affine map to the cell of the orbit
of `σ`. -/
theorem toQuotientSpace_faceInclusion (σ : Face K) (x : StandardSimplex σ.1) :
    toQuotientSpace G h (faceInclusion K σ x) = simplexToQuotient h σ x := by
  refine cellPoint_quotientComplex_eq h (SimplexOrbit.mk_mono ?_) ?_
  · rw [carrier_val, faceInclusion_val]
    exact StandardSimplex.support_subset x
  · rw [weights_map_vertexProj, weights_map_vertexProj, faceInclusion_val]

/-- The map from the realization to the space of the quotient is continuous. -/
theorem continuous_toQuotientSpace : Continuous (toQuotientSpace G h) :=
  continuous_iff_faceInclusion.2 fun σ =>
    (continuous_simplexToQuotient h σ).congr fun x => (toQuotientSpace_faceInclusion h σ x).symm

/-- The map to the quotient is invariant. -/
theorem toQuotientSpace_smul (g : G) (x : K.Realization) :
    toQuotientSpace G h (g • x) = toQuotientSpace G h x := by
  have h₁ : simplexOrbitMk G (carrier K (g • x)) = simplexOrbitMk G (carrier K x) := by
    refine SimplexOrbit.mk_eq_mk_iff.2 ⟨g, Subtype.ext ?_⟩
    rw [carrier_val, support_smul_realization]
    exact congrArg (Finset.map _) (carrier_val K x)
  refine cellPoint_quotientComplex_eq h h₁.le ?_
  rw [weights_map_vertexProj, weights_map_vertexProj, realizationMulAction_smul_val,
    ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · x.1) (funext fun v => Quotient.sound ⟨g, rfl⟩)

include h in
/-- Two points whose supports lie in simplices of the same orbit, and whose coordinates agree in
the quotient, lie in the same orbit. -/
theorem exists_smul_eq_of_mapDomain_eq {x y : K.Realization} {σ τ : Face K}
    (hx : x.1.support ⊆ σ.1) (hy : y.1.support ⊆ τ.1)
    (hστ : simplexOrbitMk G σ = simplexOrbitMk G τ)
    (hxy : Finsupp.mapDomain (orbitQuotMk G) x.1 = Finsupp.mapDomain (orbitQuotMk G) y.1) :
    ∃ g : G, g • y = x := by
  obtain ⟨g, rfl⟩ := SimplexOrbit.mk_eq_mk_iff.1 hστ
  refine ⟨g, Subtype.ext ?_⟩
  refine Finsupp.mapDomain_injOn _
    ((Smith.conditionA_iff_conditionA'.1 h).injOn_mk (SimplexOrbit.translate g τ).2) ?_ ?_ ?_
  · refine Finset.coe_subset.2 ?_
    rw [support_smul_realization]
    exact Finset.map_subset_map.2 hy
  · exact Finset.coe_subset.2 hx
  · rw [hxy, realizationMulAction_smul_val, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · y.1) (funext fun v => Quotient.sound ⟨g, rfl⟩)

/-- The point of the closed simplex `σ` over a point of the simplex of the orbit of `σ`. -/
def liftSimplexPoint (σ : Face K)
    (t : StdSimplex ℝ ((quotientComplex K G h).vert (simplexOrbitMk G σ))) : StandardSimplex σ.1 :=
  (Finset.standardSimplexHomeomorph σ.1).symm
    (t.map (Equiv.ofBijective _ (vertexProj_bijective h σ)).symm)

/-- The point of the closed simplex over a point of a cell depends continuously on it. -/
theorem continuous_liftSimplexPoint (σ : Face K) : Continuous (liftSimplexPoint h σ) :=
  (Finset.standardSimplexHomeomorph σ.1).symm.continuous.comp (StdSimplex.continuous_map ℝ _)

/-- The point over `t` is mapped to `t`. -/
theorem map_vertexProj_liftSimplexPoint (σ : Face K)
    (t : StdSimplex ℝ ((quotientComplex K G h).vert (simplexOrbitMk G σ))) :
    (Finset.standardSimplexHomeomorph σ.1 (liftSimplexPoint h σ t)).map (vertexProj h σ) = t := by
  rw [liftSimplexPoint, Homeomorph.apply_symm_apply, StdSimplex.map_map]
  exact (congrArg (fun f => t.map f)
    (Equiv.self_comp_symm (Equiv.ofBijective _ (vertexProj_bijective h σ)))).trans
      (StdSimplex.map_id t)

/-- The coordinates of the point over `t`. -/
theorem mapDomain_liftSimplexPoint (σ : Face K)
    (t : StdSimplex ℝ ((quotientComplex K G h).vert (simplexOrbitMk G σ))) :
    Finsupp.mapDomain (orbitQuotMk G) (liftSimplexPoint h σ t).1 =
      (t.map Subtype.val).weights := by
  rw [← weights_map_vertexProj h, map_vertexProj_liftSimplexPoint]

/-- Every point of a cell of the quotient has a representative in the realization. -/
theorem exists_lift_cellPoint (α : (quotientComplex K G h).Cell)
    (t : StdSimplex ℝ ((quotientComplex K G h).vert α)) :
    ∃ x : K.Realization, ∃ σ : Face K, simplexOrbitMk G σ = α ∧ x.1.support ⊆ σ.1 ∧
      Finsupp.mapDomain (orbitQuotMk G) x.1 = (t.map Subtype.val).weights := by
  obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
  refine ⟨faceInclusion K σ (liftSimplexPoint h σ t), σ, rfl, ?_, ?_⟩
  · rw [faceInclusion_val]
    exact StandardSimplex.support_subset _
  · rw [faceInclusion_val, mapDomain_liftSimplexPoint]

/-- The map from the space of the quotient to the orbit space of the realization. -/
def ofQuotientSpace : (quotientComplex K G h).Space → orbitRel.Quotient G K.Realization :=
  Quot.lift (fun p => Quotient.mk _ (exists_lift_cellPoint h p.1 p.2).choose) (by
    rintro _ _ ⟨α, β, hαβ, t⟩
    obtain ⟨σ, hσ, h₁, h₂⟩ := (exists_lift_cellPoint h α t).choose_spec
    obtain ⟨τ, hτ, h₃, h₄⟩ := (exists_lift_cellPoint h β
      (t.map (Set.inclusion ((quotientComplex K G h).vert_mono hαβ)))).choose_spec
    subst hσ
    obtain ⟨τ', hτ', h₅⟩ : ∃ τ' : Face K, simplexOrbitMk G τ' = β ∧ σ.1 ⊆ τ'.1 := by
      obtain ⟨σ', τ', h₆, h₇, h₈⟩ := hαβ
      obtain ⟨g, rfl⟩ := SimplexOrbit.mk_eq_mk_iff.1 h₆.symm
      exact ⟨SimplexOrbit.translate g τ', (SimplexOrbit.mk_translate g τ').trans h₇,
        SimplexOrbit.translate_mono g h₈⟩
    refine Quotient.sound (exists_smul_eq_of_mapDomain_eq h (h₁.trans h₅) h₃
      (hτ'.trans hτ.symm) ?_)
    rw [h₂, h₄, StdSimplex.map_map]
    rfl)

/-- The value of the map to the orbit space on the cell of the orbit of `σ`. -/
theorem ofQuotientSpace_cellPoint (σ : Face K)
    (t : StdSimplex ℝ ((quotientComplex K G h).vert (simplexOrbitMk G σ))) :
    ofQuotientSpace h (GeneralizedComplex.cellPoint (K := quotientComplex K G h) _ t) =
      Quotient.mk _ (faceInclusion K σ (liftSimplexPoint h σ t)) := by
  obtain ⟨τ, hτ, h₁, h₂⟩ := (exists_lift_cellPoint h (simplexOrbitMk G σ) t).choose_spec
  refine Quotient.sound (exists_smul_eq_of_mapDomain_eq h h₁ (τ := σ) ?_ hτ ?_)
  · rw [faceInclusion_val]
    exact StandardSimplex.support_subset _
  · rw [h₂, faceInclusion_val, mapDomain_liftSimplexPoint]

/-- The map from the space of the quotient to the orbit space is continuous. -/
theorem continuous_ofQuotientSpace : Continuous (ofQuotientSpace h) := by
  refine continuous_coinduced_dom.mpr (continuous_sigma fun α => ?_)
  obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
  exact ((continuous_quotient_mk'.comp (continuous_faceInclusion K σ)).comp
    (continuous_liftSimplexPoint h σ)).congr fun t => (ofQuotientSpace_cellPoint h σ t).symm

variable (K G) in
/-- **The space of the quotient complex is the orbit space of the realization.** -/
def quotientComplexHomeomorph :
    orbitRel.Quotient G K.Realization ≃ₜ (quotientComplex K G h).Space where
  toFun := Quotient.lift (toQuotientSpace G h) (by
    rintro _ y ⟨g, rfl⟩
    exact toQuotientSpace_smul h g y)
  invFun := ofQuotientSpace h
  left_inv z := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    refine (ofQuotientSpace_cellPoint h (carrier K x) _).trans (congrArg _ (Subtype.ext ?_))
    rw [faceInclusion_val]
    refine Finsupp.mapDomain_injOn _ ((Smith.conditionA_iff_conditionA'.1 h).injOn_mk
      (carrier K x).2) (Finset.coe_subset.2 (StandardSimplex.support_subset _))
        (Finset.coe_subset.2 (carrier_val K x).ge) ?_
    rw [mapDomain_liftSimplexPoint, weights_map_vertexProj]
  right_inv z := by
    obtain ⟨⟨α, t⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨σ, rfl⟩ := SimplexOrbit.mk_surjective α
    refine (congrArg _ (ofQuotientSpace_cellPoint h σ t)).trans ?_
    refine (toQuotientSpace_faceInclusion h σ _).trans ?_
    exact congrArg (GeneralizedComplex.cellPoint (K := quotientComplex K G h) _)
      (map_vertexProj_liftSimplexPoint h σ t)
  continuous_toFun := (continuous_toQuotientSpace h).quotient_lift _
  continuous_invFun := continuous_ofQuotientSpace h

/-- The homeomorphism maps the orbit of a point of the closed simplex `σ` to the point of the cell
of the orbit of `σ` with the same coordinates. -/
theorem quotientComplexHomeomorph_mk (σ : Face K) (x : StandardSimplex σ.1) :
    quotientComplexHomeomorph K G h (Quotient.mk _ (faceInclusion K σ x)) =
      GeneralizedComplex.cellPoint (K := quotientComplex K G h) (simplexOrbitMk G σ)
        ((Finset.standardSimplexHomeomorph σ.1 x).map (vertexProj h σ)) :=
  toQuotientSpace_faceInclusion h σ x

/-- The homeomorphism maps the image of the closed simplex `σ` onto the closed cell of the orbit
of `σ`. -/
theorem image_quotientComplexHomeomorph (σ : Face K) :
    quotientComplexHomeomorph K G h ''
        (Quotient.mk (orbitRel G K.Realization) '' {x | x.1.support ⊆ σ.1}) =
      range (GeneralizedComplex.cellPoint (K := quotientComplex K G h) (simplexOrbitMk G σ)) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h₁ := mem_convexHull_carrier K x
    rw [@Finset.coe_image, mem_standardSimplex_iff] at h₁
    let x' : StandardSimplex σ.1 := ⟨x.1, by
      rw [@Finset.coe_image]
      exact mem_standardSimplex_iff.2 ⟨h₁.1, h₁.2.1, hx⟩⟩
    have h₂ : faceInclusion K σ x' = x := Subtype.ext (faceInclusion_val K σ x')
    rw [← h₂]
    exact ⟨_, (quotientComplexHomeomorph_mk h σ x').symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨_, ⟨faceInclusion K σ (liftSimplexPoint h σ t), ?_, rfl⟩, ?_⟩
    · rw [mem_ofPred_eq, faceInclusion_val]
      exact StandardSimplex.support_subset _
    · rw [quotientComplexHomeomorph_mk, map_vertexProj_liftSimplexPoint]

end Generalized

end TopComb
