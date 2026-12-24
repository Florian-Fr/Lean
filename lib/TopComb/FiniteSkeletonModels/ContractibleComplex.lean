module

public import TopComb.FiniteSkeletonModels.CellTransport
public import TopComb.FiniteSkeletonModels.SequentialUnion
public import TopComb.GCW.Colimit
public import TopComb.GCW.Lifting
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractible free complexes with finite skeleta

For a discrete group `G` we construct a contractible free `G`-CW complex `E = ⋃ Xₙ`. Start with
`X₀ = G`. Given the free `G`-complex `Xₙ`, obtained from `Xₙ₋₁` by attaching `n`-cells, and a
homotopy `H : I × Xₙ₋₁ → Xₙ` from the inclusion to a constant map, attach to `Xₙ` one free
`(n + 1)`-cell `G × (I × Dⁿ)` for every nonequivariant `n`-cell `Dⁿ → Xₙ`: on `0 × Dⁿ` the
attaching map is the characteristic map, on `1 × Dⁿ` it is constant and on `I × ∂Dⁿ` it is `H`.
The new cells extend `H` to a homotopy `I × Xₙ → Xₙ₊₁` from the inclusion to a constant map. In the
limit these homotopies contract `E`. If `G` is finite, finitely many cells are attached in every
dimension, so that the skeleta of `E` are finite complexes.

* `ConeStep`: the data of one step, `ConeStep.exists_next`: the next step.
* `exists_contractible_free_complex`: the contractible free `G`-complex.

This is III.(1.19), Exercise 2 of T. tom Dieck, *Transformation Groups*, p. 182, for finite
groups.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

/-- A space with a continuous action of the group `G`. -/
structure ActionSpace (G : Type) [Group G] [TopologicalSpace G] where
  /-- The underlying space. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [act : MulAction G carrier]
  [cts : ContinuousSMul G carrier]

attribute [instance] ActionSpace.top ActionSpace.act ActionSpace.cts

variable {G : Type} [Group G] [TopologicalSpace G]

/-- One step of the construction: a free `G`-space `B` obtained from `A` by attaching free
`n`-cells, finitely many if `G` is finite, with a homotopy `I × A → B` from the inclusion to a
constant map. -/
structure ConeStep (A : ActionSpace G) (n : ℕ) where
  /-- The space obtained from `A` by attaching the cells. -/
  space : ActionSpace G
  /-- The inclusion of `A`. -/
  incl : A.carrier → space.carrier
  isClosedEmbedding_incl : IsClosedEmbedding incl
  incl_smul : ∀ (g : G) a, incl (g • a) = g • incl a
  /-- The attached cells. -/
  cells : GCellAttachment.{0, 0, 0} G (range incl) univ n
  isotropy_eq : ∀ j, cells.isotropy j = ⊥
  finite_cells : Finite G → Finite cells.ι
  free : ∀ (g : G) (b : space.carrier), g • b = b → g = 1
  /-- The value of the constant map. -/
  base : space.carrier
  /-- The homotopy from the inclusion to the constant map. -/
  homotopy : C(I × A.carrier, space.carrier)
  homotopy_zero : ∀ a, homotopy (0, a) = incl a
  homotopy_one : ∀ a, homotopy (1, a) = base

namespace ConeStep

variable {A : ActionSpace G} {n : ℕ} (s : ConeStep A n)

/-- **The attaching maps of the next cells.** For the nonequivariant cell `x ↦ g • φ_j x` of `B`
there is a map of the boundary of the cube `D^{n+1} = I × Dⁿ` to `B` that is the characteristic map
on `0 × Dⁿ`, constant on `1 × Dⁿ` and the homotopy on `I × ∂Dⁿ`. -/
theorem exists_attachingMap (j : s.cells.ι) (g : G) :
    ∃ ψ : C(sphere (0 : Fin (n + 1) → ℝ) 1, s.space.carrier),
      ∀ y : sphere (0 : Fin (n + 1) → ℝ) 1,
      let q := cubeSuccHomeomorph n ⟨y, sphere_subset_closedBall y.2⟩
      (q.1 = 0 → ψ y = g • s.cells.charMap j q.2) ∧ (q.1 = 1 → ψ y = s.base) ∧
        ∀ a, s.incl a = g • s.cells.charMap j q.2 → ψ y = s.homotopy (q.1, a) := by
  classical
  let q : sphere (0 : Fin (n + 1) → ℝ) 1 → I × CubeDisk n := fun y ↦
    cubeSuccHomeomorph n ⟨y, sphere_subset_closedBall y.2⟩
  have hq : Continuous q := (cubeSuccHomeomorph n).continuous.comp
    (continuous_subtype_val.subtype_mk _)
  let φ : CubeDisk n → s.space.carrier := fun x ↦ g • s.cells.charMap j x
  have hφ : Continuous φ := (s.cells.charMap j).continuous.const_smul g
  let P : Set (sphere (0 : Fin (n + 1) → ℝ) 1) := {y | φ (q y).2 ∈ range s.incl}
  have hP : IsClosed P :=
    s.isClosedEmbedding_incl.isClosed_range.preimage (hφ.comp (continuous_snd.comp hq))
  have hcases : ∀ y, (q y).1 = 0 ∨ (q y).1 = 1 ∨ y ∈ P := fun y ↦ by
    have h := (cubeSuccHomeomorph_mem_iff (⟨y, sphere_subset_closedBall y.2⟩ :
      CubeDisk (n + 1))).2 (mem_sphere_zero_iff_norm.1 y.2)
    exact h.imp_right (Or.imp_right fun hx ↦ (s.cells.smul_charMap_mem_base_iff j g _).2 hx)
  let r := s.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  let f : sphere (0 : Fin (n + 1) → ℝ) 1 → s.space.carrier := fun y ↦
    if h : y ∈ P then s.homotopy ((q y).1, r.symm ⟨_, h⟩)
      else if (q y).1 = 0 then φ (q y).2 else s.base
  have hr : ∀ {x} (h : x ∈ range s.incl), s.incl (r.symm ⟨x, h⟩) = x := fun {x} h ↦
    congrArg Subtype.val (r.apply_symm_apply ⟨x, h⟩)
  have h0 : ∀ y, (q y).1 = 0 → f y = φ (q y).2 := fun y hy ↦ by
    by_cases h : y ∈ P
    · simp only [f, h, ↓reduceDIte]
      rw [hy, s.homotopy_zero]
      exact hr h
    · simp only [f, h, ↓reduceDIte, hy, ↓reduceIte]
  have h1 : ∀ y, (q y).1 = 1 → f y = s.base := fun y hy ↦ by
    by_cases h : y ∈ P
    · simp only [f, h, ↓reduceDIte]
      rw [hy, s.homotopy_one]
    · have : (q y).1 ≠ 0 := by rw [hy]; exact one_ne_zero
      simp only [f, h, ↓reduceDIte, this, ↓reduceIte]
  have hc0 : ContinuousOn f {y | (q y).1 = 0} :=
    (hφ.comp (continuous_snd.comp hq)).continuousOn.congr h0
  have hc1 : ContinuousOn f {y | (q y).1 = 1} := continuousOn_const.congr h1
  have hcP : ContinuousOn f P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : P.domRestrict f = fun y : P ↦ s.homotopy ((q y).1, r.symm ⟨φ (q y).2, y.2⟩) := by
      funext y
      have hy : (y : sphere (0 : Fin (n + 1) → ℝ) 1) ∈ P := y.2
      simp only [Set.domRestrict_apply, f, hy, ↓reduceDIte]
    rw [this]
    exact s.homotopy.continuous.comp ((continuous_fst.comp (hq.comp continuous_subtype_val)).prodMk
      (r.symm.continuous.comp
        ((hφ.comp (continuous_snd.comp (hq.comp continuous_subtype_val))).subtype_mk _)))
  have hcl0 : IsClosed {y | (q y).1 = 0} := isClosed_eq (continuous_fst.comp hq) continuous_const
  have hcl1 : IsClosed {y | (q y).1 = 1} := isClosed_eq (continuous_fst.comp hq) continuous_const
  have hf : Continuous f := by
    rw [← continuousOn_univ, show (univ : Set (sphere (0 : Fin (n + 1) → ℝ) 1)) =
      {y | (q y).1 = 0} ∪ ({y | (q y).1 = 1} ∪ P) from
        (eq_univ_of_forall fun y ↦ hcases y).symm]
    exact hc0.union_of_isClosed (hc1.union_of_isClosed hcP hcl1 hP) hcl0 (hcl1.union hP)
  refine ⟨⟨f, hf⟩, fun y ↦ ⟨h0 y, h1 y, fun a ha ↦ ?_⟩⟩
  have hy : y ∈ P := ⟨a, ha⟩
  change f y = _
  simp only [f, hy, ↓reduceDIte]
  exact congrArg (fun a ↦ s.homotopy ((q y).1, a))
    (s.isClosedEmbedding_incl.injective ((hr hy).trans ha.symm))

variable [DiscreteTopology G]

/-- **The next step**: attach free `(n + 1)`-cells to `B` so that the homotopy extends over `B`. -/
theorem exists_next : ∃ s' : ConeStep s.space (n + 1),
    (∀ t a, s'.homotopy (t, s.incl a) = s'.incl (s.homotopy (t, a))) ∧
      s'.base = s'.incl s.base := by
  have : IsTopologicalGroup G := inferInstance
  choose ψ hψ using fun p : s.cells.ι × G ↦ s.exists_attachingMap p.1 p.2
  obtain ⟨Z, _, _, _, i, hiG, hi, c, e, he⟩ := exists_gCellAttachment_adjunction
    (fun _ : s.cells.ι × G ↦ (⊥ : Subgroup G)) (n + 1) (fun _ ↦ isClosed_discrete _) ψ
      (fun p h hh y ↦ by rw [Subgroup.mem_bot.1 hh, one_smul])
  have hc : ∀ j, c.isotropy j = ⊥ := fun j ↦ by
    obtain ⟨p, rfl⟩ := e.surjective j
    exact (he p).1
  -- the values of the new characteristic maps on the boundary
  have hval : ∀ (p : s.cells.ι × G) (t : I) (x : CubeDisk n), (t, x) ∈ cubeSuccBoundary n →
      ∃ y : sphere (0 : Fin (n + 1) → ℝ) 1,
        c.charMap (e p) ((cubeSuccHomeomorph n).symm (t, x)) = i (ψ p y) ∧
          cubeSuccHomeomorph n ⟨y, sphere_subset_closedBall y.2⟩ = (t, x) := by
    intro p t x h
    have hy : ((cubeSuccHomeomorph n).symm (t, x) : Fin (n + 1) → ℝ) ∈
        sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact (cubeSuccHomeomorph_mem_iff _).1 (by rwa [Homeomorph.apply_symm_apply])
    exact ⟨⟨_, hy⟩, (he p).2 ⟨_, hy⟩, (cubeSuccHomeomorph n).apply_symm_apply _⟩
  let r := s.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  classical
  let a : I × s.space.carrier → Z := fun q ↦
    if h : q.2 ∈ range s.incl then i (s.homotopy (q.1, r.symm ⟨q.2, h⟩)) else i s.base
  have ha : ∀ t b, a (t, s.incl b) = i (s.homotopy (t, b)) := fun t b ↦ by
    have h : s.incl b ∈ range s.incl := ⟨b, rfl⟩
    simp only [a, h, ↓reduceDIte]
    exact congrArg (fun b ↦ i (s.homotopy (t, b))) (r.symm_apply_apply b)
  let c₀ := s.cells.underlying s.isotropy_eq
  obtain ⟨F, hF, -, hFA, hFc⟩ := c₀.exists_extend_prod s.isClosedEmbedding_incl.isClosed_range
    (W := I) (Y := Z) a (by
      rw [continuousOn_univ_prod_iff]
      have : (fun p : I × range s.incl ↦ a (p.1, p.2)) = fun p ↦
          i (s.homotopy (p.1, r.symm p.2)) := by
        funext p
        have h : (p.2 : s.space.carrier) ∈ range s.incl := p.2.2
        simp only [a, h, ↓reduceDIte, Subtype.coe_eta]
      rw [this]
      exact i.continuous.comp (s.homotopy.continuous.comp
        (continuous_fst.prodMk (r.symm.continuous.comp continuous_snd))))
    (fun g w x _ ↦ by rw [Subsingleton.elim g 1, one_smul, one_smul])
    (fun p ↦ (c.charMap (e p)).comp ⟨(cubeSuccHomeomorph n).symm,
      (cubeSuccHomeomorph n).symm.continuous⟩)
    (fun p h _ q ↦ by rw [Subsingleton.elim h 1, one_smul]) (fun p t x hx ↦ by
      obtain ⟨b, hb⟩ := (s.cells.smul_charMap_mem_base_iff p.1 p.2 x).2 hx
      obtain ⟨y, hy, hyq⟩ := hval p t x (.inr (.inr hx))
      refine hy.trans ?_
      have h := (hψ p y).2.2 b (by rw [hyq]; exact hb)
      rw [h, hyq]
      exact (ha t b).symm.trans (congrArg (fun z ↦ a (t, z)) hb))
  have hFc' : ∀ (p : s.cells.ι × G) t x, F (t, p.2 • s.cells.charMap p.1 x) =
      c.charMap (e p) ((cubeSuccHomeomorph n).symm (t, x)) := fun p t x ↦ by
    have h := hFc p t 1 x
    rw [one_smul, one_smul] at h
    exact h
  have hex : ∀ b, b ∈ range s.incl ∨ ∃ (p : s.cells.ι × G) (x : CubeDisk n),
      p.2 • s.cells.charMap p.1 x = b := fun b ↦ by
    by_cases hb : b ∈ range s.incl
    · exact .inl hb
    · obtain ⟨j, g, x, -, h⟩ := s.cells.exists_eq b (mem_univ b) hb
      exact .inr ⟨(j, g), x, h⟩
  refine ⟨{
    space := ⟨Z⟩
    incl := i
    isClosedEmbedding_incl := hi
    incl_smul := hiG
    cells := c
    isotropy_eq := hc
    finite_cells := fun hG ↦ by
      have := s.finite_cells hG
      exact Finite.of_equiv _ e
    free := fun g b h ↦ c.eq_one_of_smul_eq hc (by
      rintro g _ ⟨x, rfl⟩ hx
      exact s.free g x (hi.injective ((hiG g x).trans hx))) g (mem_univ b) h
    base := i s.base
    homotopy := ⟨F, by rwa [univ_prod_univ, continuousOn_univ] at hF⟩
    homotopy_zero := fun b ↦ ?_
    homotopy_one := fun b ↦ ?_ }, fun t b ↦ ?_, rfl⟩
  · change F (0, b) = i b
    rcases hex b with ⟨b, rfl⟩ | ⟨p, x, rfl⟩
    · rw [hFA 0 _ ⟨b, rfl⟩, ha, s.homotopy_zero]
    · obtain ⟨y, hy, hyq⟩ := hval p 0 x (.inl rfl)
      rw [hFc', hy, (hψ p y).1 (congrArg Prod.fst hyq), hyq]
  · change F (1, b) = i s.base
    rcases hex b with ⟨b, rfl⟩ | ⟨p, x, rfl⟩
    · rw [hFA 1 _ ⟨b, rfl⟩, ha, s.homotopy_one]
    · obtain ⟨y, hy, hyq⟩ := hval p 1 x (.inr (.inl rfl))
      rw [hFc', hy, (hψ p y).2.1 (congrArg Prod.fst hyq)]
  · exact (hFA t _ ⟨b, rfl⟩).trans (ha t b)

variable (G) in
/-- The empty space with its action. -/
def emptySpace : ActionSpace G :=
  let _ : MulAction G PEmpty.{1} :=
    { smul := fun _ x ↦ x
      one_smul := fun x ↦ x.elim
      mul_smul := fun _ _ x ↦ x.elim }
  have : ContinuousSMul G PEmpty.{1} := ⟨continuous_of_const fun x ↦ x.2.elim⟩
  ⟨PEmpty.{1}⟩

/-- **The first step**: one free cell `G × D⁰` is attached to the empty space. -/
theorem exists_first : Nonempty (ConeStep (emptySpace G) 0) := by
  have : IsTopologicalGroup G := inferInstance
  have hs : ∀ y : sphere (0 : Fin 0 → ℝ) 1, False := fun y ↦ by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [Subsingleton.elim (y : Fin 0 → ℝ) 0, norm_zero] at h
    exact zero_ne_one h
  obtain ⟨Z, _, _, _, i, hiG, hi, c, e, he⟩ := exists_gCellAttachment_adjunction
    (A := (emptySpace G).carrier) (fun _ : Unit ↦ (⊥ : Subgroup G)) 0
      (fun _ ↦ isClosed_discrete _)
      (fun _ ↦ ⟨fun y ↦ (hs y).elim, continuous_of_const fun y ↦ (hs y).elim⟩)
      (fun _ _ _ y ↦ (hs y).elim)
  have hc : ∀ j, c.isotropy j = ⊥ := fun j ↦ by
    obtain ⟨p, rfl⟩ := e.surjective j
    exact (he p).1
  exact ⟨{
    space := ⟨Z⟩
    incl := i
    isClosedEmbedding_incl := hi
    incl_smul := hiG
    cells := c
    isotropy_eq := hc
    finite_cells := fun _ ↦ Finite.of_equiv _ e
    free := fun g b h ↦ c.eq_one_of_smul_eq hc (by
      rintro g _ ⟨x, rfl⟩ _
      exact PEmpty.elim x) g (mem_univ b) h
    base := c.charMap (e ()) (CubeDisk.center 0)
    homotopy := ⟨fun q ↦ PEmpty.elim q.2, continuous_of_const fun q ↦ PEmpty.elim q.2⟩
    homotopy_zero := fun a ↦ PEmpty.elim a
    homotopy_one := fun a ↦ PEmpty.elim a }⟩

variable (G) in
/-- The sequence of steps, `chain G n` with the cells of dimension `n`. -/
def chain : ∀ n : ℕ, Σ A : ActionSpace G, ConeStep A n
  | 0 => ⟨emptySpace G, exists_first.some⟩
  | n + 1 => ⟨(chain n).2.space, (chain n).2.exists_next.choose⟩

/-- The homotopies of consecutive steps are compatible. -/
theorem chain_homotopy (n : ℕ) (t : I) (a : (chain G n).1.carrier) :
    (chain G (n + 1)).2.homotopy (t, (chain G n).2.incl a) =
      (chain G (n + 1)).2.incl ((chain G n).2.homotopy (t, a)) :=
  (chain G n).2.exists_next.choose_spec.1 t a

/-- The base points of consecutive steps are compatible. -/
theorem chain_base (n : ℕ) :
    (chain G (n + 1)).2.base = (chain G (n + 1)).2.incl (chain G n).2.base :=
  (chain G n).2.exists_next.choose_spec.2

/-- For a finite group all spaces of the sequence are compact. -/
theorem compactSpace_chain [Finite G] : ∀ n, CompactSpace (chain G n).1.carrier
  | 0 => inferInstanceAs (CompactSpace PEmpty.{1})
  | n + 1 => by
    have := compactSpace_chain n
    have : CompactSpace (range (chain G n).2.incl) :=
      isCompact_iff_compactSpace.1 (isCompact_range (chain G n).2.isClosedEmbedding_incl.continuous)
    have := (chain G n).2.finite_cells inferInstance
    have h := isCompact_range (chain G n).2.cells.continuous_total
    rw [(chain G n).2.cells.total_surjective.range_eq] at h
    have h' := h.image continuous_subtype_val
    rw [image_univ, Subtype.range_coe] at h'
    exact ⟨h'⟩

/-- All spaces of the sequence are free `G`-spaces. -/
theorem free_chain : ∀ n (g : G) (x : (chain G n).1.carrier), g • x = x → g = 1
  | 0, _, x, _ => PEmpty.elim x
  | n + 1, g, x, h => (chain G n).2.free g x h

end ConeStep

open ConeStep

variable [DiscreteTopology G]

variable (G) in
/-- **A contractible free `G`-complex with finite skeleta.** For every discrete group `G` there is a
`G`-CW complex `E` that is contractible and on which `G` acts freely; if `G` is finite, `E` has
finitely many cells in every dimension and its skeleta are compact. -/
theorem exists_contractible_free_complex :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (x : E), g • x = x → g = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          (Finite G → ∀ n, Finite (K.cell n) ∧ IsCompact (K.skeleton n)) := by
  let i : ∀ n, (chain G n).1.carrier → (chain G (n + 1)).1.carrier := fun n ↦ (chain G n).2.incl
  have hi : ∀ n, IsClosedEmbedding (i n) := fun n ↦ (chain G n).2.isClosedEmbedding_incl
  have hG : ∀ n (g : G) x, i n (g • x) = g • i n x := fun n ↦ (chain G n).2.incl_smul
  let _ : MulAction G (SequentialUnion i) := SequentialUnion.mulAction i hG
  have hcts : ContinuousSMul G (SequentialUnion i) := SequentialUnion.continuousSMul i hG
  have hof := SequentialUnion.isClosedEmbedding_of hi
  have hrange : ∀ n, SequentialUnion.of i (n + 1) '' range (i n) = range (SequentialUnion.of i n) :=
    fun n ↦ by
      rw [← range_comp]
      exact congrArg range (funext (SequentialUnion.of_succ i n))
  let K : GCWComplex G (univ : Set (SequentialUnion i)) :=
    { skeletonLT := fun n ↦ range (SequentialUnion.of i n)
      skeletonLT_zero := range_eq_empty_iff.2 ⟨fun x : PEmpty.{1} ↦ x.elim⟩
      isGCellAttachment := fun n ↦ by
        have c := (chain G n).2.cells.mapEmbedding (hof (n + 1)) fun g x ↦ rfl
        have key : ∀ {A B : Set (SequentialUnion i)}, A = range (SequentialUnion.of i n) →
            B = range (SequentialUnion.of i (n + 1)) → GCellAttachment G A B n →
              IsGCellAttachment G (range (SequentialUnion.of i n))
                (range (SequentialUnion.of i (n + 1))) n := by
          rintro _ _ rfl rfl c
          exact ⟨c⟩
        exact key (hrange n) image_univ c
      isClosed_base := isClosed_empty
      iUnion_skeletonLT := eq_univ_of_forall fun z ↦ by
        obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
        exact mem_iUnion.2 ⟨n, x, rfl⟩
      isClosed_of_inter := fun S _ hS ↦ (SequentialUnion.isClosed_iff i).2 fun n ↦ by
        convert (hS n).preimage (SequentialUnion.continuous_of i n) using 1
        ext x
        exact ⟨fun h ↦ ⟨h, x, rfl⟩, fun h ↦ h.1⟩ }
  have hfree : ∀ (g : G) (z : SequentialUnion i), g • z = z → g = 1 := fun g z h ↦ by
    obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
    exact free_chain n g x (SequentialUnion.of_injective hi n h)
  refine ⟨SequentialUnion i, inferInstance, inferInstance, hcts, K, ?_, hfree, fun n j ↦ ?_,
    fun _ n ↦ ?_⟩
  · -- the contraction
    let H : I × SequentialUnion i → SequentialUnion i := fun q ↦
      SequentialUnion.lift i (fun n x ↦ SequentialUnion.of i (n + 1)
        ((chain G n).2.homotopy (q.1, x))) (fun n x ↦ by
          rw [chain_homotopy]
          exact SequentialUnion.of_succ i (n + 1) _) q.2
    have hH : Continuous H := by
      rw [← continuousOn_univ, ← univ_prod_univ]
      refine K.continuousOn_prod_of_skeletonLT fun n ↦ continuousOn_univ_prod_iff.2 ?_
      let r := (hof n).isEmbedding.toHomeomorph
      have : (fun p : I × range (SequentialUnion.of i n) ↦ H (p.1, p.2)) = fun p ↦
          SequentialUnion.of i (n + 1) ((chain G n).2.homotopy (p.1, r.symm p.2)) := by
        funext ⟨t, _, x, rfl⟩
        exact congrArg (fun x ↦ SequentialUnion.of i (n + 1) ((chain G n).2.homotopy (t, x)))
          (r.symm_apply_apply x).symm
      change Continuous fun p : I × range (SequentialUnion.of i n) ↦ H (p.1, p.2)
      rw [this]
      exact (SequentialUnion.continuous_of i _).comp ((chain G n).2.homotopy.continuous.comp
        (continuous_fst.prodMk (r.symm.continuous.comp continuous_snd)))
    let b := SequentialUnion.of i 1 (chain G 0).2.base
    have hb : ∀ n, SequentialUnion.of i (n + 1) (chain G n).2.base = b := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [chain_base]
        exact (SequentialUnion.of_succ i (n + 1) _).trans ih
    refine contractible_iff_id_nullhomotopic _ |>.2 ⟨b, ⟨⟨⟨H, hH⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩⟩
    · obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
      exact (congrArg (SequentialUnion.of i (n + 1)) ((chain G n).2.homotopy_zero x)).trans
        (SequentialUnion.of_succ i n x)
    · obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
      exact (congrArg (SequentialUnion.of i (n + 1)) ((chain G n).2.homotopy_one x)).trans (hb n)
  · refine (Subgroup.eq_bot_iff_forall _).2 fun h hh ↦ ?_
    exact hfree h _ ((K.cells n).smul_charMap j h hh (CubeDisk.center n))
  · have := compactSpace_chain (G := G) (n + 1)
    have hcpt : IsCompact (K.skeleton n) :=
      isCompact_range (SequentialUnion.continuous_of i (n + 1))
    exact ⟨(K.cells n).finite_index_of_isCompact hcpt, hcpt⟩

end TopComb
