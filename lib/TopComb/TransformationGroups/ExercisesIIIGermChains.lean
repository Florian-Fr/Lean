module

public import TopComb.TransformationGroups.ExercisesIIIPointedCoverings

/-!
# Chains of the nerves of an equivariant family

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. For an equivariant family `W` (`Cech.IsEquivariantFamily`) the nerves `K(W j)`
decrease with `j` and `G` permutes their ordered cells freely. On the chains:

* `IsEquivariantFamily.res`: the inclusion `C(K(W j')) → C(K(W j))` for `j ≤ j'`, with an
  equivariant retraction `IsEquivariantFamily.ret`;
* `IsEquivariantFamily.firstPart`: the projection on the span of the cells whose first vertex is in
  a fixed set of representatives of the orbits, with
  `IsEquivariantFamily.sum_chainRep_firstPart`: the sum of its conjugates is the identity;
* `IsEquivariantFamily.exists_descend`: an invariant cochain descends to the orbit complex.
-/

@[expose] public section

noncomputable section

open Set Finset Finsupp CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith MulAction TauCeti
open scoped Pointwise

namespace TopComb.Cech

universe u

theorem notMem_bot {ι : Type*} (s : Finset ι) : s ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
  fun h => h.elim

/-- Commutative squares of simplicial maps give commutative squares on chains. -/
theorem relChainMap_comp_eq {ι κ κ' τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder κ']
    [LinearOrder τ] {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {K₁ : AbstractSimplicialComplex κ} {L₁ : PreAbstractSimplicialComplex κ}
    {K₂ : AbstractSimplicialComplex κ'} {L₂ : PreAbstractSimplicialComplex κ'}
    {K₃ : AbstractSimplicialComplex τ} {L₃ : PreAbstractSimplicialComplex τ}
    (hL : ∀ s, s ∉ L)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K₁.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₁)
    (g : SimplicialMap K₁.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (hg : ∀ ⦃s : Finset κ⦄, s ∈ L₁ → s.image g ∈ L₃)
    (f' : SimplicialMap K.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f' ∈ L₂)
    (g' : SimplicialMap K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (hg' : ∀ ⦃s : Finset κ'⦄, s ∈ L₂ → s.image g' ∈ L₃) (h : ∀ v, g (f v) = g' (f' v)) (q : ℕ) :
    RelChain.map ℤ g hg q ∘ₗ RelChain.map ℤ f hf q =
      RelChain.map ℤ g' hg' q ∘ₗ RelChain.map ℤ f' hf' q := by
  have hc : g.comp f = g'.comp f' := DFunLike.ext _ _ fun v => by
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, h]
  rw [← RelChain.map_comp f hf g hg fun s hs => (hL s hs).elim,
    ← RelChain.map_comp f' hf' g' hg' fun s hs => (hL s hs).elim]
  simp only [hc]

namespace IsEquivariantFamily

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] [LinearOrder X]
  {J : Type*} [Preorder J] {W : J → X → Set X} (hW : IsEquivariantFamily G W) {j j' j'' : J}

/-- The chains of the nerve of a covering of the family. -/
abbrev Chain (j : J) (q : ℕ) : Type u := RelChain (hW.nerve j) ⊥ ℤ q

/-- The inclusion of the cells of `K(W j')` in those of `K(W j)`, `j ≤ j'`. -/
def cellMap (h : j ≤ j') {q : ℕ} (c : RelCell (hW.nerve j') ⊥ q) : RelCell (hW.nerve j) ⊥ q :=
  ⟨⟨⟨c.cell.1.1, c.cell.1.2.1, c.cell.1.2.2.mono (iInter₂_mono fun i _ => hW.anti h i)⟩,
    c.cell.2⟩, notMem_bot _⟩

/-- The inclusion of the chains of `K(W j')` in those of `K(W j)`, `j ≤ j'`. -/
def res (h : j ≤ j') (q : ℕ) : hW.Chain j' q →ₗ[ℤ] hW.Chain j q :=
  restrictChain hW.toIsCofinalFamily hW.isNerveOf_nerve notMem_bot h q

theorem res_single (h : j ≤ j') {q : ℕ} (c : RelCell (hW.nerve j') ⊥ q) (r : ℤ) :
    hW.res h q (single c r) = single (hW.cellMap h c) r := by
  refine (RelChain.map_single_of_strictMonoOn _
    (fun s hs => (notMem_bot s hs).elim) c (fun _ _ _ _ h => h) r).trans ?_
  rw [RelChain.proj_single_of_notMem (notMem_bot _)]
  congr 1
  apply RelCell.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  exact Finset.image_id

theorem res_comp (h : j ≤ j') (h' : j' ≤ j'') (q : ℕ) :
    hW.res h q ∘ₗ hW.res h' q = hW.res (h.trans h') q := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, res_single, res_single, res_single]
  rfl

theorem boundary_comp_res (h : j ≤ j') (q : ℕ) :
    RelChain.boundary ℤ q ∘ₗ hW.res h (q + 1) = hW.res h q ∘ₗ RelChain.boundary ℤ q :=
  RelChain.boundary_comp_map _ (fun s hs => (notMem_bot s hs).elim) q

open scoped Classical in
/-- The retraction of the chains of `K(W j)` on those of `K(W j')`, `j ≤ j'`: the cells which are
not in `K(W j')` go to `0`. -/
def ret (j j' : J) (q : ℕ) : hW.Chain j q →ₗ[ℤ] hW.Chain j' q :=
  Finsupp.linearCombination ℤ fun c =>
    if h : c.cell.1.1 ∈ hW.nerve j' then single ⟨⟨⟨c.cell.1.1, h⟩, c.cell.2⟩, notMem_bot _⟩ 1 else 0

theorem ret_comp_res (h : j ≤ j') (q : ℕ) : hW.ret j j' q ∘ₗ hW.res h q = LinearMap.id := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, res_single, ret, Finsupp.linearCombination_single,
    dite_eq_left (show (hW.cellMap h c).cell.1.1 ∈ hW.nerve j' from c.cell.1.2)]
  simp [cellMap]

variable [LinearOrder (orbitRel.Quotient G X)] [IsOrbitOrder G X]

theorem chainRep_single' (g : G) {q : ℕ} (c : RelCell (hW.nerve j) ⊥ q) (r : ℤ) :
    chainRep ℤ q g (single c r) = single (g • c) r :=
  chainRep_single ℤ IsRegularAction.conditionA' g c r

theorem chainRep_comp_res (g : G) (h : j ≤ j') (q : ℕ) :
    chainRep ℤ q g ∘ₗ hW.res h q = hW.res h q ∘ₗ chainRep ℤ q g := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, res_single, hW.chainRep_single',
    hW.chainRep_single', res_single]
  rfl

theorem ret_comp_chainRep (g : G) (q : ℕ) :
    hW.ret j j' q ∘ₗ chainRep ℤ q g = chainRep ℤ q g ∘ₗ hW.ret j j' q := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hW.chainRep_single', ret,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
  by_cases h : c.cell.1.1 ∈ hW.nerve j'
  · have h' : (g • c).cell.1.1 ∈ hW.nerve j' := IsSimplicialAction.smul_mem g h
    rw [dite_eq_left h, dite_eq_left h', hW.chainRep_single']
    rfl
  · have h' : (g • c).cell.1.1 ∉ hW.nerve j' := fun h' => h <| by
      have h2 := IsSimplicialAction.smul_mem (K := hW.nerve j') g⁻¹ h'
      rwa [← RelCell.smul_cell_val, inv_smul_smul] at h2
    rw [dite_eq_right h, dite_eq_right h', map_zero]

omit [LinearOrder (orbitRel.Quotient G X)] [IsOrbitOrder G X] in
variable (G) in
/-- The first vertex of a face is the chosen representative of its orbit. -/
def IsFirst (s : Finset X) : Prop :=
  ∃ v ∈ s, (∀ w ∈ s, v ≤ w) ∧ (Quotient.mk (orbitRel G X) v).out = v

open scoped Classical in
/-- The projection on the span of the cells whose first vertex is the representative of its
orbit. -/
def firstPart (j : J) (q : ℕ) : hW.Chain j q →ₗ[ℤ] hW.Chain j q :=
  Finsupp.linearCombination ℤ fun c => if IsFirst G c.cell.1.1 then single c 1 else 0

omit [LinearOrder (orbitRel.Quotient G X)] [IsOrbitOrder G X] in
theorem firstPart_comp_res (h : j ≤ j') (q : ℕ) :
    hW.firstPart j q ∘ₗ hW.res h q = hW.res h q ∘ₗ hW.firstPart j' q := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, res_single, firstPart, firstPart,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
  by_cases hc : IsFirst G c.cell.1.1
  · rw [ite_eq_left hc, ite_eq_left (show IsFirst G (hW.cellMap h c).cell.1.1 from hc), res_single]
  · rw [ite_eq_right hc, ite_eq_right (show ¬ IsFirst G (hW.cellMap h c).cell.1.1 from hc),
      map_zero]

/-- **The sum of the conjugates of the projection is the identity**, for a free action. -/
theorem sum_chainRep_firstPart [Fintype G] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (j : J) (q : ℕ) (x : hW.Chain j q) :
    ∑ g : G, chainRep ℤ q g⁻¹ (hW.firstPart j q (chainRep ℤ q g x)) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | single c r =>
    -- the first vertex of the cell and the element moving it to the representative
    set v := c.cell.1.1.min' c.cell.1.2.1 with hv
    have hvc : v ∈ c.cell.1.1 := Finset.min'_mem _ _
    obtain ⟨g₀, hg₀⟩ : ∃ g : G, g • v = (Quotient.mk (orbitRel G X) v).out :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) v))
    have hmk (g : G) (y : X) : Quotient.mk (orbitRel G X) (g • y) = Quotient.mk _ y :=
      Quotient.sound (mem_orbit y g)
    have hmono (g : G) : StrictMonoOn (g • · : X → X) (c.cell.1.1 : Set X) :=
      strictMonoOn_smul (K := hW.nerve j) IsRegularAction.conditionA' g c.cell.1.2
    have hfirst (g : G) : IsFirst G (g • c).cell.1.1 ↔ g = g₀ := by
      rw [RelCell.smul_cell_val]
      constructor
      · rintro ⟨w, hw, hmin, hout⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hw
        have h1 := hmin (g • v) (Finset.mem_map.2 ⟨v, hvc, rfl⟩)
        have h2 : y = v := le_antisymm (((hmono g).le_iff_le hy hvc).1 h1) (Finset.min'_le _ _ hy)
        subst h2
        change (Quotient.mk (orbitRel G X) (g • v)).out = g • v at hout
        rw [hmk, ← hg₀] at hout
        refine (inv_mul_eq_one.1 (hfree (g⁻¹ * g₀) v ?_))
        rw [mul_smul, hout, inv_smul_smul]
      · rintro rfl
        refine ⟨g • v, Finset.mem_map.2 ⟨v, hvc, rfl⟩, fun w hw => ?_, by rw [hmk, hg₀]⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hw
        exact ((hmono g).le_iff_le hvc hy).2 (Finset.min'_le _ _ hy)
    rw [Finset.sum_eq_single g₀]
    · rw [hW.chainRep_single', firstPart, Finsupp.linearCombination_single,
        ite_eq_left ((hfirst g₀).2 rfl), map_smul, hW.chainRep_single', inv_smul_smul, smul_single,
        smul_eq_mul, mul_one]
    · intro g _ hg
      rw [hW.chainRep_single', firstPart, Finsupp.linearCombination_single,
        ite_eq_right (fun h => hg ((hfirst g).1 h)), smul_zero, map_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- The cells of the orbit complex are the orbits of cells. -/
theorem exists_quotientChainMap_single {q : ℕ}
    (d : RelCell ((hW.nerve j).quotient G) (preQuotient G ⊥) q) (r : ℤ) :
    ∃ c : RelCell (hW.nerve j) ⊥ q, quotientChainMap (G := G) ℤ q (single c r) = single d r ∧
      ∀ c' : RelCell (hW.nerve j) ⊥ q,
        quotientChainMap (G := G) ℤ q (single c' 1) = single d 1 → ∃ g : G, g • c = c' := by
  have hval (c : RelCell (hW.nerve j) ⊥ q) (r : ℤ) :
      ∃ e : RelCell ((hW.nerve j).quotient G) (preQuotient G ⊥) q,
        quotientChainMap (G := G) ℤ q (single c r) = single e r ∧
          e.cell.1.1 = c.cell.1.1.image (orbitQuotMk G) := by
    refine ⟨_, quotientChainMap_single_of_regular (G := G) ℤ bot_le c r, ?_⟩
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    rfl
  obtain ⟨σ, hσ, hσd⟩ := mem_quotient_iff_image.1 d.cell.1.2
  have hcard : σ.card = q + 1 := by
    rw [← d.cell.2, ← hσd]
    exact (Finset.card_image_of_injOn
      ((IsRegularAction.conditionA' (K := hW.nerve j) (G := G)).injOn_mk hσ)).symm
  let c : RelCell (hW.nerve j) ⊥ q := ⟨⟨⟨σ, hσ⟩, hcard⟩, notMem_bot _⟩
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · obtain ⟨e, he, hev⟩ := hval c r
    rw [he]
    congr 1
    exact RelCell.ext (RealizationCell.ext (hev.trans hσd))
  · obtain ⟨e, he, hev⟩ := hval c' 1
    rw [he] at hc'
    have hed : e = d := Finsupp.single_left_injective one_ne_zero hc'
    subst hed
    obtain ⟨g, hg⟩ := (IsRegularAction.conditionB (K := hW.nerve j) (G := G)
      ⊤).exists_smul_eq_of_image_eq hσ c'.cell.1.2 (hσd.trans hev)
    refine ⟨g, RelCell.ext (RealizationCell.ext ?_)⟩
    rw [RelCell.smul_cell_val, ← hg, Finset.map_eq_image]
    rfl

/-- **Invariant cochains descend to the orbit complex.** -/
theorem exists_descend {M : Type*} [AddCommGroup M] [Module ℤ M] {q : ℕ} (f : hW.Chain j q →ₗ[ℤ] M)
    (hf : ∀ g : G, f ∘ₗ chainRep ℤ q g = f) :
    ∃ f' : RelChain ((hW.nerve j).quotient G) (preQuotient G ⊥) ℤ q →ₗ[ℤ] M,
      f' ∘ₗ quotientChainMap (G := G) ℤ q = f := by
  choose c hc hcu using fun d => hW.exists_quotientChainMap_single (j := j) (q := q) d 1
  refine ⟨Finsupp.linearCombination ℤ fun d => f (single (c d) 1), lhom_ext fun b r => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ r, quotientChainMap (G := G) ℤ q (single b r) = single d r :=
    ⟨_, fun r => quotientChainMap_single_of_regular (G := G) ℤ bot_le b r⟩
  obtain ⟨g, hg⟩ := hcu d b (hd 1)
  rw [LinearMap.comp_apply, hd, Finsupp.linearCombination_single, ← LinearMap.map_smul, smul_single,
    smul_eq_mul, mul_one, ← hg, ← hW.chainRep_single' g]
  exact (LinearMap.congr_fun (hf g) _).symm

/-- The chain map to the orbit complex is surjective. -/
theorem surjective_quotientChainMap (q : ℕ) :
    Function.Surjective (quotientChainMap (K := hW.nerve j) (L := ⊥) (G := G) ℤ q) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single d r =>
    obtain ⟨c, hc, -⟩ := hW.exists_quotientChainMap_single d r
    exact ⟨_, hc⟩

omit [TopologicalSpace X] [LinearOrder X] [LinearOrder (orbitRel.Quotient G X)]
  [IsOrbitOrder G X] in
theorem notMem_preQuotient_bot (s : Finset (orbitRel.Quotient G X)) :
    s ∉ preQuotient G (⊥ : PreAbstractSimplicialComplex X) :=
  fun ⟨t, ht, _⟩ => notMem_bot t ht

omit [IsOrbitOrder G X] in
/-- The restriction maps commute with the maps to the orbit complexes. -/
theorem quotientChainMap_comp_res [ContinuousConstSMul G X] (h : j ≤ j') (q : ℕ) :
    quotientChainMap (G := G) ℤ q ∘ₗ hW.res h q =
      restrictChain hW.isCofinalFamily_orbitFamily hW.isNerveOf_quotient notMem_preQuotient_bot h q
        ∘ₗ quotientChainMap (G := G) ℤ q := by
  exact relChainMap_comp_eq (K := hW.nerve j') (K₁ := hW.nerve j)
    (K₂ := (hW.nerve j').quotient G) (K₃ := (hW.nerve j).quotient G) notMem_bot
    ((hW.isNerveOf_nerve j').simplicialMap (hW.isNerveOf_nerve j) (f := id) (p := id) (hW.anti h))
    (fun s hs => (notMem_bot s hs).elim) ((hW.nerve j).quotientProjSimplicialMap G)
    quotientProjSimplicialMap_mapsTo
    ((hW.nerve j').quotientProjSimplicialMap G) quotientProjSimplicialMap_mapsTo
    ((hW.isNerveOf_quotient j').simplicialMap (hW.isNerveOf_quotient j) (f := id) (p := id)
      (hW.isCofinalFamily_orbitFamily.anti h))
    (fun s hs => (notMem_preQuotient_bot s hs).elim) (fun _ => rfl) q

end IsEquivariantFamily

end TopComb.Cech
