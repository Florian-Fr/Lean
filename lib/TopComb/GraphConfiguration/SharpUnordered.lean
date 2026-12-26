module

public import TopComb.GraphConfiguration.Sharp
public import TopComb.GraphConfiguration.Unordered

/-!
# Abrams's theorem for unordered points with the bounds `n - 1` and `n + 1`

Let the edge `e` of a finite graph be divided into `l e ≥ 2` parts, where `l e ≥ n - 1` for all
edges and `l e ≥ n + 1` for the loops. Then the inclusion of the discretized configuration
space of `n` unordered points into the space of `n` unordered points is a homotopy equivalence. The
deformation of `TopComb.GraphConfiguration.Sharp` commutes with the symmetric group, and hence
induces a deformation of the orbit spaces.

## Main results

* `TopComb.exists_homotopyEquiv_orbitSpace_of_homotopy`: an equivariant homotopy equivalence induces
  a homotopy equivalence of the orbit spaces.
* `TopComb.Multigraph.deform_comp`: the deformation commutes with the symmetric group.
* `TopComb.Multigraph.exists_homotopyEquiv_unordered_of_le`: **Abrams's theorem for unordered
  points**.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
* P. Prue, T. Scrimshaw, *Abrams's stable equivalence for graph braid groups*, arXiv:0909.5511.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.InverseBundle MulAction
open scoped ContinuousMap

namespace TopComb

/-! ### Equivariant homotopies and orbit spaces -/

section Orbit

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- An equivariant homotopy induces a homotopy of the orbit space. -/
def orbitSpaceHomotopy (K : C(unitInterval × X, X))
    (hK : ∀ (g : G) t x, K (t, g • x) = g • K (t, x)) :
    C(unitInterval × orbitRel.Quotient G X, orbitRel.Quotient G X) where
  toFun p := Quotient.map (fun x => K (p.1, x)) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨g, (hK g p.1 y).symm⟩) p.2
  continuous_toFun := by
    have h : IsOpenQuotientMap (Prod.map id (Quotient.mk (orbitRel G X)) :
        unitInterval × X → unitInterval × orbitRel.Quotient G X) :=
      IsOpenQuotientMap.id.prodMap ⟨Quotient.mk_surjective, continuous_quotient_mk',
        isOpenMap_quotient_mk'_mul⟩
    exact h.isQuotientMap.continuous_iff.2 (continuous_quotient_mk'.comp K.continuous)

/-- **Equivariant homotopy equivalences.** Let `f : X → Y` and `r : Y → X` be equivariant maps, such
that `r ∘ f` and `f ∘ r` are homotopic to the identity by equivariant homotopies. Then `f` induces a
homotopy equivalence of the orbit spaces. -/
theorem exists_homotopyEquiv_orbitSpace_of_homotopy (f : C(X, Y)) (r : C(Y, X))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (hr : ∀ (g : G) y, r (g • y) = g • r y)
    (K : C(unitInterval × X, X)) (hK : ∀ (g : G) t x, K (t, g • x) = g • K (t, x))
    (hK0 : ∀ x, K (0, x) = x) (hK1 : ∀ x, K (1, x) = r (f x))
    (L : C(unitInterval × Y, Y)) (hL : ∀ (g : G) t y, L (t, g • y) = g • L (t, y))
    (hL0 : ∀ y, L (0, y) = y) (hL1 : ∀ y, L (1, y) = f (r y)) :
    ∃ e : orbitRel.Quotient G X ≃ₕ orbitRel.Quotient G Y,
      e.toFun = StratifyingPoset.orbitSpaceContinuousMap f hf := by
  refine ⟨⟨StratifyingPoset.orbitSpaceContinuousMap f hf,
    StratifyingPoset.orbitSpaceContinuousMap r hr, ?_, ?_⟩, rfl⟩
  · refine ContinuousMap.Homotopic.symm ⟨⟨orbitSpaceHomotopy K hK, fun a => ?_, fun a => ?_⟩⟩
    all_goals
      induction a using Quotient.inductionOn with
      | h x =>
        first
          | exact congrArg (Quotient.mk (orbitRel G X)) (hK0 x)
          | exact congrArg (Quotient.mk (orbitRel G X)) (hK1 x)
  · refine ContinuousMap.Homotopic.symm ⟨⟨orbitSpaceHomotopy L hL, fun a => ?_, fun a => ?_⟩⟩
    all_goals
      induction a using Quotient.inductionOn with
      | h x =>
        first
          | exact congrArg (Quotient.mk (orbitRel G Y)) (hL0 x)
          | exact congrArg (Quotient.mk (orbitRel G Y)) (hL1 x)

end Orbit

namespace Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-! ### The deformation commutes with the symmetric group -/

section Equivariance

variable {e : E} {J : Finset (Fin n)} {x : Fin n → Γ.Realization} (σ : Equiv.Perm (Fin n))

theorem mem_map_symm {i : Fin n} : i ∈ J.map σ.symm.toEmbedding ↔ σ i ∈ J := by
  rw [Finset.mem_map_equiv, Equiv.symm_symm]

theorem control_comp (hn : n ≤ J.card + 1) :
    control e (J.map σ.symm.toEmbedding) (x ∘ σ) = control e J x := by
  by_cases h : ∃ k, k ∉ J
  · obtain ⟨k, hk⟩ := h
    rw [control_eq hn hk, control_eq (by rwa [Finset.card_map]) (k := σ.symm k) (by
      rwa [mem_map_symm, Equiv.apply_symm_apply])]
    simp
  · have h' : ¬∃ k, k ∉ J.map σ.symm.toEmbedding := fun ⟨k, hk⟩ => h ⟨σ k, by rwa [← mem_map_symm]⟩
    rw [control, control, dite_eq_right h, dite_eq_right h']

theorem spread_comp (hn : n ≤ J.card + 1) (s : ℝ) :
    spread e (J.map σ.symm.toEmbedding) s (x ∘ σ) = spread e J s x ∘ σ := by
  funext i
  have h1 : ∀ hJ hJ', lowest e (J.map σ.symm.toEmbedding) hJ (x ∘ σ) = lowest e J hJ' x := by
    intro hJ hJ'
    simp [lowest, Finset.inf'_map]
  have h2 : ∀ hJ hJ', highest e (J.map σ.symm.toEmbedding) hJ (x ∘ σ) = highest e J hJ' x := by
    intro hJ hJ'
    simp [highest, Finset.sup'_map]
  by_cases hi : σ i ∈ J
  · have hi' := (mem_map_symm σ).2 hi
    rw [Function.comp_apply, spread, spread, dite_eq_left hi, dite_eq_left hi', control_comp σ hn,
      h1 _ (nonempty_index hi), h2 _ (nonempty_index hi)]
    rfl
  · rw [Function.comp_apply, spread, spread, dite_eq_right hi,
      dite_eq_right (mt (mem_map_symm σ).1 hi)]
    rfl

variable {l l' : E → ℕ}

/-- **The deformation commutes with the symmetric group.** -/
theorem deform_comp (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) (s : ℝ) :
    deform l s (x ∘ σ) = deform l s x ∘ σ := by
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    let c' : Γ.Crowd l n := ⟨c.edge, c.index.map σ.symm.toEmbedding,
      (Finset.card_map _).trans c.card_index, c.two_le, c.le_add_one, c.not_loop⟩
    have h3 : x ∘ σ ∈ onEdge c'.edge c'.index :=
      ⟨fun i hi => h2.1 _ ((mem_map_symm σ).1 hi), fun i hi => h2.2 _ (mt (mem_map_symm σ).2 hi)⟩
    rw [deform_eq_spread hx.1 h2, deform_eq_spread (hx.1.comp σ.injective) h3]
    exact spread_comp σ (c.card_index ▸ c.le_add_one) s
  · rw [deform_of_not h1, deform_of_not]
    rintro ⟨c, hc⟩
    refine h1 ⟨⟨c.edge, c.index.map σ.toEmbedding,
      (Finset.card_map _).trans c.card_index, c.two_le, c.le_add_one, c.not_loop⟩, fun i hi => ?_⟩
    rw [Finset.mem_map_equiv] at hi
    have h2 := hc _ hi
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h2

end Equivariance

/-! ### Sparse configurations as a space with an action -/

variable (Γ) in
/-- The configurations with less than `l e` points on every open edge `e`, as a subset of the
configuration space. -/
def sparseConfiguration (l : E → ℕ) (n : ℕ) : Set (OrderedConfiguration Γ.Realization n) :=
  {x | x.point ∈ Γ.sparse l n}

theorem comp_mem_sparse {l : E → ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n → Γ.Realization}
    (hx : x ∈ Γ.sparse l n) : x ∘ σ ∈ Γ.sparse l n := by
  refine ⟨hx.1.comp σ.injective, fun e => ?_⟩
  have h : {i | (x ∘ σ) i ∈ Γ.openEdge e} = σ ⁻¹' {i | x i ∈ Γ.openEdge e} := rfl
  rw [h, ncard_preimage_of_injective_subset_range σ.injective (by simp [σ.surjective.range_eq])]
  exact hx.2 e

/-- The symmetric group acts on the sparse configurations. -/
instance (l : E → ℕ) : MulAction (Equiv.Perm (Fin n)) (Γ.sparseConfiguration l n) where
  smul σ x := ⟨σ • x.1, comp_mem_sparse σ.symm x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance (l : E → ℕ) : ContinuousConstSMul (Equiv.Perm (Fin n)) (Γ.sparseConfiguration l n) :=
  ⟨fun σ => ((continuous_const_smul σ).comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of two subsets of the configuration space. -/
def inclusionMap {A B : Set (OrderedConfiguration Γ.Realization n)} (h : A ⊆ B) : C(A, B) :=
  ⟨inclusion h, continuous_inclusion h⟩

section Step

variable [Finite V] [Finite E] {l l' : E → ℕ}

/-- The motion of the sparse configurations. -/
def deformMap (h : IsStep Γ n l l') {m : E → ℕ}
    (hm : Γ.sparseConfiguration m n ⊆ Γ.sparseConfiguration l' n) :
    C(unitInterval × Γ.sparseConfiguration m n, Γ.sparseConfiguration m n) where
  toFun p := ⟨⟨deform l p.1 p.2.1.point, deform_injective h (hm p.2.2) p.1.2.1⟩,
    deform_mem h (hm p.2.2) p.1.2.1 p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuousOn_deform h).comp_continuous
      (f := fun p : unitInterval × Γ.sparseConfiguration m n => ((p.1 : ℝ), p.2.1.point))
      ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_configuration_val n).comp
        (continuous_subtype_val.comp continuous_snd))) fun p => ⟨p.1.2, hm p.2.2⟩

omit [Finite V] [Finite E] in
theorem IsStep.subset (h : IsStep Γ n l l') :
    Γ.sparseConfiguration l n ⊆ Γ.sparseConfiguration l' n := fun x hx =>
  ⟨hx.1, fun e => (hx.2 e).trans_le (by
    have := h e
    omega)⟩

omit [Finite V] [Finite E] in
theorem deform_zero (h : IsStep Γ n l l') {x : Fin n → Γ.Realization} (hx : x ∈ Γ.sparse l' n) :
    deform l 0 x = x := by
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    rw [deform_eq_spread hx.1 h2]
    exact spread_zero c.not_loop (c.card_index ▸ c.two_le) hx.1 h2
  · exact deform_of_not h1 _

omit [Finite V] in
/-- One step for the orbit spaces. -/
theorem exists_homotopyEquiv_unordered_sparse_step (h : IsStep Γ n l l') :
    ∃ e : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.sparseConfiguration l n) ≃ₕ
        orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.sparseConfiguration l' n),
      e.toFun =
        StratifyingPoset.orbitSpaceContinuousMap (inclusionMap h.subset) fun _ _ => rfl := by
  let r : C(Γ.sparseConfiguration l' n, Γ.sparseConfiguration l n) :=
    ⟨fun x => ⟨⟨deform l 1 x.1.point, deform_injective h x.2 zero_le_one⟩, deform_one_mem h x.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (continuousOn_deform h).comp_continuous
        (f := fun x : Γ.sparseConfiguration l' n => ((1 : ℝ), x.1.point))
        (continuous_const.prodMk ((continuous_configuration_val n).comp continuous_subtype_val))
        fun x => ⟨by simp, x.2⟩⟩
  refine exists_homotopyEquiv_orbitSpace_of_homotopy (inclusionMap h.subset) r (fun _ _ => rfl)
    (fun σ x => Subtype.ext (Subtype.ext (deform_comp σ.symm h x.2 1)))
    (deformMap h h.subset)
    (fun σ t x => Subtype.ext (Subtype.ext (deform_comp σ.symm h (h.subset x.2) t)))
    (fun x => Subtype.ext (Subtype.ext (deform_zero h (h.subset x.2)))) (fun _ => rfl)
    (deformMap h subset_rfl)
    (fun σ t x => Subtype.ext (Subtype.ext (deform_comp σ.symm h x.2 t)))
    (fun x => Subtype.ext (Subtype.ext (deform_zero h x.2))) fun _ => rfl

end Step

/-! ### Abrams's theorem -/

variable [Finite V] [Finite E]

omit [Finite V] [Finite E] in
theorem discretizedConfiguration_subset_sparse {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) :
    Γ.discretizedConfiguration l n ⊆ Γ.sparseConfiguration l n := fun _ hx =>
  discretized_subset_sparse hl n hx

/-- **The discretized configuration space and sparse configurations** for unordered points. -/
theorem exists_homotopyEquiv_unordered_sparse {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) :
    ∃ e : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.discretizedConfiguration l n) ≃ₕ
        orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.sparseConfiguration l n),
      e.toFun = StratifyingPoset.orbitSpaceContinuousMap
        (inclusionMap (discretizedConfiguration_subset_sparse hl)) fun _ _ => rfl := by
  have := (Topology.IsEmbedding.subtypeVal
    (p := (· ∈ Γ.discretizedConfiguration l n))).metrizableSpace
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ Γ.sparseConfiguration l n))).metrizableSpace
  have hv : Continuous fun x : Γ.sparseConfiguration l n => x.1.point :=
    (continuous_configuration_val n).comp continuous_subtype_val
  refine StratifyingPoset.exists_homotopyEquiv_orbitSpace (P := Γ.Pattern n)
    (U := fun p => (fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹' p.star l)
    Pattern.smul_le_smul (fun p => (Pattern.isOpen_star hl p).preimage hv)
    (fun p q h x hx => Pattern.star_anti l h hx)
    (fun p q x hp hq => Pattern.exists_le_le_mem_star hl hp hq)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Pattern.exists_mem_star hl x.1.2))
    (fun σ p x hx => Pattern.comp_mem_star σ hx)
    (fun σ p x hx hx' => Pattern.eq_one_of_mem_star hx hx') _ (fun _ _ => rfl) fun p => ?_
  by_cases hp : ∀ e, p.edgeCount e < l e
  · have h1 := Pattern.contractibleSpace_sparse_inter_star hl hp
    have h2 := Pattern.contractibleSpace_discretized_inter_star hl hp
    have hc : Continuous fun x : ↥(Γ.discretized l n ∩ p.star l) =>
        (⟨x.1, Pattern.injective_of_mem_star x.2.2⟩ : OrderedConfiguration Γ.Realization n) :=
      continuous_subtype_val.subtype_mk _
    have hc' : Continuous fun x : ↥(Γ.sparse l n ∩ p.star l) =>
        (⟨x.1, Pattern.injective_of_mem_star x.2.2⟩ : OrderedConfiguration Γ.Realization n) :=
      continuous_subtype_val.subtype_mk _
    let g : (inclusionMap (discretizedConfiguration_subset_sparse (Γ := Γ) (n := n) hl) ⁻¹'
        ((fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹' p.star l)) ≃ₜ
          ↥(Γ.discretized l n ∩ p.star l) :=
      { toFun := fun x => ⟨x.1.1.point, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨⟨x.1, Pattern.injective_of_mem_star x.2.2⟩, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_configuration_val n).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := (hc.subtype_mk _).subtype_mk _ }
    let g' : ((fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹' p.star l) ≃ₜ
          ↥(Γ.sparse l n ∩ p.star l) :=
      { toFun := fun x => ⟨x.1.1.point, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨⟨x.1, Pattern.injective_of_mem_star x.2.2⟩, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (hv.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hc'.subtype_mk _).subtype_mk _ }
    have h3 := g.contractibleSpace
    have h4 := g'.contractibleSpace
    exact isHomotopyEquivOn_of_contractibleSpace _ fun _ hx => hx
  · have h1 : IsEmpty ((fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹' p.star l) :=
      ⟨fun x => hp (Pattern.edgeCount_lt hl (x := x.1.1.point) ⟨x.1.2, x.2⟩)⟩
    have h2 : IsEmpty
      (inclusionMap (discretizedConfiguration_subset_sparse (Γ := Γ) (n := n) hl) ⁻¹'
        ((fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹' p.star l)) :=
      ⟨fun x => h1.false ⟨_, x.2⟩⟩
    exact ⟨(Homeomorph.empty (X := (inclusionMap (discretizedConfiguration_subset_sparse
      (Γ := Γ) (n := n) hl) ⁻¹' ((fun x : Γ.sparseConfiguration l n => x.1.point) ⁻¹'
        p.star l) : Set _))).toHomotopyEquiv, fun x => h2.elim x⟩

/-- **Abrams's theorem for unordered points with the bounds `n - 1` and `n + 1`** (P. Prue, T.
Scrimshaw, *Abrams's stable equivalence for graph braid groups*, 2014). Let the edge `e` of a
finite graph be divided into `l e ≥ 2` parts, where `l e ≥ n - 1` for all edges and `l e ≥ n + 1`
for the loops. Then the inclusion of the discretized configuration space of `n` unordered points
into the space of `n` unordered points on the graph is a homotopy equivalence. -/
theorem exists_homotopyEquiv_unordered_of_le (Γ : Multigraph V E) {l : E → ℕ}
    (h2 : ∀ e, 2 ≤ l e) (hl : ∀ e, n - 1 ≤ l e)
    (hloop : ∀ e, Γ.ends e false = Γ.ends e true → n + 1 ≤ l e) :
    ∃ e : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.discretizedConfiguration l n) ≃ₕ
        orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n),
      e.toFun = StratifyingPoset.orbitSpaceContinuousMap
        ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ => rfl := by
  obtain ⟨hs₁, hs₂⟩ := isStep_max h2 hl hloop
  obtain ⟨e₀, h₀⟩ := exists_homotopyEquiv_unordered_sparse (Γ := Γ) (n := n) h2
  obtain ⟨e₁, h₁⟩ := exists_homotopyEquiv_unordered_sparse_step hs₁
  obtain ⟨e₂, h₂⟩ := exists_homotopyEquiv_unordered_sparse_step hs₂
  have h3 : ∀ x, x ∈ Γ.sparseConfiguration (fun e => max (l e) (n + 1)) n := fun x =>
    (sparse_eq_of_lt fun e => (Nat.lt_succ_self n).trans_le (le_max_right _ _)).ge x.2
  obtain ⟨e₃, h₃⟩ := exists_homotopyEquiv_orbitSpace_of_homotopy (G := Equiv.Perm (Fin n))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Γ.sparseConfiguration (fun e => max (l e) (n + 1)) n,
      OrderedConfiguration Γ.Realization n)) ⟨fun x => ⟨x, h3 x⟩, continuous_id.subtype_mk _⟩
    (fun _ _ => rfl) (fun _ _ => rfl) ⟨Prod.snd, continuous_snd⟩ (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ⟨Prod.snd, continuous_snd⟩ (fun _ _ _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨((e₀.trans e₁).trans e₂).trans e₃, ContinuousMap.ext fun a => ?_⟩
  change e₃.toFun (e₂.toFun (e₁.toFun (e₀.toFun a))) = _
  rw [h₀, h₁, h₂, h₃]
  induction a using Quotient.inductionOn with
  | h x => rfl

end Multigraph

end TopComb
