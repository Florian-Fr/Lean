module

public import TopComb.GraphConfiguration.Abrams
public import TopComb.GraphConfiguration.OrbitSpace

/-!
# Unordered points on a graph

The symmetric group acts on the configurations of `n` ordered points on a graph, on the discretized
configuration space and on the poset of patterns. The translates of the star of a pattern are
disjoint. Hence Abrams's theorem and the finite model pass to the orbit spaces, the spaces of `n`
unordered points.

## Main results

* `TopComb.Multigraph.exists_homotopyEquiv_unordered`: **Abrams's theorem for unordered points.**
* `TopComb.Multigraph.nonempty_homotopyEquiv_unordered_orderComplex`: the space of `n` unordered
  points on a finite graph is homotopy equivalent to the order complex of the poset of orbits of
  patterns.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

namespace Pattern

/-- The symmetric group acts on the patterns by renaming the points. -/
instance : MulAction (Equiv.Perm (Fin n)) (Γ.Pattern n) where
  smul σ p :=
    { place := fun i => p.place (σ.symm i)
      lt := fun i j => p.lt (σ.symm i) (σ.symm j)
      exists_edge := fun _ _ h => p.exists_edge _ _ h
      irrefl := fun _ => p.irrefl _
      trans := fun _ _ _ => p.trans _ _ _
      total := fun _ _ e hi hj hij => p.total _ _ e hi hj (σ.symm.injective.ne hij)
      first := fun _ _ e hi hj hij => p.first _ _ e hi hj (σ.symm.injective.ne hij)
      last := fun _ _ e hi hj hij => p.last _ _ e hi hj (σ.symm.injective.ne hij)
      occ_inj := fun _ _ v hi hj => σ.symm.injective (p.occ_inj _ _ v hi hj) }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem place_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) (i : Fin n) :
    (σ • p).place i = p.place (σ.symm i) := rfl

theorem lt_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) (i j : Fin n) :
    (σ • p).lt i j ↔ p.lt (σ.symm i) (σ.symm j) := Iff.rfl

theorem smul_le_smul (σ : Equiv.Perm (Fin n)) (p q : Γ.Pattern n) (h : p ≤ q) : σ • p ≤ σ • q :=
  ⟨fun _ => h.1 _, fun _ _ => h.2 _ _⟩

/-- The stars are permuted by the symmetric group. -/
theorem comp_mem_star {l : E → ℕ} (σ : Equiv.Perm (Fin n)) {p : Γ.Pattern n}
    {x : Fin n → Γ.Realization} (hx : x ∈ p.star l) : x ∘ σ.symm ∈ (σ • p).star l :=
  ⟨fun _ => hx.1 _, fun _ v hv _ hj => hx.2.1 _ v hv _ (σ.symm.injective.ne hj),
    fun _ _ e he h => hx.2.2 _ _ e he h⟩

/-- A permutation that preserves a strict order moves no element to a larger one. -/
theorem not_rel_apply {R : Fin n → Fin n → Prop} (hR : ∀ i, ¬R i i)
    (ht : ∀ i j k, R i j → R j k → R i k) {τ : Equiv.Perm (Fin n)}
    (h : ∀ i j, R i j → R (τ i) (τ j)) (i : Fin n) : ¬R i (τ i) := fun hi => by
  have h1 : ∀ m : ℕ, R ((τ ^ m) i) ((τ ^ (m + 1)) i) := fun m => by
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      have := h _ _ ih
      rwa [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ'] at this
  have h2 : ∀ m : ℕ, R i ((τ ^ (m + 1)) i) := fun m => by
    induction m with
    | zero => simpa using hi
    | succ m ih => exact ht _ _ _ ih (h1 _)
  obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite τ)
  have h3 := h2 (m - 1)
  rw [Nat.sub_add_cancel hm, hm'] at h3
  exact hR i h3

/-- **The translates of a star are disjoint.** -/
theorem eq_one_of_mem_star {l : E → ℕ} {p : Γ.Pattern n} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → Γ.Realization} (hx : x ∈ p.star l) (hx' : x ∘ σ.symm ∈ p.star l) : σ = 1 := by
  have h1 : ∀ i v, p.place i = .rest v → σ.symm i = i := fun i v hv => by
    by_contra hi
    have hocc : (p.place i).occ Γ = some v := by rw [hv]; rfl
    have h2 := hx.2.1 i v hocc _ hi
    have h3 := hx'.2.1 i v hocc (σ i) fun h => hi (by rw [Equiv.symm_apply_eq, h])
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h3
    exact lt_asymm h2 h3
  have h2 : ∀ i e, (p.place i).edge? = some e → (p.place (σ.symm i)).edge? = some e := by
    intro i e he
    have h3 := mem_openEdge_of_mem_region he (hx'.1 i)
    rcases p.rest_or_edge (σ.symm i) with ⟨v, hv⟩ | ⟨e', he'⟩
    · rwa [σ.symm.injective (h1 _ v hv)]
    · rw [he', openEdge_disjoint (mem_openEdge_of_mem_region he' (hx.1 _)) h3]
  have h3 : ∀ i j, p.lt i j → p.lt (σ.symm i) (σ.symm j) := by
    intro i j hij
    obtain ⟨e, hi, hj⟩ := p.exists_edge i j hij
    have h4 := hx'.2.2 i j e hi hij
    refine (p.total _ _ e (h2 i e hi) (h2 j e hj)
      (σ.symm.injective.ne (p.ne_of_lt hij))).resolve_right fun h5 => ?_
    exact lt_asymm h4 (hx.2.2 _ _ e (h2 j e hj) h5)
  have h4 : ∀ i, σ.symm i = i := by
    intro i
    rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
    · exact h1 i v hv
    · by_contra hi
      rcases p.total _ _ e he (h2 i e he) (Ne.symm hi) with h5 | h5
      · exact not_rel_apply p.irrefl p.trans h3 i h5
      · exact not_rel_apply (R := fun i j => p.lt j i) p.irrefl
          (fun i j k h h' => p.trans _ _ _ h' h) (fun i j => h3 j i) i h5
  exact Equiv.ext fun i => ((Equiv.symm_apply_eq σ).1 (h4 i)).symm

end Pattern

/-! ### The orbit spaces -/

/-- The symmetric group acts on the discretized configuration space. -/
instance (l : E → ℕ) : MulAction (Equiv.Perm (Fin n)) (Γ.discretizedConfiguration l n) where
  smul σ x := ⟨σ • x.1, (smul_mem_discretizedConfiguration_iff σ).2 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance (l : E → ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (Γ.discretizedConfiguration l n) :=
  ⟨fun σ => ((continuous_const_smul σ).comp continuous_subtype_val).subtype_mk _⟩

/-- **The poset of the orbits of patterns.** -/
instance : PartialOrder (orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n)) :=
  StratifyingPoset.orbitPartialOrder Pattern.smul_le_smul

variable [Finite V] [Finite E]

instance : TopologicalSpace.MetrizableSpace (OrderedConfiguration Γ.Realization n) :=
  (Topology.IsEmbedding.subtypeVal (p := (Function.Injective : (Fin n → Γ.Realization) →
    Prop))).metrizableSpace

omit [Finite V] [Finite E] in
theorem Pattern.edgeCount_lt_of_lt (p : Γ.Pattern n) {l : E → ℕ} (hl : ∀ e, n < l e) (e : E) :
    p.edgeCount e < l e :=
  ((ncard_le_ncard (subset_univ _)).trans (by simp [ncard_univ])).trans_lt (hl e)

/-- If all edges are long, the stars in the configuration space are contractible. -/
theorem Pattern.contractibleSpace_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (hl' : ∀ e, n < l e)
    (p : Γ.Pattern n) :
    ContractibleSpace (OrderedConfiguration.point ⁻¹' p.star l :
      Set (OrderedConfiguration Γ.Realization n)) := by
  have h := contractibleSpace_sparse_inter_star hl (p.edgeCount_lt_of_lt hl')
  let g : (OrderedConfiguration.point ⁻¹' p.star l :
      Set (OrderedConfiguration Γ.Realization n)) ≃ₜ ↥(Γ.sparse l n ∩ p.star l) :=
    { toFun := fun x => ⟨x.1.point, (sparse_eq_of_lt hl').ge x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_configuration_val n).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact g.contractibleSpace

/-- **Abrams's theorem for unordered points.** Let every edge `e` of a finite graph be divided into
`l e ≥ n + 1` parts. Then the inclusion of the discretized configuration space of `n` unordered
points into the space of `n` unordered points on the graph is a homotopy equivalence. -/
theorem exists_homotopyEquiv_unordered (Γ : Multigraph V E) {n : ℕ} {l : E → ℕ}
    (hl : ∀ e, n < l e) :
    ∃ e : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.discretizedConfiguration l n) ≃ₕ
        orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n),
      e.toFun = StratifyingPoset.orbitSpaceContinuousMap
        ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ => rfl := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let f : Γ.discretizedConfiguration l 0 ≃ₜ OrderedConfiguration Γ.Realization 0 :=
      (Homeomorph.setCongr (eq_univ_of_forall fun x i => i.elim0)).trans (Homeomorph.Set.univ _)
    refine ⟨Homeomorph.toHomotopyEquiv
      { toFun := StratifyingPoset.orbitSpaceContinuousMap (G := Equiv.Perm (Fin 0))
          ⟨f, f.continuous⟩ fun _ _ => rfl
        invFun := StratifyingPoset.orbitSpaceContinuousMap (G := Equiv.Perm (Fin 0))
          ⟨f.symm, f.symm.continuous⟩ fun _ _ => rfl
        left_inv := fun x => ?_
        right_inv := fun x => ?_
        continuous_toFun := ContinuousMap.continuous _
        continuous_invFun := ContinuousMap.continuous _ }, rfl⟩
    all_goals
      induction x using Quotient.inductionOn with
      | h x => rfl
  have hl2 : ∀ e, 2 ≤ l e := fun e => (Nat.succ_le_succ hn).trans (hl e)
  have := (Topology.IsEmbedding.subtypeVal
    (p := (· ∈ Γ.discretizedConfiguration l n))).metrizableSpace
  refine StratifyingPoset.exists_homotopyEquiv_orbitSpace (P := Γ.Pattern n)
    (U := fun p => OrderedConfiguration.point ⁻¹' p.star l) Pattern.smul_le_smul
    (fun p => (Pattern.isOpen_star hl2 p).preimage (continuous_configuration_val n))
    (fun p q h x hx => Pattern.star_anti l h hx)
    (fun p q x hp hq => Pattern.exists_le_le_mem_star hl2 hp hq)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Pattern.exists_mem_star hl2 x.2))
    (fun σ p x hx => Pattern.comp_mem_star σ hx)
    (fun σ p x hx hx' => Pattern.eq_one_of_mem_star hx hx') _ (fun _ _ => rfl) fun p => ?_
  have h1 := p.contractibleSpace_star hl2 hl
  have h2 := Pattern.contractibleSpace_discretized_inter_star hl2 (p.edgeCount_lt_of_lt hl)
  have hc : Continuous fun x : ↥(Γ.discretized l n ∩ p.star l) =>
      (⟨x.1, Pattern.injective_of_mem_star x.2.2⟩ : OrderedConfiguration Γ.Realization n) :=
    continuous_subtype_val.subtype_mk _
  let g : ((⟨Subtype.val, continuous_subtype_val⟩ : C(Γ.discretizedConfiguration l n, _)) ⁻¹'
      (OrderedConfiguration.point ⁻¹' p.star l)) ≃ₜ ↥(Γ.discretized l n ∩ p.star l) :=
    { toFun := fun x => ⟨x.1.1.point, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨⟨x.1, Pattern.injective_of_mem_star x.2.2⟩, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_configuration_val n).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (hc.subtype_mk _).subtype_mk _ }
  have h3 := g.contractibleSpace
  exact isHomotopyEquivOn_of_contractibleSpace _ fun _ hx => hx

/-- **A finite model for the space of unordered points on a graph.** For every finite graph and
every `n`, the space of `n` unordered points on the graph is homotopy equivalent to the order
complex of the finite poset of orbits of patterns. -/
theorem nonempty_homotopyEquiv_unordered_orderComplex (Γ : Multigraph V E) (n : ℕ) :
    Nonempty (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n) ≃ₕ
      (orderComplex (orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n))).Realization) := by
  let l : E → ℕ := fun _ => n + 2
  have hl : ∀ e, 2 ≤ l e := fun _ => Nat.le_add_left _ _
  exact StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex (P := Γ.Pattern n)
    (U := fun p => OrderedConfiguration.point ⁻¹' p.star l) Pattern.smul_le_smul
    (fun p => (Pattern.isOpen_star hl p).preimage (continuous_configuration_val n))
    (fun p q h x hx => Pattern.star_anti l h hx)
    (fun p q x hp hq => Pattern.exists_le_le_mem_star hl hp hq)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Pattern.exists_mem_star hl x.2))
    (fun σ p x hx => Pattern.comp_mem_star σ hx)
    (fun σ p x hx hx' => Pattern.eq_one_of_mem_star hx hx') fun p =>
      p.contractibleSpace_star hl fun _ => Nat.lt_add_of_pos_right zero_lt_two

end TopComb.Multigraph
