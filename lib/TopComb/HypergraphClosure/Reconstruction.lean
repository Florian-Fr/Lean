module

public import TopComb.HypergraphClosure.WeightedNerve

/-!
# Reconstruction from the weighted nerve

Lemma 38 and Proposition 37 of arXiv:2409.18310v2. Summation over principal
upper sets is injective by descending induction. Applying it to the sizes
of the fibers of the edge-incidence pattern determines each size, including
multiplicities of vertices that belong to exactly the same edges.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace TopComb.HypergraphClosure

section Inversion

variable {P V W : Type} [PartialOrder P] [Finite P] [Finite V] [Finite W]

/-- Summation over supersets in the inclusion order, or over predecessors
in the reverse order of Lemma 38. -/
def upperSum (f : P → ℝ) (x : P) : ℝ :=
  ∑ y ∈ (Set.Ici x).toFinite.toFinset, f y

theorem upperSum_injective : Function.Injective (upperSum (P := P)) := by
  intro f g h
  funext x
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    let U := (Set.Ici x).toFinite.toFinset
    have hx : x ∈ U := by simp [U]
    have he : ∑ y ∈ U.erase x, f y = ∑ y ∈ U.erase x, g y := by
      refine Finset.sum_congr rfl fun y hy => ih y ?_
      obtain ⟨hne,hle⟩ := Finset.mem_erase.mp hy
      exact lt_of_le_of_ne ((Set.Ici x).toFinite.mem_toFinset.mp hle) hne.symm
    have h' : ∑ y ∈ U, f y = ∑ y ∈ U, g y := congrFun h x
    rw [← U.add_sum_erase f hx, ← U.add_sum_erase g hx, he] at h'
    exact add_right_cancel h'

/-- Multiplicity of a particular value. -/
def multiplicity (f : V → P) (x : P) : ℝ :=
  Nat.card {v : V // f v = x}

theorem upperSum_multiplicity (f : V → P) (x : P) :
    upperSum (multiplicity f) x = Nat.card {v : V // x ≤ f v} := by
  let : Fintype V := Fintype.ofFinite _
  unfold upperSum multiplicity
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ _ f]
  simp

/-- Equal sizes of all principal upper preimages give a bijection preserving
the values of the two functions. -/
theorem exists_equiv_of_upper_counts (f : V → P) (g : W → P)
    (h : ∀ x, Nat.card {v : V // x ≤ f v} = Nat.card {w : W // x ≤ g w}) :
    ∃ e : V ≃ W, ∀ v, g (e v) = f v := by
  have he : multiplicity f = multiplicity g := by
    apply upperSum_injective
    funext x
    rw [upperSum_multiplicity, upperSum_multiplicity, h]
  have hc (x : P) : Nat.card {v // f v = x} = Nat.card {w // g w = x} :=
    Nat.cast_injective (R := ℝ) (congrFun he x)
  let e := fun x => Classical.choice (Finite.card_eq.mp (hc x))
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

end Inversion

namespace MHyp

variable (H : MHyp)

/-- Every vertex belongs to some edge. -/
def Covered : Prop := ∀ v : H.V, ∃ e, v ∈ H.inc e

/-- The family of edge labels incident with a vertex. -/
def pattern (v : H.V) : Finset H.E :=
  {e | v ∈ H.inc e}.toFinite.toFinset

theorem mem_pattern (v : H.V) (e : H.E) : e ∈ H.pattern v ↔ v ∈ H.inc e :=
  Set.Finite.mem_toFinset _

theorem pattern_nonempty (h : H.Covered) (v : H.V) : (H.pattern v).Nonempty := by
  obtain ⟨e,he⟩ := h v
  exact ⟨e,(H.mem_pattern v e).mpr he⟩

theorem pattern_mem (h : H.Covered) (v : H.V) : H.pattern v ∈ H.nerve.faces :=
  ⟨H.pattern_nonempty h v,v,Set.mem_iInter₂.mpr (fun e he => (H.mem_pattern v e).mp he)⟩

theorem mass_eq_count (σ : Finset H.E) :
    H.mass σ = Nat.card {v // σ ⊆ H.pattern v} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun v => by
    simp only [Finset.subset_iff, mem_pattern]

/-- Inversion on any family of label sets containing all vertex patterns. -/
theorem unique_inverse (C : Set (Finset H.E)) (h : ∀ v, H.pattern v ∈ C) :
    ∃! f : C → ℝ, ∀ σ : C, (H.mass σ.val : ℝ) = upperSum f σ := by
  let p : H.V → C := fun v => ⟨H.pattern v,h v⟩
  have he (σ : C) : (H.mass σ.val : ℝ) = upperSum (multiplicity p) σ := by
    rw [mass_eq_count, upperSum_multiplicity]
    rfl
  exact ⟨multiplicity p,he,fun g hg =>
    upperSum_injective (funext fun σ => (hg σ).symm.trans (he σ))⟩

/-- **Lemma 38.** The weights on the nerve determine a unique real-valued
function summing to the weight over each family of cofaces. -/
theorem nerve_inversion (h : H.Covered) :
    ∃! f : {σ : Finset H.E // σ ∈ H.nerve.faces} → ℝ,
      ∀ σ, (H.mass σ.val : ℝ) = upperSum f σ :=
  H.unique_inverse _ (H.pattern_mem h)

/-- The same inversion with the isolated weight-zero vertices included. -/
theorem weighted_inversion (h : H.Covered) :
    ∃! f : {σ : Finset H.E // σ ∈ H.weightedNerve} → ℝ,
      ∀ σ, (H.mass σ.val : ℝ) = upperSum f σ :=
  H.unique_inverse _ (fun v => (H.mem_weightedNerve _).mpr (.inl (H.pattern_mem h v)))

variable {H K : MHyp}

/-- The incidence-preserving bijections provided by a weighted nerve isomorphism.
Grouping vertices by nonempty patterns uses the same inversion as Lemma 38,
with zero weights on nonfaces. -/
theorem WeightedIso.exists_vertex_equiv (i : H.WeightedIso K) (h : H.Covered) (k : K.Covered) :
    ∃ u : H.V ≃ K.V, ∀ v e, v ∈ H.inc e ↔ u v ∈ K.inc (i.labels e) := by
  let P := {σ : Finset H.E // σ.Nonempty}
  let f : H.V → P := fun v => ⟨H.pattern v,H.pattern_nonempty h v⟩
  let g : K.V → P := fun v => ⟨(K.pattern v).map i.labels.symm.toEmbedding,
    Finset.map_nonempty.mpr (K.pattern_nonempty k v)⟩
  have hg (σ : P) (w : K.V) :
      σ.val.map i.labels.toEmbedding ⊆ K.pattern w ↔ σ ≤ g w := by
    change _ ↔ σ.val ⊆ (K.pattern w).map i.labels.symm.toEmbedding
    constructor
    · intro he e hem
      rw [Finset.mem_map_equiv]
      exact he (Finset.mem_map.mpr ⟨e,hem,rfl⟩)
    · intro he e hem
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hem
      exact Finset.mem_map_equiv.mp (he ha)
  have hc (σ : P) : Nat.card {v // σ ≤ f v} = Nat.card {w // σ ≤ g w} := by
    change Nat.card {v // σ.val ⊆ H.pattern v} = _
    rw [← mass_eq_count, i.mass_eq _ σ.property, mass_eq_count]
    exact Nat.card_congr (Equiv.subtypeEquivRight (hg σ))
  obtain ⟨u,hu⟩ := exists_equiv_of_upper_counts f g hc
  refine ⟨u,fun v e => ?_⟩
  have eq : (K.pattern (u v)).map i.labels.symm.toEmbedding = H.pattern v :=
    congrArg Subtype.val (hu v)
  rw [← mem_pattern, ← mem_pattern, ← eq, Finset.mem_map_equiv]
  rfl

/-- An incidence-preserving pair of bijections is an isomorphism in MHyp. -/
def isoOfIncidence (u : H.V ≃ K.V) (e : H.E ≃ K.E)
    (h : ∀ v a, v ∈ H.inc a ↔ u v ∈ K.inc (e a)) : H ≅ K where
  hom := (show H.Arrow K from ⟨u,e,fun a => by
    ext w
    rw [u.image_eq_preimage_symm, Set.mem_preimage, h, u.apply_symm_apply]⟩)
  inv := (show K.Arrow H from ⟨u.symm,e.symm,fun a => by
    ext v
    simp [u.symm.image_eq_preimage_symm,h]⟩)
  hom_inv_id := by
    change (MHyp.Arrow.mk (u.symm ∘ u) (e.symm ∘ e) _ : H.Arrow H) = ⟨id,id,_⟩
    simp [Function.comp_def]
    exact ⟨rfl,rfl⟩
  inv_hom_id := by
    change (MHyp.Arrow.mk (u ∘ u.symm) (e ∘ e.symm) _ : K.Arrow K) = ⟨id,id,_⟩
    simp [Function.comp_def]
    exact ⟨rfl,rfl⟩

/-- **Proposition 37.** Without isolated vertices the weighted nerve determines
the multihypergraph up to isomorphism. -/
theorem WeightedIso.reconstruct (i : H.WeightedIso K) (h : H.Covered) (k : K.Covered) :
    Nonempty (H ≅ K) := by
  obtain ⟨u,hu⟩ := i.exists_vertex_equiv h k
  exact ⟨isoOfIncidence u i.labels hu⟩

end MHyp
end TopComb.HypergraphClosure
