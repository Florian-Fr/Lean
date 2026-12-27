module

public import TopComb.Trisp.GeneralizedSpace
public import TopComb.Dimension.SpernerInvariance
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The number of vertices of simplicial cell complexes homeomorphic to a manifold

A simplicial cell complex (`TopComb.GeneralizedComplex`) whose space is locally the image of `ℝⁿ`
under an injective continuous map has a simplex with at least `n + 1` vertices
(`GeneralizedComplex.exists_lt_card_vert`). The proof is by invariance of dimension: otherwise
there is a simplex `σ` with the largest number `m ≤ n` of vertices; its open simplex is open in the
space, so an open subset of `ℝⁿ` has an injective continuous map into `ℝ^(m-1)`.

In particular, a simplicial cell complex homeomorphic to the `n`-dimensional torus has at least
`n + 1` vertices (`GeneralizedComplex.card_vertices_of_homeomorph_torus`).

A *crystallization* of a space `X` is a simplicial cell complex homeomorphic to `X` with the least
possible number of vertices (`IsCrystallization`), as in arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open Finset Module Convexity Set

universe u

namespace TopComb

namespace GeneralizedComplex

variable {V : Type u} {K : GeneralizedComplex V}

/-- The vertices of a cell with positive coordinates at a point of its simplex. -/
def positiveVertices (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) : Finset V :=
  t.weights.support.map (Function.Embedding.subtype _)

theorem mem_positiveVertices {σ : K.Cell} {t : StdSimplex ℝ (K.vert σ)} {v : V} :
    v ∈ positiveVertices σ t ↔ ∃ h : v ∈ K.vert σ, t.weights ⟨v, h⟩ ≠ 0 := by
  simp [positiveVertices]

theorem positiveVertices_subset (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) :
    positiveVertices σ t ⊆ K.vert σ := fun _ hv => (mem_positiveVertices.1 hv).1

theorem positiveVertices_nonempty (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) :
    (positiveVertices σ t).Nonempty := by
  refine Finset.Nonempty.map (Finsupp.support_nonempty_iff.2 fun h => ?_)
  have := t.total
  rw [h, Finsupp.sum_zero_index] at this
  exact zero_ne_one this

/-- The face of `σ` that contains the point `t` in its relative interior. -/
def carrierFace (x : K.PreSpace) : K.Cell :=
  (K.existsUnique_face x.1 _ (positiveVertices_nonempty x.1 x.2)
    (positiveVertices_subset x.1 x.2)).choose

theorem carrierFace_spec (x : K.PreSpace) :
    carrierFace x ≤ x.1 ∧ K.vert (carrierFace x) = positiveVertices x.1 x.2 :=
  (K.existsUnique_face x.1 _ (positiveVertices_nonempty x.1 x.2)
    (positiveVertices_subset x.1 x.2)).choose_spec.1

/-- The cell that contains a point of the space in its relative interior. -/
def carrierCell : K.Space → K.Cell :=
  Quot.lift carrierFace (by
    classical
    rintro _ _ ⟨σ, τ, h, t⟩
    obtain ⟨h₁, h₂⟩ := carrierFace_spec (K := K) ⟨σ, t⟩
    obtain ⟨h₃, h₄⟩ := carrierFace_spec (K := K) ⟨τ, t.map (Set.inclusion (K.vert_mono h))⟩
    refine eq_of_vert_eq (h₁.trans h) h₃ ?_
    rw [h₂, h₄]
    have hw : (t.map (Set.inclusion (K.vert_mono h))).weights
        = Finsupp.mapDomain (Set.inclusion (K.vert_mono h)) t.weights := rfl
    simp only [positiveVertices, hw]
    rw [Finsupp.mapDomain_support_of_injective (Set.inclusion_injective (K.vert_mono h)),
      map_eq_image, map_eq_image, Finset.image_image]
    rfl)

theorem carrierCell_cellPoint_spec (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) :
    carrierCell (cellPoint σ t) ≤ σ ∧
      K.vert (carrierCell (cellPoint σ t)) = positiveVertices σ t := carrierFace_spec ⟨σ, t⟩

/-- The point lies in the relative interior of `σ` if and only if all coordinates are nonzero. -/
theorem carrierCell_cellPoint_eq_iff (σ : K.Cell) (t : StdSimplex ℝ (K.vert σ)) :
    carrierCell (cellPoint σ t) = σ ↔ ∀ v, t.weights v ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := carrierCell_cellPoint_spec σ t
  constructor
  · intro h v
    rw [h] at h₂
    exact (mem_positiveVertices.1 (h₂ ▸ v.2)).2
  · intro h
    refine eq_of_vert_eq h₁ le_rfl (h₂.trans (Subset.antisymm (positiveVertices_subset σ t) ?_))
    exact fun v hv => mem_positiveVertices.2 ⟨hv, h ⟨v, hv⟩⟩

/-- A cell with the largest number of vertices is the only one that contains its relative
interior. -/
theorem eq_of_carrierCell_eq {σ τ : K.Cell} (hσ : #(K.vert τ) ≤ #(K.vert σ))
    {t : StdSimplex ℝ (K.vert τ)} (h : carrierCell (cellPoint τ t) = σ) : τ = σ := by
  have h₁ := (carrierCell_cellPoint_spec τ t).1
  rw [h] at h₁
  exact (eq_of_vert_eq h₁ le_rfl (Finset.eq_of_subset_of_card_le (K.vert_mono h₁) hσ)).symm

/-- The open simplex of a cell with the largest number of vertices is open. -/
theorem isOpen_carrierCell_eq {σ : K.Cell} (hσ : ∀ τ, #(K.vert τ) ≤ #(K.vert σ)) :
    IsOpen {x : K.Space | carrierCell x = σ} := by
  refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun τ => ?_)
  change IsOpen {t : StdSimplex ℝ (K.vert τ) | carrierCell (cellPoint τ t) = σ}
  by_cases h : τ = σ
  · subst h
    simp only [carrierCell_cellPoint_eq_iff, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      isOpen_ne_fun (StdSimplex.continuous_weights_apply ℝ v) continuous_const
  · convert isOpen_empty using 1
    exact Set.eq_empty_of_forall_notMem fun t ht => h (eq_of_carrierCell_eq (hσ τ) ht)

/-- **The dimension of a simplicial cell complex**: let `q : E → |K|` be continuous, surjective and
locally injective, where `E` is a real normed space of dimension `n`, and let `|K|` be a Hausdorff
space. Then `K` has a simplex with more than `n` vertices. -/
theorem exists_lt_card_vert {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space K.Space] {q : E → K.Space} (hq : Continuous q)
    (hsurj : Function.Surjective q) (hinj : ∀ x, ∃ U ∈ nhds x, InjOn q U) :
    ∃ σ : K.Cell, finrank ℝ E < #(K.vert σ) := by
  classical
  by_contra! hle
  -- a cell with the largest number of vertices
  obtain ⟨σ, hσ⟩ : ∃ σ : K.Cell, ∀ τ, #(K.vert τ) ≤ #(K.vert σ) := by
    have hne : (Set.range fun σ : K.Cell => #(K.vert σ)).Nonempty :=
      ⟨_, carrierCell (q 0), rfl⟩
    have hbdd : BddAbove (Set.range fun σ : K.Cell => #(K.vert σ)) :=
      ⟨finrank ℝ E, by rintro _ ⟨σ, rfl⟩; exact hle σ⟩
    obtain ⟨σ, hσ⟩ := Nat.sSup_mem hne hbdd
    exact ⟨σ, fun τ => (le_csSup hbdd ⟨τ, rfl⟩).trans_eq hσ.symm⟩
  obtain ⟨v₀, hv₀⟩ := K.vert_nonempty σ
  -- an interior point of the simplex
  obtain ⟨x, hx⟩ : ∃ x, carrierCell (q x) = σ := by
    let t : StdSimplex ℝ (K.vert σ) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ => (#(K.vert σ) : ℝ)⁻¹
        nonneg := fun _ => by simp
        total := by
          have : (#(K.vert σ) : ℝ) ≠ 0 := by
            exact_mod_cast (Finset.card_pos.2 ⟨v₀, hv₀⟩).ne'
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simp [this] }
    obtain ⟨x, hx⟩ := hsurj (cellPoint σ t)
    refine ⟨x, hx ▸ (carrierCell_cellPoint_eq_iff σ t).2 fun v => ?_⟩
    have : (#(K.vert σ) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨v₀, hv₀⟩).ne'
    simpa [t] using this
  obtain ⟨U, hU, hUinj⟩ := hinj x
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
  let O : Set E := W ∩ q ⁻¹' {y | carrierCell y = σ}
  have hO : IsOpen O := hWo.inter ((isOpen_carrierCell_eq hσ).preimage hq)
  -- coordinates on the open simplex
  have hemb : Topology.IsEmbedding (cellPoint σ) :=
    ((continuous_cellPoint σ).isClosedEmbedding (injective_cellPoint σ)).isEmbedding
  have hrange : ∀ y ∈ O, q y ∈ Set.range (cellPoint σ) := by
    rintro y ⟨-, hy⟩
    obtain ⟨⟨τ, t⟩, ht⟩ := Quot.exists_rep (q y)
    change cellPoint τ t = q y at ht
    change carrierCell (q y) = σ at hy
    rw [← ht] at hy
    obtain rfl := eq_of_carrierCell_eq (hσ τ) hy
    exact ⟨t, ht⟩
  let e := hemb.toHomeomorph
  let f : O → StdSimplex ℝ (K.vert σ) := fun y => e.symm ⟨q y, hrange y y.2⟩
  have hf : Continuous f := e.symm.continuous.comp ((hq.comp continuous_subtype_val).subtype_mk _)
  have hfq : ∀ y : O, cellPoint σ (f y) = q y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨q y, hrange y y.2⟩)
  let I := {v : K.vert σ // v ≠ ⟨v₀, hv₀⟩}
  let c : StdSimplex ℝ (K.vert σ) → I → ℝ := fun t v => t.weights v.1
  have hc : Continuous c := continuous_pi fun v => StdSimplex.continuous_weights_apply ℝ v.1
  have hcinj : Function.Injective c := by
    intro t t' h
    have hother : ∀ v, v ≠ (⟨v₀, hv₀⟩ : K.vert σ) → t.weights v = t'.weights v := fun v hv =>
      congrFun h ⟨v, hv⟩
    have ht := t.total
    have ht' := t'.total
    rw [Finsupp.sum_fintype _ _ fun _ => rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v₀, hv₀⟩ : K.vert σ))] at ht ht'
    rw [Finset.sum_congr rfl fun v hv => hother v (Finset.ne_of_mem_erase hv)] at ht
    refine StdSimplex.ext (Finsupp.ext fun v => ?_)
    by_cases hv : v = ⟨v₀, hv₀⟩
    · subst hv
      linarith
    · exact hother v hv
  let g : E → I → ℝ := fun y => if hy : y ∈ O then c (f ⟨y, hy⟩) else 0
  have hg : ∀ y : O, g y = c (f y) := fun y => dite_eq_left y.2
  have hdim := SpernerInvariance.finrank_le_of_injOn hO ⟨x, hxW, hx⟩ (f := g) (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hc.comp hf).congr fun y => (hg y).symm) (by
      intro y hy z hz hyz
      have h₁ : f ⟨y, hy⟩ = f ⟨z, hz⟩ := hcinj (by rw [← hg ⟨y, hy⟩, ← hg ⟨z, hz⟩]; exact hyz)
      refine hUinj (hWU hy.1) (hWU hz.1) ?_
      rw [← hfq ⟨y, hy⟩, ← hfq ⟨z, hz⟩, h₁])
  have hcard : Fintype.card I = #(K.vert σ) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
  rw [finrank_fintype_fun_eq_card, hcard] at hdim
  have := Finset.card_pos.2 ⟨v₀, hv₀⟩
  have := hle σ
  omega

/-- **A simplicial cell complex homeomorphic to the `n`-dimensional torus has a simplex with at
least `n + 1` vertices**; in particular it has at least `n + 1` vertices. -/
theorem exists_lt_card_vert_of_homeomorph_torus {n : ℕ} (e : K.Space ≃ₜ UnitAddTorus (Fin n)) :
    ∃ σ : K.Cell, n < #(K.vert σ) := by
  have : T2Space K.Space := e.symm.t2Space
  let p : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun x i => (x i : UnitAddCircle)
  have hp : Continuous p := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have h := exists_lt_card_vert (K := K) (q := e.symm ∘ p) (e.symm.continuous.comp hp)
    (e.symm.surjective.comp fun y => by
      choose x hx using fun i => QuotientAddGroup.mk_surjective (y i)
      exact ⟨x, funext hx⟩) fun x => by
      refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), fun y hy z hz hyz => ?_⟩
      have h : p y = p z := e.symm.injective hyz
      ext i
      have hmem : ∀ w ∈ Metric.ball x (1 / 2), w i ∈ Set.Ico (x i - 1 / 2) (x i - 1 / 2 + 1) := by
        intro w hw
        have h₁ : |w i - x i| < 1 / 2 := (dist_le_pi_dist w x i).trans_lt hw
        rw [abs_lt] at h₁
        constructor <;> linarith [h₁.1, h₁.2]
      have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem y hy) (hmem z hz)).1 (congrFun h i)
  rwa [finrank_fin_fun] at h

/-- A simplicial cell complex homeomorphic to the `n`-dimensional torus has at least `n + 1`
vertices. -/
theorem card_vertices_of_homeomorph_torus {n : ℕ} (e : K.Space ≃ₜ UnitAddTorus (Fin n)) :
    (n + 1 : ℕ) ≤ ENat.card V := by
  obtain ⟨σ, hσ⟩ := exists_lt_card_vert_of_homeomorph_torus e
  calc ((n + 1 : ℕ) : ℕ∞) ≤ (#(K.vert σ) : ℕ) := by exact_mod_cast hσ
    _ = ENat.card (K.vert σ) := by simp
    _ ≤ ENat.card V := ENat.card_le_card_of_injective Subtype.val_injective

end GeneralizedComplex

/-- **A crystallization** of a space `X`: a simplicial cell complex homeomorphic to `X` that has the
least number of vertices among the simplicial cell complexes homeomorphic to `X`. -/
def IsCrystallization {V : Type u} (K : GeneralizedComplex V) (X : Type*) [TopologicalSpace X] :
    Prop :=
  Nonempty (K.Space ≃ₜ X) ∧ ∀ {W : Type u} (L : GeneralizedComplex W),
    Nonempty (L.Space ≃ₜ X) → ENat.card V ≤ ENat.card W

end TopComb
