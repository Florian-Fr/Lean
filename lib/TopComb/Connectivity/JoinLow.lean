module

public import TopComb.Connectivity.GlueComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Path-connectedness and simple connectivity of joins

For abstract simplicial complexes `K` on `α` and `L` on `β`, write `J = K ∗ L` for their join on
`α ⊕ β` and `K ∗ R` for the join of `K` with a precomplex `R ≤ L`, a precomplex of `J`.

* `TopComb.isConnBelow_one_join`: if `K` and `L` are nonempty, `|K ∗ L|` is path-connected.
* `TopComb.isConnBelow_one_poly_join`: if `|K|` is path-connected, so is the polyhedron of
  `K ∗ R` in `|J|`, for every precomplex `R` (also `R = ⊥`, whose join with `K` is `K`).
* `TopComb.isConnBelow_two_poly_join`: if `|K|` is path-connected and `L` is finite, the
  polyhedron of `K ∗ R` is simply connected for every nonempty `R ≤ L`. The proof removes a
  maximal face `σ` of `R` and glues `K ∗ (R \ σ)` with the cone `K ∗ σ̄` along the
  path-connected `K ∗ ∂σ` (`TopComb.isConnBelow_poly_sup` at `m = 1`).
* `TopComb.isConnBelow_two_join`: `|K ∗ L|` is simply connected if one factor is path-connected,
  the other is nonempty, and both are finite.

Points are joined to vertices by straight segments in closed simplices
(`TopComb.joinedIn_poly_of_subset`).
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex
open scoped unitInterval

namespace TopComb

section Segment

variable {ι : Type*} (M : AbstractSimplicialComplex ι)

/-- Two points whose supports lie in a face `τ` of a precomplex `P` are joined by the straight
segment in the closed simplex of `τ`, inside the polyhedron of `P`. -/
theorem joinedIn_poly_of_subset {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ M.toPreAbstractSimplicialComplex) {τ : Finset ι} (hτ : τ ∈ P)
    {x y : M.Realization} (hx : x.1.support ⊆ τ) (hy : y.1.support ⊆ τ) :
    JoinedIn (poly M P) x y := by
  classical
  have hxS := mem_standardSimplex_iff.mpr ⟨Realization.nonneg M x, Realization.sum_eq_one M x, hx⟩
  have hyS := mem_standardSimplex_iff.mpr ⟨Realization.nonneg M y, Realization.sum_eq_one M y, hy⟩
  rw [← Finset.coe_image] at hxS hyS
  let bx : StandardSimplex τ := ⟨x.1, hxS⟩
  let by_ : StandardSimplex τ := ⟨y.1, hyS⟩
  have hcont : Continuous (fun t : I ↦ StandardSimplex.lineMap bx by_ t) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun v ↦ ?_
    have heq : (fun t : I ↦ (StandardSimplex.lineMap bx by_ t : ι →₀ ℝ) v) =
        fun t : I ↦ (1 - (t : ℝ)) * x.1 v + (t : ℝ) * y.1 v := by
      ext t; simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module, bx, by_]
    change Continuous (fun t : I ↦ (StandardSimplex.lineMap bx by_ t : ι →₀ ℝ) v)
    rw [heq]; fun_prop
  exact ⟨⟨⟨fun t ↦ faceInclusion M ⟨τ, hP hτ⟩ (StandardSimplex.lineMap bx by_ t),
    (continuous_faceInclusion M ⟨τ, hP hτ⟩).comp hcont⟩,
    Subtype.ext (by simp [bx]), Subtype.ext (by simp [by_])⟩,
    fun t => support_faceInclusion_mem hP hτ _⟩

/-- A point is joined to each vertex of a face of `P` containing its support. -/
theorem joinedIn_vertex {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ M.toPreAbstractSimplicialComplex) {τ : Finset ι} (hτ : τ ∈ P)
    {x : M.Realization} (hx : x.1.support ⊆ τ) {v : ι} (hv : v ∈ τ) :
    JoinedIn (poly M P) x (M.vertex v) :=
  joinedIn_poly_of_subset M hP hτ hx (by simpa using hv)

end Segment

variable {α β : Type} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- The precomplex `K ∗ R` lies in the join `K ∗ L` when `R ≤ L`. -/
theorem join_le_join {R : PreAbstractSimplicialComplex β}
    (hR : R ≤ L.toPreAbstractSimplicialComplex) :
    K.toPreAbstractSimplicialComplex.join R ≤ (K.join L).toPreAbstractSimplicialComplex := by
  rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.join_mono le_rfl hR

/-- If `K` and `L` are nonempty, the realization of their join is path-connected. -/
theorem isConnBelow_one_join [Nonempty α] [Nonempty β] :
    IsConnBelow 1 (K.join L).Realization := by
  classical
  set J := K.join L
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hJ : J.toPreAbstractSimplicialComplex ≤ J.toPreAbstractSimplicialComplex := le_rfl
  have hedge : ∀ (a : α) (b : β), ({Sum.inl a, Sum.inr b} : Finset (α ⊕ β)) ∈ J := by
    intro a b
    have := AbstractSimplicialComplex.disjSum_mem_join (K.singleton_mem a) (L.singleton_mem b)
    convert this using 1
    ext (x | x) <;> simp
  -- every vertex is joined to `inr b₀`
  have hvert : ∀ v : α ⊕ β, JoinedIn (poly J J.toPreAbstractSimplicialComplex) (J.vertex v)
      (J.vertex (Sum.inr b₀)) := by
    have hl : ∀ a : α, JoinedIn (poly J J.toPreAbstractSimplicialComplex)
        (J.vertex (Sum.inl a)) (J.vertex (Sum.inr b₀)) := fun a =>
      joinedIn_vertex J hJ (hedge a b₀) (by simp) (by simp)
    rintro (a | b)
    · exact hl a
    · exact (joinedIn_vertex J hJ (hedge a₀ b) (by simp) (by simp)).trans (hl a₀)
  have hpc : IsPathConnected (poly J J.toPreAbstractSimplicialComplex) := by
    refine ⟨J.vertex (Sum.inr b₀), support_mem J _, fun {y} hy => ?_⟩
    obtain ⟨v, hv⟩ := (J.isRelLowerSet_faces (support_mem J y)).1
    exact (hvert v).symm.trans (joinedIn_vertex J hJ hy subset_rfl hv).symm
  rw [poly_self, ← pathConnectedSpace_iff_univ] at hpc
  exact (isConnBelow_one_iff _).2 ⟨⟨J.vertex (Sum.inr b₀)⟩, hpc⟩

/-- If `|K|` is path-connected, so is the polyhedron of `K ∗ R` in `|K ∗ L|`, for every precomplex
`R ≤ L`. -/
theorem isConnBelow_one_poly_join {R : PreAbstractSimplicialComplex β}
    (hR : R ≤ L.toPreAbstractSimplicialComplex) (hK : IsConnBelow 1 K.Realization) :
    IsConnBelow 1 (poly (K.join L) (K.toPreAbstractSimplicialComplex.join R)) := by
  classical
  set J := K.join L
  set P := K.toPreAbstractSimplicialComplex.join R
  have hPJ : P ≤ J.toPreAbstractSimplicialComplex := join_le_join hR
  obtain ⟨⟨x₀⟩, hpc⟩ := (isConnBelow_one_iff _).1 hK
  obtain ⟨a₀, -⟩ := (K.isRelLowerSet_faces (support_mem K x₀)).1
  -- the inclusion `|K| → |K ∗ L|`
  have hmap : K.toPreAbstractSimplicialComplex.map (Function.Embedding.inl : α ↪ α ⊕ β) ≤ P := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 ht
    rw [show s.image ⇑(Function.Embedding.inl : α ↪ α ⊕ β) = s.map Function.Embedding.inl from
      (Finset.map_eq_image _ _).symm]
    exact PreAbstractSimplicialComplex.map_inl_mem_join hs
  let e := K.toPreAbstractSimplicialComplex.relabelingHomeomorph
    (Function.Embedding.inl : α ↪ α ⊕ β) le_rfl (hmap.trans hPJ)
  let φ : K.Realization → J.Realization := fun x => (e ⟨x, support_mem K x⟩).1
  have hφ : Continuous φ :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_id.subtype_mk _))
  have hφP : ∀ x, φ x ∈ poly J P := fun x => hmap (e ⟨x, support_mem K x⟩).2
  have hφv : ∀ a, φ (K.vertex a) = J.vertex (Sum.inl a) := fun a => Subtype.ext (by
    simp [φ, e, PreAbstractSimplicialComplex.relabelingHomeomorph_val])
  -- vertices of `K` are joined in `K ∗ R`
  have hKv : ∀ a, JoinedIn (poly J P) (J.vertex (Sum.inl a)) (J.vertex (Sum.inl a₀)) := by
    intro a
    have h := (joinedIn_univ.2 (PathConnectedSpace.joined (K.vertex a) (K.vertex a₀))).map
      hφ.continuousOn
    rw [hφv, hφv] at h
    exact h.mono (by rintro _ ⟨x, -, rfl⟩; exact hφP x)
  have hP : IsPathConnected (poly J P) := by
    refine ⟨J.vertex (Sum.inl a₀), hφv a₀ ▸ hφP _, fun {y} hy => ?_⟩
    by_cases hl : y.1.support.toLeft.Nonempty
    · obtain ⟨a, ha⟩ := hl
      exact (hKv a).symm.trans
        (joinedIn_vertex J hPJ hy subset_rfl (Finset.mem_toLeft.1 ha)).symm
    · have hτ : insert (Sum.inl a₀) y.1.support ∈ P := by
        have hy' := PreAbstractSimplicialComplex.mem_join_iff.1 hy
        rw [PreAbstractSimplicialComplex.mem_join_iff, Finset.toLeft_insert_inl,
          Finset.toRight_insert_inl, Finset.not_nonempty_iff_eq_empty.1 hl]
        exact ⟨Finset.insert_nonempty _ _, Or.inr (K.singleton_mem a₀), hy'.2.2⟩
      exact (joinedIn_vertex J hPJ hτ (Finset.subset_insert _ _)
        (Finset.mem_insert_self _ _)).symm
  exact (isConnBelow_one_iff _).2 ⟨hP.nonempty.to_subtype,
    isPathConnected_iff_pathConnectedSpace.1 hP⟩

/-- The closed simplex on a finite set, as a precomplex: its nonempty subsets. -/
def closedSimplex {γ : Type*} (s : Finset γ) : PreAbstractSimplicialComplex γ where
  faces := {t | t.Nonempty ∧ t ⊆ s}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hut hu => ⟨hu, hut.trans ht.2⟩⟩

/-- A precomplex with a maximal face removed. -/
def eraseMaximal {γ : Type*} (R : PreAbstractSimplicialComplex γ) {s : Finset γ}
    (hs : Maximal (· ∈ R.faces) s) : PreAbstractSimplicialComplex γ where
  faces := R.faces \ {s}
  isRelLowerSet_faces := by
    rintro t ⟨ht, hts⟩
    refine ⟨(R.isRelLowerSet_faces ht).1, fun u hut hu => ⟨(R.isRelLowerSet_faces ht).2 hut hu, ?_⟩⟩
    rintro rfl
    exact hts (le_antisymm (hs.2 ht hut) hut)

/-- Join distributes over unions in the second factor. -/
theorem join_sup {γ δ : Type*} (P : PreAbstractSimplicialComplex γ)
    (A B : PreAbstractSimplicialComplex δ) : P.join (A ⊔ B) = P.join A ⊔ P.join B := by
  refine SetLike.ext fun t => ?_
  change t ∈ P.join (A ⊔ B) ↔ t ∈ P.join A ∨ t ∈ P.join B
  simp only [PreAbstractSimplicialComplex.mem_join_iff]
  change _ ∧ _ ∧ (_ ∨ (_ ∨ _)) ↔ _
  tauto

/-- Join distributes over intersections in the second factor. -/
theorem join_inf {γ δ : Type*} (P : PreAbstractSimplicialComplex γ)
    (A B : PreAbstractSimplicialComplex δ) : P.join (A ⊓ B) = P.join A ⊓ P.join B := by
  refine SetLike.ext fun t => ?_
  change t ∈ P.join (A ⊓ B) ↔ t ∈ P.join A ∧ t ∈ P.join B
  simp only [PreAbstractSimplicialComplex.mem_join_iff]
  change _ ∧ _ ∧ (_ ∨ (_ ∧ _)) ↔ _
  tauto

/-- **Simple connectivity of joins.** If `|K|` is path-connected and `L` is finite, the polyhedron
of `K ∗ R` is simply connected for every nonempty precomplex `R ≤ L`. -/
theorem isConnBelow_two_poly_join [Finite β] (hK : IsConnBelow 1 K.Realization)
    {R : PreAbstractSimplicialComplex β} (hR : R ≤ L.toPreAbstractSimplicialComplex)
    (hne : R ≠ ⊥) :
    IsConnBelow 2 (poly (K.join L) (K.toPreAbstractSimplicialComplex.join R)) := by
  classical
  set J := K.join L
  suffices ∀ n, ∀ R : PreAbstractSimplicialComplex β, R.faces.ncard = n →
      R ≤ L.toPreAbstractSimplicialComplex → R ≠ ⊥ →
      IsConnBelow 2 (poly J (K.toPreAbstractSimplicialComplex.join R)) from
    this _ R rfl hR hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn hR hne
  have hfin : R.faces.Finite := Set.toFinite _
  have hRne : R.faces.Nonempty := by
    by_contra h
    exact hne (SetLike.ext fun t => by
      change t ∈ R.faces ↔ False
      simp [Set.not_nonempty_iff_eq_empty.1 h])
  obtain ⟨s, hs⟩ := hfin.exists_maximal hRne
  obtain ⟨b, hb⟩ := (R.isRelLowerSet_faces hs.1).1
  have hsL : s ∈ L := hR hs.1
  have hCL : closedSimplex s ≤ L.toPreAbstractSimplicialComplex := fun t ht =>
    L.isRelLowerSet_faces.mem_of_le hsL ht.2 ht.1
  have hRsup : R = eraseMaximal R hs ⊔ closedSimplex s := by
    refine SetLike.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · by_cases hts : t = s
      · subst hts
        exact Or.inr ⟨(R.isRelLowerSet_faces ht).1, subset_rfl⟩
      · exact Or.inl ⟨ht, hts⟩
    · rcases ht with ht | ht
      · exact ht.1
      · exact R.isRelLowerSet_faces.mem_of_le hs.1 ht.2 ht.1
  -- the cone `K ∗ σ̄`, with apex a vertex of `σ`
  have hC : IsConnBelow 2 (poly J (K.toPreAbstractSimplicialComplex.join (closedSimplex s))) := by
    refine isConnBelow_poly_of_isCone J (join_le_join hCL) (v := Sum.inr b) ⟨?_, fun t ht => ?_⟩ 2
    · rw [PreAbstractSimplicialComplex.mem_join_iff]
      refine ⟨Finset.singleton_nonempty _, Or.inl (by ext x; simp), Or.inr ?_⟩
      refine ⟨⟨b, by simp⟩, fun x hx => ?_⟩
      simp only [Finset.mem_toRight, Finset.mem_singleton, Sum.inr.injEq] at hx
      exact hx ▸ hb
    · obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 ht
      rw [PreAbstractSimplicialComplex.mem_join_iff, Finset.toLeft_insert_inr,
        Finset.toRight_insert_inr]
      refine ⟨Finset.insert_nonempty _ _, hl, Or.inr ⟨Finset.insert_nonempty _ _, ?_⟩⟩
      refine Finset.insert_subset hb ?_
      rcases hr with hr | hr
      · rw [hr]; exact Finset.empty_subset _
      · exact hr.2
  by_cases hR' : eraseMaximal R hs = ⊥
  · rw [hRsup, hR', bot_sup_eq]
    exact hC
  · have hlt : (eraseMaximal R hs).faces.ncard < n :=
      hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hs.1 hfin
    have h' := ih _ hlt (eraseMaximal R hs) rfl (fun t ht => hR ht.1) hR'
    have hI := isConnBelow_one_poly_join (K := K) (L := L)
      ((inf_le_right : eraseMaximal R hs ⊓ closedSimplex s ≤ _).trans hCL) hK
    rw [join_inf] at hI
    rw [hRsup, join_sup]
    exact isConnBelow_poly_sup J h' hC hI

/-- If `|K|` is path-connected, `L` is nonempty and finite, then `|K ∗ L|` is simply connected. -/
theorem isConnBelow_two_join_of_left [Finite β] [Nonempty β] (hK : IsConnBelow 1 K.Realization) :
    IsConnBelow 2 (K.join L).Realization := by
  rw [← isConnBelow_poly_self_iff, AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
  refine isConnBelow_two_poly_join hK le_rfl fun h => ?_
  obtain ⟨b⟩ := ‹Nonempty β›
  have : ({b} : Finset β) ∈ (⊥ : PreAbstractSimplicialComplex β) :=
    h ▸ L.singleton_mem b
  exact this

variable (K L) in
/-- The realizations of `K ∗ L` and `L ∗ K` are homeomorphic. -/
def joinCommHomeomorph : (K.join L).Realization ≃ₜ (L.join K).Realization := by
  classical
  have hmap : (K.join L).toPreAbstractSimplicialComplex.map (Equiv.sumComm α β).toEmbedding =
      (L.join K).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.map_join_swap
  exact ((K.join L).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Equiv.sumComm α β).toEmbedding hmap rfl le_rfl).trans
    ((Homeomorph.setCongr (poly_self (L.join K))).trans (Homeomorph.Set.univ _))

/-- If `|L|` is path-connected, `K` is nonempty and finite, then `|K ∗ L|` is simply connected. -/
theorem isConnBelow_two_join_of_right [Finite α] [Nonempty α] (hL : IsConnBelow 1 L.Realization) :
    IsConnBelow 2 (K.join L).Realization :=
  (IsConnBelow.homeomorph_iff (joinCommHomeomorph K L) 2).2 (isConnBelow_two_join_of_left hL)

end TopComb
