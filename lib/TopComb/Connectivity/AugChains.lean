module

public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TopComb.Connectivity.Bridge
public import TopComb.Simplicial.VertexComponents

/-!
# Augmented ordered chains of a simplicial complex

For an abstract simplicial complex `K` on a linearly ordered type, `TopComb.augChains K` is the
augmented ordered simplicial chain complex `C̃(K)`, graded by the number of vertices of a face: in
degree `n` it is free on the faces with `n` vertices (`TopComb.AugFace K n`), and in degree `0` it
is free on the empty face, a copy of `ℤ`. The boundary of a face `s` is
`∂ s = ∑_{v ∈ s} (-1)^{#{w ∈ s | w < v}} (s \ {v})`; on faces with one vertex it is the
augmentation.

Thus `H_n(C̃(K))` is the reduced simplicial homology `H̃_{n-1}(K)`.

* `TopComb.augBoundary_eq`: in degrees `≥ 2` the boundary is TauCeti's ordered simplicial
  boundary (`TauCeti.orderedSimplicialChainComplex`), through `TopComb.augFaceEquiv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

namespace TopComb

variable {α : Type} (K : AbstractSimplicialComplex α)

/-- The faces of `K` with `n` vertices, together with the empty face when `n = 0`. -/
abbrev AugFace (n : ℕ) : Type := {s : Finset α // (s = ∅ ∨ s ∈ K) ∧ s.card = n}

variable {K}

theorem AugFace.ext {n : ℕ} {s t : AugFace K n} (h : s.1 = t.1) : s = t := Subtype.ext h

/-- The empty face, the only element of `AugFace K 0`. -/
def AugFace.empty : AugFace K 0 := ⟨∅, Or.inl rfl, rfl⟩

theorem AugFace.eq_empty (s : AugFace K 0) : s = AugFace.empty :=
  AugFace.ext (Finset.card_eq_zero.1 s.2.2)

instance : Unique (AugFace K 0) := ⟨⟨AugFace.empty⟩, AugFace.eq_empty⟩

theorem AugFace.mem {n : ℕ} (s : AugFace K (n + 1)) : s.1 ∈ K := by
  rcases s.2.1 with h | h
  · have := s.2.2
    rw [h, Finset.card_empty] at this
    omega
  · exact h

variable [LinearOrder α]

/-- Deleting a vertex from a face with `n + 1` vertices. -/
def AugFace.erase {n : ℕ} (s : AugFace K (n + 1)) (v : s.1) : AugFace K n := by
  refine ⟨s.1.erase v, ?_, by rw [Finset.card_erase_of_mem v.2, s.2.2]; rfl⟩
  by_cases h : s.1.erase v = ∅
  · exact Or.inl h
  · exact Or.inr (K.isRelLowerSet_faces.mem_of_le s.mem (Finset.erase_subset _ _)
      (Finset.nonempty_iff_ne_empty.2 h))

@[simp]
theorem AugFace.erase_val {n : ℕ} (s : AugFace K (n + 1)) (v : s.1) :
    (s.erase v).1 = s.1.erase v :=
  rfl

/-- The sign of the deletion of `v` from `s`: `-1` to the number of vertices of `s` below `v`. -/
def augSign (s : Finset α) (v : α) : ℤ := (-1) ^ (s.filter (· < v)).card

variable (K) in
/-- The boundary of a face: the alternating sum of the faces obtained by deleting one vertex. -/
def augBoundaryFace {n : ℕ} (s : AugFace K (n + 1)) : AugFace K n →₀ ℤ :=
  ∑ v : s.1, augSign s.1 v • single (s.erase v) 1

variable (K) in
/-- The augmented boundary map. -/
def augBoundary (n : ℕ) : (AugFace K (n + 1) →₀ ℤ) →ₗ[ℤ] (AugFace K n →₀ ℤ) :=
  linearCombination ℤ (augBoundaryFace K)

theorem augBoundary_single {n : ℕ} (s : AugFace K (n + 1)) :
    augBoundary K n (single s 1) = augBoundaryFace K s := by
  simp [augBoundary]

/-- The vertex in position `j` of the increasing enumeration has `j` vertices below it. -/
theorem card_filter_lt_orderEmbOfFin (s : Finset α) {k : ℕ} (h : s.card = k) (j : Fin k) :
    (s.filter (· < s.orderEmbOfFin h j)).card = j := by
  have : s.filter (· < s.orderEmbOfFin h j) =
      (Finset.univ.filter (fun i : Fin k => i < j)).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [this, Finset.card_map]
  simp only [Fin.lt_def]
  rw [Fin.card_filter_val_lt]
  omega

/-- TauCeti's vertex enumeration of a cell is the increasing enumeration of its face. -/
theorem vertexEmbedding_eq {K : AbstractSimplicialComplex α} {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell K n) :
    ⇑c.vertexEmbedding = c.1.1.orderEmbOfFin c.2 :=
  Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding

/-- Faces with `n + 1` vertices are TauCeti's `n`-cells. -/
def augFaceEquiv (n : ℕ) : AugFace K (n + 1) ≃ AbstractSimplicialComplex.RealizationCell K n where
  toFun s := ⟨⟨s.1, s.mem⟩, s.2.2⟩
  invFun c := ⟨c.1.1, Or.inr c.1.2, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The chain groups in degrees `≥ 1` are TauCeti's ordered chain groups. -/
def augChainEquiv (n : ℕ) :
    (AugFace K (n + 1) →₀ ℤ) ≃ₗ[ℤ] TauCeti.OrderedSimplicialChain K ℤ n :=
  Finsupp.domLCongr (augFaceEquiv n)

theorem augFaceEquiv_erase {n : ℕ} (s : AugFace K (n + 2)) (j : Fin (n + 2)) :
    augFaceEquiv n (s.erase ((s.1.orderIsoOfFin s.2.2) j)) =
      (augFaceEquiv (n + 1) s).face j :=
  AbstractSimplicialComplex.RealizationCell.ext (by
    rw [AbstractSimplicialComplex.RealizationCell.face_val, vertexEmbedding_eq]
    exact congrArg (s.1.erase ·) (Finset.coe_orderIsoOfFin_apply _ _ _))

/-- In degrees `≥ 2` the augmented boundary is TauCeti's ordered simplicial boundary. -/
theorem augBoundary_eq (n : ℕ) :
    (augChainEquiv (K := K) n).toLinearMap ∘ₗ augBoundary K (n + 1) =
      TauCeti.OrderedSimplicialChain.boundary ℤ n ∘ₗ
        (augChainEquiv (K := K) (n + 1)).toLinearMap := by
  refine lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearEquiv.coe_coe,
    augBoundary_single, augChainEquiv, Finsupp.domLCongr_single,
    TauCeti.OrderedSimplicialChain.boundary_single]
  rw [augBoundaryFace, map_sum]
  refine (Fintype.sum_equiv (s.1.orderIsoOfFin s.2.2).toEquiv _ _ fun j => ?_).symm
  simp only [map_zsmul, Finsupp.domLCongr_single, augSign, RelIso.coe_fn_toEquiv]
  rw [augFaceEquiv_erase, Finset.coe_orderIsoOfFin_apply, card_filter_lt_orderEmbOfFin]

/-- The boundary of a face, indexed by the increasing enumeration of its vertices. -/
theorem augBoundaryFace_eq_sum_fin {n : ℕ} (s : AugFace K (n + 1)) :
    augBoundaryFace K s = ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ (j : ℕ) • single (s.erase (s.1.orderIsoOfFin s.2.2 j)) 1 := by
  refine (Fintype.sum_equiv (s.1.orderIsoOfFin s.2.2).toEquiv _ _ fun j => ?_).symm
  simp only [augSign, RelIso.coe_fn_toEquiv]
  rw [Finset.coe_orderIsoOfFin_apply, card_filter_lt_orderEmbOfFin]

/-- `∂ ∘ ∂ = 0` from faces with two vertices to the empty face. -/
theorem augBoundary_comp_zero : augBoundary K 0 ∘ₗ augBoundary K 1 = 0 := by
  refine lhom_ext' fun s => LinearMap.ext_ring ?_
  have he : ∀ t : AugFace K 0, single t (1 : ℤ) = single AugFace.empty 1 := fun t => by
    rw [t.eq_empty]
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, augBoundary_single,
    LinearMap.zero_apply, augBoundaryFace_eq_sum_fin, map_sum, map_zsmul, he]
  simp

/-- `∂ ∘ ∂ = 0`. -/
theorem augBoundary_comp (n : ℕ) : augBoundary K n ∘ₗ augBoundary K (n + 1) = 0 := by
  cases n with
  | zero => exact augBoundary_comp_zero
  | succ m =>
    have h : (augChainEquiv (K := K) m).toLinearMap ∘ₗ
        (augBoundary K (m + 1) ∘ₗ augBoundary K (m + 2)) = 0 := by
      rw [← LinearMap.comp_assoc, augBoundary_eq, LinearMap.comp_assoc, augBoundary_eq,
        ← LinearMap.comp_assoc, TauCeti.OrderedSimplicialChain.boundary_boundary,
        LinearMap.zero_comp]
    refine LinearMap.ext fun x => ?_
    exact (augChainEquiv (K := K) m).injective (by simpa using LinearMap.congr_fun h x)

variable (K) in
/-- The augmented ordered chain complex `C̃(K)`, graded by the number of vertices. -/
abbrev augChains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (AugFace K n →₀ ℤ))
    (fun n => ModuleCat.ofHom (augBoundary K n)) fun n => by
      rw [← ModuleCat.ofHom_comp, augBoundary_comp]
      rfl

theorem augChains_d (n : ℕ) :
    (augChains K).d (n + 1) n = ModuleCat.ofHom (augBoundary K n) := by
  simp [augChains, ChainComplex.of_d]

/-- Exactness of `C̃(K)` in degree `n + 1`, on chains. -/
theorem isZero_augChains_homology_succ_iff (n : ℕ) :
    Limits.IsZero ((augChains K).homology (n + 1)) ↔
      ∀ z, augBoundary K n z = 0 → ∃ y, augBoundary K (n + 1) y = z := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, ChainComplex.of_d]
  rfl

/-- Exactness of `C̃(K)` in degree `0`, on chains. -/
theorem isZero_augChains_homology_zero_iff :
    Limits.IsZero ((augChains K).homology 0) ↔ ∀ z, ∃ y, augBoundary K 0 y = z := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g,
    ChainComplex.of_d_ne _ _ (by omega : (0 : ℕ) ≠ 0 + 1), ModuleCat.hom_zero,
    LinearMap.zero_apply, forall_const]
  rfl

/-- The face with the single vertex `v`. -/
def AugFace.vertex (v : α) : AugFace K 1 := ⟨{v}, Or.inr (K.singleton_mem v), rfl⟩

omit [LinearOrder α] in
theorem AugFace.eq_vertex (s : AugFace K 1) : ∃ v, s = AugFace.vertex v := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
  exact ⟨v, AugFace.ext hv⟩

/-- The boundary of a vertex is the empty face. -/
theorem augBoundary_vertex (v : α) (c : ℤ) :
    augBoundary K 0 (single (AugFace.vertex v) c) = single AugFace.empty c := by
  rw [← smul_single_one, map_zsmul, augBoundary_single, augBoundaryFace_eq_sum_fin,
    Fin.sum_univ_one, Subsingleton.elim (AugFace.erase _ _) AugFace.empty]
  simp

/-- The boundary of an edge. -/
theorem augBoundary_edge {v w : α} (hvw : v < w) (h : ({v, w} : Finset α) ∈ K) :
    augBoundary K 1 (single ⟨{v, w}, Or.inr h, Finset.card_pair hvw.ne⟩ 1) =
      single (AugFace.vertex w) 1 - single (AugFace.vertex v) 1 := by
  rw [augBoundary_single, augBoundaryFace_eq_sum_fin, Fin.sum_univ_two]
  have h0 : (({v, w} : Finset α).orderIsoOfFin (Finset.card_pair hvw.ne) 0 : α) = v := by
    rw [Finset.coe_orderIsoOfFin_apply]
    refine (Finset.orderEmbOfFin_zero (s := {v, w}) (Finset.card_pair hvw.ne)
      (by norm_num)).trans ?_
    exact le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨le_rfl, hvw.le⟩))
  have h1 : (({v, w} : Finset α).orderIsoOfFin (Finset.card_pair hvw.ne) 1 : α) = w := by
    rw [Finset.coe_orderIsoOfFin_apply]
    refine (Finset.orderEmbOfFin_last (s := {v, w}) (Finset.card_pair hvw.ne)
      (by norm_num)).trans ?_
    exact le_antisymm (Finset.max'_le _ _ _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hvw.le, le_rfl⟩)) (Finset.le_max' _ _ (by simp))
  have e0 : AugFace.erase (K := K) ⟨{v, w}, Or.inr h, Finset.card_pair hvw.ne⟩
      (({v, w} : Finset α).orderIsoOfFin (Finset.card_pair hvw.ne) 0) = AugFace.vertex w :=
    AugFace.ext (by rw [AugFace.erase_val, h0]; simp [AugFace.vertex, hvw.ne])
  have e1 : AugFace.erase (K := K) ⟨{v, w}, Or.inr h, Finset.card_pair hvw.ne⟩
      (({v, w} : Finset α).orderIsoOfFin (Finset.card_pair hvw.ne) 1) = AugFace.vertex v :=
    AugFace.ext (by
      rw [AugFace.erase_val, h1, Finset.erase_insert_of_ne hvw.ne, Finset.erase_singleton]
      rfl)
  rw [e0, e1]
  simp [sub_eq_add_neg]

/-- The coefficient sum of a `1`-chain is the coefficient of its boundary. -/
theorem augBoundary_zero_apply (z : AugFace K 1 →₀ ℤ) :
    augBoundary K 0 z = single AugFace.empty (augBoundary K 0 z AugFace.empty) := by
  refine Finsupp.ext fun t => ?_
  rw [Subsingleton.elim t AugFace.empty, single_eq_same]

/-- In a nonempty complex, `C̃(K)` is exact in degree `0`. -/
theorem isZero_augChains_homology_zero [Nonempty α] :
    Limits.IsZero ((augChains K).homology 0) := by
  rw [isZero_augChains_homology_zero_iff]
  intro z
  obtain ⟨v⟩ := ‹Nonempty α›
  refine ⟨single (AugFace.vertex v) (z AugFace.empty), ?_⟩
  rw [augBoundary_vertex]
  refine Finsupp.ext fun t => ?_
  rw [Subsingleton.elim t AugFace.empty, single_eq_same]

/-- If the realization is path-connected, `C̃(K)` is exact in degree `1`: the difference of two
vertices is the boundary of an edge path. -/
theorem isZero_augChains_homology_one [Nonempty α] [PathConnectedSpace K.Realization] :
    Limits.IsZero ((augChains K).homology 1) := by
  classical
  rw [isZero_augChains_homology_succ_iff]
  set B := LinearMap.range (augBoundary K 1)
  obtain ⟨v₀⟩ := ‹Nonempty α›
  -- vertices in the same edge component differ by a boundary
  have hedge : ∀ v w : α, Relation.EqvGen (fun v w : α => ({v, w} : Finset α) ∈ K) v w →
      single (AugFace.vertex (K := K) w) (1 : ℤ) - single (AugFace.vertex v) 1 ∈ B := by
    intro v w hvw
    induction hvw with
    | rel v w h =>
      rcases lt_trichotomy v w with hlt | rfl | hlt
      · exact ⟨_, augBoundary_edge hlt h⟩
      · simp
      · rw [Finset.pair_comm] at h
        rw [← neg_sub]
        exact B.neg_mem ⟨_, augBoundary_edge hlt h⟩
    | refl => simp
    | symm v w _ ih => rw [← neg_sub]; exact B.neg_mem ih
    | trans u v w _ _ ih₁ ih₂ =>
      have := B.add_mem ih₂ ih₁
      rwa [sub_add_sub_cancel] at this
  have hvert : ∀ v : α, single (AugFace.vertex (K := K) v) (1 : ℤ) -
      single (AugFace.vertex v₀) 1 ∈ B := by
    intro v
    apply hedge
    have hj : Joined (K.vertex v₀) (K.vertex v) := PathConnectedSpace.joined _ _
    have hc := VertexComponents.component_of_joined K hj
    rw [VertexComponents.component_on_star K (VertexComponents.vertex_mem_star K v₀),
      VertexComponents.component_on_star K (VertexComponents.vertex_mem_star K v)] at hc
    exact Quot.eqvGen_exact hc
  -- every chain differs from a multiple of `v₀` by a boundary
  have hall : ∀ z : AugFace K 1 →₀ ℤ,
      z - augBoundary K 0 z AugFace.empty • single (AugFace.vertex v₀) 1 ∈ B := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have := B.add_mem hf hg
      convert this using 1
      simp only [map_add, Finsupp.add_apply, add_smul]
      abel
    | single t c =>
      obtain ⟨v, rfl⟩ := AugFace.eq_vertex t
      rw [augBoundary_vertex, single_eq_same, ← smul_single_one (AugFace.vertex v) c,
        ← smul_sub]
      exact B.smul_mem c (hvert v)
  intro z hz
  have := hall z
  rw [hz, Finsupp.zero_apply, zero_smul, sub_zero] at this
  exact this

theorem augChains_X (n : ℕ) : (augChains K).X n = ModuleCat.of ℤ (AugFace K n →₀ ℤ) :=
  rfl

theorem augChains_d' (n : ℕ) :
    (augChains K).d (n + 1) n = eqToHom (augChains_X (n + 1)) ≫
      ModuleCat.ofHom (augBoundary K n) ≫ eqToHom (augChains_X n).symm := by
  rw [augChains_d]
  rfl

/-- The chain groups of `C̃(K)` in degrees `≥ 1` are those of TauCeti's ordered chain complex. -/
def augChainsXIso (k : ℕ) :
    (augChains K).X (k + 1) ≅ (TauCeti.orderedSimplicialChainComplex K ℤ).X k :=
  eqToIso (augChains_X (k + 1)) ≪≫ (augChainEquiv (K := K) k).toModuleIso ≪≫
    eqToIso (TauCeti.orderedSimplicialChainComplex_X ℤ k).symm

theorem augChainsXIso_comm (k : ℕ) :
    (augChainsXIso (K := K) (k + 1)).hom ≫ (TauCeti.orderedSimplicialChainComplex K ℤ).d (k + 1) k =
      (augChains K).d (k + 2) (k + 1) ≫ (augChainsXIso k).hom := by
  rw [TauCeti.orderedSimplicialChainComplex_d, augChains_d']
  simp only [augChainsXIso, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_hom, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_comp, augBoundary_eq]

/-- The augmented chain complex agrees with TauCeti's ordered chain complex in degrees `≥ 1`, at
the level of homology in degrees `≥ 2`. -/
def augChainsHomologyIsoOrdered (n : ℕ) :
    (augChains K).homology (n + 2) ≅ (TauCeti.orderedSimplicialChainComplex K ℤ).homology (n + 1) :=
  (augChains K).homologyIsoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk
      (S₁ := (augChains K).sc' (n + 3) (n + 2) (n + 1))
      (S₂ := (TauCeti.orderedSimplicialChainComplex K ℤ).sc' (n + 2) (n + 1) n)
      (augChainsXIso (n + 2)) (augChainsXIso (n + 1)) (augChainsXIso n)
      (augChainsXIso_comm (n + 1)) (augChainsXIso_comm n)) ≪≫
    ((TauCeti.orderedSimplicialChainComplex K ℤ).homologyIsoSc' (n + 2) (n + 1) n
      (by simp) (by simp)).symm

/-- The homology of `C̃(K)` in degree `n + 2` is the integral singular homology of `|K|` in degree
`n + 1`. -/
def augChainsHomologyIso (n : ℕ) : (augChains K).homology (n + 2) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of K.Realization) :=
  augChainsHomologyIsoOrdered n ≪≫ TauCeti.orderedSimplicialHomologyIsoSingularHomology K ℤ (n + 1)

/-- If `|K|` is `IsConnBelow a`, the homology of `C̃(K)` vanishes in degrees `≤ a`. -/
theorem isZero_augChains_homology {a : ℕ} (h : TopologicalSpace.IsConnBelow a K.Realization)
    {i : ℕ} (hi : i ≤ a) : Limits.IsZero ((augChains K).homology i) := by
  have hne : Nonempty α := by
    obtain ⟨x⟩ := ((TopologicalSpace.isConnBelow_zero _).1 (h.mono (Nat.zero_le a)))
    obtain ⟨v, -⟩ := Stars.covered K x
    exact ⟨v⟩
  match i, hi with
  | 0, _ => exact isZero_augChains_homology_zero
  | 1, hi =>
    have : PathConnectedSpace K.Realization :=
      ((TopologicalSpace.isConnBelow_one_iff _).1 (h.mono hi)).2
    exact isZero_augChains_homology_one
  | n + 2, hi =>
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    exact (IsConnBelow.isZero_homology h (by omega) (by omega)).of_iso (augChainsHomologyIso n)

end TopComb
