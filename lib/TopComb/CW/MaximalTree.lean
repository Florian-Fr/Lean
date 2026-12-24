module

public import TopComb.CW.FiniteSubcomplex
public import TopComb.CW.ConnectivityGluing
import TopComb.Connectivity.CompactSubsets
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Maximal trees in one-dimensional CW complexes

* `TopComb.contractibleSpace_iff_forall_connGE`: a CW complex is contractible if and only if it is
  `k`-connected for all `k`.
* `TopComb.contractibleSpace_unionSubcomplex`: the union of a nonempty chain of contractible
  subcomplexes is contractible.
* `TopComb.exists_contractible_subcomplex_forall_mem`: every path-connected CW complex without cells
  of dimension at least `2` has a contractible subcomplex that contains all vertices, a maximal
  tree. The complex may have infinitely many cells.

The proof takes a maximal contractible subcomplex, by Zorn's lemma. If a vertex were missing, then
by connectedness some edge would join a vertex of the subcomplex to a vertex outside it, and the
subcomplex with this edge added would still be contractible. See A. Hatcher, *Algebraic Topology*,
Proposition 1A.1.
-/

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

namespace TopComb

/-- A contractible space is `k`-connected for every `k`. -/
theorem connGE_of_contractibleSpace {X : Type*} [TopologicalSpace X] [ContractibleSpace X] (k : ℤ) :
    ConnGE X k := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  refine ConnGE.of_homotopyEquiv e (ConnGE.mono (k := (k.toNat : ℤ)) ?_ k.self_le_toNat)
  exact connGE_natCast_iff.2 (isNConnected_iff.2 ⟨inferInstance, fun n _ x => inferInstance⟩)

/-- A space of CW type is contractible if and only if it is `k`-connected for every `k`. -/
theorem contractibleSpace_iff_forall_connGE {X : Type*} [TopologicalSpace X] [TauCeti.CWType X] :
    ContractibleSpace X ↔ ∀ k : ℤ, ConnGE X k := by
  refine ⟨fun _ k => connGE_of_contractibleSpace k, fun h => ?_⟩
  have := connGE_zero_iff.1 (h 0)
  obtain ⟨x⟩ := this.nonempty
  exact TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x fun n =>
    (connGE_natCast_iff.1 (h (n + 1 : ℕ))).subsingleton_homotopyGroup le_rfl x

/-! ### Unions of chains -/

section Union

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- A subcomplex of a CW complex has CW type. -/
theorem cwType_subcomplex (E : Subcomplex C) : TauCeti.CWType E := by
  let _ : CWComplex (E : Set X) := CWComplex.Subcomplex.instCWComplex E
  exact TauCeti.CWType.of_cwComplex (E : Set X)

/-- A compact subset of the union of a nonempty chain of subcomplexes lies in one of them. -/
theorem exists_mem_chain_of_isCompact {S : Set (Subcomplex C)} (hS : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ (unionSubcomplex S : Set X)) :
    ∃ E ∈ S, K ⊆ (E : Set X) := by
  have key : ∀ A : Set (Σ n, cell C n), A.Finite → A ⊆ subcomplexCells (unionSubcomplex S) →
      ∃ E ∈ S, A ⊆ subcomplexCells E := fun A hA => by
    induction A, hA using Set.Finite.induction_on with
    | empty => exact fun _ => hne.imp fun E hE => ⟨hE, empty_subset _⟩
    | @insert a A _ _ ih =>
      intro h
      obtain ⟨E, hE, hAE⟩ := ih ((subset_insert _ _).trans h)
      obtain ⟨F, hF, haF⟩ := h (mem_insert _ _)
      obtain hEF | hFE := hS.total hE hF
      · exact ⟨F, hF, insert_subset haF fun b hb => le_iff_I_subset.1 hEF _ (hAE hb)⟩
      · exact ⟨E, hE, insert_subset (le_iff_I_subset.1 hFE _ haF) hAE⟩
  obtain ⟨E, hE, hA⟩ := key _
    (TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK)
    fun a ⟨x, hx, hxa⟩ => ((unionSubcomplex S).mem_I_iff_of_mem_openCell hxa).2 (hKS hx)
  refine ⟨E, hE, fun x hx => ?_⟩
  obtain hD | ⟨n, j, -, hj⟩ :=
    (unionSubcomplex S).mem_iff_mem_base_or_exists_mem_openCell.1 (hKS hx)
  · exact hD.elim
  · exact (E.mem_I_iff_of_mem_openCell hj).1 (hA (a := ⟨n, j⟩) ⟨x, hx, hj⟩)

/-- **Unions of chains of contractible subcomplexes.** The union of a nonempty chain of contractible
subcomplexes of a CW complex is contractible. -/
theorem contractibleSpace_unionSubcomplex {S : Set (Subcomplex C)} (hS : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) (hc : ∀ E ∈ S, ContractibleSpace E) :
    ContractibleSpace (unionSubcomplex S) := by
  have : Nonempty (unionSubcomplex S) := by
    obtain ⟨E, hE⟩ := hne
    have := hc E hE
    obtain ⟨x⟩ : Nonempty E := inferInstance
    exact ⟨⟨x, le_unionSubcomplex hE x.2⟩⟩
  have := cwType_subcomplex (unionSubcomplex S)
  refine contractibleSpace_of_isCompact_subset_nullhomotopic fun s hs => ?_
  obtain ⟨E, hE, hsE⟩ := exists_mem_chain_of_isCompact hS hne
    (hs.image continuous_subtype_val) (image_subset_iff.2 fun x _ => x.2)
  have := hc E hE
  have e : (Subtype.val ⁻¹' (E : Set X) : Set (unionSubcomplex S)) ≃ₜ E :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      ((show (E : Set X) ⊆ unionSubcomplex S from le_unionSubcomplex hE).trans
        Subtype.range_coe.ge)
  have := e.contractibleSpace
  exact ⟨_, image_subset_iff.1 hsE, (id_nullhomotopic _).comp_right
    ⟨Subtype.val, continuous_subtype_val⟩⟩

end Union

/-! ### Adding an edge -/

section Edge

variable {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

omit [T2Space X] in
private theorem cellFrontier_zero_subset (v : cell C 0) (s : Set X) : cellFrontier 0 v ⊆ s := by
  rw [cellFrontier_zero_eq_empty]
  exact empty_subset _

omit [T2Space X] in
private theorem disjoint_openCell_one (e : cell C 1) (v : cell C 0) {x : X}
    (hx : x ∈ closedCell 0 v) : x ∉ openCell 1 e := fun hx' => by
  rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton] at hx
  have := eq_of_not_disjoint_openCell (C := C) (not_disjoint_iff.2 ⟨x, hx, hx'⟩)
  simp at this

/-- A closed edge whose two endpoints are different is contractible. -/
private theorem contractibleSpace_closedCell_one (e : cell C 1) {x y : cell C 0}
    (h : cellFrontier 1 e = closedCell 0 x ∪ closedCell 0 y) (hxy : x ≠ y) :
    ContractibleSpace (closedCell 1 e) := by
  have hinj : InjOn (map 1 e) (closedBall 0 1) := by
    intro a ha b hb hab
    have hf : ∀ c ∈ sphere (0 : Fin 1 → ℝ) 1, map 1 e c ∉ openCell 1 e := fun c hc => by
      have hc' : map 1 e c ∈ cellFrontier 1 e := ⟨c, hc, rfl⟩
      rw [h] at hc'
      exact hc'.elim (disjoint_openCell_one e x) (disjoint_openCell_one e y)
    obtain ha' | ha' := (mem_closedBall.1 ha).lt_or_eq <;>
      obtain hb' | hb' := (mem_closedBall.1 hb).lt_or_eq
    · exact (map 1 e).injOn (by rwa [source_eq]) (by rwa [source_eq]) hab
    · exact absurd (hab ▸ ⟨a, ha', rfl⟩ : map 1 e b ∈ openCell 1 e) (hf b hb')
    · exact absurd (hab ▸ ⟨b, hb', rfl⟩ : map 1 e a ∈ openCell 1 e) (hf a ha')
    · by_contra hne
      have hval : ∀ c ∈ sphere (0 : Fin 1 → ℝ) 1, c = -1 ∨ c = 1 := fun c hc => by
        have : |c 0| = 1 := by
          simpa [Pi.norm_def] using mem_sphere_zero_iff_norm.1 hc
        obtain h | h := (abs_eq zero_le_one).1 this
        · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
        · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      have hall : cellFrontier 1 e = {map 1 e a} := by
        rw [cellFrontier_one_eq, image_pair]
        obtain rfl | rfl := hval a ha' <;> obtain rfl | rfl := hval b hb'
        · exact absurd rfl hne
        · rw [← hab, pair_eq_singleton]
        · rw [← hab, pair_eq_singleton]
        · exact absurd rfl hne
      rw [hall, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at h
      have h₁ : map 0 x ![] ∈ ({map 1 e a} : Set X) := h ▸ Or.inl rfl
      have h₂ : map 0 y ![] ∈ ({map 1 e a} : Set X) := h ▸ Or.inr rfl
      exact hxy (injective_map_zero C (h₁.trans h₂.symm))
  have : ContractibleSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : Continuous ((closedBall 0 1).domRestrict (map 1 e)) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn 1 e)
  have hemb := hc.isClosedEmbedding (injOn_iff_injective.1 hinj)
  have e' := hemb.isEmbedding.toHomeomorph
  rw [range_domRestrict] at e'
  exact e'.symm.contractibleSpace

/-- **Adding an edge.** Let `T` be a contractible subcomplex, and `e` an edge with one endpoint `x`
in `T` and the other endpoint `y` not in `T`. Then `T` together with `y` and `e` is a contractible
subcomplex. -/
theorem exists_contractible_subcomplex_edge (T : Subcomplex C) [ContractibleSpace T] (e : cell C 1)
    {x y : cell C 0} (h : cellFrontier 1 e = closedCell 0 x ∪ closedCell 0 y) (hx : x ∈ T.I 0)
    (hy : y ∉ T.I 0) : ∃ T' : Subcomplex C, ContractibleSpace T' ∧ T ≤ T' ∧ y ∈ T'.I 0 := by
  have hxy : x ≠ y := fun hxy => hy (hxy ▸ hx)
  have hyT : map 0 y ![] ∉ T := fun h' => hy ((T.mem_I_iff_of_mem_openCell
    (by rw [openCell_zero_eq_singleton]; rfl)).2 h')
  have heT : e ∉ T.I 1 := fun he => hyT (T.cellFrontier_subset_of_mem he (h ▸ Or.inr
    (by rw [closedCell_zero_eq_singleton]; rfl)))
  -- the closed edge as a subcomplex
  let B₀ : Subcomplex C := attachCell (attachCell ⊥ x (cellFrontier_zero_subset _ _)) y
    (cellFrontier_zero_subset _ _)
  let B : Subcomplex C := attachCell B₀ e (by
    rw [h]
    exact union_subset_union_left _ subset_union_right)
  have hB : (B : Set X) = closedCell 1 e := by
    have : cellFrontier 1 e ⊆ closedCell 1 e := cellFrontier_subset_closedCell 1 e
    rw [h] at this
    change ((∅ ∪ closedCell 0 x) ∪ closedCell 0 y) ∪ closedCell 1 e = _
    rw [empty_union]
    exact union_eq_right.2 this
  have hBc : ContractibleSpace B := by
    have := contractibleSpace_closedCell_one e h hxy
    exact (Homeomorph.setCongr hB).contractibleSpace
  have hTB : ((T ⊓ B : Subcomplex C) : Set X) = {map 0 x ![]} := by
    rw [coe_inf, hB, ← cellFrontier_union_openCell_eq_closedCell, h, closedCell_zero_eq_singleton,
      closedCell_zero_eq_singleton]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨?_, Or.inl (Or.inl rfl)⟩)
    · rintro z ⟨hz, (hz' | hz') | hz'⟩
      · exact hz'
      · exact absurd (hz' ▸ hz) hyT
      · exact absurd ((T.mem_I_iff_of_mem_openCell hz').2 hz) heT
    · exact (T.mem_I_iff_of_mem_openCell (by rw [openCell_zero_eq_singleton]; rfl)).1 hx
  have hTBc : ContractibleSpace (T ⊓ B : Subcomplex C) := by
    exact (Homeomorph.setCongr hTB).contractibleSpace
  refine ⟨T ⊔ B, ?_, subset_union_left, Or.inr (Or.inl (Or.inr rfl))⟩
  have := cwType_subcomplex (T ⊔ B)
  exact contractibleSpace_iff_forall_connGE.2 fun k => connGE_sup (connGE_of_contractibleSpace k)
    (connGE_of_contractibleSpace k) (connGE_of_contractibleSpace (k - 1))

/-- **Maximal trees.** A path-connected CW complex without cells of dimension at least `2` has a
contractible subcomplex that contains all vertices. -/
theorem exists_contractible_subcomplex_forall_mem [PathConnectedSpace C]
    (hC : ∀ n, 2 ≤ n → IsEmpty (cell C n)) :
    ∃ T : Subcomplex C, ContractibleSpace T ∧ ∀ v : cell C 0, v ∈ T.I 0 := by
  -- a vertex
  obtain ⟨v₀⟩ : Nonempty (cell C 0) := by
    obtain ⟨x, hx⟩ : Nonempty C := inferInstance
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    obtain ⟨n, j, -⟩ := mem_iUnion₂.1 hx
    match n, j with
    | 0, j => exact ⟨j⟩
    | 1, j => exact ⟨(CWComplex.exists_cellFrontier_one_eq j).choose⟩
    | n + 2, j => exact ((hC (n + 2) (by lia)).false j).elim
  let S : Set (Subcomplex C) := {T | ContractibleSpace T}
  obtain ⟨T, -, hT⟩ := zorn_le_nonempty₀ S (fun c hc hchain E hE =>
      ⟨unionSubcomplex c, contractibleSpace_unionSubcomplex hchain ⟨E, hE⟩ hc,
        fun F hF => le_unionSubcomplex hF⟩)
    (attachCell ⊥ v₀ (cellFrontier_zero_subset _ _)) (by
      have h : ((attachCell ⊥ v₀ (cellFrontier_zero_subset _ _) : Subcomplex C) : Set X) =
          {map 0 v₀ ![]} := by
        rw [coe_attachCell, coe_bot, empty_union, closedCell_zero_eq_singleton]
      exact (Homeomorph.setCongr h).contractibleSpace)
  have hTc : ContractibleSpace T := hT.prop
  refine ⟨T, hTc, fun v => ?_⟩
  by_contra hv
  -- both endpoints of an edge lie in `T`, or none does
  have hno : ∀ (e : cell C 1) (x y : cell C 0),
      cellFrontier 1 e = closedCell 0 x ∪ closedCell 0 y → x ∈ T.I 0 → y ∈ T.I 0 := by
    intro e x y h hx
    by_contra hy
    obtain ⟨T', hT', hle, hyT'⟩ := exists_contractible_subcomplex_edge T e h hx hy
    exact hy (le_iff_I_subset.1 (hT.le_of_ge hT' hle) 0 hyT')
  have hmem : ∀ {x : cell C 0}, x ∈ T.I 0 ↔ map 0 x ![] ∈ T := fun {x} =>
    T.mem_I_iff_of_mem_openCell (by rw [openCell_zero_eq_singleton]; rfl)
  -- the union of the cells that meet `T` in their closure, and the union of the others
  let I : Π n, Set (cell C n) := fun n => {j | (closedCell n j ∩ T).Nonempty}
  have hsub : ∀ J : Π n, Set (cell C n), (∀ e ∈ J 1, ∀ x y : cell C 0,
      cellFrontier 1 e = closedCell 0 x ∪ closedCell 0 y → x ∈ J 0 ∧ y ∈ J 0) →
      ∀ n (j : J n), closedCell n (j : cell C n) ⊆
        ∅ ∪ ⋃ (n : ℕ) (j : J n), openCell (C := C) n j := by
    rintro J hJ n ⟨j, hj⟩
    rw [empty_union]
    match n, j, hj with
    | 0, j, hj =>
      rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
      exact fun x hx => mem_iUnion₂.2 ⟨0, ⟨j, hj⟩, hx⟩
    | 1, j, hj =>
      obtain ⟨x, y, h⟩ := CWComplex.exists_cellFrontier_one_eq j
      obtain ⟨hx, hy⟩ := hJ j hj x y h
      rw [← cellFrontier_union_openCell_eq_closedCell, h, closedCell_zero_eq_singleton,
        closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
      exact union_subset (union_subset (fun z hz => mem_iUnion₂.2 ⟨0, ⟨x, hx⟩, hz⟩)
        fun z hz => mem_iUnion₂.2 ⟨0, ⟨y, hy⟩, hz⟩) fun z hz => mem_iUnion₂.2 ⟨1, ⟨j, hj⟩, hz⟩
    | n + 2, j, _ => exact ((hC (n + 2) (by lia)).false j).elim
  have hI0 : ∀ {x : cell C 0}, x ∈ I 0 ↔ x ∈ T.I 0 := fun {x} => by
    rw [hmem]
    change (closedCell 0 x ∩ T).Nonempty ↔ _
    rw [closedCell_zero_eq_singleton, singleton_inter_nonempty]
    exact Iff.rfl
  have hI1 : ∀ (e : cell C 1) (x y : cell C 0),
      cellFrontier 1 e = closedCell 0 x ∪ closedCell 0 y →
      (e ∈ I 1 ↔ x ∈ T.I 0) ∧ (x ∈ T.I 0 ↔ y ∈ T.I 0) := by
    intro e x y h
    have hxy : x ∈ T.I 0 ↔ y ∈ T.I 0 := ⟨hno e x y h, hno e y x (h.trans (union_comm _ _))⟩
    refine ⟨⟨fun ⟨z, hz, hzT⟩ => ?_, fun hx => ⟨map 0 x ![], ?_, hmem.1 hx⟩⟩, hxy⟩
    · rw [← cellFrontier_union_openCell_eq_closedCell, h, closedCell_zero_eq_singleton,
        closedCell_zero_eq_singleton] at hz
      obtain (hz | hz) | hz := hz
      · exact hmem.2 (hz ▸ hzT)
      · exact hxy.2 (hmem.2 (hz ▸ hzT))
      · refine hmem.2 (T.cellFrontier_subset_of_mem ((T.mem_I_iff_of_mem_openCell hz).2 hzT) ?_)
        rw [h, closedCell_zero_eq_singleton]
        exact Or.inl rfl
    · refine cellFrontier_subset_closedCell 1 e ?_
      rw [h, closedCell_zero_eq_singleton]
      exact Or.inl rfl
  let A : Subcomplex C := Subcomplex.mk' C (∅ ∪ ⋃ (n : ℕ) (j : I n), openCell (C := C) n j) I
    (hsub I fun e he x y h => ⟨hI0.2 ((hI1 e x y h).1.1 he),
      hI0.2 ((hI1 e x y h).2.1 ((hI1 e x y h).1.1 he))⟩) rfl
  let B : Subcomplex C := Subcomplex.mk' C
    (∅ ∪ ⋃ (n : ℕ) (j : ((I n)ᶜ : Set (cell C n))), openCell (C := C) n j) (fun n => (I n)ᶜ)
    (hsub (fun n => (I n)ᶜ) fun e he x y h =>
      ⟨fun hx => he ((hI1 e x y h).1.2 (hI0.1 hx)),
        fun hy => he ((hI1 e x y h).1.2 ((hI1 e x y h).2.2 (hI0.1 hy)))⟩) rfl
  have hCc : IsPreconnected C := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hCc A B A.closed B.closed
    (fun z hz => by
      rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hz
      obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hz
      by_cases h : j ∈ I n
      · exact Or.inl ((A.mem_I_iff_of_mem_openCell hj).1 h)
      · exact Or.inr ((B.mem_I_iff_of_mem_openCell hj).1 h))
    (by
      obtain ⟨t⟩ : Nonempty T := inferInstance
      refine ⟨t, T.subset_complex t.2, ?_⟩
      obtain hD | ⟨n, j, -, hj⟩ := T.mem_iff_mem_base_or_exists_mem_openCell.1 t.2
      · exact hD.elim
      · exact (A.mem_I_iff_of_mem_openCell hj).1
          ⟨t, openCell_subset_closedCell n j hj, t.2⟩)
    ⟨map 0 v ![], closedCell_subset_complex 0 v (by rw [closedCell_zero_eq_singleton]; rfl),
      (B.mem_I_iff_of_mem_openCell (by rw [openCell_zero_eq_singleton]; rfl)).1
        fun h => hv (hI0.1 h)⟩
  obtain hD | ⟨n, j, hjA, hj⟩ := A.mem_iff_mem_base_or_exists_mem_openCell.1 hzA
  · exact hD.elim
  · exact (B.mem_I_iff_of_mem_openCell hj).2 hzB hjA

end Edge

end TopComb
