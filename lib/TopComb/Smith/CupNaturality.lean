module

public import TopComb.Smith.CupProduct

@[expose] public section

/-!
# Naturality of the cup product of simplicial cochains

A simplicial map `f : K → K'` need not preserve the vertex orders, so the pullback of an
Alexander–Whitney product is not the product of the pullbacks on the nose. They agree in
cohomology (`Smith.cupHom_naturality`); this file gives the comparison.

**Tuple chains.** All vertex tuples `[v₀, …, vₙ]` of `K'` span the tuple chains
`Smith.TupleChain` with the alternating face boundary (`Smith.tupleBoundary`,
`Smith.tupleBoundary_tupleBoundary`). Sorting a tuple, with the sign of the sorting permutation,
gives a chain map to the increasing tuples (`Smith.tupleSort`, `Smith.tupleBoundary_tupleSort`).
The cone on the first vertex of a tuple (`Smith.tupleCone`) gives a chain homotopy from the
identity to sorting (`Smith.tupleHomotopy`, `Smith.tupleBoundary_tupleHomotopy`), supported on
the faces spanned by the tuples (acyclic carriers).

**Comparison.** For cocycles `φ, ψ` of `K'`, the Alexander–Whitney formula on all tuples
(`Smith.tupleCup`) is a cocycle of the tuple chains; on sorted tuples it is the cochain `φ ∪ ψ`,
and on the tuples `f[v₀, …, vₙ]` it is `f^*φ ∪ f^*ψ`. Composing it with the homotopy gives a
cochain `η` with `f^*φ ∪ f^*ψ − f^*(φ ∪ ψ) = δη` (`Smith.cupCochain_map_sub`).
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti Finset Finsupp AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section TupleChains

variable {κ : Type u} (R : Type v) [CommRing R]

variable (κ) in
/-- **Tuple chains**: finite linear combinations of all vertex tuples `[v₀, …, vₙ]`. -/
abbrev TupleChain (n : ℕ) : Type (max u v) :=
  (Fin (n + 1) → κ) →₀ R

/-- **The boundary of tuple chains**:
`∂[v₀, …, v_{n+1}] = Σⱼ (−1)ʲ [v₀, …, v̂ⱼ, …, v_{n+1}]`. -/
def tupleBoundary (n : ℕ) : TupleChain κ R (n + 1) →ₗ[R] TupleChain κ R n :=
  linearCombination R fun g => ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (g ∘ j.succAbove) 1

theorem tupleBoundary_single (n : ℕ) (g : Fin (n + 2) → κ) :
    tupleBoundary R n (single g 1) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (g ∘ j.succAbove) 1 := by
  rw [tupleBoundary, linearCombination_single, one_smul]

/-- **The cone on a vertex**: `v · [v₀, …, vₙ] = [v, v₀, …, vₙ]`. -/
def tupleCone (x : κ) (n : ℕ) : TupleChain κ R n →ₗ[R] TupleChain κ R (n + 1) :=
  lmapDomain R R fun g => (Fin.cons x g : Fin (n + 2) → κ)

theorem tupleCone_single (x : κ) (n : ℕ) (g : Fin (n + 1) → κ) (r : R) :
    tupleCone R x n (single g r) = single (Fin.cons x g : Fin (n + 2) → κ) r :=
  mapDomain_single

omit [CommRing R] in
theorem cons_comp_succAbove_succ (x : κ) {n : ℕ} (g : Fin (n + 2) → κ) (i : Fin (n + 2)) :
    (Fin.cons x g : Fin (n + 3) → κ) ∘ i.succ.succAbove =
      (Fin.cons x (g ∘ i.succAbove) : Fin (n + 2) → κ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

/-- **The cone identity**: `∂(v · z) = z − v · ∂z`. -/
theorem tupleBoundary_tupleCone (x : κ) (n : ℕ) (z : TupleChain κ R (n + 1)) :
    tupleBoundary R (n + 1) (tupleCone R x (n + 1) z) =
      z - tupleCone R x n (tupleBoundary R n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]; abel
  | single g r =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [tupleCone_single, tupleBoundary_single, Fin.sum_univ_succ, tupleBoundary_single,
      map_sum, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    have hg : (Fin.cons x g : Fin (n + 3) → κ) ∘ Fin.succ = g := by
      funext k
      simp
    rw [hg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cons_comp_succAbove_succ, map_smul, tupleCone_single, Fin.val_succ, pow_succ, mul_neg_one,
      neg_smul]

omit [CommRing R] in
/-- The first simplicial identity for `Fin.succAbove`. -/
theorem succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
  funext k
  apply Fin.ext
  rw [Fin.le_def] at h
  simp only [Function.comp_apply, val_succAbove_eq_ite, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- **The boundary of a boundary of tuple chains vanishes.** -/
theorem tupleBoundary_tupleBoundary (n : ℕ) (z : TupleChain κ R (n + 2)) :
    tupleBoundary R n (tupleBoundary R (n + 1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | single g r =>
    rw [← smul_single_one, map_smul, map_smul, tupleBoundary_single, map_sum]
    simp_rw [map_smul, tupleBoundary_single, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let P := Fin (n + 3) × Fin (n + 2)
    let S : Finset P := {ji : P | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
    rw [← Finset.sum_add_sum_compl S, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun ji hji => (ji.2.succ,
      Fin.castLT ji.1 (lt_of_le_of_lt (Finset.mem_filter.mp hji).2 ji.2.is_lt))) ?_ ?_ ?_ ?_
    · intro ji hji
      simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
        Fin.val_castLT] at hji ⊢
      omega
    · rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' h
      rw [Prod.mk.injEq] at h ⊢
      exact ⟨Fin.ext (by simpa using congrArg Fin.val h.2),
        Fin.succ_injective _ h.1⟩
    · rintro ⟨j', i'⟩ hji'
      simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hji'
      refine ⟨(Fin.castSucc i', j'.pred ?_), ?_, ?_⟩
      · rintro rfl
        simp only [Fin.val_zero, not_lt_zero] at hji'
      · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
        omega
      · simp only [Fin.succ_pred, Fin.castLT_castSucc]
    · rintro ⟨j, i⟩ hji
      have hji' : (j : ℕ) ≤ i := (Finset.mem_filter.mp hji).2
      have hcomp := succAbove_comp_succAbove
        (i := Fin.castLT j (lt_of_le_of_lt hji' i.is_lt)) (j := i) (Fin.le_def.mpr hji')
      rw [Fin.castSucc_castLT] at hcomp
      simp only [Fin.val_succ, Fin.val_castLT]
      rw [Function.comp_assoc, Function.comp_assoc, hcomp, ← neg_smul]
      congr 1
      rw [pow_succ]
      ring

end TupleChains

section Support

variable {κ : Type u} [DecidableEq κ] (R : Type v) [CommRing R]

variable (κ) in
/-- The tuple chains on the tuples with vertices in `s`. -/
def tupleSupp (n : ℕ) (s : Finset κ) : Submodule R (TupleChain κ R n) :=
  supported R R {g | univ.image g ⊆ s}

variable {R}

theorem single_mem_tupleSupp {n : ℕ} {s : Finset κ} {g : Fin (n + 1) → κ}
    (hg : univ.image g ⊆ s) (r : R) : single g r ∈ tupleSupp κ R n s :=
  single_mem_supported R r hg

/-- A linear map sending the tuples with vertices in `s` into the chains on such tuples
preserves `tupleSupp κ R _ s`. -/
theorem mem_tupleSupp_of_single {n m : ℕ} {s : Finset κ}
    (F : TupleChain κ R n →ₗ[R] TupleChain κ R m)
    (hF : ∀ g : Fin (n + 1) → κ, univ.image g ⊆ s → F (single g 1) ∈ tupleSupp κ R m s)
    {y : TupleChain κ R n} (hy : y ∈ tupleSupp κ R n s) : F y ∈ tupleSupp κ R m s := by
  rw [tupleSupp, supported_eq_span_single] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact hF g hg
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Two linear maps agreeing on the tuples with vertices in `s` agree on `tupleSupp κ R _ s`. -/
theorem eq_on_tupleSupp {n : ℕ} {s : Finset κ} {N : Type*} [AddCommGroup N] [Module R N]
    (F G : TupleChain κ R n →ₗ[R] N)
    (hF : ∀ g : Fin (n + 1) → κ, univ.image g ⊆ s → F (single g 1) = G (single g 1))
    {y : TupleChain κ R n} (hy : y ∈ tupleSupp κ R n s) : F y = G y := by
  rw [tupleSupp, supported_eq_span_single] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact hF g hg
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

omit [CommRing R] in
theorem image_comp_subset {α : Type*} [Fintype α] {n : ℕ} (g : Fin (n + 1) → κ)
    (e : α → Fin (n + 1)) : univ.image (g ∘ e) ⊆ univ.image g := fun x hx => by
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem g (mem_univ _)

theorem tupleBoundary_mem {n : ℕ} {s : Finset κ} {y : TupleChain κ R (n + 1)}
    (hy : y ∈ tupleSupp κ R (n + 1) s) : tupleBoundary R n y ∈ tupleSupp κ R n s := by
  refine mem_tupleSupp_of_single _ (fun g hg => ?_) hy
  rw [tupleBoundary_single]
  exact sum_mem fun j _ => Submodule.smul_mem _ _
    (single_mem_tupleSupp ((image_comp_subset g _).trans hg) 1)

theorem tupleCone_mem {n : ℕ} {s : Finset κ} {x : κ} (hx : x ∈ s)
    {y : TupleChain κ R n} (hy : y ∈ tupleSupp κ R n s) :
    tupleCone R x n y ∈ tupleSupp κ R (n + 1) s := by
  refine mem_tupleSupp_of_single _ (fun g hg => ?_) hy
  rw [tupleCone_single]
  refine single_mem_tupleSupp (fun v hv => ?_) 1
  obtain ⟨k, -, rfl⟩ := mem_image.mp hv
  refine Fin.cases ?_ (fun k => ?_) k
  · simpa using hx
  · simpa using hg (mem_image_of_mem g (mem_univ k))

end Support

section Sorting

variable {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ) (R : Type v) [CommRing R]

/-- **Sorting tuple chains**: a tuple goes to the increasing enumeration of the face it spans,
with the sign of the sorting permutation, and to `0` if it repeats a vertex or spans no face
(the chain `OrderedSimplicialChain.tupleChain` read as a tuple chain). -/
def tupleSort (n : ℕ) : TupleChain κ R n →ₗ[R] TupleChain κ R n :=
  lmapDomain R R (fun c : RealizationCell K n => (c.vertexEmbedding : Fin (n + 1) → κ)) ∘ₗ
    linearCombination R fun g => OrderedSimplicialChain.tupleChain (K := K) R g

variable {K R}

theorem tupleSort_single {n : ℕ} (g : Fin (n + 1) → κ) :
    tupleSort K R n (single g 1) =
      lmapDomain R R (fun c : RealizationCell K n => (c.vertexEmbedding : Fin (n + 1) → κ))
        (OrderedSimplicialChain.tupleChain (K := K) R g) := by
  rw [tupleSort, LinearMap.comp_apply, linearCombination_single, one_smul]

/-- The increasing enumeration of a cell intertwines the boundaries. -/
theorem tupleBoundary_comp_lmapDomain (n : ℕ) :
    tupleBoundary R n ∘ₗ
        lmapDomain R R
          (fun c : RealizationCell K (n + 1) => (c.vertexEmbedding : Fin (n + 2) → κ)) =
      lmapDomain R R (fun c : RealizationCell K n => (c.vertexEmbedding : Fin (n + 1) → κ)) ∘ₗ
        OrderedSimplicialChain.boundary R n := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single,
    tupleBoundary_single, OrderedSimplicialChain.boundary_single, map_sum, mapDomain_smul,
    RealizationCell.vertexEmbedding_face]

theorem exists_vertexEmbedding_eq {n : ℕ} {g : Fin (n + 1) → κ} (hg : StrictMono g)
    (hK : univ.image g ∈ K) :
    ∃ c : RealizationCell K n, (c.vertexEmbedding : Fin (n + 1) → κ) = g := by
  let c : RealizationCell K n :=
    ⟨⟨univ.image g, hK⟩, by rw [card_image_of_injective _ hg.injective, card_fin]⟩
  exact ⟨c, (Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem
    c.strictMono_vertexEmbedding).trans
      (Finset.orderEmbOfFin_unique c.2 (fun x => mem_image_of_mem g (mem_univ x)) hg).symm⟩

/-- **Sorting fixes the vertices** of `K`. -/
theorem tupleSort_zero {g : Fin 1 → κ} (hg : univ.image g ∈ K) :
    tupleSort K R 0 (single g 1) = single g 1 := by
  have hmono : StrictMono g := fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; simp)
  obtain ⟨c, hc⟩ := exists_vertexEmbedding_eq hmono hg
  rw [tupleSort_single, ← hc, OrderedSimplicialChain.tupleChain_vertexEmbedding, lmapDomain_apply,
    mapDomain_single]

/-- **Sorting commutes with the boundary** on the tuples spanning faces of `K`. -/
theorem tupleBoundary_tupleSort {n : ℕ} {g : Fin (n + 2) → κ} (hg : univ.image g ∈ K) :
    tupleBoundary R n (tupleSort K R (n + 1) (single g 1)) =
      tupleSort K R n (tupleBoundary R n (single g 1)) := by
  rw [tupleSort_single, ← LinearMap.comp_apply, tupleBoundary_comp_lmapDomain,
    LinearMap.comp_apply, OrderedSimplicialChain.boundary_tupleChain hg, tupleBoundary_single,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, tupleSort_single]

theorem tupleSort_mem {n : ℕ} {s : Finset κ} {y : TupleChain κ R n}
    (hy : y ∈ tupleSupp κ R n s) : tupleSort K R n y ∈ tupleSupp κ R n s := by
  refine mem_tupleSupp_of_single _ (fun g hg => ?_) hy
  rw [tupleSort_single]
  by_cases hK : univ.image g ∈ K
  · by_cases hinj : Function.Injective g
    · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
      rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
        lmapDomain_apply, mapDomain_single]
      refine Submodule.smul_of_tower_mem _ _ (single_mem_tupleSupp (fun v hv => hg ?_) 1)
      obtain ⟨a, -, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨σ.symm a, mem_univ _, by simp⟩
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]
      exact zero_mem _
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK, map_zero]
    exact zero_mem _

end Sorting

section Homotopy

variable {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ) (R : Type v) [CommRing R]

/-- **The chain homotopy from the identity to sorting**: `D 0 = 0` and
`D[v₀, …, v_{n+1}] = v₀ · (z − sort z − D(∂z))` for `z = [v₀, …, v_{n+1}]`. -/
def tupleHomotopy : (n : ℕ) → TupleChain κ R n →ₗ[R] TupleChain κ R (n + 1)
  | 0 => 0
  | n + 1 => linearCombination R fun g => tupleCone R (g 0) (n + 1)
      (single g 1 - tupleSort K R (n + 1) (single g 1) -
        tupleHomotopy n (tupleBoundary R n (single g 1)))

/-- The term `D ∘ ∂` of the homotopy identity, `0` in degree `0`. -/
def tupleHomotopyLower : (n : ℕ) → TupleChain κ R n →ₗ[R] TupleChain κ R n
  | 0 => 0
  | n + 1 => tupleHomotopy K R n ∘ₗ tupleBoundary R n

variable {K R}

theorem tupleHomotopy_succ_single (n : ℕ) (g : Fin (n + 2) → κ) :
    tupleHomotopy K R (n + 1) (single g 1) = tupleCone R (g 0) (n + 1)
      (single g 1 - tupleSort K R (n + 1) (single g 1) -
        tupleHomotopy K R n (tupleBoundary R n (single g 1))) := by
  rw [tupleHomotopy, linearCombination_single, one_smul]

theorem tupleHomotopyLower_tupleBoundary (n : ℕ) (z : TupleChain κ R (n + 1)) :
    tupleHomotopyLower K R n (tupleBoundary R n z) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [tupleHomotopyLower, LinearMap.comp_apply, tupleBoundary_tupleBoundary, map_zero]

/-- **The homotopy preserves supports**: the tuples of `D z` have their vertices among those of
`z`. -/
theorem tupleHomotopy_mem (n : ℕ) {s : Finset κ} {y : TupleChain κ R n}
    (hy : y ∈ tupleSupp κ R n s) : tupleHomotopy K R n y ∈ tupleSupp κ R (n + 1) s := by
  induction n with
  | zero => exact zero_mem _
  | succ n ih =>
    refine mem_tupleSupp_of_single _ (fun g hg => ?_) hy
    rw [tupleHomotopy_succ_single]
    refine tupleCone_mem (hg (mem_image_of_mem g (mem_univ 0))) (sub_mem (sub_mem ?_ ?_) ?_)
    · exact single_mem_tupleSupp hg 1
    · exact tupleSort_mem (single_mem_tupleSupp hg 1)
    · exact ih (tupleBoundary_mem (single_mem_tupleSupp hg 1))

/-- **The homotopy identity** `∂D + D∂ = id − sort` on the chains of the tuples spanning a face
of `K`. -/
theorem tupleBoundary_tupleHomotopy (n : ℕ) {s : Finset κ} (hs : s ∈ K) {y : TupleChain κ R n}
    (hy : y ∈ tupleSupp κ R n s) :
    tupleBoundary R n (tupleHomotopy K R n y) =
      y - tupleSort K R n y - tupleHomotopyLower K R n y := by
  have hK : ∀ g : Fin (n + 1) → κ, univ.image g ⊆ s → univ.image g ∈ K := fun g hg =>
    K.isRelLowerSet_faces.mem_of_le hs hg (univ_nonempty.image _)
  induction n with
  | zero =>
    refine eq_on_tupleSupp (tupleBoundary R 0 ∘ₗ tupleHomotopy K R 0)
      (LinearMap.id - tupleSort K R 0 - tupleHomotopyLower K R 0) (fun g hg => ?_) hy
    simp only [tupleHomotopy, tupleHomotopyLower, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_zero, tupleSort_zero (hK g hg), sub_self]
  | succ n ih =>
    refine eq_on_tupleSupp (tupleBoundary R (n + 1) ∘ₗ tupleHomotopy K R (n + 1))
      (LinearMap.id - tupleSort K R (n + 1) - tupleHomotopyLower K R (n + 1))
      (fun g hg => ?_) hy
    have hy' := tupleBoundary_mem (R := R) (single_mem_tupleSupp (n := n + 1) hg 1)
    have h₀ : tupleBoundary R n (single g 1 - tupleSort K R (n + 1) (single g 1) -
        tupleHomotopy K R n (tupleBoundary R n (single g 1))) = 0 := by
      rw [map_sub, map_sub, tupleBoundary_tupleSort (hK g hg),
        ih hy' (fun g hg => K.isRelLowerSet_faces.mem_of_le hs hg (univ_nonempty.image _)),
        tupleHomotopyLower_tupleBoundary]
      abel
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      tupleHomotopy_succ_single, tupleBoundary_tupleCone, h₀, map_zero, sub_zero,
      tupleHomotopyLower]

end Homotopy

section TupleCup

variable {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ}
  {L₁ L₂ L₃ : PreAbstractSimplicialComplex κ} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The Alexander–Whitney product on tuple chains**:
`[v₀, …, vₙ] ↦ μ(φ[v₀, …, v_p], ψ[v_p, …, vₙ])` on all vertex tuples. -/
def tupleCup {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (n : ℕ) : TupleChain κ R n →ₗ[R] M₃ :=
  linearCombination R fun g => seqCup μ φ ψ (seqExt g)

theorem tupleCup_single {p q n : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (g : Fin (n + 1) → κ) :
    tupleCup μ φ ψ n (single g 1) = seqCup μ φ ψ (seqExt g) := by
  rw [tupleCup, linearCombination_single, one_smul]

/-- **The product of cocycles is a cocycle on tuple chains.** -/
theorem tupleCup_tupleBoundary {p q n : ℕ} (h : p + q = n) (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (hφ : (relChainComplex K L₁ R).d (p + 1) p ≫ φ = 0)
    (hψ : (relChainComplex K L₂ R).d (q + 1) q ≫ ψ = 0) {s : Finset κ} (hs : s ∈ K)
    {z : TupleChain κ R (n + 1)} (hz : z ∈ tupleSupp κ R (n + 1) s) :
    tupleCup μ φ ψ n (tupleBoundary R n z) = 0 := by
  subst h
  refine eq_on_tupleSupp (tupleCup μ φ ψ (p + q) ∘ₗ tupleBoundary R (p + q)) 0
    (fun g hg => ?_) hz
  have hK : univ.image g ∈ K := K.isRelLowerSet_faces.mem_of_le hs hg (univ_nonempty.image _)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, tupleBoundary_single, map_sum]
  have key := seqCup_leibniz μ φ ψ (seqExt g) (by rwa [image_range_seqExt])
  have e₁ : seqCup μ (0 : (relChainComplex K L₁ R).X (p + 1) ⟶ M₁) ψ (seqExt g) = 0 := by
    simp only [seqCup, tupleEval_zero, map_zero, LinearMap.zero_apply]
  have e₂ : seqCup μ φ (0 : (relChainComplex K L₂ R).X (q + 1) ⟶ M₂) (seqExt g) = 0 := by
    simp only [seqCup, tupleEval_zero, map_zero]
  rw [hφ, hψ, e₁, e₂, smul_zero, add_zero] at key
  rw [← key, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • seqCup μ φ ψ (seqDel j (seqExt g))) (p + q + 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, tupleCup_single, seqCup_congr μ φ ψ fun i hi => seqExt_comp_succAbove g j hi]

/-- **On sorted tuples the product is the cochain product.** -/
theorem tupleCup_tupleSort (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂)
    (g : Fin (n + 1) → κ) :
    tupleCup μ φ ψ n (tupleSort K R n (single g 1)) = tupleEval (cupCochain L₃ μ n φ ψ) g := by
  rw [tupleSort_single, tupleEval, cochainHom_cupCochain, LinearMap.comp_apply]
  have key := LinearMap.congr_fun (cupAbs_comp_incl_proj μ hL h φ ψ)
    (OrderedSimplicialChain.tupleChain (K := K) R g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [key, tupleCup, lmapDomain_apply, linearCombination_mapDomain]
  rfl

/-- **The product vanishes on the tuples of a face in `L₃`.** -/
theorem tupleCup_eq_zero (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂)
    {s : Finset κ} (hs : s ∈ K) (hs₃ : s ∈ L₃) {z : TupleChain κ R n}
    (hz : z ∈ tupleSupp κ R n s) : tupleCup μ φ ψ n z = 0 := by
  subst h
  refine eq_on_tupleSupp (tupleCup μ φ ψ (p + q)) 0 (fun g hg => ?_) hz
  rw [LinearMap.zero_apply, tupleCup_single, seqCup]
  have hsub : ∀ (L : PreAbstractSimplicialComplex κ), s ∈ L → ∀ t : Finset κ, t.Nonempty →
      t ⊆ s → t ∈ L := fun L hL t ht hts => L.isRelLowerSet_faces.mem_of_le hL hts ht
  have himage : ∀ i, seqExt g i ∈ s := fun i => hg (seqExt_mem_image g i)
  rcases hL s hs hs₃ with h₁ | h₂
  · rw [tupleEval_eq_zero_of_mem φ (hsub L₁ h₁ _ (by simp) fun v hv => ?_), map_zero,
      LinearMap.zero_apply]
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact himage _
  · rw [tupleEval_eq_zero_of_mem ψ (hsub L₂ h₂ _ (by simp) fun v hv => ?_), map_zero]
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact himage _

end TupleCup

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L₁ L₂ L₃ : PreAbstractSimplicialComplex ι}
  {L₁' L₂' L₃' : PreAbstractSimplicialComplex κ} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)

variable (L₃) in
/-- **The comparison cochain** `η` with `f^*φ ∪ f^*ψ − f^*(φ ∪ ψ) = δη`: the product on tuple
chains of the homotopy `D` applied to the tuples `f[v₀, …, v_m]`. -/
def cupHomotopy {p q : ℕ} (φ : (relChainComplex K' L₁' R).X p ⟶ M₁)
    (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂) (m : ℕ) : (relChainComplex K L₃ R).X m ⟶ M₃ :=
  ModuleCat.ofHom (linearCombination R fun c : RelCell K L₃ m =>
    tupleCup μ φ ψ (m + 1) (tupleHomotopy K' R m (single (f ∘ c.cell.vertexEmbedding) 1)))

theorem cochainHom_sub {L : PreAbstractSimplicialComplex ι} {M : ModuleCat.{max u v} R} {p : ℕ}
    (φ φ' : (relChainComplex K L R).X p ⟶ M) : cochainHom (φ - φ') = cochainHom φ - cochainHom φ' :=
  rfl

theorem image_vertexEmbedding_mem {m : ℕ} (c : RealizationCell K m) :
    univ.image c.vertexEmbedding ∈ K := by
  rw [c.image_vertexEmbedding]
  exact c.1.2

/-- **The pulled-back product of pulled-back cochains** on a cell is the tuple product on its
image tuple. -/
theorem cupCochain_map_single (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ L₁')
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ L₂') {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K' L₁' R).X p ⟶ M₁) (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂)
    (c : RelCell K L₃ n) :
    cochainHom (cupCochain L₃ μ n ((relChainComplexMap R f hf₁).f p ≫ φ)
        ((relChainComplexMap R f hf₂).f q ≫ ψ)) (single c 1) =
      tupleCup μ φ ψ n (single (f ∘ c.cell.vertexEmbedding) 1) := by
  subst h
  have hK := image_vertexEmbedding_mem c.cell
  rw [cupCochain_single, one_smul, tupleCup_single, seqCup, seqCup,
    tupleEval_map f hf₁ φ _ (image_seqSeg_mem hK p),
    tupleEval_map f hf₂ ψ _ (image_seqSeg_shift_mem hK p q)]
  rfl

/-- **The pullback of a product** on a cell is the product on its sorted image tuple. -/
theorem map_cupCochain_single (hL : CupCompatible K' L₁' L₂' L₃')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ L₃') {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K' L₁' R).X p ⟶ M₁) (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂)
    (c : RelCell K L₃ n) :
    cochainHom ((relChainComplexMap R f hf₃).f n ≫ cupCochain L₃' μ n φ ψ) (single c 1) =
      tupleCup μ φ ψ n (tupleSort K' R n (single (f ∘ c.cell.vertexEmbedding) 1)) := by
  rw [← tupleEval_vertexEmbedding, tupleEval_map f hf₃ _ _ (image_vertexEmbedding_mem c.cell),
    tupleCup_tupleSort μ hL h]

/-- **Pullback and product commute in degree `0`.** -/
theorem cupCochain_map_zero (hL : CupCompatible K' L₁' L₂' L₃')
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ L₁')
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ L₂')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ L₃') {p q : ℕ} (h : p + q = 0)
    (φ : (relChainComplex K' L₁' R).X p ⟶ M₁) (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂) :
    cupCochain L₃ μ 0 ((relChainComplexMap R f hf₁).f p ≫ φ)
        ((relChainComplexMap R f hf₂).f q ≫ ψ) =
      (relChainComplexMap R f hf₃).f 0 ≫ cupCochain L₃' μ 0 φ ψ := by
  refine cochain_ext fun c => ?_
  rw [cupCochain_map_single μ f hf₁ hf₂ h, map_cupCochain_single μ f hL hf₃ h,
    tupleSort_zero (f.image_comp_mem (image_vertexEmbedding_mem c.cell))]

/-- The comparison cochain on the projection of a cell. -/
theorem cochainHom_cupHomotopy_proj (hL : CupCompatible K' L₁' L₂' L₃')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ L₃') {p q m : ℕ} (h : p + q = m + 1)
    (φ : (relChainComplex K' L₁' R).X p ⟶ M₁) (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂)
    (d : RealizationCell K m) :
    cochainHom (cupHomotopy L₃ μ f φ ψ m) (RelChain.proj R L₃ m (single d 1)) =
      tupleCup μ φ ψ (m + 1) (tupleHomotopy K' R m (single (f ∘ d.vertexEmbedding) 1)) := by
  classical
  have hK := f.image_comp_mem (image_vertexEmbedding_mem d)
  by_cases hd : d.1.1 ∈ L₃
  · rw [RelChain.proj_single_of_mem hd, map_zero]
    have hd' : univ.image (f ∘ d.vertexEmbedding) ∈ L₃' := by
      rw [← Finset.image_image, d.image_vertexEmbedding]
      exact hf₃ hd
    exact (tupleCup_eq_zero μ hL h φ ψ hK hd'
      (tupleHomotopy_mem m (single_mem_tupleSupp subset_rfl 1))).symm
  · rw [RelChain.proj_single_of_notMem hd]
    exact linearCombination_single _ _ _ |>.trans (one_smul _ _)

/-- **The comparison of the pulled-back products**: for cocycles `φ, ψ` of `K'`,
`f^*φ ∪ f^*ψ − f^*(φ ∪ ψ) = δη` in degree `m + 1`. -/
theorem cupCochain_map_sub (hL : CupCompatible K' L₁' L₂' L₃')
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ L₁')
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ L₂')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ L₃') {p q m : ℕ} (h : p + q = m + 1)
    (φ : (relChainComplex K' L₁' R).X p ⟶ M₁) (ψ : (relChainComplex K' L₂' R).X q ⟶ M₂)
    (hφ : (relChainComplex K' L₁' R).d (p + 1) p ≫ φ = 0)
    (hψ : (relChainComplex K' L₂' R).d (q + 1) q ≫ ψ = 0) :
    cupCochain L₃ μ (m + 1) ((relChainComplexMap R f hf₁).f p ≫ φ)
        ((relChainComplexMap R f hf₂).f q ≫ ψ) -
        (relChainComplexMap R f hf₃).f (m + 1) ≫ cupCochain L₃' μ (m + 1) φ ψ =
      (relChainComplex K L₃ R).d (m + 1) m ≫ cupHomotopy L₃ μ f φ ψ m := by
  refine cochain_ext fun c => ?_
  set g := f ∘ c.cell.vertexEmbedding with hg
  have hK : univ.image g ∈ K' := f.image_comp_mem (image_vertexEmbedding_mem c.cell)
  have hmem := single_mem_tupleSupp (R := R) (subset_refl (univ.image g)) 1
  have key := tupleBoundary_tupleHomotopy (m + 1) hK hmem
  rw [tupleHomotopyLower, LinearMap.comp_apply] at key
  have key' := congrArg (tupleCup μ φ ψ (m + 1)) key
  rw [tupleCup_tupleBoundary μ h φ ψ hφ hψ hK (tupleHomotopy_mem _ hmem), map_sub, map_sub,
    eq_comm, sub_eq_zero] at key'
  rw [cochainHom_sub, LinearMap.sub_apply, cupCochain_map_single μ f hf₁ hf₂ h,
    map_cupCochain_single μ f hL hf₃ h, ← hg, key', cochainHom_d_comp, LinearMap.comp_apply,
    RelChain.boundary_single, map_sum, tupleBoundary_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul]
  rw [cochainHom_cupHomotopy_proj μ f hL hf₃ h, RealizationCell.vertexEmbedding_face]
  rfl

open TauCeti.ChainComplex in
/-- **Naturality of the cup product** for a simplicial map `f : K → K'` sending `Lᵢ` into
`Lᵢ'`: `f^*(x ∪ y) = f^*x ∪ f^*y`. The map need not preserve the vertex orders. -/
theorem cupHom_naturality (hL : CupCompatible K' L₁' L₂' L₃') (hL' : CupCompatible K L₁ L₂ L₃)
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ L₁')
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ L₂')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ L₃') {p q n : ℕ} (h : p + q = n)
    (x : relCohomology K' L₁' R M₁ p) (y : relCohomology K' L₂' R M₂ q) :
    (cohomologyMap (relChainComplexMap R f hf₃) M₃ n).hom (cupHom μ hL h x y) =
      cupHom μ hL' h ((cohomologyMap (relChainComplexMap R f hf₁) M₁ p).hom x)
        ((cohomologyMap (relChainComplexMap R f hf₂) M₂ q).hom y) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  rw [cupHom_homologyπ, homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, cupHom_homologyπ]
  cases n with
  | zero =>
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, iCycles_cupPairing_cycles,
      iCycles_cupPairing_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    exact (cupCochain_map_zero μ f hL hf₁ hf₂ hf₃ h _ _).symm
  | succ m =>
    have key := cupCochain_map_sub μ f hL hf₁ hf₂ hf₃ h _ _ (d_comp_linearYonedaObj_iCycles _ _ a)
      (d_comp_linearYonedaObj_iCycles _ _ b)
    refine ((relCochainComplex K L₃ R M₃).moduleCat_homologyπ_eq_iff
      (CochainComplex.prev_nat_succ m) _ _).2 ⟨-cupHomotopy L₃ μ f
        ((relCochainComplex K' L₁' R M₁).iCycles p a)
        ((relCochainComplex K' L₂' R M₂).iCycles q b) m, ?_⟩
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cupPairing_cycles, iCycles_cupPairing_cycles,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg key).symm.trans (neg_sub _ _))

/-- **The pullback of the unit class is the unit class.** -/
theorem cohomologyMap_unitClass {L : PreAbstractSimplicialComplex ι}
    {L' : PreAbstractSimplicialComplex κ} (hL : ∀ s, s ∉ L) (hL' : ∀ s, s ∉ L')
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') :
    (cohomologyMap (relChainComplexMap R f hf) (Smith.fieldCoeff.{v, u} R) 0).hom
        (unitClass K' L' R hL') = unitClass K L R hL := by
  obtain ⟨a, ha, ha'⟩ := iCycles_unitClass (K := K') (R := R) hL'
  obtain ⟨b, hb, hb'⟩ := iCycles_unitClass (K := K) (R := R) hL
  rw [← ha, ← hb, TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply, ha', hb']
  refine cochain_ext fun c => ?_
  rw [← tupleEval_vertexEmbedding, tupleEval_map f hf _ _ (image_vertexEmbedding_mem c.cell),
    tupleEval_unitCochain hL', ← tupleEval_vertexEmbedding, tupleEval_unitCochain hL]

end Naturality

end TopComb.Smith
