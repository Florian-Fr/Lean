module

public import TopComb.Smith.Contiguity

@[expose] public section

/-!
# Locally finite chains of contiguous maps

A sequence of simplicial maps `f₀, f₁, f₂, … : K → K'`, each contiguous to the next, that is
eventually constant at every vertex with limit `f_∞`, induces the same map in homology and in
cohomology at both ends: `f_∞^* = f₀^*`. The number of steps needed may be unbounded over the
vertices, so the contiguity class of `f₀` need not contain `f_∞`; but on every cell only finitely
many steps move, and the sum of the prism operators of the consecutive pairs
(`Smith.seqPrism`) is a chain homotopy. This is the simplicial input of the homotopy invariance
of Čech cohomology for paracompact spaces (`TopComb.Cech.Homotopy`), where the steps are the
nerve maps of a subdivision of `[0, 1]` that gets finer towards infinity in `X`.

* `Smith.prism_single_eq_zero_of_eqOn`: the prism operator of two maps vanishes on a cell where
  they agree.
* `Smith.seqPrism F N`: on a cell `c`, the sum of the prism operators of `(F k, F (k + 1))` over
  `k < N(c)`, where `N(c)` bounds the stabilization indices `N v` of the vertices of `c`.
* `Smith.seqRelChainHomotopy`: the relative form, a chain homotopy between the chain maps of
  `f_∞` and `f₀` on `C(K, L) → C(K', L')`; `Smith.cohomologyMap_eq_of_seqContiguous` and
  `Smith.homologyMap_eq_of_seqContiguous`.
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Vanishing

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  (R : Type v) [Ring R]

omit [LinearOrder ι] [LinearOrder κ] in
/-- A prism tuple of two maps that agree on the tuple repeats an entry. -/
theorem not_injective_prismTuple {f g : ι → κ} {n : ℕ} {v : Fin (n + 1) → ι}
    (h : ∀ i, f (v i) = g (v i)) (i : Fin (n + 1)) : ¬Function.Injective (prismTuple f g v i) := by
  intro hinj
  have h₁ : prismTuple f g v i i.castSucc = f (v i) :=
    prismTuple_of_le f g i (by simp) (by simp)
  have h₂ : prismTuple f g v i i.succ = g (v i) :=
    prismTuple_of_lt f g i (by simp) (by simp)
  have := hinj (h₁.trans ((h i).trans h₂.symm))
  exact absurd (congrArg Fin.val this) (by simp)

/-- **The prism operator vanishes where the maps agree**: if `f` and `g` agree on the vertices
of a cell `c`, the prism operator of `f, g` vanishes on `c`. -/
theorem prism_single_eq_zero_of_eqOn
    {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex} {n : ℕ} {c : RealizationCell K n}
    (h : ∀ v ∈ c.1.1, f v = g v) (r : R) : prism R f g n (single c r) = 0 := by
  rw [prism_single, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective
    (not_injective_prismTuple (fun j => h _ (c.vertexEmbedding_mem j)) i), smul_zero]

end Vanishing

section Sequence

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  (R : Type v) [Ring R]
  (F : ℕ → PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (N : ι → ℕ)

/-- The stabilization bound of a cell: the largest stabilization index of its vertices. -/
def cellBound {n : ℕ} (c : RealizationCell K n) : ℕ :=
  c.1.1.sup N

/-- **The prism operator of a sequence of maps** `D : C_n(K) → C_{n+1}(K')`: on a cell `c`, the
sum over `k < N(c)` of the prism operators of `F k` and `F (k + 1)`. -/
def seqPrism (n : ℕ) : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K' R (n + 1) :=
  linearCombination R fun c => ∑ k ∈ range (cellBound N c), prism R (F k) (F (k + 1)) n (single c 1)

variable {F N}
variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)
  (hN : ∀ v k, N v ≤ k → F k v = f v)

include hN

/-- From the stabilization index on, the prism operators vanish on a cell. -/
theorem prism_single_eq_zero_of_cellBound_le {n : ℕ} {c : RealizationCell K n} {k : ℕ}
    (hk : cellBound N c ≤ k) (r : R) : prism R (F k) (F (k + 1)) n (single c r) = 0 := by
  refine prism_single_eq_zero_of_eqOn R (fun v hv => ?_) r
  have hv' : N v ≤ k := (Finset.le_sup (f := N) hv).trans hk
  rw [hN v k hv', hN v (k + 1) (hv'.trans (Nat.le_succ k))]

/-- The sequence prism operator on a cell is the sum of the prism operators over `k < M` for any
`M` at least the stabilization bound of the cell. -/
theorem seqPrism_single {n : ℕ} (c : RealizationCell K n) (r : R) {M : ℕ}
    (hM : cellBound N c ≤ M) :
    seqPrism R F N n (single c r) = ∑ k ∈ range M, prism R (F k) (F (k + 1)) n (single c r) := by
  rw [seqPrism, linearCombination_single]
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  | succ M hM ih =>
    rw [ih, Finset.sum_range_succ, prism_single_eq_zero_of_cellBound_le R f hN hM, add_zero]

omit hN in
/-- The faces of a cell have smaller stabilization bounds. -/
theorem cellBound_face_le {n : ℕ} (c : RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    cellBound N (c.face j) ≤ cellBound N c :=
  Finset.sup_mono (c.face_val_subset j)

omit hN in
/-- The sum of the maps of a telescoping sequence. -/
theorem sum_range_map_sub {n : ℕ} (M : ℕ) (x : OrderedSimplicialChain K R n) :
    ∑ k ∈ range M, (OrderedSimplicialChain.map R (F (k + 1)) n x -
        OrderedSimplicialChain.map R (F k) n x) =
      OrderedSimplicialChain.map R (F M) n x - OrderedSimplicialChain.map R (F 0) n x :=
  Finset.sum_range_sub (fun k => OrderedSimplicialChain.map R (F k) n x) M

/-- The map of `F M` on a cell is the map of the limit `f` once `M` is at least the
stabilization bound of the cell. -/
theorem map_single_eq_of_cellBound_le {n : ℕ} (c : RealizationCell K n) (r : R) {M : ℕ}
    (hM : cellBound N c ≤ M) :
    OrderedSimplicialChain.map R (F M) n (single c r) =
      OrderedSimplicialChain.map R f n (single c r) := by
  rw [OrderedSimplicialChain.map_single, OrderedSimplicialChain.map_single]
  congr 2
  funext i
  exact hN _ M ((Finset.le_sup (f := N) (c.vertexEmbedding_mem i)).trans hM)

variable (hF : ∀ k, PreAbstractSimplicialComplex.AreContiguous (F k) (F (k + 1)))
include hF

/-- **The sequence prism identity**: `∂ D + D ∂ = f − F 0` on `C_{n+1}(K)`. -/
theorem boundary_comp_seqPrism_add_seqPrism_comp_boundary (n : ℕ) :
    OrderedSimplicialChain.boundary R (n + 1) ∘ₗ seqPrism R F N (n + 1) +
        seqPrism R F N n ∘ₗ OrderedSimplicialChain.boundary R n =
      OrderedSimplicialChain.map R f (n + 1) - OrderedSimplicialChain.map R (F 0) (n + 1) := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  set M := cellBound N c
  have hb : seqPrism R F N n (OrderedSimplicialChain.boundary R n (single c 1)) =
      ∑ k ∈ range M, prism R (F k) (F (k + 1)) n
        (OrderedSimplicialChain.boundary R n (single c 1)) := by
    simp only [OrderedSimplicialChain.boundary_single, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, seqPrism_single R f hN _ _ (cellBound_face_le c j), Finset.smul_sum]
    simp only [map_smul]
    rfl
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply]
  rw [hb, seqPrism_single R f hN c 1 le_rfl, map_sum, ← Finset.sum_add_distrib]
  have hk : ∀ k ∈ range M, OrderedSimplicialChain.boundary R (n + 1)
      (prism R (F k) (F (k + 1)) (n + 1) (single c 1)) +
        prism R (F k) (F (k + 1)) n (OrderedSimplicialChain.boundary R n (single c 1)) =
      OrderedSimplicialChain.map R (F (k + 1)) (n + 1) (single c 1) -
        OrderedSimplicialChain.map R (F k) (n + 1) (single c 1) := fun k _ =>
    LinearMap.congr_fun (boundary_comp_prism_add_prism_comp_boundary (R := R) (hF k) n)
      (single c 1)
  rw [Finset.sum_congr rfl hk, sum_range_map_sub, map_single_eq_of_cellBound_le R f hN c 1 le_rfl]

/-- The sequence prism identity in degree `0`: `∂ D = f − F 0` on `C_0(K)`. -/
theorem boundary_comp_seqPrism_zero :
    OrderedSimplicialChain.boundary R 0 ∘ₗ seqPrism R F N 0 =
      OrderedSimplicialChain.map R f 0 - OrderedSimplicialChain.map R (F 0) 0 := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply]
  rw [seqPrism_single R f hN c 1 le_rfl, map_sum]
  have hk : ∀ k ∈ range (cellBound N c), OrderedSimplicialChain.boundary R 0
      (prism R (F k) (F (k + 1)) 0 (single c 1)) =
      OrderedSimplicialChain.map R (F (k + 1)) 0 (single c 1) -
        OrderedSimplicialChain.map R (F k) 0 (single c 1) := fun k _ =>
    LinearMap.congr_fun (boundary_comp_prism_zero (R := R) (hF k)) (single c 1)
  rw [Finset.sum_congr rfl hk, sum_range_map_sub, map_single_eq_of_cellBound_le R f hN c 1 le_rfl]

end Sequence

section Relative

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  (R : Type v) [Ring R] {n : ℕ}
  {F : ℕ → PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex} {N : ι → ℕ}
  (hFL : ∀ k ⦃s : Finset ι⦄, s ∈ L → s.image (F k) ∪ s.image (F (k + 1)) ∈ L')

namespace RelChain

variable {R} in
include hFL in
/-- The sequence prism operator sends the cells of `L` to chains on cells of `L'`. -/
theorem proj_seqPrism_single_of_mem {c : RealizationCell K n} (hc : c.1.1 ∈ L) (r : R) :
    proj R L' (n + 1) (seqPrism R F N n (single c r)) = 0 := by
  rw [seqPrism, linearCombination_single, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  exact fun k _ => proj_prism_single_of_mem (hFL k) hc 1

variable (F N) in
/-- **The relative sequence prism operator** `D : C_n(K, L) → C_{n+1}(K', L')`. -/
def seqPrism (_hFL : ∀ k ⦃s : Finset ι⦄, s ∈ L → s.image (F k) ∪ s.image (F (k + 1)) ∈ L')
    (n : ℕ) : RelChain K L R n →ₗ[R] RelChain K' L' R (n + 1) :=
  proj R L' (n + 1) ∘ₗ Smith.seqPrism R F N n ∘ₗ incl R n

/-- The relative sequence prism operator commutes with the projections from absolute chains. -/
theorem seqPrism_comp_proj :
    seqPrism R F N hFL n ∘ₗ proj R L n = proj R L' (n + 1) ∘ₗ Smith.seqPrism R F N n := by
  have h := comp_incl_proj (K := K) (L := L) (proj R L' (n + 1) ∘ₗ Smith.seqPrism R F N n)
    fun c hc r => proj_seqPrism_single_of_mem hFL hc r
  simpa only [seqPrism, LinearMap.comp_assoc] using h

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hN : ∀ v k, N v ≤ k → F k v = f v)
  (hF : ∀ k, PreAbstractSimplicialComplex.AreContiguous (F k) (F (k + 1)))
include hN hF

/-- **The relative sequence prism identity**: `∂ D + D ∂ = f − F 0` on `C_{n+1}(K, L)`. -/
theorem boundary_comp_seqPrism_add_seqPrism_comp_boundary (n : ℕ) :
    boundary R (n + 1) ∘ₗ seqPrism R F N hFL (n + 1) + seqPrism R F N hFL n ∘ₗ boundary R n =
      map R f hfL (n + 1) - map R (F 0) (mapsTo_left (hFL 0)) (n + 1) := by
  have h1 : boundary R (n + 1) ∘ₗ seqPrism R F N hFL (n + 1) = proj R L' (n + 1) ∘ₗ
      (OrderedSimplicialChain.boundary R (n + 1) ∘ₗ Smith.seqPrism R F N (n + 1)) ∘ₗ
        incl R (n + 1) := by
    rw [seqPrism, ← LinearMap.comp_assoc, boundary_comp_proj]
    simp only [LinearMap.comp_assoc]
  have h2 : seqPrism R F N hFL n ∘ₗ boundary R n = proj R L' (n + 1) ∘ₗ
      (Smith.seqPrism R F N n ∘ₗ OrderedSimplicialChain.boundary R n) ∘ₗ incl R (n + 1) := by
    rw [boundary, ← LinearMap.comp_assoc, seqPrism_comp_proj]
    simp only [LinearMap.comp_assoc]
  rw [h1, h2, ← LinearMap.comp_add, ← LinearMap.add_comp,
    Smith.boundary_comp_seqPrism_add_seqPrism_comp_boundary R f hN hF, LinearMap.sub_comp,
    LinearMap.comp_sub]
  rfl

/-- The relative sequence prism identity in degree `0`: `∂ D = f − F 0` on `C_0(K, L)`. -/
theorem boundary_comp_seqPrism_zero :
    boundary R 0 ∘ₗ seqPrism R F N hFL 0 =
      map R f hfL 0 - map R (F 0) (mapsTo_left (hFL 0)) 0 := by
  rw [seqPrism, ← LinearMap.comp_assoc, boundary_comp_proj, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (incl R 0) (Smith.seqPrism R F N 0),
    Smith.boundary_comp_seqPrism_zero R f hN hF, LinearMap.sub_comp, LinearMap.comp_sub]
  rfl

end RelChain

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hN : ∀ v k, N v ≤ k → F k v = f v)
  (hF : ∀ k, PreAbstractSimplicialComplex.AreContiguous (F k) (F (k + 1)))

/-- **A locally finite chain of contiguous maps gives a chain homotopy**: for maps
`F 0, F 1, … : K → K'`, each contiguous to the next on `(K, L) → (K', L')`, with `F k v = f v`
for `k ≥ N v`, the relative sequence prism operator is a chain homotopy between the chain maps
`C(K, L) → C(K', L')` of `f` and `F 0`. -/
def seqRelChainHomotopy :
    Homotopy (relChainComplexMap R f hfL)
      (relChainComplexMap R (F 0) (RelChain.mapsTo_left (hFL 0))) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (fun n => ModuleCat.ofHom (RelChain.seqPrism R F N hFL n))
    (by
      rw [HomologicalComplex.sub_f_apply, relChainComplexMap_f, relChainComplexMap_f,
        relChainComplex_d]
      ext x
      exact (LinearMap.congr_fun (RelChain.boundary_comp_seqPrism_zero R hFL f hfL hN hF)
        x).symm)
    (fun n => by
      rw [HomologicalComplex.sub_f_apply, relChainComplexMap_f, relChainComplexMap_f,
        relChainComplex_d, relChainComplex_d]
      ext x
      exact (LinearMap.congr_fun
        (RelChain.boundary_comp_seqPrism_add_seqPrism_comp_boundary R hFL f hfL hN hF n)
          x).symm.trans (add_comm _ _))

include hN hF in
/-- **Locally finite chains of contiguous maps induce equal maps in homology**:
`f_* = (F 0)_* : H_n(K, L; R) → H_n(K', L'; R)`. -/
theorem homologyMap_eq_of_seqContiguous (n : ℕ) :
    HomologicalComplex.homologyMap (relChainComplexMap R f hfL) n =
      HomologicalComplex.homologyMap (relChainComplexMap R (F 0) (RelChain.mapsTo_left (hFL 0)))
        n :=
  (seqRelChainHomotopy R hFL f hfL hN hF).homologyMap_eq n

include hN hF in
/-- **Locally finite chains of contiguous maps induce equal maps in cohomology**: for maps
`F 0, F 1, … : K → K'`, each contiguous to the next on `(K, L) → (K', L')`, and eventually equal
to `f` at every vertex, `f^* = (F 0)^* : H^n(K', L'; A) → H^n(K, L; A)`. -/
theorem cohomologyMap_eq_of_seqContiguous {R : Type v} [CommRing R]
    (hFL : ∀ k ⦃s : Finset ι⦄, s ∈ L → s.image (F k) ∪ s.image (F (k + 1)) ∈ L')
    (hfL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') (A : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyMap (relChainComplexMap R f hfL) A n =
      cohomologyMap (relChainComplexMap R (F 0) (RelChain.mapsTo_left (hFL 0))) A n :=
  ((seqRelChainHomotopy R hFL f hfL hN hF).linearYonedaFunctorMap R A).homologyMap_eq n

end Relative

end TopComb.Smith
