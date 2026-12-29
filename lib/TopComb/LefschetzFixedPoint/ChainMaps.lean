module

public import TopComb.CohenMacaulay.Homology
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Lefschetz numbers of chain maps of simplicial complexes

A chain map between the simplicial chain complexes of two simplicial complexes need not come from a
simplicial map. The chains are those of `TopComb.SetChain`, with coefficients in a commutative ring
`R`; a chain of dimension `q` is supported on the faces with `q + 1` vertices.

## Main definitions and results

* `TopComb.IsSimplicialChainMap`: chain maps, as families of linear maps.
* `TopComb.chainTrace`: the trace of an endomorphism of the chains with a given number of vertices,
  the sum of its diagonal coefficients (`TopComb.trace_eq_chainTrace`).
* `TopComb.chainLefschetzNumber`: the alternating sum of the traces of a chain map.
* `TopComb.sum_chainTrace_eq_one`: if the reduced homology of `K` vanishes in the dimensions below
  `N` and a chain map is zero on the `N`-chains and preserves the sum of the coefficients of a
  `0`-chain, then the alternating sum of its traces in the dimensions below `N` is `1`.
* `TopComb.chainLefschetzNumber_eq_one_of_cone`: **a chain map from a simplicial cone to itself that
  maps vertices to vertices has the Lefschetz number `1`**.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math. 147
  (2002), 671–691, Lemma 6.1.
-/

noncomputable section

open Finset Finsupp PreAbstractSimplicialComplex

namespace TopComb

open SetChain

variable {R : Type*} [CommRing R]

/-! ### Traces -/

private theorem comp_single_apply {X Y : Type*} {B : Set Y} (hB : B.Finite)
    {U : (X →₀ R) →ₗ[R] (Y →₀ R)} (V : (Y →₀ R) →ₗ[R] (X →₀ R)) {x : X}
    (hU : U (single x 1) ∈ Finsupp.supported R R B) :
    V (U (single x 1)) x = ∑ y ∈ hB.toFinset, U (single x 1) y * V (single y 1) x := by
  have hsub : (U (single x 1)).support ⊆ hB.toFinset := fun y hy =>
    hB.mem_toFinset.2 (hU (Finset.mem_coe.2 hy))
  conv_lhs => rw [← Finsupp.sum_single (U (single x 1)), Finsupp.sum_of_support_subset _ hsub _
    fun _ _ => single_zero _, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The sum of the diagonal coefficients of a product of two maps between free modules does not
depend on the order of the factors. -/
theorem finsum_mem_comp_comm {X Y : Type*} {A : Set X} {B : Set Y} (hA : A.Finite) (hB : B.Finite)
    {U : (X →₀ R) →ₗ[R] (Y →₀ R)} {V : (Y →₀ R) →ₗ[R] (X →₀ R)}
    (hU : ∀ x ∈ A, U (single x 1) ∈ Finsupp.supported R R B)
    (hV : ∀ y ∈ B, V (single y 1) ∈ Finsupp.supported R R A) :
    ∑ᶠ x ∈ A, V (U (single x 1)) x = ∑ᶠ y ∈ B, U (V (single y 1)) y := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Finset.sum_congr rfl fun x hx => comp_single_apply hB V (hU x (hA.mem_toFinset.1 hx)),
    Finset.sum_congr rfl fun y hy => comp_single_apply hA U (hV y (hB.mem_toFinset.1 hy)),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

section Trace

variable {α : Type*} (S : Set (Finset α)) (n : ℕ) (T : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R))

theorem finite_faces {S : Set (Finset α)} (hS : S.Finite) (n : ℕ) :
    (faces S n).Finite := hS.subset fun _ h => h.1

/-- The sum of the diagonal coefficients of an endomorphism `T` on the faces of `S` with `n`
vertices. If `T` maps chains on these faces to chains on these faces, this is the trace. -/
def chainTrace : R := ∑ᶠ s ∈ faces S n, T (single s 1) s

variable {S n T}

theorem trace_eq_chainTrace (hS : (faces S n).Finite)
    (hT : ∀ c ∈ Finsupp.supported R R (faces S n), T c ∈ Finsupp.supported R R (faces S n)) :
    LinearMap.trace R (Finsupp.supported R R (faces S n)) (T.restrict hT) = chainTrace S n T := by
  classical
  have := hS.fintype
  let b : Module.Basis (faces S n) R (Finsupp.supported R R (faces S n)) :=
    ⟨Finsupp.supportedEquivFinsupp _⟩
  have hb (s : faces S n) : (b s : Finset α →₀ R) = single s.1 1 :=
    Finsupp.supportedEquivFinsupp_symm_single (R := R) (M := R) (faces S n) s 1
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace, chainTrace,
    finsum_mem_eq_finite_toFinset_sum _ hS]
  refine sum_bij (fun s _ => s.1) (fun s _ => hS.mem_toFinset.2 s.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun s hs => ⟨⟨s, hS.mem_toFinset.1 hs⟩, mem_univ _, rfl⟩) fun s _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change T (b s : Finset α →₀ R) s.1 = _
  rw [hb]

theorem chainTrace_congr {T' : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)}
    (h : ∀ c, supp R S n c → T c = T' c) : chainTrace S n T = chainTrace S n T' :=
  finsum_mem_congr rfl fun s hs => by rw [h _ (Finsupp.single_mem_supported R _ hs)]

theorem chainTrace_add (hS : S.Finite) (T T' : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)) :
    chainTrace S n (T + T') = chainTrace S n T + chainTrace S n T' :=
  finsum_mem_add_distrib (finite_faces hS n)

@[simp] theorem chainTrace_zero :
    chainTrace S n (0 : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)) = 0 := by
  simp [chainTrace]

/-- `tr (V U) = tr (U V)` for maps between the chains of two complexes. -/
theorem chainTrace_comp_comm {β : Type*} {S' : Set (Finset β)} {m : ℕ} (hS : S.Finite)
    (hS' : S'.Finite) {U : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R)}
    {V : (Finset β →₀ R) →ₗ[R] (Finset α →₀ R)} (hU : ∀ c, supp R S n c → supp R S' m (U c))
    (hV : ∀ c, supp R S' m c → supp R S n (V c)) :
    chainTrace S n (V ∘ₗ U) = chainTrace S' m (U ∘ₗ V) :=
  finsum_mem_comp_comm (finite_faces hS n) (finite_faces hS' m)
    (fun _ hs => hU _ (Finsupp.single_mem_supported R _ hs))
    fun _ hs => hV _ (Finsupp.single_mem_supported R _ hs)

end Trace

/-! ### Chain maps -/

variable {α β : Type*} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

theorem faces_augFaces_succ (q : ℕ) : faces (augFaces K) (q + 1) = faces K.faces (q + 1) := by
  ext s
  refine and_congr_left fun hs => mem_augFaces_of_nonempty (card_pos.1 ?_)
  omega

theorem supp_augFaces_succ {q : ℕ} {c : Finset α →₀ R} :
    supp R (augFaces K) (q + 1) c ↔ supp R K.faces (q + 1) c := by
  rw [supp, supp, faces_augFaces_succ]

theorem finite_augFaces (hK : K.faces.Finite) : (augFaces K).Finite :=
  ((Set.finite_singleton ∅).union hK).subset fun _ h => h

variable [LinearOrder α] [LinearOrder β]

variable (K L) in
/-- **Chain maps** between the simplicial chain complexes of `K` and `L`: linear maps `φ q` that map
`q`-chains of `K` to `q`-chains of `L` and that commute with the boundary maps in the dimensions
`q ≥ 1`. Here a `q`-chain is supported on the faces with `q + 1` vertices. The values of `φ q` on
other chains have no meaning. -/
structure IsSimplicialChainMap (φ : ℕ → (Finset α →₀ R) →ₗ[R] (Finset β →₀ R)) : Prop where
  /-- The image of a `q`-chain is a `q`-chain. -/
  supp_map : ∀ q c, supp R K.faces (q + 1) c → supp R L.faces (q + 1) (φ q c)
  /-- The maps commute with the boundary maps. -/
  bd_map : ∀ q c, supp R K.faces (q + 2) c → bd R (φ (q + 1) c) = φ q (bd R c)

omit [LinearOrder α] in
variable (K) in
/-- The Lefschetz number `∑ (-1)^q tr (φ q)` of a chain map from `K` to itself. -/
def chainLefschetzNumber (φ : ℕ → (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)) : R :=
  ∑ᶠ q : ℕ, (-1) ^ q * chainTrace K.faces (q + 1) (φ q)

omit [LinearOrder α] in
theorem chainLefschetzNumber_eq_sum {N : ℕ} (hN : ∀ s ∈ K, s.card ≤ N)
    (φ : ℕ → (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)) :
    chainLefschetzNumber K φ = ∑ q ∈ range N, (-1) ^ q * chainTrace K.faces (q + 1) (φ q) := by
  refine finsum_eq_finsetSum_of_support_subset _ fun q hq => ?_
  by_contra hqN
  refine hq ?_
  have : faces K.faces (q + 1) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
    have := hN s hs.1
    have := hs.2
    simp only [coe_range, Set.mem_Iio] at hqN
    omega
  simp [chainTrace, this]

/-- A linear map that maps vertices to vertices preserves the sums of the coefficients of
`0`-chains, which are the boundaries of these chains in the augmented chain complex. -/
theorem bd_map_eq_of_vertices {f : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R)}
    (hf : ∀ x, {x} ∈ K → ∃ y, {y} ∈ L ∧ f (single {x} 1) = single {y} 1) {c : Finset α →₀ R}
    (hc : supp R K.faces 1 c) (e : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R))
    (he : e (single ∅ 1) = single ∅ 1) :
    bd R (f c) = e (bd R c) := by
  have hle : Finsupp.supported R R (faces K.faces 1) ≤ LinearMap.eqLocus (bd R ∘ₗ f)
      (e ∘ₗ bd R) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 hs'
    obtain ⟨y, -, hy⟩ := hf x hs
    change bd R (f (single {x} 1)) = e (bd R (single {x} 1))
    rw [hy, bd_single_singleton, bd_single_singleton, he]
  exact hle hc

/-- **Lefschetz numbers and acyclic complexes.** Let `K` be a finite complex whose reduced homology
vanishes in the dimensions `-1, …, N - 1`. Let `φ` be a chain map from `K` to itself that preserves
the sums of the coefficients of `0`-chains and that is zero on the `N`-chains. Then the alternating
sum of the traces of `φ` in the dimensions `0, …, N - 1` is `1`. -/
theorem sum_chainTrace_eq_one (hK : K.faces.Finite) {N : ℕ} (hac : IsAcyclicBelow R K (N + 1))
    {φ : ℕ → (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)} (hφ : IsSimplicialChainMap K K φ)
    (haug : ∀ c, supp R K.faces 1 c → bd R (φ 0 c) = bd R c)
    (htop : ∀ c, supp R K.faces (N + 1) c → φ N c = 0) :
    ∑ q ∈ range N, (-1) ^ q * chainTrace K.faces (q + 1) (φ q) = 1 := by
  obtain ⟨h, h₁, h₂, -⟩ := exists_contraction augFaces_down (hac _)
  let H := linearCombination R h
  have hH : ∀ {n}, n < N + 1 → ∀ {c}, supp R (augFaces K) n c → supp R (augFaces K) (n + 1) (H c) :=
    fun hn _ hc => supp_linearCombination h₁ hn hc
  have hbd : ∀ {n}, n < N + 1 → ∀ {c}, supp R (augFaces K) n c →
      bd R (H c) = c - H (bd R c) := fun hn _ hc => bd_linearCombination_eq h₂ hn hc
  have hS := finite_augFaces hK
  have hφs : ∀ {q c}, supp R (augFaces K) (q + 1) c → supp R (augFaces K) (q + 1) (φ q c) :=
    fun hc => supp_augFaces_succ.2 (hφ.supp_map _ _ (supp_augFaces_succ.1 hc))
  let b : ℕ → R := fun m => chainTrace (augFaces K) m (bd R ∘ₗ φ m ∘ₗ H)
  have hb : ∀ q < N, chainTrace K.faces (q + 1) (φ q) = b (q + 1) + b q := by
    intro q hq
    have h₃ : chainTrace (augFaces K) (q + 1) (φ q) = chainTrace (augFaces K) (q + 1)
        (bd R ∘ₗ φ (q + 1) ∘ₗ H + (φ q ∘ₗ H) ∘ₗ bd R) := by
      refine chainTrace_congr fun c hc => ?_
      change φ q c = bd R (φ (q + 1) (H c)) + φ q (H (bd R c))
      rw [hφ.bd_map _ _ (supp_augFaces_succ.1 (hH (by omega) hc)), hbd (by omega) hc, ← map_add,
        sub_add_cancel]
    have h₄ : chainTrace (augFaces K) (q + 1) (φ q) = chainTrace K.faces (q + 1) (φ q) := by
      rw [chainTrace, chainTrace, faces_augFaces_succ]
    rw [← h₄, h₃, chainTrace_add hS, chainTrace_comp_comm (m := q) hS hS
      (fun c hc => supp_bd R augFaces_down hc) fun c hc => hφs (c := H c) (hH (by omega) hc)]
  have hb₀ : b 0 = 1 := by
    have hf : faces (augFaces K) 0 = {∅} := by
      ext s
      constructor
      · exact fun hs => card_eq_zero.1 hs.2
      · rintro rfl
        exact ⟨empty_mem_augFaces, card_empty⟩
    have hs : supp R (augFaces K) 0 (single ∅ (1 : R)) :=
      Finsupp.single_mem_supported R _ ⟨empty_mem_augFaces, card_empty⟩
    change ∑ᶠ s ∈ faces (augFaces K) 0, bd R (φ 0 (H (single s 1))) s = 1
    rw [hf, finsum_mem_singleton, haug _ (supp_augFaces_succ.1 (hH (by omega) hs)),
      hbd (by omega) hs]
    simp [bd_single, bdFace]
  have hbN : b N = 0 := by
    refine (chainTrace_congr (T' := 0) fun c hc => ?_).trans chainTrace_zero
    change bd R (φ N (H c)) = 0
    rw [htop _ (supp_augFaces_succ.1 (hH (by omega) hc)), map_zero]
  have hsum : ∀ n, ∑ q ∈ range n, (-1) ^ q * (b (q + 1) + b q) = b 0 - (-1) ^ n * b n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [Finset.sum_congr rfl fun q hq => by rw [hb q (mem_range.1 hq)], hsum, hb₀, hbN, mul_zero,
    sub_zero]

/-! ### Cones -/

/-- The reduced homology of a simplicial cone vanishes: if `v` is the apex, then the chain `v * z`
has the boundary `z` for every cycle `z`. -/
theorem isAcyclicBelow_of_cone [DecidableEq α] {v : α} (hv : {v} ∈ K) (hK : ∀ s ∈ K, insert v s ∈ K)
    (m : ℕ) : IsAcyclicBelow R K m := by
  rw [isAcyclicBelow_iff]
  obtain rfl := Subsingleton.elim ‹DecidableEq α› LinearOrder.toDecidableEq
  intro j _ z hz hbz
  refine ⟨cone R v z, ?_, by rw [bd_cone_eq, hbz, map_zero, sub_zero]⟩
  rw [supp_iff] at hz ⊢
  intro s hs
  obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  obtain ⟨htK, htc⟩ := hz t ht
  refine ⟨.inr ?_, by rw [card_insert_of_notMem hvt, htc]⟩
  rcases htK with rfl | htK
  · exact hv
  · exact hK t htK

/-- **Lefschetz numbers of chain maps of cones.** Let `K` be a finite simplicial cone with the apex
`v`: the simplex `{v}` belongs to `K`, and `s ∪ {v}` belongs to `K` for every `s ∈ K`. A chain map
from `K` to itself that maps vertices to vertices has the Lefschetz number `1`. Lemma 3.1 of
arXiv:2612.13068 (Ziegler, Lemma 6.1), for all commutative rings of coefficients. -/
theorem chainLefschetzNumber_eq_one_of_cone [DecidableEq α] (hfin : K.faces.Finite) {v : α}
    (hv : {v} ∈ K) (hK : ∀ s ∈ K, insert v s ∈ K)
    {φ : ℕ → (Finset α →₀ R) →ₗ[R] (Finset α →₀ R)} (hφ : IsSimplicialChainMap K K φ)
    (hvert : ∀ x, {x} ∈ K → ∃ y, {y} ∈ K ∧ φ 0 (single {x} 1) = single {y} 1) :
    chainLefschetzNumber K φ = 1 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ K, s.card ≤ N := by
    obtain ⟨N, hN⟩ := (hfin.image card).bddAbove
    exact ⟨N, fun s hs => hN ⟨s, hs, rfl⟩⟩
  rw [chainLefschetzNumber_eq_sum hN]
  refine sum_chainTrace_eq_one hfin (isAcyclicBelow_of_cone hv hK _) hφ
    (fun c hc => bd_map_eq_of_vertices hvert hc LinearMap.id rfl) fun c hc => ?_
  have : c = 0 := by
    ext s
    by_contra hs
    obtain ⟨h₁, h₂⟩ := (supp_iff R).1 hc s hs
    have := hN s h₁
    omega
  rw [this, map_zero]

end TopComb
