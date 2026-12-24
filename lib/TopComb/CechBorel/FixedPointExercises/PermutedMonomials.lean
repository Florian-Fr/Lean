module

public import TopComb.Algebra.ExteriorIntegral
public import TopComb.Algebra.BorelProjectiveGenerator
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Involutions of exterior algebras over `ℤ₂`

Let `Θ` be an involution of a commutative algebra `A` over `ℤ₂` that is an exterior algebra on the
generators `c₁, …, c_k, Θc₁, …, Θc_k`. The monomials in these generators are a basis that `Θ`
permutes, so an invariant element is a combination of the products of the elements `cᵢ Θcᵢ` and of
an element `y + Θy` (`mem_span_of_involution`).

* `exists_involution_basis`: an involution of a vector space `V` over `ℤ₂` of dimension `2k` whose
  space of invariants has dimension `k` has a basis of the form `cᵢ, Θcᵢ`.
* `bijective_exteriorMap_of_linearIndependent`: any basis of the space of generators generates an
  exterior algebra.
* `finrank_quotient_range_le`: a bound for the ranks in an exact sequence of the type of the Gysin
  sequence `Bₙ → Aₙ → Aₙ₊₁ → Bₙ₊₁`.
-/

@[expose] public section

noncomputable section

open DirectSum Finset Module

namespace TopComb

section Basis

/-- **Free involutions of vector spaces over `ℤ₂`**: if the involution `T` of `V`, `dim V = 2k`, has
a space of invariants of dimension `k`, there are `c₁, …, c_k ∈ V` such that the `cᵢ` and `T cᵢ` are
a basis of `V`. -/
theorem exists_involution_basis {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (T : V →ₗ[ZMod 2] V) (hT : ∀ x, T (T x) = x) {k : ℕ}
    (hV : finrank (ZMod 2) V = k + k)
    (hk : finrank (ZMod 2) (LinearMap.ker (LinearMap.id + T)) = k) :
    ∃ c : Fin k → V, LinearIndependent (ZMod 2) (Fin.append c (T ∘ c)) := by
  have h2 : ∀ x : V, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  let N : V →ₗ[ZMod 2] V := LinearMap.id + T
  have hN : ∀ x, N x = x + T x := fun _ => rfl
  have hNT : ∀ x, N (T x) = N x := fun x => by rw [hN, hN, hT, add_comm]
  have hNN : ∀ x, N (N x) = 0 := fun x => by rw [hN x, map_add, hNT, h2]
  have hr : finrank (ZMod 2) (LinearMap.range N) = k := by
    have := N.finrank_range_add_finrank_ker
    have h : finrank (ZMod 2) (LinearMap.ker N) = k := hk
    omega
  let b := finBasisOfFinrankEq (ZMod 2) (LinearMap.range N) hr
  choose c hc using fun i => (b i).2
  have hind : ∀ a : Fin k → ZMod 2, ∑ i, a i • N (c i) = 0 → a = 0 := by
    intro a ha
    refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent a (Subtype.ext ?_))
    rw [Submodule.coe_sum, Submodule.coe_zero, ← ha]
    exact sum_congr rfl fun i _ => by rw [Submodule.coe_smul, hc]
  refine ⟨c, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply] at hg
  have h1 : (fun i => g (Fin.castAdd k i) + g (Fin.natAdd k i)) = 0 := hind _ (by
    have h := congrArg N hg
    rw [map_add, map_sum, map_sum, map_zero] at h
    rw [← h, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [map_smul, map_smul, hNT, add_smul])
  have h3 : ∀ i, g (Fin.natAdd k i) = g (Fin.castAdd k i) := fun i =>
    (CharTwo.add_eq_zero.1 (congrFun h1 i)).symm
  have h4 : (fun i => g (Fin.castAdd k i)) = 0 := hind _ (by
    rw [← hg, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [h3, hN, smul_add])
  exact Fin.addCases (fun i => congrFun h4 i) fun i => (h3 i).trans (congrFun h4 i)

end Basis

section Invariants

/-- **Invariants of a permutation module over `ℤ₂`**: if the involution `Θ` permutes the elements of
a basis by the involution `σ`, every invariant element is the sum of a combination of the basis
elements fixed by `σ` and of an element `x + Θx`. -/
theorem mem_span_fixed_of_permutation {ι H : Type*} [Finite ι] [AddCommGroup H] [Module (ZMod 2) H]
    (b : Basis ι (ZMod 2) H) (Θ : H →ₗ[ZMod 2] H) (σ : ι → ι) (hσ : ∀ a, σ (σ a) = a)
    (hΘ : ∀ a, Θ (b a) = b (σ a)) {y : H} (hy : Θ y = y) :
    y ∈ Submodule.span (ZMod 2) (b '' {a | σ a = a}) ⊔ LinearMap.range (LinearMap.id + Θ) := by
  classical
  have := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hc : ∀ a, b.repr y (σ a) = b.repr y a := by
    intro a
    have h : Θ y = ∑ a, b.repr y (σ a) • b a := by
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum]
      refine sum_nbij' σ σ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun a _ => hσ a)
        (fun a _ => hσ a) fun a _ => by rw [map_smul, hΘ, hσ]
    have h1 := congrArg (fun z => b.repr z a) (h.symm.trans hy)
    exact (congrFun (b.repr_sum_self fun a => b.repr y (σ a)) a).symm.trans h1
  let z : H := ∑ a with a < σ a, b.repr y a • b a
  have hz : Θ z = ∑ a with σ a < a, b.repr y a • b a := by
    rw [map_sum]
    refine sum_nbij' σ σ (fun a ha => ?_) (fun a ha => ?_) (fun a _ => hσ a) (fun a _ => hσ a)
      fun a _ => by rw [map_smul, hΘ, hc]
    · simpa [hσ] using ha
    · simpa [hσ] using ha
  have hsum : y = (∑ a with σ a = a, b.repr y a • b a) + (z + Θ z) := by
    rw [hz]
    conv_lhs => rw [← b.sum_repr y]
    rw [← sum_filter_add_sum_filter_not univ (fun a => σ a = a)]
    refine congrArg (_ + ·) ?_
    rw [← sum_filter_add_sum_filter_not _ (fun a => a < σ a), filter_filter, filter_filter]
    refine congrArg₂ (· + ·) (sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl)
      (sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl)
    · exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
    · exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) h.1, fun h => ⟨h.ne, h.not_gt⟩⟩
  rw [hsum]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a, (mem_filter.1 ha).2, rfl⟩)) ⟨z, rfl⟩

end Invariants

section Exterior

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] (hcomm : ∀ x y : A, x * y = y * x)
  (Θ : A →ₐ[ZMod 2] A) {k : ℕ} {c : Fin k → A} (hΘ : ∀ i, Θ (Θ (c i)) = c i)
  (hg : IsAnticommuting (Fin.append c (Θ ∘ c)))
  (hb : Function.Bijective (exteriorMap (ZMod 2) hg))

include hcomm in
/-- In a commutative algebra the elements of the basis are products of generators. -/
theorem exteriorMap_extBasis_eq_prod {m : ℕ} {f : Fin m → A} (hf : IsAnticommuting f)
    (s : Finset (Fin m)) :
    letI : CommRing A := { ‹Ring A› with mul_comm := hcomm }
    exteriorMap (ZMod 2) hf (extBasis (ZMod 2) m s) = ∏ i ∈ s, f i := by
  let _ : CommRing A := { ‹Ring A› with mul_comm := hcomm }
  rw [exteriorMap_extBasis]
  refine (List.prod_ofFn (f := fun i => f (s.orderEmbOfFin rfl i))).trans ?_
  conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl]
  rw [prod_map]
  rfl

include hcomm hΘ hb in
/-- **Invariants of an involution of an exterior algebra** on `c₁, …, c_k, Θc₁, …, Θc_k`: they are
sums of a combination of products of the elements `cᵢ Θcᵢ` and of an element `x + Θx`. -/
theorem mem_span_of_involution {y : A} (hy : Θ y = y) :
    y ∈ Submodule.span (ZMod 2) (Set.range fun I : Finset (Fin k) =>
      (I.toList.map fun i => c i * Θ (c i)).prod) ⊔
        LinearMap.range (LinearMap.id + Θ.toLinearMap) := by
  classical
  let _ : CommRing A := { ‹Ring A› with mul_comm := hcomm }
  let e₀ : Fin (k + k) → Fin (k + k) := Fin.append (Fin.natAdd k) (Fin.castAdd k)
  have he₁ : ∀ i, e₀ (Fin.castAdd k i) = Fin.natAdd k i := Fin.append_left _ _
  have he₂ : ∀ i, e₀ (Fin.natAdd k i) = Fin.castAdd k i := Fin.append_right _ _
  have hee : Function.Involutive e₀ :=
    Fin.addCases (fun i => by rw [he₁, he₂]) fun i => by rw [he₂, he₁]
  let e : Fin (k + k) ≃ Fin (k + k) := hee.toPerm
  let b : Basis (Finset (Fin (k + k))) (ZMod 2) A :=
    (extBasis (ZMod 2) (k + k)).map
      (LinearEquiv.ofBijective (exteriorMap (ZMod 2) hg).toLinearMap hb)
  have hbs : ∀ s, b s = ∏ i ∈ s, Fin.append c (Θ ∘ c) i := fun s =>
    exteriorMap_extBasis_eq_prod hcomm hg s
  have hΘe : ∀ i, Θ (Fin.append c (Θ ∘ c) i) = Fin.append c (Θ ∘ c) (e₀ i) :=
    Fin.addCases (fun i => by rw [he₁, Fin.append_left, Fin.append_right]; rfl) fun i => by
      rw [he₂, Fin.append_left, Fin.append_right]
      exact hΘ i
  have h := mem_span_fixed_of_permutation b Θ.toLinearMap (fun s => s.map e.toEmbedding)
    (fun s => by
      rw [map_map]
      conv_rhs => rw [← map_refl (s := s)]
      exact congrArg (s.map ·) (Function.Embedding.ext hee)) (fun s => by
      rw [hbs, hbs, prod_map]
      exact (map_prod Θ _ _).trans (prod_congr rfl fun i _ => hΘe i)) hy
  refine (sup_le_sup_right (Submodule.span_mono ?_) _ :
    Submodule.span (ZMod 2) (b '' {s | s.map e.toEmbedding = s}) ⊔ _ ≤ _) h
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ i, e₀ i ∈ s ↔ i ∈ s := fun i => by
    conv_lhs => rw [← (hs : s.map e.toEmbedding = s)]
    exact mem_map' e.toEmbedding
  refine ⟨univ.filter fun i => Fin.castAdd k i ∈ s, ?_⟩
  refine (prod_map_toList _ _).trans ((hbs s).trans ?_).symm
  have h1 : ∏ i ∈ s, Fin.append c (Θ ∘ c) i =
      ∏ i, if i ∈ s then Fin.append c (Θ ∘ c) i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h1, Fin.prod_univ_add, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h2 : Fin.natAdd k i ∈ s ↔ Fin.castAdd k i ∈ s := by rw [← hs' (Fin.castAdd k i), he₁]
  rw [Fin.append_left, Fin.append_right]
  by_cases hi : Fin.castAdd k i ∈ s
  · rw [ite_eq_left hi, ite_eq_left (h2.2 hi), ite_eq_left hi]
    rfl
  · rw [ite_eq_right hi, ite_eq_right fun h => hi (h2.1 h), ite_eq_right hi, one_mul]

include hcomm hb in
/-- The product of `c₁ ⋯ c_k` and its image is not zero. -/
theorem prod_mul_ne_zero_of_involution : (List.ofFn c).prod * Θ (List.ofFn c).prod ≠ 0 := by
  let _ : CommRing A := { ‹Ring A› with mul_comm := hcomm }
  have h := (map_ne_zero_iff _ hb.1).2 ((extBasis (ZMod 2) (k + k)).ne_zero univ)
  rw [exteriorMap_extBasis_eq_prod hcomm hg] at h
  refine ne_of_eq_of_ne ?_ h
  rw [Fin.prod_univ_add, map_list_prod, List.map_ofFn]
  simp only [Fin.append_left, Fin.append_right]
  exact congrArg₂ (· * ·) List.prod_ofFn List.prod_ofFn

end Exterior

section Generators

variable {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [GRing V] [GAlgebra K V] {m n : ℕ}

/-- **Change of generators of an exterior algebra**: if `⨁ᵢ Vᵢ` is an exterior algebra on
`a₁, …, a_m ∈ Vₙ`, then it is one on every linearly independent family `b₁, …, b_m` in the span of
the `aᵢ`. -/
theorem bijective_exteriorMap_of_linearIndependent {a b : Fin m → V n}
    (ha : IsAnticommuting fun i => DirectSum.of V n (a i))
    (hb : Function.Bijective (exteriorMap K ha))
    (hs : ∀ i, b i ∈ Submodule.span K (Set.range a)) (hl : LinearIndependent K b) :
    ∃ hb' : IsAnticommuting fun i => DirectSum.of V n (b i),
      Function.Bijective (exteriorMap K hb') := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (hs i)
  have hι : ∀ d : Fin m → K, exteriorMap K ha (ExteriorAlgebra.ι K d) =
      DirectSum.of V n (∑ i, d i • a i) := fun d => by
    rw [exteriorMap_ι, Fintype.linearCombination_apply, map_sum]
    exact sum_congr rfl fun i _ => ((DirectSum.lof K ℕ V n).map_smul _ _).symm
  have hcb : ∀ i, exteriorMap K ha (ExteriorAlgebra.ι K (c i)) = DirectSum.of V n (b i) :=
    fun i => (hι _).trans (congrArg _ (hc i))
  let L : (Fin m → K) →ₗ[K] Fin m → K := Fintype.linearCombination K c
  have hE : ∀ i, (exteriorMap K ha).comp (ExteriorAlgebra.map L)
      (ExteriorAlgebra.ι K (Pi.single i 1)) = DirectSum.of V n (b i) := fun i => by
    rw [AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, Fintype.linearCombination_apply_single,
      one_smul, hcb]
  have hb' := isAnticommuting_of_algHom _ hE
  refine ⟨hb', ?_⟩
  rw [← eq_exteriorMap hb' _ hE]
  have hLi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun d hd => ?_
    refine funext (Fintype.linearIndependent_iff.1 hl d ?_)
    have h : ∑ i, d i • b i = ∑ j, L d j • a j := by
      simp only [L, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, sum_smul,
        ← hc, smul_sum, smul_smul, smul_eq_mul]
      exact sum_comm
    rw [h, hd]
    simp
  have hLs := LinearMap.surjective_of_injective hLi
  let Le := LinearEquiv.ofBijective L ⟨hLi, hLs⟩
  refine hb.comp (Function.bijective_iff_has_inverse.2
    ⟨ExteriorAlgebra.map Le.symm.toLinearMap, fun x => ?_, fun x => ?_⟩)
  · refine (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map L Le.symm.toLinearMap) x).trans ?_
    rw [show Le.symm.toLinearMap ∘ₗ L = LinearMap.id from
      LinearMap.ext Le.symm_apply_apply, ExteriorAlgebra.map_id]
    rfl
  · refine (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map Le.symm.toLinearMap L) x).trans ?_
    rw [show L ∘ₗ Le.symm.toLinearMap = LinearMap.id from
      LinearMap.ext Le.apply_symm_apply, ExteriorAlgebra.map_id]
    rfl

omit [∀ i, Module K (V i)] [GAlgebra K V] in
/-- A product of `l` elements of degree `n` has degree `l n`. -/
theorem exists_of_eq_list_prod {ι : Type*} (a : ι → V n) (l : List ι) {N : ℕ}
    (hN : l.length * n = N) :
    ∃ y : V N, (l.map fun i => DirectSum.of V n (a i)).prod = DirectSum.of V N y := by
  induction l generalizing N with
  | nil =>
    obtain rfl : 0 = N := by simpa using hN
    exact ⟨GradedMonoid.GOne.one, rfl⟩
  | cons i l ih =>
    obtain ⟨y, hy⟩ := ih rfl
    obtain rfl : n + l.length * n = N := by
      rw [← hN, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨_, by rw [List.map_cons, List.prod_cons, hy, DirectSum.of_mul_of]⟩

variable {a : Fin m → V n} (ha : IsAnticommuting fun i => DirectSum.of V n (a i))
  (hb : Function.Bijective (exteriorMap K ha))

/-- The basis elements of the exterior algebra are homogeneous. -/
theorem exists_exteriorMap_extBasis (s : Finset (Fin m)) {N : ℕ} (hN : #s * n = N) :
    ∃ y : V N, exteriorMap K ha (extBasis K m s) = DirectSum.of V N y := by
  obtain ⟨y, hy⟩ := exists_of_eq_list_prod a (List.ofFn fun i => s.orderEmbOfFin rfl i)
    (by rw [List.length_ofFn, hN])
  rw [List.map_ofFn] at hy
  exact ⟨y, (exteriorMap_extBasis ha s).trans hy⟩

include hb in
/-- The elements of degree `N` are combinations of the products of `j` generators with
`j n = N`. -/
theorem of_mem_span_extBasis {N : ℕ} (y : V N) : DirectSum.of V N y ∈ Submodule.span K
    ((fun s => exteriorMap K ha (extBasis K m s)) '' {s | #s * n = N}) := by
  classical
  obtain ⟨z, hz⟩ := hb.2 (DirectSum.of V N y)
  have h : DirectSum.of V N y = degreePart K V N (exteriorMap K ha z) := by
    rw [hz, degreePart_of_same]
  rw [h, ← (extBasis K m).sum_repr z, map_sum, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨w, hw⟩ := exists_exteriorMap_extBasis (K := K) ha s rfl
  by_cases hs : #s * n = N
  · subst hs
    rw [hw, degreePart_of_same, ← hw]
    exact Submodule.subset_span ⟨s, rfl, rfl⟩
  · rw [hw, degreePart_of_ne (Ne.symm hs)]
    exact Submodule.zero_mem _

include hb in
/-- `V_N = 0` if `N` is not one of the numbers `0, n, …, m n`. -/
theorem subsingleton_of_exteriorMap {N : ℕ} (hN : ∀ j ≤ m, j * n ≠ N) : Subsingleton (V N) := by
  refine subsingleton_of_forall_eq 0 fun y => DirectSum.of_injective N ?_
  have h := of_mem_span_extBasis ha hb y
  rw [show {s : Finset (Fin m) | #s * n = N} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun s hs =>
    hN _ (card_finset_fin_le s) hs, Set.image_empty, Submodule.span_empty] at h
  exact ((Submodule.mem_bot K).1 h).trans (map_zero _).symm

include hb in
/-- The generators are a basis of `Vₙ`, `n ≥ 1`. -/
theorem span_eq_top_of_exteriorMap (hn : 1 ≤ n) :
    Submodule.span K (Set.range a) = ⊤ ∧ LinearIndependent K a := by
  classical
  have hs1 : ∀ i, exteriorMap K ha (extBasis K m {i}) = DirectSum.of V n (a i) := fun i => by
    rw [exteriorMap_extBasis]
    have h : ∀ (j : ℕ) (h : #({i} : Finset (Fin m)) = j) (_ : j = 1), (List.ofFn fun l : Fin j =>
        DirectSum.of V n (a (({i} : Finset (Fin m)).orderEmbOfFin h l))).prod =
          DirectSum.of V n (a i) := by
      rintro _ h rfl
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
      rw [mem_singleton.1 (orderEmbOfFin_mem _ h 0)]
    exact h _ rfl (card_singleton i)
  have hinj : Function.Injective (DirectSum.lof K ℕ V n) := DirectSum.of_injective n
  constructor
  · refine eq_top_iff.2 fun y _ => ?_
    have h := of_mem_span_extBasis ha hb y
    have h2 : Submodule.span K ((fun s => exteriorMap K ha (extBasis K m s)) '' {s | #s * n = n}) ≤
        (Submodule.span K (Set.range a)).map (DirectSum.lof K ℕ V n) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨i, rfl⟩ := card_eq_one.1 (Nat.eq_of_mul_eq_mul_right hn
        ((hs : #s * n = n).trans (one_mul n).symm))
      exact ⟨a i, Submodule.subset_span ⟨i, rfl⟩, (hs1 i).symm⟩
    obtain ⟨z, hz, hzy⟩ := h2 h
    rwa [← hinj hzy]
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 : exteriorMap K ha (∑ i, g i • extBasis K m {i}) = 0 := by
      rw [map_sum, ← map_zero (DirectSum.lof K ℕ V n), ← hg, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, hs1, map_smul]; rfl
    have h1 : ∑ i, g i • extBasis K m {i} = 0 := (map_eq_zero_iff _ hb.1).1 h0
    exact Fintype.linearIndependent_iff.1 ((extBasis K m).linearIndependent.comp _
      (singleton_injective)) g h1 i

include hb in
/-- The top degree `m n`, `n ≥ 1`, has rank one. -/
theorem finrank_top_of_exteriorMap (hn : 1 ≤ n) : finrank K (V (m * n)) = 1 := by
  classical
  obtain ⟨y, hy⟩ := exists_exteriorMap_extBasis (K := K) ha univ (N := m * n)
    (by rw [card_univ, Fintype.card_fin])
  have hy0 : y ≠ 0 := fun h => (extBasis K m).ne_zero univ (hb.1 (by
    rw [hy, h, map_zero, map_zero]))
  refine finrank_eq_one y hy0 fun z => ?_
  have h := of_mem_span_extBasis ha hb z
  rw [show {s : Finset (Fin m) | #s * n = m * n} = {univ} from Set.ext fun s => ⟨fun hs =>
    card_eq_iff_eq_univ s |>.1 ((Nat.eq_of_mul_eq_mul_right hn hs).trans (Fintype.card_fin m).symm),
    fun hs => by
      rw [Set.mem_singleton_iff.1 hs, Set.mem_ofPred_eq, card_univ, Fintype.card_fin]⟩,
    Set.image_singleton] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  refine ⟨c, DirectSum.of_injective (β := V) (m * n) (Eq.trans ?_ hc)⟩
  rw [hy]
  exact (DirectSum.lof K ℕ V _).map_smul c y

end Generators

section Ranks

variable {K : Type*} [Field K] {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, FiniteDimensional K (A n)]
  (r : ∀ n, A n →ₗ[K] B n) (τ : ∀ n, B n →ₗ[K] A n) (t : ∀ n, A n →ₗ[K] A (n + 1))

/-- **A bound for ranks**: let `t : Aₙ → Aₙ₊₁`, `r : Aₙ → Bₙ` and `τ : Bₙ → Aₙ` be linear maps with
`ker r = im t`, `r` injective on `A₀`, and `t τ = 0`. Suppose that there are elements of the `Aₙ`,
indexed by a finite set `ι`, such that `r(Aₙ)` is contained in the span of the images of the
elements of degree `n` and of `r τ(Bₙ)`. Then `Aₙ / τ(Bₙ)` has rank at most the number of
elements of degree at most `n`. -/
theorem finrank_quotient_range_le (h₀ : Function.Injective (r 0))
    (ht : ∀ n z, r (n + 1) z = 0 → z ∈ LinearMap.range (t n)) (htτ : ∀ n z, t n (τ n z) = 0)
    {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hq : ∀ n, ∃ q : {i // d i = n} → A n, ∀ z, r n z ∈
      Submodule.span K (Set.range fun i => r n (q i)) ⊔ LinearMap.range (r n ∘ₗ τ n)) (n : ℕ) :
    finrank K (A n ⧸ LinearMap.range (τ n)) ≤ #{i | d i ≤ n} := by
  classical
  have key : ∀ (n : ℕ) (S : Submodule K (A n)), (∀ z, r n z = 0 → z ∈ S) →
      finrank K (A n ⧸ LinearMap.range (τ n)) ≤
        finrank K (S.map (LinearMap.range (τ n)).mkQ) + #{i | d i = n} := by
    intro n S hS
    obtain ⟨q, hq⟩ := hq n
    let U := Submodule.span K (Set.range fun i => (LinearMap.range (τ n)).mkQ (q i))
    have h1 : S.map (LinearMap.range (τ n)).mkQ ⊔ U = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨x', hx, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.1 (hq z)
      have hx' : x' ∈ (Submodule.span K (Set.range q)).map (r n) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hx
      obtain ⟨x, hx₁, rfl⟩ := hx'
      have h2 : z - x - τ n y ∈ S := hS _ (by
        rw [map_sub, map_sub, ← h]
        simp)
      have h3 : (LinearMap.range (τ n)).mkQ z = (LinearMap.range (τ n)).mkQ (z - x - τ n y) +
          (LinearMap.range (τ n)).mkQ x := by
        have h4 : (LinearMap.range (τ n)).mkQ (τ n y) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
        rw [map_sub, map_sub, h4]
        abel
      rw [h3]
      refine Submodule.add_mem_sup ⟨_, h2, rfl⟩ ?_
      have h5 : U = (Submodule.span K (Set.range q)).map (LinearMap.range (τ n)).mkQ := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [h5]
      exact ⟨x, hx₁, rfl⟩
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (S.map (LinearMap.range (τ n)).mkQ) U
    rw [h1, finrank_top] at h2
    refine h2.trans (Nat.add_le_add_left ?_ _)
    refine (finrank_range_le_card _).trans_eq ?_
    exact Fintype.card_subtype _
  induction n with
  | zero =>
    refine (key 0 ⊥ fun z hz => (Submodule.mem_bot K).2 (h₀ (hz.trans (map_zero _).symm))).trans ?_
    rw [Submodule.map_bot, finrank_bot, zero_add]
    exact card_le_card fun i hi => by simpa using (mem_filter.1 hi).2.le
  | succ n ih =>
    refine (key (n + 1) (LinearMap.range (t n)) (ht n)).trans ?_
    have h1 : (LinearMap.range (t n)).map (LinearMap.range (τ (n + 1))).mkQ =
        LinearMap.range ((LinearMap.range (τ n)).liftQ
          ((LinearMap.range (τ (n + 1))).mkQ ∘ₗ t n) (by
            rintro _ ⟨y, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.comp_apply, htτ, map_zero])) := by
      rw [Submodule.range_liftQ, LinearMap.range_comp]
    rw [h1]
    refine (Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans ih) _).trans_eq ?_
    rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' => by omega), ← filter_or]
    exact congrArg card (filter_congr fun i _ => by omega)

end Ranks

end TopComb
