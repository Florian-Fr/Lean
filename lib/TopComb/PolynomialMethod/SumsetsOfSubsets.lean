module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import TopComb.LinAlg.LeadingEntriesOfBoundedRank
public import TopComb.PolynomialMethod.CrootLevPach

/-!
# Sumsets as unions of sumsets of small subsets

Let `K` be a finite field with `q` elements, and let `m` be the number of monomials in `n` variables
of total degree at most `(q - 1) n / 3` with exponents at most `q - 1`. J. S. Ellenberg showed that
all subsets `S` and `T` of `K^n` have subsets `S'` and `T'` with `|S'| + |T'| ≤ 3 m` and
`(S' + T) ∪ (S + T') = S + T`. The number `3 m` is at most `3 c^n` for some `c < q`.

## Main results

* `TopComb.PolynomialMethod.exists_add_union_add_eq`: the theorem of Ellenberg;
* `TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow`: there is a number `c < q` that depends
  only on `q` with `|S'| + |T'| < c^n` for all `n ≥ 1`;
* `TopComb.PolynomialMethod.exists_add_self_eq`: for `S = T` one subset `S'` with
  `S' + S = S + S`;
* `TopComb.PolynomialMethod.card_le_of_threeAPFree`: the theorem of Ellenberg and Gijswijt on sets
  without three-term arithmetic progressions;
* `TopComb.PolynomialMethod.card_le_of_add_eq_add`: the bound for multi-coloured sum-free sets.

## Implementation notes

For a polynomial `P` of degree at most `d`, reduced in each variable, that vanishes outside `S + T`
the matrix `(P(s + t))` with `s ∈ S`, `t ∈ T` has rank at most `2 m_{d/2}` by the lemma of Croot,
Lev and Pach. By the theorem of Meshulam the leading positions of all these matrices are contained
in `2 m_{d/2}` rows and columns. Hence a reduced polynomial of degree at most `d` that vanishes
outside `S + T` and at all sums that belong to these rows and columns is zero. By dimension there
are at most `q^n - m_d` other sums in `S + T`, and each of them needs one further row.

## References

* J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Discrete Analysis 2017:14,
  arXiv:1612.01929.
* J. S. Ellenberg, D. Gijswijt, *On large subsets of F_q^n with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343.
* R. Kleinberg, *A nearly tight upper bound on tri-colored sum-free sets in characteristic 2*,
  arXiv:1605.08416.
-/

@[expose] public section

open Finset Module MvPolynomial
open scoped Pointwise

namespace TopComb.PolynomialMethod

/-- The number `M(𝔽_q^n) = 3 m`, where `m` is the number of monomials in `n` variables of total
degree at most `(q - 1) n / 3` with exponents at most `q - 1`. -/
def threeMonomialCount (q n : ℕ) : ℕ := 3 * monomialCount q n ((q - 1) * n / 3)

/-- By symmetry there are at most as many reduced monomials of degree more than `2 (q - 1) n / 3`
as reduced monomials of degree at most `(q - 1) n / 3`. -/
theorem pow_sub_monomialCount_le (q n : ℕ) (hq : 1 ≤ q) :
    q ^ n - monomialCount q n (2 * ((q - 1) * n) / 3) ≤ monomialCount q n ((q - 1) * n / 3) := by
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by push_cast [hq]; ring
  have hc : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * n := by positivity
  have h := pow_sub_le_monomialCount q n (d := ((2 * ((q - 1) * n) : ℕ) : ℝ) / (3 : ℕ))
    (by positivity) (by push_cast; rw [← hq1]; linarith)
  rw [Nat.floor_div_eq_div, show ((q : ℝ) - 1) * n - ((2 * ((q - 1) * n) : ℕ) : ℝ) / (3 : ℕ) =
    (((q - 1) * n : ℕ) : ℝ) / (3 : ℕ) by push_cast; rw [← hq1]; ring, Nat.floor_div_eq_div] at h
  have h' : (q : ℝ) ^ n ≤ ((monomialCount q n ((q - 1) * n / 3) +
      monomialCount q n (2 * ((q - 1) * n) / 3) : ℕ) : ℝ) := by push_cast; linarith
  have h2 : q ^ n ≤ monomialCount q n ((q - 1) * n / 3) +
      monomialCount q n (2 * ((q - 1) * n) / 3) := by exact_mod_cast h'
  omega

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

/-- The matrices `(P(s + t))` with `s ∈ S` and `t ∈ T`, as a linear function of the polynomial
`P`. -/
noncomputable def sumMatrix (S T : Finset (Fin n → K)) :
    MvPolynomial (Fin n) K →ₗ[K] Matrix S T K where
  toFun P := Matrix.of fun s t => eval (s.1 + t.1) P
  map_add' P Q := by ext; simp
  map_smul' a P := by ext; simp [smul_eval]

/-- The theorem of Ellenberg with a free parameter `d` in place of `2 (q - 1) n / 3`. -/
theorem exists_add_union_add_eq_of_degree (S T : Finset (Fin n → K)) (d : ℕ) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      #S' + #T' ≤ 2 * monomialCount (Fintype.card K) n (d / 2) +
        (Fintype.card K ^ n - monomialCount (Fintype.card K) n d) ∧
      (S' + T) ∪ (S + T') = S + T := by
  classical
  let _ : LinearOrder S := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder T := linearOrderOfSTO WellOrderingRel
  -- the reduced polynomials of degree at most `d` that vanish outside `S + T`
  let V : Submodule K (MvPolynomial (Fin n) K) := reducedPolynomials K n d ⊓
    ⨅ x ∈ (S + T)ᶜ, LinearMap.ker (MvPolynomial.aeval (R := K) x).toLinearMap
  have hV : ∀ P, P ∈ V ↔ P ∈ reducedPolynomials K n d ∧ ∀ x ∉ S + T, eval x P = 0 := by
    intro P
    simp [V, MvPolynomial.aeval_eq_eval]
  obtain ⟨R, C, hRC, hcov⟩ := exists_lines_isLeadingPosition (V.map (sumMatrix S T))
    (r := 2 * monomialCount (Fintype.card K) n (d / 2)) (by
      rintro _ ⟨P, hP, rfl⟩
      have h := mem_reducedPolynomials.1 ((hV P).1 hP).1
      exact rank_eval_add_le_of_degree_lt h.1 h.2 (fun s : S => s.1) fun t : T => t.1)
  let S₀ : Finset (Fin n → K) := R.map (Function.Embedding.subtype _)
  let T₀ : Finset (Fin n → K) := C.map (Function.Embedding.subtype _)
  have hS₀ : S₀ ⊆ S := fun x hx => by
    obtain ⟨s, -, rfl⟩ := mem_map.1 hx
    exact s.2
  have hT₀ : T₀ ⊆ T := fun x hx => by
    obtain ⟨t, -, rfl⟩ := mem_map.1 hx
    exact t.2
  -- the sums that do not belong to the rows in `R` and the columns in `C`
  let U : Finset (Fin n → K) := (S + T) \ ((S₀ + T) ∪ (S + T₀))
  have hU : #U ≤ Fintype.card K ^ n - monomialCount (Fintype.card K) n d := by
    let L : reducedPolynomials K n d →ₗ[K] ((Uᶜ : Finset (Fin n → K)) → K) :=
      (LinearMap.funLeft K K Subtype.val).comp
        ((evalₗ K (Fin n)).domRestrict (reducedPolynomials K n d))
    have hL : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun P hP => ?_
      have hP0 : ∀ x ∉ U, eval x P.1 = 0 := fun x hx =>
        congrFun hP ⟨x, mem_compl.2 hx⟩
      have hPV : P.1 ∈ V := (hV _).2 ⟨P.2, fun x hx => hP0 x fun h => hx (mem_sdiff.1 h).1⟩
      have hM : sumMatrix S T P.1 = 0 := by
        by_contra hne
        obtain ⟨s, t, hst⟩ := exists_isLeadingPosition hne
        refine hst.1 (hP0 _ fun h => (mem_sdiff.1 h).2 ?_)
        rcases hcov _ (Submodule.mem_map_of_mem hPV) s t hst with h | h
        · exact mem_union_left _ (add_mem_add (mem_map_of_mem _ h) t.2)
        · exact mem_union_right _ (add_mem_add s.2 (mem_map_of_mem _ h))
      refine Subtype.ext (eval_injOn_reducedPolynomials n d P.2 (Submodule.zero_mem _) ?_)
      funext x
      change eval x P.1 = eval x 0
      rw [map_zero]
      by_cases hx : x ∈ S + T
      · obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.1 hx
        exact congrFun (congrFun hM ⟨s, hs⟩) ⟨t, ht⟩
      · exact ((hV _).1 hPV).2 x hx
    have h1 := LinearMap.finrank_le_finrank_of_injective hL
    rw [finrank_reducedPolynomials, finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl,
      Fintype.card_fun, Fintype.card_fin] at h1
    have h2 := card_le_univ U
    rw [Fintype.card_fun, Fintype.card_fin] at h2
    omega
  have hUS : ∀ x ∈ U, ∃ s ∈ S, ∃ t ∈ T, s + t = x := fun x hx => mem_add.1 (mem_sdiff.1 hx).1
  choose! f hfS g hgT hfg using hUS
  refine ⟨S₀ ∪ U.image f, union_subset hS₀ (image_subset_iff.2 hfS), T₀, hT₀, ?_, ?_⟩
  · have h1 := card_union_le S₀ (U.image f)
    have h2 : #(U.image f) ≤ #U := card_image_le
    simp only [S₀, T₀, card_map] at h1 ⊢
    omega
  · refine Subset.antisymm (union_subset (add_subset_add_right
      (union_subset hS₀ (image_subset_iff.2 hfS))) (add_subset_add_left hT₀)) fun x hx => ?_
    by_cases hxU : x ∈ U
    · rw [← hfg x hxU]
      exact mem_union_left _ (add_mem_add (mem_union_right _ (mem_image_of_mem _ hxU)) (hgT x hxU))
    · have : x ∈ (S₀ + T) ∪ (S + T₀) := by
        by_contra h
        exact hxU (mem_sdiff.2 ⟨hx, h⟩)
      exact union_subset_union (add_subset_add_right subset_union_left) Subset.rfl this

/-- **Theorem 1 of J. S. Ellenberg**, *Sumsets as unions of sumsets of subsets*, arXiv:1612.01929.
Let `K` be a finite field with `q` elements. All subsets `S` and `T` of `K^n` have subsets `S'` and
`T'` with `|S'| + |T'| ≤ M(𝔽_q^n)` and `(S' + T) ∪ (S + T') = S + T`. Here `M(𝔽_q^n)` is three times
the number of monomials in `n` variables of total degree at most `(q - 1) n / 3` with exponents at
most `q - 1`. -/
theorem exists_add_union_add_eq (S T : Finset (Fin n → K)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, #S' + #T' ≤ threeMonomialCount (Fintype.card K) n ∧
      (S' + T) ∪ (S + T') = S + T := by
  obtain ⟨S', hS', T', hT', h, hST⟩ :=
    exists_add_union_add_eq_of_degree S T (2 * ((Fintype.card K - 1) * n) / 3)
  refine ⟨S', hS', T', hT', h.trans ?_, hST⟩
  have h1 := pow_sub_monomialCount_le (Fintype.card K) n Fintype.card_pos
  rw [show 2 * ((Fintype.card K - 1) * n) / 3 / 2 = (Fintype.card K - 1) * n / 3 by omega]
  rw [threeMonomialCount]
  omega

/-- **Corollary 2 of arXiv:1612.01929.** Every subset `S` of `K^n` has a subset `S'` with at most
`M(𝔽_q^n)` elements such that `S' + S = S + S`. -/
theorem exists_add_self_eq (S : Finset (Fin n → K)) :
    ∃ S' ⊆ S, #S' ≤ threeMonomialCount (Fintype.card K) n ∧ S' + S = S + S := by
  obtain ⟨S₁, h₁, S₂, h₂, hle, h⟩ := exists_add_union_add_eq S S
  refine ⟨S₁ ∪ S₂, union_subset h₁ h₂, (card_union_le _ _).trans hle, ?_⟩
  rw [union_add, add_comm S₂ S, h]

/-- **The theorem of Ellenberg and Gijswijt**, Corollary 3 of arXiv:1612.01929. A subset of `K^n`
without three-term arithmetic progressions has at most `M(𝔽_q^n)` elements. As in Mathlib,
`ThreeAPFree` means that `a + c = b + b` with `a, b, c ∈ S` implies `a = b`; in characteristic two
only sets with at most one element have this property. -/
theorem card_le_of_threeAPFree {S : Finset (Fin n → K)}
    (hS : ThreeAPFree (S : Set (Fin n → K))) : #S ≤ threeMonomialCount (Fintype.card K) n := by
  obtain ⟨S', hS', hle, h⟩ := exists_add_self_eq S
  refine (card_le_card fun s hs => ?_).trans hle
  obtain ⟨a, ha, c, hc, hac⟩ := mem_add.1 (h ▸ add_mem_add hs hs)
  exact hS (hS' ha) hs hc hac ▸ ha

/-- **The bound for multi-coloured sum-free sets** of R. Kleinberg and of J. Blasiak, T. Church,
H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and C. Umans, Corollary 4 of arXiv:1612.01929. Let
`s_1, …, s_N` and `t_1, …, t_N` be points of `K^n` such that `s_i + t_i = s_j + t_k` holds only for
`j = k = i`. Then `N ≤ M(𝔽_q^n)`. -/
theorem card_le_of_add_eq_add {ι : Type*} [Fintype ι] {s t : ι → Fin n → K}
    (h : ∀ i j k, s i + t i = s j + t k → j = i ∧ k = i) :
    Fintype.card ι ≤ threeMonomialCount (Fintype.card K) n := by
  classical
  obtain ⟨S', hS', T', hT', hle, hST⟩ := exists_add_union_add_eq (univ.image s) (univ.image t)
  have hs : ∀ i, s i ∈ univ.image s := fun i => mem_image_of_mem _ (mem_univ i)
  have ht : ∀ i, t i ∈ univ.image t := fun i => mem_image_of_mem _ (mem_univ i)
  have hinj : ∀ i i', s i = s i' → i = i' := fun i i' hi => (h i' i i' (by rw [hi])).1
  have hinj' : ∀ i i', t i = t i' → i = i' := fun i i' hi => (h i' i' i (by rw [hi])).2
  have key : ∀ i, s i ∈ S' ∨ t i ∈ T' := by
    intro i
    rcases mem_union.1 (hST ▸ add_mem_add (hs i) (ht i)) with h' | h'
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 h'
      obtain ⟨j, -, rfl⟩ := mem_image.1 (hS' ha)
      obtain ⟨k, -, rfl⟩ := mem_image.1 hb
      exact Or.inl ((h i j k hab.symm).1 ▸ ha)
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 h'
      obtain ⟨j, -, rfl⟩ := mem_image.1 ha
      obtain ⟨k, -, rfl⟩ := mem_image.1 (hT' hb)
      exact Or.inr ((h i j k hab.symm).2 ▸ hb)
  refine le_trans ?_ hle
  calc Fintype.card ι = #(({i | s i ∈ S'} : Finset ι) ∪ ({i | t i ∈ T'} : Finset ι)) := by
        rw [← card_univ]
        congr 1
        ext i
        simpa using key i
    _ ≤ #({i | s i ∈ S'} : Finset ι) + #({i | t i ∈ T'} : Finset ι) := card_union_le _ _
    _ ≤ #S' + #T' := by
      refine Nat.add_le_add (card_le_card_of_injOn s (fun i hi => (mem_filter.1 hi).2)
        fun i _ i' _ => hinj i i') (card_le_card_of_injOn t (fun i hi => (mem_filter.1 hi).2)
        fun i _ i' _ => hinj' i i')

/-! ### Exponential bounds -/

/-- For `q ≥ 2` there is a number `c < q` with `M(𝔽_q^n) ≤ 3 c^n` for all `n`. -/
theorem exists_threeMonomialCount_le {q : ℕ} (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c < q ∧ ∀ n : ℕ, (threeMonomialCount q n : ℝ) ≤ 3 * c ^ n := by
  obtain ⟨ε, hε, h⟩ := exists_monomialCount_le hq (δ := 1 / 6) (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(q : ℝ) ^ (1 - ε), by positivity, ?_, fun n => ?_⟩
  · calc (q : ℝ) ^ (1 - ε) < (q : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
      _ = q := Real.rpow_one _
  · have hq2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by push_cast [show 1 ≤ q by omega]; ring
    have h1 := h n
    rw [show (1 / 2 - 1 / 6 : ℝ) * (q - 1) * n = (((q - 1) * n : ℕ) : ℝ) / (3 : ℕ) by
      push_cast; rw [hq2]; ring, Nat.floor_div_eq_div, Real.rpow_mul hq0.le,
      Real.rpow_natCast] at h1
    rw [threeMonomialCount, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)

open Filter Topology in
/-- **The theorem in the abstract of arXiv:1612.01929.** For every finite field `K` with `q`
elements there is a number `c < q` such that for all `n ≥ 1` all subsets `S` and `T` of `K^n` have
subsets `S'` and `T'` with `|S'| + |T'| < c^n` and `(S' + T) ∪ (S + T') = S + T`. -/
theorem exists_add_union_add_eq_lt_pow (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∃ c : ℝ, 0 < c ∧ c < Fintype.card K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ S T : Finset (Fin n → K),
      ∃ S' ⊆ S, ∃ T' ⊆ T, ((#S' + #T' : ℕ) : ℝ) < c ^ n ∧ (S' + T) ∪ (S + T') = S + T := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨c₀, hc₀, hc₀q, h₀⟩ := exists_threeMonomialCount_le hq
  obtain ⟨c₁, h01, h1q⟩ := exists_between hc₀q
  have hc₁ : 0 < c₁ := hc₀.trans h01
  -- for large `n` the bound `3 c₀^n` is smaller than `c₁^n`
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (3 : ℝ) ((one_lt_div hc₀).2 h01)
  -- for small `n` it is enough that `q^n - 1 < c^n`
  have hev : ∀ᶠ c : ℝ in 𝓝[<] (Fintype.card K : ℝ), c₁ < c ∧ c < Fintype.card K ∧
      ∀ n ∈ range N, (Fintype.card K : ℝ) ^ n - 1 < c ^ n := by
    refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h1q)).and
      ((eventually_mem_nhdsWithin (s := Set.Iio _)).and ((Finset.eventually_all _).2 fun n _ => ?_))
    have : Tendsto (fun c : ℝ => c ^ n) (𝓝[<] (Fintype.card K : ℝ))
        (𝓝 ((Fintype.card K : ℝ) ^ n)) :=
      ((continuous_pow n).tendsto _).mono_left nhdsWithin_le_nhds
    exact this.eventually_const_lt (by linarith)
  obtain ⟨c, hc1, hcq, hc⟩ := hev.exists
  have hc0 : 0 < c := hc₁.trans hc1
  refine ⟨c, hc0, hcq, fun n hn S T => ?_⟩
  by_cases hnN : N ≤ n
  · obtain ⟨S', hS', T', hT', hle, h⟩ := exists_add_union_add_eq S T
    refine ⟨S', hS', T', hT', ?_, h⟩
    calc ((#S' + #T' : ℕ) : ℝ) ≤ threeMonomialCount (Fintype.card K) n := by exact_mod_cast hle
      _ ≤ 3 * c₀ ^ n := h₀ n
      _ < (c₁ / c₀) ^ n * c₀ ^ n := by
        gcongr
        exact hN.trans_le (pow_le_pow_right₀ ((one_lt_div hc₀).2 h01).le hnN)
      _ = c₁ ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hc₀.ne']
      _ ≤ c ^ n := by gcongr
  · have hcn := hc n (mem_range.2 (not_le.1 hnN))
    have hcard : Fintype.card (Fin n → K) = Fintype.card K ^ n := by simp
    have hsmall : ∀ A : Finset (Fin n → K), A ≠ univ → (#A : ℝ) < c ^ n := by
      intro A hA
      have h1 : #A + 1 ≤ Fintype.card K ^ n := by
        have := card_lt_univ_of_notMem (s := A)
          (by simpa [Finset.eq_univ_iff_forall] using hA : ∃ x, x ∉ A).choose_spec
        omega
      have h2 : (#A : ℝ) + 1 ≤ (Fintype.card K : ℝ) ^ n := by exact_mod_cast h1
      linarith
    by_cases hS : S = univ
    · by_cases hT : T = univ
      · refine ⟨{0}, by simp [hS], ∅, by simp, ?_, by
          have h0 : ∀ A : Finset (Fin n → K), 0 ∈ A → A + univ = univ := fun A hA =>
            eq_univ_of_forall fun x => mem_add.2 ⟨0, hA, x, mem_univ x, zero_add x⟩
          rw [hS, hT, add_empty, union_empty, h0 _ (mem_singleton_self 0), h0 _ (mem_univ 0)]⟩
        have h1 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ n := by
          have : 2 ≤ Fintype.card K ^ n := hq.trans (Nat.le_self_pow (by omega) _)
          exact_mod_cast this
        simp only [card_singleton, card_empty, add_zero, Nat.cast_one]
        linarith
      · exact ⟨∅, by simp, T, Subset.rfl, by simpa using hsmall T hT, by simp⟩
    · exact ⟨S, Subset.rfl, ∅, by simp, by simpa using hsmall S hS, by simp⟩

end TopComb.PolynomialMethod
