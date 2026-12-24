module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.TFAE
public import TopComb.Cohomology.CircleRelativeThom

/-!
# Dimensions in a long exact sequence of Gysin type

Let `H` and `F` be graded vector spaces with a long exact sequence

`⋯ → Fⁿ⁺¹ --ψ--> Hⁿ --c--> Hⁿ⁺² --π--> Fⁿ⁺² --ψ--> Hⁿ⁺¹ → ⋯`,

for example the Gysin sequence of a circle space.

* `TopComb.GysinRanks.finrank_add_sum`: the dimension of `Hⁿ` together with the ranks of the maps
  `ψ` below degree `n` is the sum of the dimensions of the groups `Fⁱ`, `i ≤ n`, `i ≡ n` mod 2;
* `TopComb.GysinRanks.tfae`: if `Fⁱ = 0` for `i > n`, the maps `π` are surjective if and only if
  the dimensions of the groups `Hʳ`, `r > n`, are as large as possible;
* `TopComb.GysinRanks.bijective_specialization`: let `Θ : ⨁ Hⁱ → ⨁ Eⁱ` be a surjective map with
  kernel `(c - 1) ⨁ Hⁱ` that respects the parity of degrees. If the maps `c` are bijective from
  degree `r` on, then `Θ` is an isomorphism of `Hʳ ⊕ Hʳ⁺¹` with `⨁ Eⁱ`.
-/

@[expose] public section

open Module
open TopComb.CircleRelative (parity parity_step)

namespace TopComb.GysinRanks

variable {K : Type*} [Field K]

/-! ### The dimensions -/

section Ranks

variable {H F : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)]
  {c : ∀ n, H n →ₗ[K] H (n + 2)} {π : ∀ n, H n →ₗ[K] F n} {ψ : ∀ n, F (n + 1) →ₗ[K] H n}
  (h₁ : ∀ n, Function.Exact (c n) (π (n + 2))) (h₂ : ∀ n, Function.Exact (π (n + 1)) (ψ n))
  (h₃ : ∀ n, Function.Exact (ψ n) (c n)) (h₄ : ∀ n < 2, Function.Injective (π n))
  (h₅ : Function.Surjective (π 0))

/-- The dimension of the middle term of an exact sequence. -/
theorem finrank_of_exact {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] {f : U →ₗ[K] V} {g : V →ₗ[K] W}
    (h : Function.Exact f g) :
    finrank K V = finrank K (LinearMap.range f) + finrank K (LinearMap.range g) := by
  rw [← h.linearMap_ker_eq, add_comm, g.finrank_range_add_finrank_ker]

variable [∀ n, FiniteDimensional K (H n)] [∀ n, FiniteDimensional K (F n)]

include h₁ h₂ h₃ h₄ h₅

/-- **The dimensions in a Gysin sequence.** The dimension of `Hⁿ` and the ranks of the connecting
maps `ψ` below degree `n` add up to the sum of the dimensions of the groups `Fⁱ`, `i ≤ n`, `i ≡ n`
mod 2. -/
theorem finrank_add_sum (n : ℕ) :
    finrank K (H n) + ∑ j ∈ Finset.range n, finrank K (LinearMap.range (ψ j)) =
      parity (fun i ↦ finrank K (F i)) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, (LinearEquiv.ofBijective _ ⟨h₄ 0 two_pos, h₅⟩).finrank_eq]
    simp [parity, Finset.sum_filter]
  | one =>
    have e := finrank_of_exact (h₂ 0)
    have e' := LinearMap.finrank_range_of_inj (h₄ 1 one_lt_two)
    have hp : parity (fun i ↦ finrank K (F i)) 1 = finrank K (F 1) := by
      simp [parity, Finset.sum_filter, Finset.sum_range_succ]
    rw [Finset.sum_range_one, hp]
    exact (congrArg (· + _) e'.symm).trans e.symm
  | more n ih _ =>
    have e₁ := finrank_of_exact (h₃ n)
    have e₂ := finrank_of_exact (h₁ n)
    have e₃ : finrank K (F (n + 2)) = finrank K (LinearMap.range (π (n + 2))) +
      finrank K (LinearMap.range (ψ (n + 1))) := finrank_of_exact (h₂ (n + 1))
    rw [parity_step, ← ih, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

omit h₁ h₃ h₄ h₅ [∀ n, FiniteDimensional K (H n)] [∀ n, FiniteDimensional K (F n)] in
/-- The map `π` is surjective in positive degrees if and only if the maps `ψ` vanish. -/
theorem surjective_iff_eq_zero (n : ℕ) : Function.Surjective (π (n + 1)) ↔ ψ n = 0 := by
  rw [← LinearMap.range_eq_top, ← (h₂ n).linearMap_ker_eq, LinearMap.ker_eq_top]

omit h₁ h₄ h₅ [∀ n, FiniteDimensional K (H n)] [∀ n, FiniteDimensional K (F n)] in
/-- The maps `π` are surjective in positive degrees if and only if the maps `c` are injective. -/
theorem surjective_iff_injective (n : ℕ) :
    Function.Surjective (π (n + 1)) ↔ Function.Injective (c n) := by
  rw [surjective_iff_eq_zero h₂, ← LinearMap.ker_eq_bot, (h₃ n).linearMap_ker_eq,
    LinearMap.range_eq_bot]

variable {n : ℕ} (hF : ∀ i, n < i → Subsingleton (F i))

include hF

omit h₁ h₂ h₃ h₄ h₅ [∀ n, FiniteDimensional K (H n)] [∀ n, FiniteDimensional K (F n)] in
/-- The sum over the degrees of one parity and over those of the other parity. -/
theorem parity_add_parity_succ {r : ℕ} (hr : n ≤ r) :
    parity (fun i ↦ finrank K (F i)) r + parity (fun i ↦ finrank K (F i)) (r + 1) =
      ∑ i ∈ Finset.range (n + 1), finrank K (F i) := by
  have h0 (i) (hi : n < i) : finrank K (F i) = 0 := have := hF i hi; finrank_zero_of_subsingleton
  have h1 : parity (fun i ↦ finrank K (F i)) r =
      ∑ i ∈ Finset.range (r + 1 + 1), if i % 2 = r % 2 then finrank K (F i) else 0 := by
    rw [parity, Finset.sum_filter, Finset.sum_range_succ _ (r + 1), ite_eq_right (by omega),
      add_zero]
  have h2 : ∑ i ∈ Finset.range (r + 1 + 1), finrank K (F i) =
      ∑ i ∈ Finset.range (n + 1), finrank K (F i) :=
    (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi ↦
      h0 i (by rw [Finset.mem_range] at hi; omega)).symm
  rw [h1, parity, Finset.sum_filter, ← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      simp [hi, hr, Nat.add_mod]

/-- The dimensions of `Hʳ` and `Hʳ⁺¹`, `r ≥ n`, add up to at most the dimension of `⨁ Fⁱ`. -/
theorem finrank_add_succ_le {r : ℕ} (hr : n ≤ r) :
    finrank K (H r) + finrank K (H (r + 1)) ≤ ∑ i ∈ Finset.range (n + 1), finrank K (F i) := by
  rw [← parity_add_parity_succ hF hr, ← finrank_add_sum h₁ h₂ h₃ h₄ h₅,
    ← finrank_add_sum h₁ h₂ h₃ h₄ h₅]
  omega

/-- If the dimensions of `Hʳ` and `Hʳ⁺¹` for one `r ≥ n` add up to the dimension of `⨁ Fⁱ`, the maps
`ψ` vanish. -/
theorem eq_zero_of_finrank_add_succ {r : ℕ} (hr : n ≤ r)
    (h : finrank K (H r) + finrank K (H (r + 1)) = ∑ i ∈ Finset.range (n + 1), finrank K (F i))
    (j : ℕ) : ψ j = 0 := by
  by_cases hj : j < r + 1
  · have e₁ := finrank_add_sum h₁ h₂ h₃ h₄ h₅ r
    have e₂ := finrank_add_sum h₁ h₂ h₃ h₄ h₅ (r + 1)
    rw [← parity_add_parity_succ hF hr] at h
    have e₃ : ∑ j ∈ Finset.range (r + 1), finrank K (LinearMap.range (ψ j)) = 0 := by omega
    exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1
      (Finset.sum_eq_zero_iff.1 e₃ j (Finset.mem_range.2 hj)))
  · have := hF (j + 1) (by omega)
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- **Maximal dimensions.** Let `Fⁱ = 0` for `i > n`. The following are equivalent: the maps
`π : Hʲ → Fʲ` are surjective; for all `r > n` the dimensions of `Hʳ` and `Hʳ⁺¹` add up to the
dimension of `⨁ Fⁱ`; for all `r > n` the dimension of `Hʳ` is the sum of the dimensions of the `Fⁱ`
with `i ≡ r` mod 2. -/
theorem tfae : List.TFAE [
    ∀ j, Function.Surjective (π j),
    ∀ r, n < r → finrank K (H r) + finrank K (H (r + 1)) =
      ∑ i ∈ Finset.range (n + 1), finrank K (F i),
    ∀ r, n < r → finrank K (H r) = parity (fun i ↦ finrank K (F i)) r] := by
  tfae_have 1 → 3 := fun h r _ ↦ by
    rw [← finrank_add_sum h₁ h₂ h₃ h₄ h₅, Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
    rw [(surjective_iff_eq_zero h₂ j).1 (h (j + 1)), LinearMap.range_zero, finrank_bot]
  tfae_have 3 → 2 := fun h r hr ↦ by
    rw [h r hr, h (r + 1) (by omega), parity_add_parity_succ hF hr.le]
  tfae_have 2 → 1 := fun h j ↦ by
    cases j with
    | zero => exact h₅
    | succ j =>
      exact (surjective_iff_eq_zero h₂ j).2
        (eq_zero_of_finrank_add_succ h₁ h₂ h₃ h₄ h₅ hF n.le_succ (h _ n.lt_succ_self) j)
  tfae_finish

end Ranks

/-! ### Specialization at `c = 1` -/

section Specialization

variable {H E : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)] {c : ∀ n, H n →ₗ[K] H (n + 2)}
  {Θ : DirectSum ℕ H →ₗ[K] DirectSum ℕ E}

variable (c) in
/-- The map of `⨁ Hⁿ` given by the maps `c : Hⁿ → Hⁿ⁺²`. -/
def shift : DirectSum ℕ H →ₗ[K] DirectSum ℕ H :=
  DirectSum.toModule K ℕ _ fun n ↦ DirectSum.lof K ℕ H (n + 2) ∘ₗ c n

theorem shift_lof (n : ℕ) (x : H n) :
    shift c (DirectSum.lof K ℕ H n x) = DirectSum.lof K ℕ H (n + 2) (c n x) :=
  DirectSum.toModule_lof ..

theorem shift_apply_add_two (z : DirectSum ℕ H) (n : ℕ) : shift c z (n + 2) = c n (z n) := by
  have h : DirectSum.component K ℕ H (n + 2) ∘ₗ shift c = c n ∘ₗ DirectSum.component K ℕ H n := by
    refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [shift_lof]
    by_cases hi : i = n
    · subst hi
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right_iff.2 (by omega),
        dite_eq_right_iff.2 (by omega), map_zero]
  exact LinearMap.congr_fun h z

theorem shift_apply_lt_two (z : DirectSum ℕ H) {n : ℕ} (hn : n < 2) : shift c z n = 0 := by
  have h : DirectSum.component K ℕ H n ∘ₗ shift c = 0 := by
    refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [shift_lof, DirectSum.component.of, dite_eq_right_iff.2 (by omega)]
    rfl
  exact LinearMap.congr_fun h z

variable (hs : Function.Surjective Θ) (hk : ∀ x, Θ x = 0 ↔ ∃ z, x = shift c z - z)
  (hp : ∀ (n i : ℕ) (y : H n), i % 2 ≠ n % 2 → Θ (DirectSum.lof K ℕ H n y) i = 0)
  {r : ℕ} (hc : ∀ n, r ≤ n → Function.Bijective (c n))

include hk hc

/-- If the maps `c` are injective from degree `r` on, then `Θ` is injective on `Hʳ`. -/
theorem injective_specialization_lof : Function.Injective (Θ ∘ₗ DirectSum.lof K ℕ H r) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨z, hz⟩ := (hk _).1 hx
  have hcomp (i : ℕ) : DirectSum.lof K ℕ H r x i = shift c z i - z i := by rw [hz]; rfl
  have hne {i : ℕ} (hi : i ≠ r) : z i = shift c z i := by
    have h := hcomp i
    rw [show DirectSum.lof K ℕ H r x i = 0 from DirectSum.of_eq_of_ne r i x hi] at h
    exact (sub_eq_zero.1 h.symm).symm
  have hlow (i : ℕ) (hi : i < r) : z i = 0 := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [hne hi.ne]
      match i, ih, hi with
      | 0, _, _ => exact shift_apply_lt_two z two_pos
      | 1, _, _ => exact shift_apply_lt_two z one_lt_two
      | i + 2, ih, hi => rw [shift_apply_add_two, ih i (by omega) (by omega), map_zero]
  have hhigh (k : ℕ) : z (r + 2 * k) = 0 → z r = 0 := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro h
      refine ih ((injective_iff_map_eq_zero _).1 (hc (r + 2 * k) (by omega)).1 _ ?_)
      rw [← shift_apply_add_two, ← hne (by omega)]
      exact h
  have hzr : z r = 0 := by
    refine hhigh ((DFinsupp.support z).sup id + 1) ?_
    by_contra h
    have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 h)
    simp only [id_eq] at this
    omega
  have hxr := hcomp r
  rw [show DirectSum.lof K ℕ H r x r = x from DirectSum.of_eq_same r x, hzr, sub_zero] at hxr
  rw [hxr]
  match r, hlow with
  | 0, _ => exact shift_apply_lt_two z two_pos
  | 1, _ => exact shift_apply_lt_two z one_lt_two
  | r + 2, hlow => rw [shift_apply_add_two, hlow r (by omega), map_zero]

/-- Every value of `Θ` on a homogeneous element is taken on `Hʳ`, if the degrees have the same
parity. -/
theorem exists_specialization_lof_eq {n : ℕ} (hn : n % 2 = r % 2) (u : H n) :
    ∃ x : H r, Θ (DirectSum.lof K ℕ H r x) = Θ (DirectSum.lof K ℕ H n u) := by
  have hstep (n : ℕ) (u : H n) : Θ (DirectSum.lof K ℕ H (n + 2) (c n u)) =
      Θ (DirectSum.lof K ℕ H n u) :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((hk _).2 ⟨_, by rw [shift_lof]⟩))
  rcases le_total n r with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, r = n + 2 * k := ⟨(r - n) / 2, by omega⟩
    clear hc hn h
    induction k with
    | zero => exact ⟨u, rfl⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨c _ x, (hstep _ x).trans hx⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + 2 * k := ⟨(n - r) / 2, by omega⟩
    clear hn h
    induction k with
    | zero => exact ⟨u, rfl⟩
    | succ k ih =>
      obtain ⟨v, rfl⟩ := (hc (r + 2 * k) (by omega)).2 u
      obtain ⟨x, hx⟩ := ih v
      exact ⟨x, hx.trans (hstep _ v).symm⟩

include hs hp

/-- **Specialization in high degrees.** Let `Θ : ⨁ Hⁱ → ⨁ Eⁱ` be surjective with kernel
`(c - 1) ⨁ Hⁱ`, and let it respect the parity of degrees. If the maps `c : Hⁿ → Hⁿ⁺²` are bijective
for `n ≥ r`, then `Θ` maps `Hʳ ⊕ Hʳ⁺¹` isomorphically onto `⨁ Eⁱ`. -/
theorem bijective_specialization : Function.Bijective
    ((Θ ∘ₗ DirectSum.lof K ℕ H r).coprod (Θ ∘ₗ DirectSum.lof K ℕ H (r + 1))) := by
  have hc' : ∀ n, r + 1 ≤ n → Function.Bijective (c n) := fun n hn ↦ hc n (by omega)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ h ↦ ?_
    have hxy : ∀ i, Θ (DirectSum.lof K ℕ H r x) i + Θ (DirectSum.lof K ℕ H (r + 1) y) i = 0 :=
      fun i ↦ congrArg (fun v : DirectSum ℕ E ↦ v i) h
    have hx : Θ (DirectSum.lof K ℕ H r x) = 0 := DFinsupp.ext fun i ↦ by
      by_cases hi : i % 2 = r % 2
      · have := hxy i
        rwa [hp (r + 1) i y (by omega), add_zero] at this
      · exact hp r i x hi
    have hy : Θ (DirectSum.lof K ℕ H (r + 1) y) = 0 := DFinsupp.ext fun i ↦ by
      have := hxy i
      rwa [hx, DirectSum.zero_apply, zero_add] at this
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (injective_specialization_lof hk hc) x hx)
      ((injective_iff_map_eq_zero _).1 (injective_specialization_lof hk hc') y hy)
  · intro y
    obtain ⟨z, rfl⟩ := hs y
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | of n u =>
      by_cases hn : n % 2 = r % 2
      · obtain ⟨x, hx⟩ := exists_specialization_lof_eq hk hc hn u
        exact ⟨(x, 0), by rw [LinearMap.coprod_apply, map_zero, add_zero]; exact hx⟩
      · obtain ⟨x, hx⟩ := exists_specialization_lof_eq hk hc' (by omega) u
        exact ⟨(0, x), by rw [LinearMap.coprod_apply, map_zero, zero_add]; exact hx⟩

/-- The dimension of `⨁ Eⁱ` is the sum of the dimensions of `Hʳ` and `Hʳ⁺¹`. -/
theorem finrank_specialization [FiniteDimensional K (H r)] [FiniteDimensional K (H (r + 1))] :
    FiniteDimensional K (DirectSum ℕ E) ∧
      finrank K (DirectSum ℕ E) = finrank K (H r) + finrank K (H (r + 1)) := by
  let e := LinearEquiv.ofBijective _ (bijective_specialization hs hk hp hc)
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans finrank_prod⟩

end Specialization

end TopComb.GysinRanks
