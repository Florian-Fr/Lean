module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The slice rank of a function of several variables

Let `T : ∏ᵢ Xᵢ → K` be a function of finitely many variables with values in a field. A *slice* is a
function `x ↦ h (xᵢ) * g (x)` in which `g` does not depend on the variable `xᵢ`. The *slice rank* of
`T` is the least number of slices with sum `T`. For functions of two variables on finite sets it is
the rank of a matrix.

## Main definitions and results

* `TopComb.SliceRank.IsSlice`, `TopComb.SliceRank.HasSliceRankLE`,
  `TopComb.SliceRank.sliceRank`: slices, sums of `m` slices and the slice rank;
* `TopComb.SliceRank.HasSliceRankLE.comp`: the slice rank does not increase under substitutions
  `xᵢ = φᵢ (yᵢ)`; this contains the restriction to subsets;
* `TopComb.SliceRank.card_le_of_hasSliceRankLE`: **the lemma of Tao**: if `T : (ι → A) → K` is a
  function of at least two variables such that `T x ≠ 0` if and only if all coordinates of `x` are
  equal, then `T` is not a sum of fewer than `|A|` slices;
* `TopComb.SliceRank.sliceRank_eq_card`: the slice rank of such a function is `|A|`;
* `TopComb.SliceRank.hasSliceRankLE_of_expansion`: if `T` is a sum of products of functions of one
  variable such that each product has a factor from a list, then the slice rank of `T` is at most
  the number of functions in the lists.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, 2016,
  <https://terrytao.wordpress.com/2016/05/18/>, Lemma 1.
* E. Naslund, W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017) e15,
  arXiv:1606.09575, Lemma 6.
-/

@[expose] public section

open Finset Module

namespace TopComb.SliceRank

variable {ι K : Type*} [Field K] {X Y : ι → Type*}

/-! ### Slices -/

/-- A *slice*: the product of a function of one variable `xᵢ` and a function of the other
variables. -/
def IsSlice (f : (∀ i, X i) → K) : Prop :=
  ∃ (i : ι) (h : X i → K) (g : (∀ j : {j // j ≠ i}, X j) → K), ∀ x, f x = h (x i) * g fun j => x j

/-- `HasSliceRankLE T m` means that `T` is a sum of `m` slices. -/
def HasSliceRankLE (T : (∀ i, X i) → K) (m : ℕ) : Prop :=
  ∃ f : Fin m → (∀ i, X i) → K, (∀ j, IsSlice (f j)) ∧ ∀ x, T x = ∑ j, f j x

/-- The *slice rank*: the least number of slices with sum `T` (and `0` if there is no such number,
which does not happen for functions of at least one variable on finite sets, see
`hasSliceRankLE_sliceRank`). -/
noncomputable def sliceRank (T : (∀ i, X i) → K) : ℕ :=
  sInf {m | HasSliceRankLE T m}

/-- A multiple of a slice is a slice. Hence linear combinations of slices are sums of slices. -/
theorem IsSlice.const_mul {f : (∀ i, X i) → K} (hf : IsSlice f) (c : K) :
    IsSlice fun x => c * f x := by
  obtain ⟨i, h, g, hf⟩ := hf
  exact ⟨i, fun a => c * h a, g, fun x => by simp only [hf x, mul_assoc]⟩

/-- The zero function is a slice. -/
theorem isSlice_zero [Nonempty ι] : IsSlice (0 : (∀ i, X i) → K) :=
  ⟨Classical.arbitrary ι, 0, 0, by simp⟩

/-- A function of the form `h (xᵢ) * g (x)`, where `g` does not depend on `xᵢ`, is a slice. -/
theorem isSlice_of_forall_eq {f g : (∀ i, X i) → K} (i : ι) (h : X i → K)
    (hg : ∀ x y : ∀ i, X i, (∀ j, j ≠ i → x j = y j) → g x = g y)
    (hf : ∀ x, f x = h (x i) * g x) : IsSlice f := by
  classical
  refine ⟨i, h, fun z => if hz : ∃ x : ∀ i, X i, ∀ j : {j // j ≠ i}, x j = z j then
    g hz.choose else 0, fun x => ?_⟩
  have hz : ∃ y : ∀ i, X i, ∀ j : {j // j ≠ i}, y j = x j := ⟨x, fun _ => rfl⟩
  simp only [hf x, dite_eq_left hz]
  exact congrArg _ (hg _ _ fun j hj => (hz.choose_spec ⟨j, hj⟩).symm)

/-- A sum of slices over any finite index set. -/
theorem HasSliceRankLE.of_sum {κ : Type*} (s : Finset κ) {T : (∀ i, X i) → K}
    (f : κ → (∀ i, X i) → K) (hf : ∀ j ∈ s, IsSlice (f j)) (hT : ∀ x, T x = ∑ j ∈ s, f j x) :
    HasSliceRankLE T #s := by
  refine ⟨fun j => f (s.equivFin.symm j), fun j => hf _ (s.equivFin.symm j).2, fun x => ?_⟩
  rw [hT x, ← sum_coe_sort s fun j => f j x]
  exact (s.equivFin.symm.sum_comp fun j : s => f j x).symm

/-- For functions of at least one variable, zero slices can be added. -/
theorem HasSliceRankLE.mono [Nonempty ι] {T : (∀ i, X i) → K} {m n : ℕ} (h : HasSliceRankLE T m)
    (hmn : m ≤ n) : HasSliceRankLE T n := by
  obtain ⟨f, hf, hT⟩ := h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨Fin.append f 0, fun j => ?_, fun x => by simp [Fin.sum_univ_add, hT x]⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa using hf j
  · simpa using isSlice_zero

/-- The slice rank does not increase under substitutions `xᵢ = φᵢ (yᵢ)`. -/
theorem HasSliceRankLE.comp {T : (∀ i, X i) → K} {m : ℕ} (h : HasSliceRankLE T m)
    (φ : ∀ i, Y i → X i) : HasSliceRankLE (fun y : ∀ i, Y i => T fun i => φ i (y i)) m := by
  obtain ⟨f, hf, hT⟩ := h
  refine ⟨fun j y => f j fun i => φ i (y i), fun j => ?_, fun y => hT _⟩
  obtain ⟨i, h, g, hf⟩ := hf j
  exact ⟨i, fun a => h (φ i a), fun z => g fun j => φ j (z j), fun y => hf _⟩

/-- A function on finite sets is a sum of `|Xᵢ|` slices, for each variable `xᵢ`. -/
theorem hasSliceRankLE_card (i : ι) [Fintype (X i)] (T : (∀ i, X i) → K) :
    HasSliceRankLE T (Fintype.card (X i)) := by
  classical
  refine HasSliceRankLE.of_sum univ (fun a x => (if x i = a then 1 else 0) *
    T (Function.update x i a)) (fun a _ => ?_) fun x => ?_
  · refine isSlice_of_forall_eq i (fun b => if b = a then 1 else 0)
      (g := fun x => T (Function.update x i a)) (fun x y h => congrArg T ?_) fun x => rfl
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]
  · simp [ite_mul]

/-- For functions of at least one variable on finite sets the slice rank is attained. -/
theorem hasSliceRankLE_sliceRank [Nonempty ι] [∀ i, Finite (X i)] (T : (∀ i, X i) → K) :
    HasSliceRankLE T (sliceRank T) :=
  have := Fintype.ofFinite (X (Classical.arbitrary ι))
  Nat.sInf_mem (s := {m | HasSliceRankLE T m})
    ⟨Fintype.card (X (Classical.arbitrary ι)), hasSliceRankLE_card (Classical.arbitrary ι) T⟩

/-- A decomposition into `m` slices bounds the slice rank. -/
theorem sliceRank_le {T : (∀ i, X i) → K} {m : ℕ} (h : HasSliceRankLE T m) : sliceRank T ≤ m :=
  Nat.sInf_le h

/-! ### Upper bounds from expansions -/

/-- **Slices from an expansion.** Let `T` be a sum over `s ∈ S` of products `c s * ∏ᵢ φᵢ (pᵢ s)(xᵢ)`
of functions of one variable, and let `Mᵢ` be finite sets of indices. If each `s ∈ S` has a
coordinate `i` with `pᵢ s ∈ Mᵢ`, then `T` is a sum of `∑ᵢ |Mᵢ|` slices. -/
theorem hasSliceRankLE_of_expansion [Fintype ι] {κ : Type*} {N : ι → Type*} (S : Finset κ)
    {T : (∀ i, X i) → K} (c : κ → K) (p : ∀ i, κ → N i) (φ : ∀ i, N i → X i → K)
    (M : ∀ i, Finset (N i)) (hT : ∀ x, T x = ∑ s ∈ S, c s * ∏ i, φ i (p i s) (x i))
    (hM : ∀ s ∈ S, ∃ i, p i s ∈ M i) : HasSliceRankLE T (∑ i, #(M i)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hS : S = ∅ := eq_empty_of_forall_notMem fun s hs => (hM s hs).elim fun i _ => hι.elim i
    exact ⟨fun _ => 0, fun j => absurd j.2 (by simp), fun x => by simp [hT, hS]⟩
  have hM' : ∀ s, ∃ i, s ∈ S → p i s ∈ M i := fun s => by
    by_cases hs : s ∈ S
    · exact (hM s hs).imp fun _ h _ => h
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hs⟩
  choose q hq using hM'
  rw [← card_sigma]
  refine HasSliceRankLE.of_sum _ (fun (b : Σ i, N i) x =>
    φ b.1 b.2 (x b.1) * ∑ s ∈ S with (⟨q s, p (q s) s⟩ : Σ i, N i) = b,
      c s * ∏ j ∈ univ.erase b.1, φ j (p j s) (x j)) (fun b _ => ?_) fun x => ?_
  · refine isSlice_of_forall_eq b.1 (φ b.1 b.2) (g := fun x =>
      ∑ s ∈ S with (⟨q s, p (q s) s⟩ : Σ i, N i) = b,
        c s * ∏ j ∈ univ.erase b.1, φ j (p j s) (x j)) (fun x y h => ?_) fun x => rfl
    refine sum_congr rfl fun s _ => congrArg _ (prod_congr rfl fun j hj => ?_)
    rw [h j (ne_of_mem_erase hj)]
  · rw [hT x, ← sum_fiberwise_of_maps_to (t := univ.sigma M)
      (g := fun s => (⟨q s, p (q s) s⟩ : Σ i, N i))
      (fun s hs => mem_sigma.2 ⟨mem_univ _, hq s hs⟩)]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    obtain rfl := (mem_filter.1 hs).2
    rw [← mul_prod_erase univ (fun i => φ i (p i s) (x i)) (mem_univ (q s))]
    ring

/-! ### The lemma of Tao -/

section Diagonal

variable {A : Type*}

/-- Summation over all coordinates but `t`, with fixed value of `x t`. -/
private theorem sum_split [Fintype ι] [Fintype A] [DecidableEq ι] (t : ι) (F : (ι → A) → K) :
    ∑ x, F x = ∑ y : {j // j ≠ t} → A, ∑ b, F ((Equiv.funSplitAt t A).symm (b, y)) := by
  rw [← (Equiv.funSplitAt t A).symm.sum_comp, Fintype.sum_prod_type_right]

private theorem split_apply_self [DecidableEq ι] (t : ι) (b : A) (y : {j // j ≠ t} → A) :
    (Equiv.funSplitAt t A).symm (b, y) t = b := by simp [Equiv.funSplitAt]

private theorem split_apply_of_ne [DecidableEq ι] {t j : ι} (hj : j ≠ t) (b : A)
    (y : {j // j ≠ t} → A) : (Equiv.funSplitAt t A).symm (b, y) j = y ⟨j, hj⟩ := by
  simp [Equiv.funSplitAt, hj]

variable [Fintype A] [DecidableEq K]

/-- A subspace of `Kᴬ` contains a function that is nonzero in at least as many points as the
dimension of the subspace. -/
theorem exists_finrank_le_card_support (W : Submodule K (A → K)) :
    ∃ v ∈ W, finrank K W ≤ #{a | v a ≠ 0} := by
  classical
  suffices h : ∀ n ≤ finrank K W, ∃ v ∈ W, n ≤ #{a | v a ≠ 0} from h _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, W.zero_mem, Nat.zero_le _⟩
  | succ n ih =>
    intro hn
    obtain ⟨v, hv, hvn⟩ := ih (Nat.le_of_succ_le hn)
    by_cases hlt : n + 1 ≤ #{a | v a ≠ 0}
    · exact ⟨v, hv, hlt⟩
    let R : W →ₗ[K] ({a // v a ≠ 0} → K) :=
      (LinearMap.funLeft K K (Subtype.val : {a // v a ≠ 0} → A)).comp W.subtype
    have hR : LinearMap.ker R ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [finrank_fintype_fun_eq_card, Fintype.card_subtype]
      omega)
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
    have hwv : ∀ a, v a ≠ 0 → (w : A → K) a = 0 := fun a ha =>
      congrFun (LinearMap.mem_ker.1 hw) ⟨a, ha⟩
    obtain ⟨b, hb⟩ : ∃ b, (w : A → K) b ≠ 0 := by
      by_contra! h
      exact hw0 (Subtype.ext (funext h))
    refine ⟨v + w, W.add_mem hv w.2, ?_⟩
    have hvb : v b = 0 := by
      by_contra h
      exact hb (hwv b h)
    have hsub : insert b ({a | v a ≠ 0} : Finset A) ⊆
        univ.filter fun a => (v + (w : A → K)) a ≠ 0 := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · simp [hvb, hb]
      · have ha := (mem_filter.1 ha).2
        simp [hwv a ha, ha]
    refine le_trans ?_ (card_le_card hsub)
    rw [card_insert_of_notMem (by simp [hvb])]
    omega

/-- The functions on the support of `u` that are orthogonal to the functions `h j`. -/
private def orth (u : A → K) {κ : Type*} (h : κ → A → K) : Submodule K (A → K) where
  carrier := {w | (∀ a, u a = 0 → w a = 0) ∧ ∀ j, ∑ a, h j a * w a = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    exact ⟨fun a ha => by simp [hv a ha, hw a ha],
      fun j => by simp [mul_add, sum_add_distrib, hv' j, hw' j]⟩
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨fun a ha => by simp [hv a ha], fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hv' j, mul_zero]

private theorem card_support_le_finrank_orth (u : A → K) {κ : Type*} [Fintype κ]
    (h : κ → A → K) : #{a | u a ≠ 0} ≤ finrank K (orth u h) + Fintype.card κ := by
  classical
  let E : ({a // u a ≠ 0} → K) →ₗ[K] (A → K) :=
    { toFun := fun w a => if ha : u a ≠ 0 then w ⟨a, ha⟩ else 0
      map_add' := fun v w => by ext a; by_cases ha : u a = 0 <;> simp [ha]
      map_smul' := fun c w => by ext a; by_cases ha : u a = 0 <;> simp [ha] }
  have hE : ∀ (w : {a // u a ≠ 0} → K) (a : {a // u a ≠ 0}), E w a = w a := fun w a => by
    simp [E, a.2]
  let F : ({a // u a ≠ 0} → K) →ₗ[K] (κ → K) :=
    { toFun := fun w j => ∑ a, h j a * E w a
      map_add' := fun v w => by ext j; simp [mul_add, sum_add_distrib]
      map_smul' := fun c w => by
        ext j
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum,
          RingHom.id_apply] }
  have h1 := LinearMap.finrank_range_add_finrank_ker F
  have h2 : finrank K (LinearMap.range F) ≤ Fintype.card κ := by
    simpa using Submodule.finrank_le (LinearMap.range F)
  have h3 : finrank K (LinearMap.ker F) ≤ finrank K (orth u h) := by
    let G : LinearMap.ker F →ₗ[K] orth u h :=
      (E.comp (LinearMap.ker F).subtype).codRestrict _ fun w =>
        ⟨fun a ha => by simp [E, ha], fun j => congrFun (LinearMap.mem_ker.1 w.2) j⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := G) fun v w hvw => ?_
    refine Subtype.ext (funext fun a => ?_)
    exact (hE _ a).symm.trans ((congrFun (congrArg Subtype.val hvw) a).trans (hE _ a))
  rw [finrank_fintype_fun_eq_card, Fintype.card_subtype] at h1
  omega

private theorem exists_weights [DecidableEq ι] {m : ℕ} (i : Fin m → ι) (h : Fin m → A → K)
    (S : Finset ι) : ∃ V : ι → A → K, (∀ j, i j ∈ S → ∑ a, h j a * V (i j) a = 0) ∧
      Fintype.card A ≤ #{a | ∏ t ∈ S, V t a ≠ 0} + #{j | i j ∈ S} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert t S ht ih =>
    obtain ⟨V, hV, hc⟩ := ih
    set u : A → K := fun a => ∏ t ∈ S, V t a with hu
    change _ ≤ #{a | u a ≠ 0} + _ at hc
    obtain ⟨v, hv, hvc⟩ := exists_finrank_le_card_support
      (orth u fun j : {j // i j = t} => h j)
    have hle := card_support_le_finrank_orth u fun j : {j // i j = t} => h j
    rw [Fintype.card_subtype] at hle
    have hVS : ∀ s ∈ S, Function.update V t v s = V s := fun s hs =>
      Function.update_of_ne (ne_of_mem_of_not_mem hs ht) _ _
    refine ⟨Function.update V t v, fun j hj => ?_, ?_⟩
    · rcases mem_insert.1 hj with hj | hj
      · rw [hj, Function.update_self]
        exact hv.2 ⟨j, hj⟩
      · rw [hVS _ hj]
        exact hV j hj
    · have h1 : (univ.filter fun a => ∏ s ∈ insert t S, Function.update V t v s a ≠ 0) =
          univ.filter fun a => v a ≠ 0 := by
        refine filter_congr fun a _ => ?_
        rw [prod_insert ht, Function.update_self, prod_congr rfl fun s hs => by rw [hVS s hs]]
        refine ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h fun h0 => h ?_⟩
        exact hv.1 a h0
      have h2 : #{j | i j ∈ insert t S} = #{j | i j = t} + #{j | i j ∈ S} := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext j
          simp
        · exact disjoint_filter.2 fun j _ h1 h2 => ht (h1 ▸ h2)
      rw [h1, h2]
      omega

variable [Fintype ι]

/-- **The lemma of Tao on the slice rank of a diagonal function.** Let `T` be a function of at least
two variables in a finite set `A` with values in a field such that `T x ≠ 0` if and only if all
coordinates of `x` are equal. Then `T` is not a sum of fewer than `|A|` slices.

For three variables this is Lemma 6 of E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free
sets*, arXiv:1606.09575, and Lemma 1 of T. Tao, *A symmetric formulation of the
Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*. -/
theorem card_le_of_hasSliceRankLE [Nontrivial ι] {T : (ι → A) → K} {m : ℕ}
    (hT : ∀ x, T x ≠ 0 ↔ ∀ i j, x i = x j) (h : HasSliceRankLE T m) : Fintype.card A ≤ m := by
  classical
  obtain ⟨f, hf, hTf⟩ := h
  choose i h g hf using hf
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  set S : Finset ι := (univ.erase i₀).erase i₁ with hS
  have hi₁ : i₁ ∉ S := notMem_erase _ _
  have hSi : insert i₁ S = univ.erase i₀ := insert_erase (mem_erase.2 ⟨h01.symm, mem_univ _⟩)
  obtain ⟨V, hV, hc⟩ := exists_weights i h S
  set u : A → K := fun a => ∏ t ∈ S, V t a with hu
  change _ ≤ #{a | u a ≠ 0} + _ at hc
  let W := orth u fun j : {j // i j = i₁} => h j
  have hW := card_support_le_finrank_orth u fun j : {j // i j = i₁} => h j
  let U := Submodule.span K (Set.range fun j : {j // i j = i₀} => h j)
  have hU : finrank K U ≤ Fintype.card {j // i j = i₀} := finrank_range_le_card _
  let c : A → K := fun a => T fun _ => a
  have hc0 : ∀ a, c a ≠ 0 := fun a => (hT _).2 fun _ _ => rfl
  have key : ∀ w ∈ W, (fun a => c a * (u a * w a)) ∈ U := by
    intro w hw
    set V' : ι → A → K := Function.update V i₁ w with hV'
    have hV'S : ∀ s ∈ S, V' s = V s := fun s hs =>
      Function.update_of_ne (ne_of_mem_of_not_mem hs hi₁) _ _
    have horth : ∀ j, i j ≠ i₀ → ∑ a, h j a * V' (i j) a = 0 := by
      intro j hj
      by_cases hj1 : i j = i₁
      · rw [hj1, hV', Function.update_self]
        exact hw.2 ⟨j, hj1⟩
      · have : i j ∈ S := mem_erase.2 ⟨hj1, mem_erase.2 ⟨hj, mem_univ _⟩⟩
        rw [hV'S _ this]
        exact hV j this
    let P : (ι → A) → K := fun x => ∏ t ∈ univ.erase i₀, V' t (x t)
    have hdiag : ∀ a, ∑ x, (if x i₀ = a then T x * P x else 0) = c a * (u a * w a) := by
      intro a
      rw [sum_eq_single (fun _ => a)]
      · simp only [ite_true, P, c]
        rw [← hSi, prod_insert hi₁, hV', Function.update_self, mul_comm (w a),
          prod_congr rfl fun s hs => by rw [← hV', hV'S s hs]]
      · intro x _ hx
        split_ifs with hxa
        · have : T x = 0 := by
            by_contra h0
            exact hx (funext fun t => ((hT x).1 h0 t i₀).trans hxa)
          rw [this, zero_mul]
        · rfl
      · simp
    have hzero : ∀ j, i j ≠ i₀ → ∀ a, ∑ x, (if x i₀ = a then f j x * P x else 0) = 0 := by
      intro j hj a
      rw [sum_split (i j)]
      refine sum_eq_zero fun y _ => ?_
      have : ∀ b, (if (Equiv.funSplitAt (i j) A).symm (b, y) i₀ = a then
          f j ((Equiv.funSplitAt (i j) A).symm (b, y)) *
            P ((Equiv.funSplitAt (i j) A).symm (b, y)) else 0) =
          (h j b * V' (i j) b) * (if y ⟨i₀, hj.symm⟩ = a then
            g j y * ∏ t ∈ ((univ.erase i₀).erase (i j)).attach,
              V' t (y ⟨t, ne_of_mem_erase t.2⟩) else 0) := by
        intro b
        rw [split_apply_of_ne hj.symm]
        split_ifs
        · rw [hf, split_apply_self]
          simp only [P]
          rw [← mul_prod_erase (univ.erase i₀) _ (mem_erase.2 ⟨hj, mem_univ (i j)⟩),
            split_apply_self, ← prod_attach ((univ.erase i₀).erase (i j))]
          have e1 : (fun t : {t // t ≠ i j} => (Equiv.funSplitAt (i j) A).symm (b, y) t) = y :=
            funext fun t => split_apply_of_ne t.2 _ _
          rw [e1, prod_congr rfl fun t _ => by rw [split_apply_of_ne (ne_of_mem_erase t.2)]]
          ring
        · rw [mul_zero]
      simp only [this, ← sum_mul, horth j hj, zero_mul]
    have hspan : ∀ j, i j = i₀ → ∃ d : K, ∀ a,
        ∑ x, (if x i₀ = a then f j x * P x else 0) = d * h j a := by
      intro j hj
      refine ⟨∑ y : {t // t ≠ i j} → A, g j y * ∏ t ∈ (univ.erase i₀).attach,
        V' t (y ⟨t, fun h => ne_of_mem_erase t.2 (h.trans hj)⟩), fun a => ?_⟩
      rw [sum_split (i j), sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single a]
      · have e0 : (Equiv.funSplitAt (i j) A).symm (a, y) i₀ = a := by
          rw [← hj, split_apply_self]
        rw [ite_eq_left e0, hf, split_apply_self]
        simp only [P]
        rw [← prod_attach (univ.erase i₀)]
        have e1 : (fun t : {t // t ≠ i j} => (Equiv.funSplitAt (i j) A).symm (a, y) t) = y :=
          funext fun t => split_apply_of_ne t.2 _ _
        rw [e1, prod_congr rfl fun t _ => by
          rw [split_apply_of_ne fun h => ne_of_mem_erase t.2 (h.trans hj)]]
        ring
      · intro b _ hb
        rw [ite_eq_right]
        rwa [← hj, split_apply_self]
      · simp
    have hsum : (fun a => c a * (u a * w a)) =
        ∑ j, fun a => ∑ x, (if x i₀ = a then f j x * P x else 0) := by
      funext a
      rw [← hdiag a, Finset.sum_apply, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [hTf, sum_mul]
      · simp
    rw [hsum]
    refine U.sum_mem fun j _ => ?_
    by_cases hj : i j = i₀
    · obtain ⟨d, hd⟩ := hspan j hj
      have : (fun a => ∑ x, (if x i₀ = a then f j x * P x else 0)) = d • h j := funext hd
      rw [this]
      exact U.smul_mem _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · have : (fun a => ∑ x, (if x i₀ = a then f j x * P x else 0)) = 0 := funext (hzero j hj)
      rw [this]
      exact U.zero_mem
  let Φ : W →ₗ[K] U :=
    { toFun := fun w => ⟨_, key w w.2⟩
      map_add' := fun v w => by ext a; simp [mul_add]
      map_smul' := fun d w => Subtype.ext (funext fun a => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
  have hΦ : finrank K W ≤ finrank K U := by
    refine LinearMap.finrank_le_finrank_of_injective (f := Φ) fun v w hvw => ?_
    refine Subtype.ext (funext fun a => ?_)
    by_cases ha : u a = 0
    · rw [v.2.1 a ha, w.2.1 a ha]
    · exact mul_left_cancel₀ ha (mul_left_cancel₀ (hc0 a)
        (congrFun (congrArg Subtype.val hvw) a))
  rw [Fintype.card_subtype] at hU hW
  change _ ≤ finrank K W + _ at hW
  have hm : #{j | i j ∈ S} + #{j | i j = i₁} + #{j | i j = i₀} = m := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · convert card_fin m using 2
      ext j
      by_cases h0 : i j = i₀ <;> by_cases h1 : i j = i₁ <;> simp [hS, h0, h1]
    · refine disjoint_left.2 fun j h1 h2 => ?_
      have h2 := (mem_filter.1 h2).2
      rcases mem_union.1 h1 with h1 | h1
      · have := (mem_filter.1 h1).2
        simp [hS, h2] at this
      · exact h01 (h2.symm.trans (mem_filter.1 h1).2)
    · exact disjoint_filter.2 fun j _ h1 h2 => hi₁ (h2 ▸ h1)
  omega

omit [DecidableEq K] in
/-- **The slice rank of a diagonal function** of at least two variables in a finite set `A` is
`|A|`: Lemma 6 of E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*,
arXiv:1606.09575, for any number of variables. -/
theorem sliceRank_eq_card [Nontrivial ι] {T : (ι → A) → K}
    (hT : ∀ x, T x ≠ 0 ↔ ∀ i j, x i = x j) : sliceRank T = Fintype.card A := by
  classical
  exact le_antisymm (sliceRank_le (hasSliceRankLE_card (Classical.arbitrary ι) T))
    (card_le_of_hasSliceRankLE hT (hasSliceRankLE_sliceRank T))

end Diagonal

end TopComb.SliceRank
