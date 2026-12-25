module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Convenient.HomSpace
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Operads in topological spaces

An operad `O` consists of spaces `O(n)`, `n ≥ 0`, with a right action of the symmetric group `𝔖_n`
on `O(n)`, a point `1 ∈ O(1)`, and structural maps
`μ : (O(n₁) × ⋯ × O(n_k)) × O(k) → O(n₁ + ⋯ + n_k)`, which are associative, have `1` as a unit and
are equivariant; `O(0)` is a point.

* `SymmetricSequence`: spaces `O(n)` with right actions of the symmetric groups;
  `SymmetricSequence.relabel e : O(n) → O(m)` for a bijection `e` of the sets of `m` and of `n`
  letters is the action of `e` if `m = n` as natural numbers;
* `TopOperad`: operads, with the structural map `TopOperad.comp` and the unit `TopOperad.one`;
* `TopOperad.IsSymmetricFree`: the actions of the symmetric groups are free;
* `TopOperad.Hom` and the category of operads.

These are Definitions 7.1 and 7.4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, who
follow J. P. May, *The geometry of iterated loop spaces* (1972).

## Conventions

* The letters of `n₁ + ⋯ + n_k` are the pairs `(i, j)` with `1 ≤ i ≤ k`, `1 ≤ j ≤ n_i` in the
  lexicographic order; this is the bijection `finSigmaFinEquiv` of Mathlib. The associativity of
  this numbering is `finSigmaFinEquiv_assoc`.
* The text works in the category of compactly generated spaces, with the products of that category.
  Here the spaces are arbitrary, the products have the product topology, and the structural maps are
  *k-continuous* (`KContinuous`): their compositions with all continuous maps from compact Hausdorff
  spaces are continuous. This is the same as continuity for the compactly generated topology on the
  product. Every continuous map is k-continuous.
* A morphism of operads preserves the unit. The definition in the text lists the compatibility with
  the actions of the symmetric groups and with the structural maps; the unit is included here
  because it corresponds to the condition `Θ₁(x; 1) = x` for the action of an operad on a space.
-/

@[expose] public section

open Equiv Topology CategoryTheory
open MulOpposite (op)

universe w v v' v''

namespace TopComb

/-! ### k-continuous maps -/

/-- The family of all compact Hausdorff spaces, which are the test spaces for k-continuity. -/
abbrev CompactTest (K : CompHaus.{w}) : Type w := K

/-- A map is *k-continuous* if its compositions with all continuous maps from compact Hausdorff
spaces are continuous. For maps from a compactly generated space this is continuity. -/
abbrev KContinuous {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : Y → Z) : Prop :=
  ContinuousGeneratedBy CompactTest.{w} f

instance isGeneratedBy_compactTest_prod (K L : CompHaus.{w}) :
    IsGeneratedBy CompactTest.{w} (CompactTest K × CompactTest L) :=
  inferInstanceAs (IsGeneratedBy CompactTest.{w} (CompactTest (CompHaus.of (K × L))))

namespace KContinuous

variable {W Y Z : Type*} [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Z]

theorem prodMk {f : W → Y} {g : W → Z} (hf : KContinuous.{w} f) (hg : KContinuous.{w} g) :
    KContinuous.{w} fun x ↦ (f x, g x) :=
  fun _ u ↦ (hf u).prodMk (hg u)

theorem pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {f : W → ∀ i, Z i}
    (hf : ∀ i, KContinuous.{w} fun x ↦ f x i) : KContinuous.{w} f :=
  fun _ u ↦ continuous_pi fun i ↦ hf i u

/-- A k-continuous map from a compactly generated space is continuous. -/
theorem continuous [IsGeneratedBy CompactTest.{w} W] {f : W → Y} (hf : KContinuous.{w} f) :
    Continuous f :=
  (IsGeneratedBy.continuous_iff CompactTest.{w} f).2 fun _ u ↦ hf u

end KContinuous

/-! ### The numbering of the pairs -/

section Numbering

variable {k : ℕ} {n : Fin k → ℕ}

/-- The bijection of the pairs `(i, j)` with the letters of `n₁ + ⋯ + n_k` is the lexicographic
order. -/
theorem finSigmaFinEquiv_lt {i i' : Fin k} {j : Fin (n i)} {j' : Fin (n i')}
    (h : i < i' ∨ i = i' ∧ (j : ℕ) < j') :
    finSigmaFinEquiv (⟨i, j⟩ : (i : Fin k) × Fin (n i)) < finSigmaFinEquiv ⟨i', j'⟩ := by
  rcases h with h | ⟨rfl, h⟩
  · rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    let N (t : ℕ) : ℕ := if h : t < k then n ⟨t, h⟩ else 0
    have key (a : Fin k) : ∑ p : Fin a, n (Fin.castLE a.2.le p) = ∑ p ∈ Finset.range a, N p := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h : (p : ℕ) < k := p.2.trans a.2
      simp only [N, h, ↓reduceDIte]
      rfl
    have h1 : ∑ p ∈ Finset.range (i + 1), N p ≤ ∑ p ∈ Finset.range i', N p :=
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have h2 : N i = n i := dite_eq_left i.2
    rw [Finset.sum_range_succ, h2, ← key, ← key] at h1
    have h3 := j.2
    simp only at h1 ⊢
    omega
  · rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    exact Nat.add_lt_add_left h _

theorem finSigmaFinEquiv_lt_iff {i i' : Fin k} {j : Fin (n i)} {j' : Fin (n i')} :
    finSigmaFinEquiv (⟨i, j⟩ : (i : Fin k) × Fin (n i)) < finSigmaFinEquiv ⟨i', j'⟩ ↔
      i < i' ∨ i = i' ∧ (j : ℕ) < j' := by
  refine ⟨fun h ↦ ?_, finSigmaFinEquiv_lt⟩
  by_contra hn
  obtain h' | ⟨rfl, h'⟩ : i' < i ∨ i' = i ∧ (j' : ℕ) ≤ j := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact absurd (.inl h1) hn
    · exact .inr ⟨h1.symm, not_lt.1 fun h2 ↦ hn (.inr ⟨h1, h2⟩)⟩
    · exact .inl h1
  · exact lt_asymm h (finSigmaFinEquiv_lt (.inl h'))
  · rcases h'.lt_or_eq with h2 | h2
    · exact lt_asymm h (finSigmaFinEquiv_lt (.inr ⟨rfl, h2⟩))
    · rw [Fin.ext h2] at h
      exact lt_irrefl _ h

/-- The letters of `∑ᵢ ∑ⱼ m(i, j)` and of `∑ₚ m(p)`, for `p` in the letters of `∑ᵢ nᵢ`, have the
same number. -/
theorem sum_finSigmaFinEquiv (m : Fin (∑ i, n i) → ℕ) :
    ∑ i, ∑ j, m (finSigmaFinEquiv ⟨i, j⟩) = ∑ p, m p := by
  rw [← finSigmaFinEquiv.sum_comp m, Fintype.sum_sigma]

/-- **The numbering of the triples `(i, j, l)` is associative**: the letter `((i, j), l)` of
`∑ₚ m(p)` and the letter `(i, (j, l))` of `∑ᵢ ∑ⱼ m(i, j)` have the same number. -/
theorem finSigmaFinEquiv_assoc (m : Fin (∑ i, n i) → ℕ) (i : Fin k) (j : Fin (n i))
    (l : Fin (m (finSigmaFinEquiv ⟨i, j⟩))) :
    finCongr (sum_finSigmaFinEquiv m) (finSigmaFinEquiv
      (⟨i, finSigmaFinEquiv (⟨j, l⟩ : (j : Fin (n i)) × Fin (m (finSigmaFinEquiv ⟨i, j⟩)))⟩ :
        (i : Fin k) × Fin (∑ j, m (finSigmaFinEquiv ⟨i, j⟩)))) =
      finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨i, j⟩, l⟩ : (p : Fin (∑ i, n i)) × Fin (m p)) := by
  -- the map from the first numbering to the second one is strictly monotone and surjective
  let f (x : Fin (∑ i, ∑ j, m (finSigmaFinEquiv ⟨i, j⟩))) : Fin (∑ p, m p) :=
    let y := finSigmaFinEquiv.symm x
    let z := finSigmaFinEquiv.symm y.2
    finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨y.1, z.1⟩, z.2⟩ : (p : Fin (∑ i, n i)) × Fin (m p))
  have hf (i : Fin k) (j : Fin (n i)) (l : Fin (m (finSigmaFinEquiv ⟨i, j⟩))) :
      f (finSigmaFinEquiv ⟨i, finSigmaFinEquiv (⟨j, l⟩ :
        (j : Fin (n i)) × Fin (m (finSigmaFinEquiv ⟨i, j⟩)))⟩) =
        finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨i, j⟩, l⟩ := by
    simp only [f]
    rw [Equiv.symm_apply_apply]
    simp only
    rw [Equiv.symm_apply_apply]
  have hs (x) : ∃ i j l, x = finSigmaFinEquiv (⟨i, finSigmaFinEquiv (⟨j, l⟩ :
      (j : Fin (n i)) × Fin (m (finSigmaFinEquiv ⟨i, j⟩)))⟩ :
        (i : Fin k) × Fin (∑ j, m (finSigmaFinEquiv ⟨i, j⟩))) := by
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    exact ⟨i, j, l, rfl⟩
  have hmono : StrictMono f := by
    intro x x' h
    obtain ⟨i, j, l, rfl⟩ := hs x
    obtain ⟨i', j', l', rfl⟩ := hs x'
    rw [hf, hf]
    rcases finSigmaFinEquiv_lt_iff.1 h with h | ⟨rfl, h⟩
    · exact finSigmaFinEquiv_lt (.inl (finSigmaFinEquiv_lt (.inl h)))
    · rcases finSigmaFinEquiv_lt_iff.1 (Fin.lt_def.2 h) with h | ⟨rfl, h⟩
      · exact finSigmaFinEquiv_lt (.inl (finSigmaFinEquiv_lt (.inr ⟨rfl, h⟩)))
      · exact finSigmaFinEquiv_lt (.inr ⟨rfl, h⟩)
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨⟨p, l⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    exact ⟨_, hf i j l⟩
  have hcast : StrictMono ⇑(finCongr (sum_finSigmaFinEquiv m)) := fun _ _ h ↦ h
  have h : ⇑(finCongr (sum_finSigmaFinEquiv m)) = f :=
    (hcast.range_inj_of_wellFoundedLT hmono).1
      ((finCongr _).surjective.range_eq.trans hsurj.range_eq.symm)
  rw [h, hf]

variable {n' : Fin k → ℕ}

/-- The bijection `(i, j) ↦ (π(i), σᵢ(j))` of the letters of `n₁ + ⋯ + n_k` with the letters of
`n'₁ + ⋯ + n'_k`, for a permutation `π` of the blocks and bijections `σᵢ` of the block `i` with the
block `π(i)`. -/
def blockEquiv (π : Perm (Fin k)) (σ : ∀ i, Fin (n i) ≃ Fin (n' (π i))) :
    Fin (∑ i, n i) ≃ Fin (∑ i, n' i) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr π σ).trans finSigmaFinEquiv)

theorem blockEquiv_apply (π : Perm (Fin k)) (σ : ∀ i, Fin (n i) ≃ Fin (n' (π i))) (i : Fin k)
    (j : Fin (n i)) :
    blockEquiv π σ (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨π i, σ i j⟩ := by
  rw [blockEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable (n) in
/-- The permutation `π_{n₁,…,n_k}` of Definition 7.1 of arXiv:2004.12350: the `k` blocks with
`n₁, …, n_k` letters are permuted as `π` permutes `1, …, k`. The block `π(i)` of the image has `n_i`
letters. -/
def blockPermutation (π : Perm (Fin k)) : Fin (∑ i, n i) ≃ Fin (∑ i, n (π.symm i)) :=
  blockEquiv π fun i ↦ finCongr (congrArg n (π.symm_apply_apply i).symm)

theorem blockPermutation_apply (π : Perm (Fin k)) (i : Fin k) (j : Fin (n (π.symm i))) :
    blockPermutation n π (finSigmaFinEquiv ⟨π.symm i, j⟩) =
      finSigmaFinEquiv (⟨i, j⟩ : (i : Fin k) × Fin (n (π.symm i))) := by
  have key (i₁ i₂ : Fin k) (h : i₁ = i₂) (j₁ : Fin (n (π.symm i₁))) (j₂ : Fin (n (π.symm i₂)))
      (hj : (j₁ : ℕ) = j₂) : finSigmaFinEquiv (⟨i₁, j₁⟩ : (i : Fin k) × Fin (n (π.symm i))) =
        finSigmaFinEquiv ⟨i₂, j₂⟩ := by
    subst h
    rw [Fin.ext hj]
  rw [blockPermutation, blockEquiv_apply]
  exact key _ _ (π.apply_symm_apply i) _ _ rfl

/-- The permutation `(π₁, …, π_k)` of Definition 7.1 of arXiv:2004.12350: the image under the
inclusion `𝔖_{n₁} × ⋯ × 𝔖_{n_k} → 𝔖_{n₁ + ⋯ + n_k}`. -/
def sumPermutation (σ : ∀ i, Perm (Fin (n i))) : Perm (Fin (∑ i, n i)) :=
  blockEquiv 1 σ

theorem sumPermutation_apply (σ : ∀ i, Perm (Fin (n i))) (i : Fin k) (j : Fin (n i)) :
    sumPermutation σ (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨i, σ i j⟩ :=
  blockEquiv_apply 1 σ i j

end Numbering

/-! ### Symmetric sequences -/

/-- A *symmetric sequence*: topological spaces `O(n)` with a right action of the symmetric group
`𝔖_n` on `O(n)`. A right action is an action of the opposite group. -/
structure SymmetricSequence where
  /-- The space `O(n)`. -/
  obj : ℕ → Type v
  [top : ∀ n, TopologicalSpace (obj n)]
  [act : ∀ n, MulAction (Perm (Fin n))ᵐᵒᵖ (obj n)]
  [cont : ∀ n, ContinuousConstSMul (Perm (Fin n))ᵐᵒᵖ (obj n)]

namespace SymmetricSequence

attribute [instance] top act cont

variable (O : SymmetricSequence.{v})

/-- The map `O(n) → O(m)` given by a bijection `e` of the sets of `m` and of `n` letters. Then
`m = n`, and the map is the right action of `e`. -/
def relabel {m n : ℕ} (e : Fin m ≃ Fin n) (x : O.obj n) : O.obj m :=
  have h : n = m := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  op (e.trans (finCongr h)) • (h ▸ x)

variable {O}

theorem relabel_perm {n : ℕ} (e : Perm (Fin n)) (x : O.obj n) : O.relabel e x = op e • x := rfl

theorem relabel_refl {n : ℕ} (x : O.obj n) : O.relabel (.refl _) x = x := one_smul _ x

theorem relabel_finCongr_self {n : ℕ} (h : n = n) (x : O.obj n) : O.relabel (finCongr h) x = x :=
  one_smul _ x

theorem relabel_relabel {m n l : ℕ} (e : Fin m ≃ Fin n) (f : Fin n ≃ Fin l) (x : O.obj l) :
    O.relabel e (O.relabel f x) = O.relabel (e.trans f) x := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨f⟩
  exact (mul_smul (op e) (op f) x).symm

theorem continuous_relabel {m n : ℕ} (e : Fin m ≃ Fin n) : Continuous (O.relabel e) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact continuous_const_smul (op e)

end SymmetricSequence

/-! ### Operads -/

/-- **An operad** in topological spaces: Definition 7.1 of arXiv:2004.12350. The structural map
`comp n (b₁, …, b_k) a` is `μ(b₁, …, b_k; a)`. The maps `relabel (finCongr h) : O(n) → O(m)` are the
identifications for equal numbers `m = n`. -/
structure TopOperad extends SymmetricSequence.{v} where
  /-- The space `O(0)` is a point. -/
  [uniqueZero : Unique (obj 0)]
  /-- The structural map `μ : (O(n₁) × ⋯ × O(n_k)) × O(k) → O(n₁ + ⋯ + n_k)`. -/
  comp {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, obj (n i)) (a : obj k) : obj (∑ i, n i)
  continuous_comp {k : ℕ} (n : Fin k → ℕ) :
    KContinuous.{w} fun p : (∀ i, obj (n i)) × obj k ↦ comp n p.1 p.2
  /-- The element `1 ∈ O(1)`. -/
  one : obj 1
  /-- `μ(c₁, …, c_n; μ(b₁, …, b_k; a)) = μ(d₁, …, d_k; a)`, where `dᵢ` is the value of `μ` on `bᵢ`
  and the elements `c_{(i,1)}, …, c_{(i,nᵢ)}`. -/
  comp_assoc {k : ℕ} (n : Fin k → ℕ) (m : Fin (∑ i, n i) → ℕ) (c : ∀ p, obj (m p))
    (b : ∀ i, obj (n i)) (a : obj k) :
    toSymmetricSequence.relabel (finCongr (sum_finSigmaFinEquiv m)) (comp m c (comp n b a)) =
      comp (fun i ↦ ∑ j, m (finSigmaFinEquiv ⟨i, j⟩))
        (fun i ↦ comp (fun j ↦ m (finSigmaFinEquiv ⟨i, j⟩))
          (fun j ↦ c (finSigmaFinEquiv ⟨i, j⟩)) (b i)) a
  /-- `μ(a; 1) = a`. -/
  comp_one {n : ℕ} (a : obj n) : comp (fun _ : Fin 1 ↦ n) (fun _ ↦ a) one =
    toSymmetricSequence.relabel (finCongr (Fin.sum_univ_one _)) a
  /-- `μ(1, …, 1; b) = b`. -/
  one_comp {k : ℕ} (b : obj k) : comp (fun _ : Fin k ↦ 1) (fun _ ↦ one) b =
    toSymmetricSequence.relabel (finCongr (by simp)) b
  /-- `μ(b₁, …, b_k; a · π) = μ(b_{π⁻¹(1)}, …, b_{π⁻¹(k)}; a) · π_{n₁,…,n_k}`. -/
  comp_smul {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, obj (n i)) (a : obj k) (π : Perm (Fin k)) :
    comp n b (op π • a) = toSymmetricSequence.relabel (blockPermutation n π)
      (comp (fun i ↦ n (π.symm i)) (fun i ↦ b (π.symm i)) a)
  /-- `μ(b₁ · π₁, …, b_k · π_k; a) = μ(b₁, …, b_k; a) · (π₁, …, π_k)`. -/
  smul_comp {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, obj (n i)) (a : obj k) (σ : ∀ i, Perm (Fin (n i))) :
    comp n (fun i ↦ op (σ i) • b i) a = op (sumPermutation σ) • comp n b a

namespace TopOperad

attribute [instance] uniqueZero

/-- An operad is `𝔖`-*free* if the symmetric group `𝔖_n` acts freely on `O(n)` for every `n`:
Definition 7.1 of arXiv:2004.12350. -/
def IsSymmetricFree (O : TopOperad.{w, v}) : Prop :=
  ∀ n, IsFreeAction (Perm (Fin n))ᵐᵒᵖ (O.obj n)

variable {O : TopOperad.{w, v}} {k : ℕ}

theorem relabel_comp_congr {n n' : Fin k → ℕ} (h : ∀ i, n i = n' i) (b : ∀ i, O.obj (n' i))
    (a : O.obj k) :
    O.comp n (fun i ↦ O.relabel (finCongr (h i)) (b i)) a =
      O.relabel (finCongr (Finset.sum_congr rfl fun i _ ↦ h i)) (O.comp n' b a) := by
  obtain rfl : n = n' := funext h
  simp only [SymmetricSequence.relabel_finCongr_self]

/-- **The two equivariance conditions together**: for a permutation `π` of `1, …, k` and bijections
`σᵢ` of the letters of the block `i` with those of the block `π(i)`,
`μ(b_{π(1)} · σ₁, …, b_{π(k)} · σ_k; a · π) = μ(b₁, …, b_k; a) · (π, σ)`. -/
theorem comp_relabel {n n' : Fin k → ℕ} (π : Perm (Fin k)) (σ : ∀ i, Fin (n i) ≃ Fin (n' (π i)))
    (b : ∀ i, O.obj (n' i)) (a : O.obj k) :
    O.comp n (fun i ↦ O.relabel (σ i) (b (π i))) (op π • a) =
      O.relabel (blockEquiv π σ) (O.comp n' b a) := by
  obtain rfl : n = fun i ↦ n' (π i) := funext fun i ↦ Fin.equiv_iff_eq.1 ⟨σ i⟩
  have h1 : O.comp (fun i ↦ n' (π i)) (fun i ↦ O.relabel (σ i) (b (π i))) (op π • a) =
      op (sumPermutation σ) • O.comp (fun i ↦ n' (π i)) (fun i ↦ b (π i)) (op π • a) :=
    O.smul_comp _ (fun i ↦ b (π i)) (op π • a) σ
  have h2 (i : Fin k) : n' (π (π.symm i)) = n' i := congrArg n' (π.apply_symm_apply i)
  have h3 : (fun i ↦ b (π (π.symm i))) = fun i ↦ O.relabel (finCongr (h2 i)) (b i) :=
    funext fun i ↦ by
      have key : ∀ (i' : Fin k) (h : i' = i) (h' : n' i' = n' i),
          b i' = O.relabel (finCongr h') (b i) := by
        rintro _ rfl h'
        exact (SymmetricSequence.relabel_finCongr_self _ _).symm
      exact key _ (π.apply_symm_apply i) (h2 i)
  rw [h1, O.comp_smul, h3, relabel_comp_congr h2, ← SymmetricSequence.relabel_perm,
    SymmetricSequence.relabel_relabel, SymmetricSequence.relabel_relabel]
  congr 1
  refine Equiv.ext fun x ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [Equiv.trans_apply, Equiv.trans_apply, sumPermutation_apply, blockPermutation,
    blockEquiv_apply, blockEquiv_apply]
  refine Fin.ext ?_
  rw [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  simp only [h2]
  rfl

/-! ### Morphisms -/

/-- **A morphism of operads** `Φ : O → D`: equivariant maps `Φ_n : O(n) → D(n)` that are compatible
with the structural maps and the units. Definition 7.4 of arXiv:2004.12350. -/
structure Hom (O : TopOperad.{w, v}) (D : TopOperad.{w, v'}) where
  /-- The map `Φ_n : O(n) → D(n)`. -/
  toFun (n : ℕ) : O.obj n → D.obj n
  continuous_toFun (n : ℕ) : KContinuous.{w} (toFun n)
  map_smul {n : ℕ} (π : Perm (Fin n)) (a : O.obj n) : toFun n (op π • a) = op π • toFun n a
  map_comp {k : ℕ} (n : Fin k → ℕ) (b : ∀ i, O.obj (n i)) (a : O.obj k) :
    toFun _ (O.comp n b a) = D.comp n (fun i ↦ toFun (n i) (b i)) (toFun k a)
  map_one : toFun 1 O.one = D.one

namespace Hom

variable {D : TopOperad.{w, v'}} {E : TopOperad.{w, v''}}

@[ext]
theorem ext {Φ Ψ : Hom O D} (h : ∀ n a, Φ.toFun n a = Ψ.toFun n a) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  exact funext fun n ↦ funext (h n)

theorem map_relabel (Φ : Hom O D) {m n : ℕ} (e : Fin m ≃ Fin n) (a : O.obj n) :
    Φ.toFun m (O.relabel e a) = D.relabel e (Φ.toFun n a) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  exact Φ.map_smul e a

/-- The identity morphism. -/
def id (O : TopOperad.{w, v}) : Hom O O where
  toFun _ a := a
  continuous_toFun _ := continuous_id.continuousGeneratedBy
  map_smul _ _ := rfl
  map_comp _ _ _ := rfl
  map_one := rfl

/-- The composition of morphisms. -/
def comp (Φ : Hom O D) (Ψ : Hom D E) : Hom O E where
  toFun n a := Ψ.toFun n (Φ.toFun n a)
  continuous_toFun n := (Ψ.continuous_toFun n).comp (Φ.continuous_toFun n)
  map_smul π a := by rw [Φ.map_smul, Ψ.map_smul]
  map_comp n b a := by rw [Φ.map_comp, Ψ.map_comp]
  map_one := by rw [Φ.map_one, Ψ.map_one]

end Hom

/-- **The category of operads**: Definition 7.4 of arXiv:2004.12350. -/
instance : Category TopOperad.{w, v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

theorem id_toFun (O : TopOperad.{w, v}) (n : ℕ) (a : O.obj n) : Hom.toFun (𝟙 O) n a = a := rfl

theorem comp_toFun {O D E : TopOperad.{w, v}} (Φ : O ⟶ D) (Ψ : D ⟶ E) (n : ℕ) (a : O.obj n) :
    Hom.toFun (Φ ≫ Ψ) n a = Hom.toFun Ψ n (Hom.toFun Φ n a) := rfl

end TopOperad

end TopComb
