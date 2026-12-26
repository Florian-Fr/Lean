module

public import TopComb.Simplicial.Garland
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Cochains with coefficients `ℤ/2`, norms and coboundary expansion

A finite complex is a family `S` of finite subsets of a finite type `α` that is closed under subsets
(the conventions of `TopComb.SetChain`; the empty face belongs to `S`, so cohomology is reduced). A
cochain is a function `Finset α → ZMod 2`; in degree `k` only its values on the faces with
`n = k + 1` vertices matter. All notions below are indexed by the **number of vertices** `n`, so the
cochains of degree `k` belong to `n = k + 1`, and `n = 0` is the degree `-1` of the empty face.

* `cobdTwo φ t = ∑_{v ∈ t} φ (t \ {v})`, `IsCocycle`, `IsCoboundary`;
* `CohomologyVanishes S n`: every cocycle is a coboundary; `cohomologyVanishes_iff_hZero`: this is
  the vanishing `SetChain.HZero (ZMod 2) S k` of reduced homology, `n = k + 1`;
* `FaceNorm α`: a norm on cochains that is subadditive and monotone in the support, given by a
  monotone and subadditive function on sets of faces; `FaceNorm.ofWeight` is the norm of a weight
  function on the faces, `hammingNorm` the size of the support, `normalizedNorm S` the fraction of
  the faces of `S`, `topNorm S n` the weights that count the faces with `n` vertices
  above a face;
* `classNorm N S n φ`: the distance of `φ` from the coboundaries;
* `IsExpanding N S n ε`: `ε ‖[φ]‖ ≤ ‖δφ‖` (coboundary expansion); `expansionConst` is the largest
  such `ε`;
* `IsCofilling N S n L`: every coboundary `δφ` is the coboundary of some `ψ` with `‖ψ‖ ≤ L ‖δφ‖`
  (a cofilling, or coisoperimetric, inequality);
* `IsCosystolic N S n η`: a cocycle that is not a coboundary has norm at least `η`.

`isExpanding_iff` says that a complex is `ε`-expanding if and only if its cohomology vanishes and it
satisfies the `ε⁻¹`-cofilling inequality, and `exists_isExpanding_iff` that some positive `ε` exists
if and only if the cohomology vanishes. The definitions follow D. Dotterrer, T. Kaufman and
U. Wagner, *On expansion and topological overlap* (arXiv:1506.04558), and N. Linial, R. Meshulam,
*Homological connectivity of random 2-complexes* (2006); M. Gromov, *Singularities, expanders and
topology of maps, Part 2* (2010). For cochains of degree `1` with values in a group, on
two-dimensional complexes, see `TauCeti.h1`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α : Type*}

/-! ### The coboundary -/

section Coboundary

variable [DecidableEq α]

/-- The coboundary of cochains with coefficients `ℤ/2`: `(δφ)(t) = ∑_{v ∈ t} φ (t \ {v})`. -/
def cobdTwo : (Finset α → ZMod 2) →ₗ[ZMod 2] (Finset α → ZMod 2) where
  toFun φ t := ∑ v ∈ t, φ (t.erase v)
  map_add' φ ψ := by ext t; simp [Finset.sum_add_distrib]
  map_smul' a φ := by ext t; simp [Finset.mul_sum]

theorem cobdTwo_apply (φ : Finset α → ZMod 2) (t : Finset α) :
    cobdTwo φ t = ∑ v ∈ t, φ (t.erase v) := rfl

end Coboundary

/-- Evaluation of a cochain on a chain. -/
def evalTwo (φ : Finset α → ZMod 2) : (Finset α →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp]
theorem evalTwo_single (φ : Finset α → ZMod 2) (s : Finset α) (a : ZMod 2) :
    evalTwo φ (Finsupp.single s a) = a * φ s := by
  simp [evalTwo]

theorem evalTwo_bdFace [LinearOrder α] (φ : Finset α → ZMod 2) (s : Finset α) :
    evalTwo φ (SetChain.bdFace (ZMod 2) s) = cobdTwo φ s := by
  have h : ∀ v, SetChain.sgn (ZMod 2) s v = 1 := fun v => by
    unfold SetChain.sgn
    rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  simp [SetChain.bdFace, h, cobdTwo_apply]

/-- The coboundary is dual to the boundary of `TopComb.SetChain`. -/
theorem evalTwo_bd [LinearOrder α] (φ : Finset α → ZMod 2) (c : Finset α →₀ ZMod 2) :
    evalTwo φ (SetChain.bd (ZMod 2) c) = evalTwo (cobdTwo φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a => rw [SetChain.bd_single, map_smul, evalTwo_bdFace, evalTwo_single, smul_eq_mul]

/-- `δ ∘ δ = 0`. -/
theorem cobdTwo_cobdTwo [inst : DecidableEq α] (φ : Finset α → ZMod 2) :
    cobdTwo (cobdTwo φ) = 0 := by
  classical
  let o : LinearOrder α := linearOrderOfSTO WellOrderingRel
  obtain rfl : inst = o.toDecidableEq := Subsingleton.elim _ _
  ext s
  rw [← evalTwo_bdFace, ← evalTwo_bd, SetChain.bd_bdFace, map_zero, Pi.zero_apply]

theorem add_self_cochain (φ : Finset α → ZMod 2) : φ + φ = 0 := by
  ext s; exact CharTwo.add_self_eq_zero _

/-! ### Cocycles, coboundaries and cohomology -/

section Cohomology

variable [DecidableEq α] {S : Set (Finset α)} {n : ℕ} {φ ψ : Finset α → ZMod 2}

/-- `φ` is a cocycle of `S` on the faces with `n` vertices: `δφ` vanishes on the faces of `S` with
`n + 1` vertices. -/
def IsCocycle (S : Set (Finset α)) (n : ℕ) (φ : Finset α → ZMod 2) : Prop :=
  ∀ t ∈ S, #t = n + 1 → cobdTwo φ t = 0

/-- `φ` is a coboundary on the faces of `S` with `n` vertices. -/
def IsCoboundary (S : Set (Finset α)) (n : ℕ) (φ : Finset α → ZMod 2) : Prop :=
  ∃ ψ, ∀ s ∈ S, #s = n → φ s = cobdTwo ψ s

/-- The reduced cohomology of `S` with coefficients `ℤ/2` in degree `n - 1` vanishes: every cocycle
on the faces with `n` vertices is a coboundary. -/
def CohomologyVanishes (S : Set (Finset α)) (n : ℕ) : Prop :=
  ∀ φ, IsCocycle S n φ → IsCoboundary S n φ

theorem IsCocycle.add (hφ : IsCocycle S n φ) (hψ : IsCocycle S n ψ) : IsCocycle S n (φ + ψ) :=
  fun t ht hc => by rw [map_add, Pi.add_apply, hφ t ht hc, hψ t ht hc, add_zero]

theorem IsCoboundary.add (hφ : IsCoboundary S n φ) (hψ : IsCoboundary S n ψ) :
    IsCoboundary S n (φ + ψ) := by
  obtain ⟨a, ha⟩ := hφ
  obtain ⟨b, hb⟩ := hψ
  exact ⟨a + b, fun s hs hc => by rw [map_add, Pi.add_apply, Pi.add_apply, ha s hs hc, hb s hs hc]⟩

theorem isCoboundary_cobdTwo (ψ : Finset α → ZMod 2) : IsCoboundary S n (cobdTwo ψ) :=
  ⟨ψ, fun _ _ _ => rfl⟩

theorem isCocycle_cobdTwo (ψ : Finset α → ZMod 2) : IsCocycle S n (cobdTwo ψ) :=
  fun t _ _ => by rw [cobdTwo_cobdTwo]; rfl

/-- The coboundary of a cochain only depends on its values on the facets. -/
theorem cobdTwo_congr (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : ∀ s ∈ S, #s = n → φ s = ψ s)
    {t : Finset α} (ht : t ∈ S) (hc : #t = n + 1) : cobdTwo φ t = cobdTwo ψ t :=
  Finset.sum_congr rfl fun v hv => h _ (hS t ht _ (Finset.erase_subset _ _)) (by
    rw [Finset.card_erase_of_mem hv, hc, Nat.add_sub_cancel])

theorem IsCoboundary.isCocycle (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : IsCoboundary S n φ) :
    IsCocycle S n φ := by
  obtain ⟨ψ, hψ⟩ := h
  exact fun t ht hc => (cobdTwo_congr hS hψ ht hc).trans (isCocycle_cobdTwo (S := S) ψ t ht hc)

end Cohomology

/-- A functional that vanishes on the kernel of `g` factors through `g`. -/
private theorem exists_factor {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (g : V →ₗ[K] W) (e : V →ₗ[K] K) (h : ∀ c, g c = 0 → e c = 0) :
    ∃ f : W →ₗ[K] K, ∀ c, f (g c) = e c := by
  have h1 : e ∈ LinearMap.range g.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).2 fun c hc => h c hc
  obtain ⟨f, hf⟩ := h1
  exact ⟨f, fun c => LinearMap.congr_fun hf c⟩

/-- Vanishing of reduced cohomology with coefficients `ℤ/2` in degree `k` is the vanishing of
reduced homology: both say that the faces with `k`, `k + 1`, `k + 2` vertices give an exact
sequence. -/
theorem cohomologyVanishes_iff_hZero [LinearOrder α] (S : Set (Finset α)) (k : ℕ) :
    CohomologyVanishes S (k + 1) ↔ SetChain.HZero (ZMod 2) S k := by
  -- a chain supported on the faces with `n` vertices only sees those values of a cochain
  have heval : ∀ {n : ℕ} {φ ψ : Finset α → ZMod 2} {c : Finset α →₀ ZMod 2},
      SetChain.supp (ZMod 2) S n c → (∀ s ∈ S, #s = n → φ s = ψ s) →
        evalTwo φ c = evalTwo ψ c := by
    intro n φ ψ c hc h
    simp only [evalTwo, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := (SetChain.supp_iff _).1 hc s (Finsupp.mem_support_iff.1 hs)
    rw [h s h1 h2]
  have hsingle : ∀ {n : ℕ} {s : Finset α}, s ∈ S → #s = n →
      SetChain.supp (ZMod 2) S n (Finsupp.single s 1) := fun h1 h2 =>
    Finsupp.single_mem_supported _ _ ⟨h1, h2⟩
  -- a functional on chains is evaluation of a cochain
  have hfun : ∀ (f : (Finset α →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : Finset α →₀ ZMod 2),
      evalTwo (fun s => f (Finsupp.single s 1)) c = f c := by
    intro f c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s a =>
      rw [evalTwo_single, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · intro h z hz hbz
    let M := (Finsupp.supported (ZMod 2) (ZMod 2) (SetChain.faces S (k + 2))).map
      (SetChain.bd (ZMod 2))
    by_contra hne
    have hzM : z ∉ M := by
      rintro ⟨y, hy, rfl⟩
      exact hne ⟨y, hy, rfl⟩
    obtain ⟨f, hfz, hfM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzM inferInstance
    have hf0 : ∀ y ∈ M, f y = 0 := fun y hy => by
      have : f y ∈ M.map f := Submodule.mem_map_of_mem hy
      rwa [hfM] at this
    obtain ⟨ψ, hψ⟩ := h (fun s => f (Finsupp.single s 1)) fun t ht htc => by
      have h1 := evalTwo_bd (fun s => f (Finsupp.single s 1)) (Finsupp.single t 1)
      rw [evalTwo_single, one_mul, hfun] at h1
      rw [← h1]
      exact hf0 _ ⟨_, hsingle ht htc, rfl⟩
    apply hfz
    rw [← hfun f z, heval hz hψ, ← evalTwo_bd, hbz, map_zero]
  · intro h φ hφ
    -- `φ` vanishes on the cycles, so it factors through the boundary
    let A := Finsupp.supported (ZMod 2) (ZMod 2) (SetChain.faces S (k + 1))
    let g := SetChain.bd (ZMod 2) ∘ₗ A.subtype
    obtain ⟨f, hf⟩ := exists_factor (V := A) g (evalTwo φ ∘ₗ A.subtype) fun c hc => by
      obtain ⟨y, hy, hyc⟩ := h c c.2 hc
      change evalTwo φ (c : Finset α →₀ ZMod 2) = 0
      rw [← hyc, evalTwo_bd, heval (ψ := 0) hy hφ]
      simp [evalTwo]
    refine ⟨fun s => f (Finsupp.single s 1), fun s hs hsc => ?_⟩
    have h1 := hf ⟨Finsupp.single s 1, hsingle hs hsc⟩
    change f (SetChain.bd (ZMod 2) (Finsupp.single s 1)) = evalTwo φ (Finsupp.single s 1) at h1
    rw [evalTwo_single, one_mul] at h1
    rw [← h1, ← hfun f, evalTwo_bd, evalTwo_single, one_mul]

/-! ### Norms -/

/-- A norm on cochains with coefficients `ℤ/2` that only depends on the support, given as a function
on finite sets of faces with `‖∅‖ = 0` that is monotone and subadditive: `‖C‖ ≤ ‖A‖ + ‖B‖` whenever
`C ⊆ A ∪ B`. -/
structure FaceNorm (α : Type*) where
  /-- The norm of a finite set of faces. -/
  toFun : Finset (Finset α) → ℝ
  empty' : toFun ∅ = 0
  le_add' : ∀ A B C : Finset (Finset α), (∀ s ∈ C, s ∈ A ∨ s ∈ B) → toFun C ≤ toFun A + toFun B

namespace FaceNorm

instance : CoeFun (FaceNorm α) fun _ => Finset (Finset α) → ℝ := ⟨toFun⟩

variable (N : FaceNorm α)

@[simp]
theorem apply_empty : N ∅ = 0 := N.empty'

theorem mono {A B : Finset (Finset α)} (h : A ⊆ B) : N A ≤ N B := by
  simpa using N.le_add' B ∅ A fun s hs => Or.inl (h hs)

theorem nonneg (A : Finset (Finset α)) : 0 ≤ N A := by
  simpa using N.mono (Finset.empty_subset A)

theorem union_le [DecidableEq (Finset α)] (A B : Finset (Finset α)) : N (A ∪ B) ≤ N A + N B :=
  N.le_add' A B _ fun _ => Finset.mem_union.1

theorem biUnion_le [DecidableEq (Finset α)] {ι : Type*} (I : Finset ι)
    (A : ι → Finset (Finset α)) : N (I.biUnion A) ≤ ∑ i ∈ I, N (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (N.union_le _ _).trans (by gcongr)

/-- The norm given by nonnegative weights on the faces. -/
def ofWeight (w : Finset α → ℝ) (hw : ∀ s, 0 ≤ w s) : FaceNorm α where
  toFun A := ∑ s ∈ A, w s
  empty' := Finset.sum_empty
  le_add' A B C h := by
    classical
    calc ∑ s ∈ C, w s ≤ ∑ s ∈ A ∪ B, w s :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_union.2 (h s hs))
            fun s _ _ => hw s
      _ ≤ ∑ s ∈ A ∪ B, w s + ∑ s ∈ A ∩ B, w s :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hw s)
      _ = _ := Finset.sum_union_inter

theorem ofWeight_apply (w : Finset α → ℝ) (hw : ∀ s, 0 ≤ w s) (A : Finset (Finset α)) :
    ofWeight w hw A = ∑ s ∈ A, w s := rfl

variable [Fintype α] (S : Set (Finset α)) (n : ℕ)

/-- The norm of a cochain on the faces of `S` with `n` vertices. -/
def norm (φ : Finset α → ZMod 2) : ℝ := N ((SetChain.facesFin S n).filter fun s => φ s ≠ 0)

variable {S n}

theorem norm_nonneg (φ : Finset α → ZMod 2) : 0 ≤ N.norm S n φ := N.nonneg _

theorem norm_mono {φ ψ : Finset α → ZMod 2} (h : ∀ s ∈ S, #s = n → φ s ≠ 0 → ψ s ≠ 0) :
    N.norm S n φ ≤ N.norm S n ψ :=
  N.mono fun s hs => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨h3, h4⟩ := SetChain.mem_facesFin.1 h1
    exact Finset.mem_filter.2 ⟨h1, h s h3 h4 h2⟩

theorem norm_congr {φ ψ : Finset α → ZMod 2} (h : ∀ s ∈ S, #s = n → φ s = ψ s) :
    N.norm S n φ = N.norm S n ψ :=
  le_antisymm (N.norm_mono fun s h1 h2 h3 => h s h1 h2 ▸ h3)
    (N.norm_mono fun s h1 h2 h3 => (h s h1 h2).symm ▸ h3)

theorem norm_eq_zero {φ : Finset α → ZMod 2} (h : ∀ s ∈ S, #s = n → φ s = 0) :
    N.norm S n φ = 0 := by
  rw [N.norm_congr (ψ := 0) h]
  simp [norm]

@[simp]
theorem norm_zero : N.norm S n 0 = 0 := N.norm_eq_zero fun _ _ _ => rfl

theorem norm_add_le (φ ψ : Finset α → ZMod 2) :
    N.norm S n (φ + ψ) ≤ N.norm S n φ + N.norm S n ψ := by
  refine N.le_add' _ _ _ fun s hs => ?_
  simp only [Finset.mem_filter, Pi.add_apply] at hs ⊢
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  exact hs.2 (by rw [h1 hs.1, h2 hs.1, add_zero])

theorem norm_sum_le {ι : Type*} (I : Finset ι) (φ : ι → Finset α → ZMod 2) :
    N.norm S n (∑ i ∈ I, φ i) ≤ ∑ i ∈ I, N.norm S n (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.norm_add_le _ _).trans (by gcongr)

theorem norm_le_one (φ : Finset α → ZMod 2) : N.norm S n φ ≤ N.norm S n 1 :=
  N.norm_mono fun _ _ _ _ => by simp

variable (S) in
/-- Every face of `S` has positive norm. -/
def Faithful : Prop := ∀ s ∈ S, 0 < N {s}

theorem Faithful.norm_eq_zero_iff {N : FaceNorm α} (hN : N.Faithful S) {φ : Finset α → ZMod 2} :
    N.norm S n φ = 0 ↔ ∀ s ∈ S, #s = n → φ s = 0 := by
  refine ⟨fun h s hs hc => ?_, N.norm_eq_zero⟩
  by_contra hne
  have h1 : N {s} ≤ N.norm S n φ := N.mono (Finset.singleton_subset_iff.2
    (Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 ⟨hs, hc⟩, hne⟩))
  exact absurd (hN s hs) (by rw [← h]; exact not_lt.2 h1)

end FaceNorm

/-- The Hamming norm: the number of faces in the support. -/
def hammingNorm (α : Type*) : FaceNorm α := FaceNorm.ofWeight (fun _ => 1) fun _ => zero_le_one

theorem hammingNorm_apply (A : Finset (Finset α)) : hammingNorm α A = #A := by
  simp [hammingNorm, FaceNorm.ofWeight_apply]

section Norms

variable [Fintype α] (S : Set (Finset α)) (n : ℕ)

theorem hammingNorm_norm (φ : Finset α → ZMod 2) :
    (hammingNorm α).norm S n φ = #((SetChain.facesFin S n).filter fun s => φ s ≠ 0) :=
  hammingNorm_apply _

omit [Fintype α] in
theorem hammingNorm_faithful : (hammingNorm α).Faithful S := fun s _ => by
  simp [hammingNorm_apply]

/-- The normalized Hamming norm of a complex `S`: the fraction of the faces of `S` with `n` vertices
that lie in the support. -/
def normalizedNorm : FaceNorm α :=
  FaceNorm.ofWeight (fun s => (#(SetChain.facesFin S #s) : ℝ)⁻¹) fun _ => by positivity

theorem normalizedNorm_norm (φ : Finset α → ZMod 2) :
    (normalizedNorm S).norm S n φ =
      #((SetChain.facesFin S n).filter fun s => φ s ≠ 0) / #(SetChain.facesFin S n) := by
  rw [FaceNorm.norm, normalizedNorm, FaceNorm.ofWeight_apply, div_eq_mul_inv, ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun s hs => ?_
  rw [(SetChain.mem_facesFin.1 (Finset.mem_filter.1 hs).1).2]

theorem normalizedNorm_norm_one (h : (SetChain.facesFin S n).Nonempty) :
    (normalizedNorm S).norm S n 1 = 1 := by
  rw [normalizedNorm_norm, Finset.filter_true_of_mem (by simp)]
  exact div_self (by exact_mod_cast h.card_ne_zero)

theorem normalizedNorm_faithful : (normalizedNorm S).Faithful S := fun s hs => by
  rw [normalizedNorm, FaceNorm.ofWeight_apply, Finset.sum_singleton]
  have : 0 < #(SetChain.facesFin S #s) :=
    Finset.card_pos.2 ⟨s, SetChain.mem_facesFin.2 ⟨hs, rfl⟩⟩
  positivity

open scoped Classical in
/-- The norm that weights a face `s` by the number of faces of `S` with `n` vertices containing it,
divided by `C(n, #s)` times the number of all faces with `n` vertices. For a pure complex and its
facets this is the weight function used for coboundary expansion by A. Lubotzky, R. Meshulam and
S. Mozes, *Expansion of building-like complexes* (arXiv:1407.6303). -/
def topNorm : FaceNorm α :=
  FaceNorm.ofWeight (fun s => #((SetChain.facesFin S n).filter (s ⊆ ·)) /
    (n.choose #s * #(SetChain.facesFin S n))) fun _ => by positivity

/-- In the norm `topNorm S n` the faces with `m ≤ n` vertices together have norm `1`. -/
theorem topNorm_norm_one (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {m : ℕ} (hm : m ≤ n)
    (h : (SetChain.facesFin S n).Nonempty) : (topNorm S n).norm S m 1 = 1 := by
  classical
  have hn : (#(SetChain.facesFin S n) : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  have hc : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [FaceNorm.norm, topNorm, FaceNorm.ofWeight_apply, Finset.filter_true_of_mem (by simp)]
  have h1 : ∀ s ∈ SetChain.facesFin S m,
      (#((SetChain.facesFin S n).filter (s ⊆ ·)) : ℝ) / (n.choose #s * #(SetChain.facesFin S n)) =
        (#((SetChain.facesFin S n).filter (s ⊆ ·)) : ℝ) *
          (n.choose m * #(SetChain.facesFin S n) : ℝ)⁻¹ := fun s hs => by
    rw [(SetChain.mem_facesFin.1 hs).2, div_eq_mul_inv]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum]
  have h2 : ∑ s ∈ SetChain.facesFin S m, #((SetChain.facesFin S n).filter (s ⊆ ·)) =
      #(SetChain.facesFin S n) * n.choose m := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun s t : Finset α => s ⊆ t)).trans ?_
    refine Finset.sum_eq_card_nsmul fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := SetChain.mem_facesFin.1 ht
    rw [← ht2, ← Finset.card_powersetCard]
    congr 1
    ext s
    rw [Finset.mem_bipartiteBelow, SetChain.mem_facesFin, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hS t ht1 s h.1, h.2⟩, h.1⟩⟩
  rw [h2]
  push_cast
  field_simp

end Norms

/-! ### Distance to the coboundaries, expansion, cofilling and cosystoles -/

section Expansion

variable [Fintype α] [DecidableEq α] (N : FaceNorm α) (S : Set (Finset α)) (n : ℕ)

/-- The distance `‖[φ]‖ = min ‖φ + δψ‖` of a cochain from the coboundaries. -/
def classNorm (φ : Finset α → ZMod 2) : ℝ := ⨅ ψ, N.norm S n (φ + cobdTwo ψ)

/-- **Coboundary expansion**: `ε ‖[φ]‖ ≤ ‖δφ‖` for every cochain `φ` on the faces with `n`
vertices. -/
def IsExpanding (ε : ℝ) : Prop :=
  ∀ φ, ε * classNorm N S n φ ≤ N.norm S (n + 1) (cobdTwo φ)

/-- The **cofilling inequality** with constant `L`: every coboundary `δφ` on the faces with `n + 1`
vertices has a cofilling `ψ`, that is `δψ = δφ`, with `‖ψ‖ ≤ L ‖δφ‖`. -/
def IsCofilling (L : ℝ) : Prop :=
  ∀ φ, ∃ ψ, (∀ t ∈ S, #t = n + 1 → cobdTwo ψ t = cobdTwo φ t) ∧
    N.norm S n ψ ≤ L * N.norm S (n + 1) (cobdTwo φ)

/-- **Large cosystoles**: every cocycle on the faces with `n` vertices that is not a coboundary has
norm at least `η`. -/
def IsCosystolic (η : ℝ) : Prop :=
  ∀ φ, IsCocycle S n φ → ¬ IsCoboundary S n φ → η ≤ N.norm S n φ

/-- The **coboundary expansion constant**: the infimum of `‖δφ‖ / ‖[φ]‖` over the cochains `φ` that
are not coboundaries (and `0` if every cochain is a coboundary). -/
def expansionConst : ℝ :=
  sInf {r | ∃ φ, ¬ IsCoboundary S n φ ∧ r = N.norm S (n + 1) (cobdTwo φ) / classNorm N S n φ}

variable {N S n}

/-- The distance to the coboundaries is attained. -/
theorem exists_classNorm_eq (φ : Finset α → ZMod 2) :
    ∃ ψ, classNorm N S n φ = N.norm S n (φ + cobdTwo ψ) := by
  obtain ⟨ψ, hψ⟩ := exists_eq_ciInf_of_finite (f := fun ψ => N.norm S n (φ + cobdTwo ψ))
  exact ⟨ψ, hψ.symm⟩

theorem classNorm_le (φ ψ : Finset α → ZMod 2) :
    classNorm N S n φ ≤ N.norm S n (φ + cobdTwo ψ) :=
  ciInf_le (Set.finite_range _).bddBelow ψ

theorem classNorm_le_norm (φ : Finset α → ZMod 2) : classNorm N S n φ ≤ N.norm S n φ := by
  simpa using classNorm_le (N := N) (S := S) (n := n) φ 0

theorem classNorm_nonneg (φ : Finset α → ZMod 2) : 0 ≤ classNorm N S n φ := by
  obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := N) (S := S) (n := n) φ
  exact hψ ▸ N.norm_nonneg _

theorem classNorm_eq_zero_of_isCoboundary {φ : Finset α → ZMod 2} (h : IsCoboundary S n φ) :
    classNorm N S n φ = 0 := by
  obtain ⟨ψ, hψ⟩ := h
  refine le_antisymm ((classNorm_le φ ψ).trans_eq (N.norm_eq_zero fun s hs hc => ?_))
    (classNorm_nonneg _)
  rw [Pi.add_apply, hψ s hs hc]
  exact CharTwo.add_self_eq_zero _

theorem classNorm_eq_zero_iff (hN : N.Faithful S) {φ : Finset α → ZMod 2} :
    classNorm N S n φ = 0 ↔ IsCoboundary S n φ := by
  refine ⟨fun h => ?_, classNorm_eq_zero_of_isCoboundary⟩
  obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := N) (S := S) (n := n) φ
  refine ⟨ψ, fun s hs hc => ?_⟩
  have := hN.norm_eq_zero_iff.1 (hψ.symm.trans h) s hs hc
  rwa [Pi.add_apply, CharTwo.add_eq_zero] at this

theorem classNorm_pos_iff (hN : N.Faithful S) {φ : Finset α → ZMod 2} :
    0 < classNorm N S n φ ↔ ¬ IsCoboundary S n φ := by
  rw [← classNorm_eq_zero_iff hN, (classNorm_nonneg φ).lt_iff_ne, ne_comm]

theorem IsExpanding.mono {ε ε' : ℝ} (h : IsExpanding N S n ε) (hε : ε' ≤ ε) :
    IsExpanding N S n ε' := fun φ =>
  (mul_le_mul_of_nonneg_right hε (classNorm_nonneg φ)).trans (h φ)

/-- Expansion gives cofillings with the inverse constant. -/
theorem IsExpanding.isCofilling {ε : ℝ} (hε : 0 < ε) (h : IsExpanding N S n ε) :
    IsCofilling N S n ε⁻¹ := by
  intro φ
  obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := N) (S := S) (n := n) φ
  refine ⟨φ + cobdTwo ψ, fun t _ _ => by rw [map_add, cobdTwo_cobdTwo, add_zero], ?_⟩
  rw [← hψ, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
  exact h φ

/-- Expansion makes the cohomology vanish. -/
theorem IsExpanding.cohomologyVanishes (hN : N.Faithful S) {ε : ℝ} (hε : 0 < ε)
    (h : IsExpanding N S n ε) : CohomologyVanishes S n := by
  intro φ hφ
  have h1 := h φ
  rw [N.norm_eq_zero hφ] at h1
  exact (classNorm_eq_zero_iff hN).1
    (le_antisymm (nonpos_of_mul_nonpos_right h1 hε) (classNorm_nonneg φ))

/-- If the cohomology vanishes, cofillings give expansion. -/
theorem IsCofilling.isExpanding {L : ℝ} (hL : 0 < L) (h : IsCofilling N S n L)
    (hS : CohomologyVanishes S n) : IsExpanding N S n L⁻¹ := by
  intro φ
  obtain ⟨ψ, hψ, hle⟩ := h φ
  obtain ⟨χ, hχ⟩ := hS (φ + ψ) fun t ht hc => by
    rw [map_add, Pi.add_apply, hψ t ht hc]; exact CharTwo.add_self_eq_zero _
  rw [inv_mul_eq_div, div_le_iff₀ hL, mul_comm]
  refine ((classNorm_le φ χ).trans_eq (N.norm_congr fun s hs hc => ?_)).trans hle
  rw [Pi.add_apply, ← hχ s hs hc, Pi.add_apply, ← add_assoc]
  rw [show φ s + φ s = 0 from CharTwo.add_self_eq_zero _, zero_add]

/-- **Coboundary expansion is vanishing of cohomology and a cofilling inequality**: Lemma 4 of
D. Dotterrer, T. Kaufman and U. Wagner, *On expansion and topological overlap*
(arXiv:1506.04558). -/
theorem isExpanding_iff (hN : N.Faithful S) {ε : ℝ} (hε : 0 < ε) :
    IsExpanding N S n ε ↔ CohomologyVanishes S n ∧ IsCofilling N S n ε⁻¹ :=
  ⟨fun h => ⟨h.cohomologyVanishes hN hε, h.isCofilling hε⟩, fun h => by
    simpa using h.2.isExpanding (inv_pos.2 hε) h.1⟩

/-- Every finite complex satisfies some cofilling inequality. -/
theorem exists_isCofilling (hN : N.Faithful S) : ∃ L, 0 < L ∧ IsCofilling N S n L := by
  classical
  -- the finitely many cochains with nonzero coboundary give a smallest positive value
  let r : (Finset α → ZMod 2) → ℝ := fun φ => N.norm S n φ / N.norm S (n + 1) (cobdTwo φ)
  obtain ⟨φ₀, h0⟩ := Finite.exists_max r
  refine ⟨r φ₀ + 1, ?_, fun φ => ?_⟩
  · have : 0 ≤ r φ₀ := div_nonneg (N.norm_nonneg _) (N.norm_nonneg _)
    linarith
  rcases (N.norm_nonneg (S := S) (n := n + 1) (cobdTwo φ)).eq_or_lt with h | h
  · refine ⟨0, fun t ht hc => ?_, by rw [← h]; simp⟩
    rw [hN.norm_eq_zero_iff.1 h.symm t ht hc, map_zero, Pi.zero_apply]
  · refine ⟨φ, fun _ _ _ => rfl, ?_⟩
    rw [← div_le_iff₀ h]
    exact (h0 φ).trans (by linarith)

/-- **Some positive expansion constant exists if and only if the cohomology vanishes.** -/
theorem exists_isExpanding_iff (hN : N.Faithful S) :
    (∃ ε, 0 < ε ∧ IsExpanding N S n ε) ↔ CohomologyVanishes S n := by
  refine ⟨fun ⟨ε, hε, h⟩ => h.cohomologyVanishes hN hε, fun h => ?_⟩
  obtain ⟨L, hL, hLc⟩ := exists_isCofilling (N := N) (S := S) (n := n) hN
  exact ⟨L⁻¹, inv_pos.2 hL, hLc.isExpanding hL h⟩

/-- The expansion constant is the largest `ε` for which the complex is `ε`-expanding. -/
theorem isExpanding_iff_le_expansionConst (hN : N.Faithful S) (h : ∃ φ, ¬ IsCoboundary S n φ)
    {ε : ℝ} : IsExpanding N S n ε ↔ ε ≤ expansionConst N S n := by
  have hbdd : BddBelow {r | ∃ φ, ¬ IsCoboundary S n φ ∧
      r = N.norm S (n + 1) (cobdTwo φ) / classNorm N S n φ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, _, rfl⟩
    exact div_nonneg (N.norm_nonneg _) (classNorm_nonneg _)
  constructor
  · intro hε
    obtain ⟨φ₀, h0⟩ := h
    refine le_csInf ⟨_, φ₀, h0, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [le_div_iff₀ ((classNorm_pos_iff hN).2 hφ)]
    exact hε φ
  · intro hε φ
    by_cases hφ : IsCoboundary S n φ
    · rw [classNorm_eq_zero_of_isCoboundary hφ, mul_zero]
      exact N.norm_nonneg _
    · rw [← le_div_iff₀ ((classNorm_pos_iff hN).2 hφ)]
      exact hε.trans (csInf_le hbdd ⟨φ, hφ, rfl⟩)

/-- **The expansion constant is positive if and only if the cohomology vanishes** (Remark 1 after
Definition 1.1 of A. Lubotzky, R. Meshulam and S. Mozes, arXiv:1407.6303). It is assumed that some
cochain is not a coboundary, since the minimum in the definition is otherwise over the empty set. -/
theorem expansionConst_pos_iff (hN : N.Faithful S) (h : ∃ φ, ¬ IsCoboundary S n φ) :
    0 < expansionConst N S n ↔ CohomologyVanishes S n := by
  rw [← exists_isExpanding_iff hN]
  exact ⟨fun h0 => ⟨_, h0, (isExpanding_iff_le_expansionConst hN h).2 le_rfl⟩,
    fun ⟨ε, hε, hεS⟩ => hε.trans_le ((isExpanding_iff_le_expansionConst hN h).1 hεS)⟩

/-- A complex with vanishing cohomology has cosystoles as large as one likes. -/
theorem CohomologyVanishes.isCosystolic (h : CohomologyVanishes S n) (η : ℝ) :
    IsCosystolic N S n η := fun φ hφ hn => absurd (h φ hφ) hn

theorem IsCosystolic.mono {η η' : ℝ} (h : IsCosystolic N S n η) (hη : η' ≤ η) :
    IsCosystolic N S n η' := fun φ hφ hn => hη.trans (h φ hφ hn)

theorem IsCofilling.mono {L L' : ℝ} (h : IsCofilling N S n L) (hL : L ≤ L') :
    IsCofilling N S n L' := fun φ => by
  obtain ⟨ψ, h1, h2⟩ := h φ
  exact ⟨ψ, h1, h2.trans (mul_le_mul_of_nonneg_right hL (N.norm_nonneg _))⟩

/-- **Cofilling as expansion away from the cocycles**, (3) of arXiv:1506.04558: the cofilling
inequality with constant `L` says that `‖δφ‖ ≥ L⁻¹ ‖φ + ζ‖` for some cocycle `ζ`. -/
theorem isCofilling_iff_exists_cocycle {L : ℝ} :
    IsCofilling N S n L ↔ ∀ φ, ∃ ζ, IsCocycle S n ζ ∧
      N.norm S n (φ + ζ) ≤ L * N.norm S (n + 1) (cobdTwo φ) := by
  constructor
  · intro h φ
    obtain ⟨ψ, h1, h2⟩ := h φ
    refine ⟨φ + ψ, fun t ht hc => ?_, ?_⟩
    · rw [map_add, Pi.add_apply, h1 t ht hc]; exact CharTwo.add_self_eq_zero _
    · rwa [← add_assoc, add_self_cochain, zero_add]
  · intro h φ
    obtain ⟨ζ, h1, h2⟩ := h φ
    exact ⟨φ + ζ, fun t ht hc => by rw [map_add, Pi.add_apply, h1 t ht hc, add_zero], h2⟩

end Expansion

end TopComb.Expansion
