module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

/-!
# Simplicial chains indexed by finite sets

For a linearly ordered vertex type `α` and a coefficient ring `R`, a chain is a finitely supported
function `Finset α →₀ R`; a face `s` stands for the oriented simplex with the vertices of `s` in
increasing order. The boundary is the augmented alternating boundary

`∂ s = ∑_{v ∈ s} (-1)^{#{w ∈ s | w < v}} (s \ {v})`,

so that the boundary of a vertex is the empty face. A simplicial complex is a family `S` of finite
sets; a chain of `S` with `n` vertices is a chain supported on the members of `S` with `n`
elements (`SetChain.supp`).

* `SetChain.bd`, `SetChain.bd_bd`: the boundary and `∂ ∘ ∂ = 0`;
* `SetChain.HZero R S k`: the reduced homology `H̃_k(S; R)` vanishes, i.e. every chain of `S` with
  `k + 1` vertices and zero boundary is the boundary of a chain of `S` with `k + 2` vertices;
* `SetChain.hZero_rat_of_cocycle_real`: if every real `k`-cocycle of `S` is a coboundary, then
  `H̃_k(S; ℚ) = 0`;
* `SetChain.not_hZero_of_card_lt`: over a field, `H̃_k(S) ≠ 0` when the number of `k`-faces
  exceeds the numbers of `(k - 1)`- and `(k + 1)`-faces together (the Betti number inequality
  `β_k ≥ f_k − f_{k−1} − f_{k+1}`).

These chains are the augmented ordered simplicial chains; in degrees `k ≥ 1` their homology is that
of TauCeti's `orderedSimplicialChainComplex` (see `TopComb.Simplicial.Homology.Bridge`).
-/

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α : Type*} [LinearOrder α]

/-- The number of vertices of `s` below `v`: the position of `v` in the increasing enumeration
of `s`. -/
def pos (s : Finset α) (v : α) : ℕ := (s.filter (· < v)).card

/-- The sign `(-1)^{pos s v}` of deleting `v` from `s`. -/
def sgn (R : Type*) [CommRing R] (s : Finset α) (v : α) : R := (-1) ^ pos s v

theorem pos_erase_add {s : Finset α} {v w : α} (hv : v ∈ s) :
    pos (s.erase v) w + (if v < w then 1 else 0) = pos s w := by
  unfold pos
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, h⟩)]
    have : 0 < (s.filter (· < w)).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (s := s.filter (· < w)) (a := v)
      (fun hm => h (Finset.mem_filter.1 hm).2)]
    rfl

variable (R : Type*) [CommRing R]

/-- Exchange of two deletions: the two orders of deleting `v` and `w` carry opposite signs. -/
theorem sgn_mul_sgn_erase {s : Finset α} {v w : α} (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    sgn R s v * sgn R (s.erase v) w = -(sgn R s w * sgn R (s.erase w) v) := by
  unfold sgn
  have h1 := pos_erase_add (w := w) hv
  have h2 := pos_erase_add (w := v) hw
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hvw with h | h
  · simp only [h, not_lt.2 h.le, ite_true, ite_false] at h1 h2
    rw [show pos s w + pos (s.erase w) v = pos s v + pos (s.erase v) w + 1 by omega, pow_succ]
    ring
  · simp only [h, not_lt.2 h.le, ite_true, ite_false] at h1 h2
    rw [show pos s v + pos (s.erase v) w = pos s w + pos (s.erase w) v + 1 by omega, pow_succ]
    ring

theorem sgn_sq (s : Finset α) (v : α) : sgn R s v * sgn R s v = 1 := by
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; simp

/-- The boundary of a single face. -/
def bdFace (s : Finset α) : Finset α →₀ R := ∑ v ∈ s, sgn R s v • single (s.erase v) 1

/-- The augmented alternating boundary of chains. -/
def bd : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) := linearCombination R (bdFace R)

theorem bd_single (s : Finset α) (a : R) :
    bd R (single s a) = a • bdFace R s := by
  simp [bd]

theorem bd_single_one (s : Finset α) : bd R (single s 1) = bdFace R s := by
  simp [bd_single]

theorem bdFace_apply (s t : Finset α) :
    bdFace R s t = ∑ v ∈ s, if s.erase v = t then sgn R s v else 0 := by
  simp [bdFace, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem bd_bdFace (s : Finset α) : bd R (bdFace R s) = 0 := by
  classical
  have : bd R (bdFace R s) = ∑ x ∈ s.offDiag,
      (sgn R s x.1 * sgn R (s.erase x.1) x.2) • single ((s.erase x.1).erase x.2) (1 : R) := by
    rw [bdFace, map_sum]
    simp_rw [map_smul, bd_single_one, bdFace, Finset.smul_sum, smul_smul]
    rw [Finset.sum_sigma', ← Finset.sum_bij (s := s.offDiag)
      (fun x _ => (⟨x.1, x.2⟩ : (_ : α) × α)) ?_ ?_ ?_ (fun _ _ => rfl)]
    · intro x hx
      simp only [Finset.mem_offDiag] at hx
      simp only [Finset.mem_sigma, Finset.mem_erase]
      exact ⟨hx.1, hx.2.2.symm, hx.2.1⟩
    · intro x _ y _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx
      exact ⟨(x.1, x.2), Finset.mem_offDiag.2 ⟨hx.1, hx.2.2, hx.2.1.symm⟩, rfl⟩
  rw [this]
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_offDiag] at hx
    dsimp only
    rw [Finset.erase_right_comm, sgn_mul_sgn_erase R hx.1 hx.2.1 hx.2.2, neg_smul,
      neg_add_cancel]
  · intro x hx _ h
    simp only [Finset.mem_offDiag] at hx
    exact hx.2.2 (congrArg Prod.fst h).symm
  · intro x hx
    simp only [Finset.mem_offDiag] at hx ⊢
    exact ⟨hx.2.1, hx.1, Ne.symm hx.2.2⟩
  · intro x _; rfl

/-- `∂ ∘ ∂ = 0`. -/
theorem bd_bd (c : Finset α →₀ R) : bd R (bd R c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a => rw [bd_single, map_smul, bd_bdFace, smul_zero]

/-! ### Chains of a complex and vanishing of reduced homology -/

/-- The faces of `S` with `n` vertices. -/
def faces (S : Set (Finset α)) (n : ℕ) : Set (Finset α) := {s | s ∈ S ∧ s.card = n}

/-- `c` is a chain of `S` with `n` vertices: it is supported on faces of `S` with `n` vertices. -/
def supp (S : Set (Finset α)) (n : ℕ) (c : Finset α →₀ R) : Prop :=
  c ∈ Finsupp.supported R R (faces S n)

omit [LinearOrder α] in
theorem supp_iff {S : Set (Finset α)} {n : ℕ} {c : Finset α →₀ R} :
    supp R S n c ↔ ∀ s, c s ≠ 0 → s ∈ S ∧ s.card = n := by
  simp only [supp, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]
  rfl

/-- The reduced homology `H̃_k(S; R)` vanishes: every chain of `S` with `k + 1` vertices and zero
boundary is the boundary of a chain of `S` with `k + 2` vertices. For `k = 0` this is the vanishing
of reduced `H̃₀`, since the boundary of a vertex is the empty face. -/
def HZero (S : Set (Finset α)) (k : ℕ) : Prop :=
  ∀ z, supp R S (k + 1) z → bd R z = 0 → ∃ y, supp R S (k + 2) y ∧ bd R y = z

/-- The boundary of a chain on faces with `n + 1` vertices of a complex closed under subsets is
supported on faces with `n` vertices. -/
theorem supp_bd {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {n : ℕ}
    {c : Finset α →₀ R} (hc : supp R S (n + 1) c) : supp R S n (bd R c) := by
  classical
  unfold supp at hc ⊢
  rw [Finsupp.mem_supported] at hc
  have : bd R c = ∑ s ∈ c.support, c s • bdFace R s := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum, bd_single]
  rw [this]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  obtain ⟨hsS, hsc⟩ := hc hs
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
  refine Finsupp.single_mem_supported R _ ⟨hS s hsS _ (Finset.erase_subset _ _), ?_⟩
  rw [Finset.card_erase_of_mem hv, hsc]; rfl

/-! ### From real cohomology to rational homology -/

/-- Evaluation of a rational chain on a real cochain. -/
def eval (ψ : Finset α → ℝ) : (Finset α →₀ ℚ) →ₗ[ℚ] ℝ := linearCombination ℚ ψ

omit [LinearOrder α] in
theorem eval_single (ψ : Finset α → ℝ) (s : Finset α) (a : ℚ) :
    eval ψ (single s a) = (a : ℝ) * ψ s := by
  simp [eval, Rat.smul_def]

theorem cast_sgn (s : Finset α) (v : α) : ((sgn ℚ s v : ℚ) : ℝ) = sgn ℝ s v := by
  simp [sgn]

/-- The coboundary of a real cochain, evaluated on a face. -/
def cobd (ψ : Finset α → ℝ) (s : Finset α) : ℝ := ∑ v ∈ s, sgn ℝ s v * ψ (s.erase v)

theorem eval_bd (ψ : Finset α → ℝ) (c : Finset α →₀ ℚ) : eval ψ (bd ℚ c) = eval (cobd ψ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a =>
    rw [bd_single, map_smul, eval_single, bdFace, map_sum, cobd, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, eval_single, ← cast_sgn, Rat.smul_def, Rat.smul_def]
    push_cast; ring

/-- If every real `k`-cocycle of `S` (a function on the faces with `k + 1` vertices whose
coboundary vanishes on the faces with `k + 2` vertices) is a coboundary, then the rational
reduced homology `H̃_k(S; ℚ)` vanishes. -/
theorem hZero_rat_of_cocycle_real (S : Set (Finset α)) (k : ℕ)
    (h : ∀ φ : Finset α → ℝ, (∀ t ∈ S, t.card = k + 2 → cobd φ t = 0) →
      ∃ ψ : Finset α → ℝ, ∀ s ∈ S, s.card = k + 1 → φ s = cobd ψ s) :
    HZero ℚ S k := by
  intro z hz hbz
  let M : Submodule ℚ (Finset α →₀ ℚ) :=
    (Finsupp.supported ℚ ℚ (faces S (k + 2))).map (bd ℚ)
  by_contra hne
  have hzM : z ∉ M := by
    rintro ⟨y, hy, rfl⟩
    exact hne ⟨y, hy, rfl⟩
  obtain ⟨f, hfz, hfM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzM inferInstance
  have hf0 : ∀ y ∈ M, f y = 0 := fun y hy => by
    have : f y ∈ M.map f := Submodule.mem_map_of_mem hy
    rw [hfM] at this
    exact this
  let φ : Finset α → ℝ := fun s => (f (single s 1) : ℝ)
  have hφ : ∀ c, eval φ c = (f c : ℝ) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s a =>
      rw [eval_single, show single s a = a • single s (1 : ℚ) by simp, map_smul, smul_eq_mul]
      push_cast; rfl
  have hcoc : ∀ t ∈ S, t.card = k + 2 → cobd φ t = 0 := by
    intro t ht htc
    have h1 : eval φ (bd ℚ (single t 1)) = eval (cobd φ) (single t 1) := eval_bd φ _
    rw [eval_single, Rat.cast_one, one_mul, hφ] at h1
    rw [← h1, hf0 _ ⟨single t 1, Finsupp.single_mem_supported ℚ _ ⟨ht, htc⟩, rfl⟩,
      Rat.cast_zero]
  obtain ⟨ψ, hψ⟩ := h φ hcoc
  apply hfz
  have h2 : eval φ z = eval (cobd ψ) z := by
    rw [supp, Finsupp.mem_supported] at hz
    simp only [eval, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hsS, hsc⟩ := hz hs
    rw [hψ s hsS hsc]
  rw [← eval_bd, hbz, map_zero, hφ] at h2
  exact_mod_cast h2

/-! ### The Betti number inequality -/

/-- Over a field, if the faces of `S` with `k + 1` vertices outnumber those with `k` and `k + 2`
vertices together, then `H̃_k(S) ≠ 0`. This is the inequality `β_k ≥ f_k − f_{k−1} − f_{k+1}` in
the form used to detect nonvanishing homology. -/
theorem not_hZero_of_card_lt {K : Type*} [Field K] [Fintype α] (S : Set (Finset α)) (k : ℕ)
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hlt : Nat.card (faces S k) + Nat.card (faces S (k + 2)) < Nat.card (faces S (k + 1))) :
    ¬ HZero K S k := by
  classical
  intro hH
  let A := Finsupp.supported K K (faces S (k + 1))
  let g := bd K ∘ₗ A.subtype
  have hfin : ∀ n, Module.finrank K (Finsupp.supported K K (faces S n)) = Nat.card (faces S n) := by
    intro n
    rw [(Finsupp.supportedEquivFinsupp (M := K) (R := K) (faces S n)).finrank_eq,
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  -- the range of `g` lies in the chains with `k` vertices
  have hrange : LinearMap.range g ≤ Finsupp.supported K K (faces S k) := by
    rintro _ ⟨c, rfl⟩
    exact supp_bd K hS c.2
  -- the cycles lie in the boundaries of chains with `k + 2` vertices
  have hker : (LinearMap.ker g).map A.subtype ≤
      (Finsupp.supported K K (faces S (k + 2))).map (bd K) := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, hy, hyc⟩ := hH c c.2 hc
    exact ⟨y, hy, hyc⟩
  have : Module.Finite K A := Module.Finite.of_injective A.subtype A.injective_subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := A) (V₂ := Finset α →₀ K) g
  have h2 := Submodule.finrank_mono hrange
  have h3 := Submodule.finrank_mono hker
  rw [Submodule.finrank_map_subtype_eq] at h3
  have h4 := Submodule.finrank_map_le (bd K) (Finsupp.supported K K (faces S (k + 2)))
  rw [hfin] at h1 h2 h4
  omega

end TopComb.SetChain

namespace TopComb.SetChain

variable {α : Type*} [LinearOrder α]

/-! ### From integral to rational homology -/

/-- Integral chains as rational chains. -/
def castQ (c : Finset α →₀ ℤ) : Finset α →₀ ℚ := Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero c

omit [LinearOrder α] in
theorem castQ_apply (c : Finset α →₀ ℤ) (s : Finset α) : castQ c s = (c s : ℚ) := rfl

omit [LinearOrder α] in
theorem castQ_zero : castQ (0 : Finset α →₀ ℤ) = 0 := by
  ext; simp [castQ_apply]

omit [LinearOrder α] in
theorem castQ_add (c d : Finset α →₀ ℤ) : castQ (c + d) = castQ c + castQ d := by
  ext s; simp [castQ_apply]

omit [LinearOrder α] in
theorem castQ_single (s : Finset α) (a : ℤ) : castQ (single s a) = single s (a : ℚ) := by
  classical
  ext t
  rw [castQ_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem castQ_bd (c : Finset α →₀ ℤ) : castQ (bd ℤ c) = bd ℚ (castQ c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, castQ_zero, map_zero]
  | add a b ha hb => rw [map_add, castQ_add, castQ_add, ha, hb, map_add]
  | single s a =>
    rw [bd_single, castQ_single, bd_single, bdFace, bdFace]
    ext t
    simp [castQ_apply, Finsupp.single_apply, sgn]

/-- `H̃_k(S; ℤ) = 0` implies `H̃_k(S; ℚ) = 0`. -/
theorem hZero_rat_of_hZero_int {S : Set (Finset α)} {k : ℕ} (h : HZero ℤ S k) :
    HZero ℚ S k := by
  classical
  intro z hz hbz
  -- clear denominators
  set N : ℕ := ∏ s ∈ z.support, (z s).den with hN
  have hNpos : (N : ℚ) ≠ 0 := by
    rw [hN]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun s _ => by exact_mod_cast (z s).den_nz
  have hint : ∀ s, ∃ m : ℤ, (N : ℚ) * z s = m := by
    intro s
    by_cases hs : s ∈ z.support
    · obtain ⟨M, hM⟩ : (z s).den ∣ N := Finset.dvd_prod_of_mem _ hs
      refine ⟨(z s).num * M, ?_⟩
      rw [hM]; push_cast
      rw [mul_comm ((z s).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      ring
    · exact ⟨0, by rw [Finsupp.notMem_support_iff.1 hs]; simp⟩
  choose m hm using hint
  let w : Finset α →₀ ℤ := Finsupp.onFinset z.support (fun s => if s ∈ z.support then m s else 0)
    (fun s hs => by by_contra h; simp [h] at hs)
  have hw : castQ w = (N : ℚ) • z := by
    ext s
    simp only [castQ_apply, w, Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hs
    · rw [← hm]
    · rw [Finsupp.notMem_support_iff.1 hs]; simp
  have hwsupp : supp ℤ S (k + 1) w := by
    rw [supp_iff]
    intro s hs
    have : castQ w s ≠ 0 := by rw [castQ_apply]; exact_mod_cast hs
    rw [hw, Finsupp.smul_apply, smul_eq_mul] at this
    exact (supp_iff ℚ).1 hz s (right_ne_zero_of_mul this)
  have hwb : bd ℤ w = 0 := by
    have : castQ (bd ℤ w) = 0 := by rw [castQ_bd, hw, map_smul, hbz, smul_zero]
    ext s
    have := congrArg (· s) this
    simpa [castQ_apply] using this
  obtain ⟨y, hy, hyw⟩ := h w hwsupp hwb
  refine ⟨(N : ℚ)⁻¹ • castQ y, ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    refine (supp_iff ℤ).1 hy s fun h0 => hs ?_
    simp [castQ_apply, h0]
  · rw [map_smul, ← castQ_bd, hyw, hw, smul_smul, inv_mul_cancel₀ hNpos, one_smul]

end TopComb.SetChain
