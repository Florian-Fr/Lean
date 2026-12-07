module

public import TopologicalFLM.Projective

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

namespace Height
open TopologicalSpace
abbrev F := ZMod 2
theorem bit (x : F) : x = 0 ∨ x = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x
def sign (x : F) : ℝ := if x = 0 then 1 else -1
@[simp] theorem abs_sign (x : F) : |sign x| = 1 := by unfold sign; split_ifs <;> norm_num
@[simp] theorem square (x : F) : sign x * sign x = 1 := by unfold sign; split_ifs <;> norm_num
theorem negate {x y : F} (h : x ≠ y) : sign x = -sign y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp_all [sign]
def adjust (x : F) (t : ℝ) := if 0 < t then x else x+1
theorem adjust_flip (x y : F) (h : x ≠ y) {t : ℝ} (ht : t ≠ 0) : adjust x t = adjust y (-t) := by
  have eq : ∀ a b : F, a ≠ b → a = b+1 := by decide
  rcases lt_or_gt_of_ne ht with ht|ht
  · simpa [adjust,ht,ht.not_gt] using (eq _ _ h.symm).symm
  simpa [adjust,ht,ht.not_gt] using eq _ _ h

variable {V : Type*} [Fintype V] [Nonempty V] (K : AbstractSimplicialComplex V)
abbrev D (V : Type*) [Fintype V] := targetDim (2*Fintype.card V) (2*Fintype.card V) 1

/-- Compress a collection of local primitives with constant differences on star overlaps.
The new primitives agree locally with an old one up to a constant. -/
theorem compress (b : V → K.Realization → F) (t : V → V → F)
    (ht : ∀ i j x, x ∈ Stars.star K i → x ∈ Stars.star K j → t i j = b i x - b j x) :
    ∃ U : Fin (D V + 1) → Opens K.Realization, (∀ x, ∃ a, x ∈ U a) ∧
      ∀ a, ∃ f : K.Realization → F, ∀ x ∈ U a, ∃ i c, ∃ o : Set K.Realization,
        IsOpen o ∧ x ∈ o ∧ o ⊆ Stars.star K i ∧ ∀ y ∈ o, f y = b i y + c := by
  classical
  let B i j := sign (t i j)
  let r i (x : K.Realization) j := B i j * x.val j
  have nonneg (x : K.Realization) (j) := AbstractSimplicialComplex.Realization.nonneg K x j
  have mem i x : r i x ∈ matrixRegion B 1 := by
    have he : (∑ j, x.val j) = 1 := by
      rw [← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)]
      exact AbstractSimplicialComplex.Realization.sum_eq_one K x
    refine ⟨?_,i,?_⟩
    · simpa [r,B,abs_mul,abs_of_nonneg (nonneg x _)] using he
    simp [row,r,B,← mul_assoc,he]
  let p (i : V) : C(K.Realization,matrixRegion B 1) := ⟨fun x => ⟨r i x,mem i x⟩,
    (continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp K.continuous_realization_coe)).subtype_mk _⟩
  obtain ⟨m,hm,ho⟩ := matrix_log_bound B (by intros; simp [B]) (ρ := 1) zero_lt_one le_rfl
  let g i x a := (m (p i x)) a
  have cg i a : Continuous (fun x => g i x a) := by unfold g; fun_prop
  have eq i j x (hi : x ∈ Stars.star K i) (hj : x ∈ Stars.star K j) a :
      g j x a = if b i x = b j x then g i x a else -g i x a := by
    split_ifs with e
    · have same : p j x = p i x := by
        apply Subtype.ext
        funext l
        change B j l * x.val l = B i l * x.val l
        rcases (nonneg x l).eq_or_lt with h|h
        · simp [← h]
        simp [B,ht _ _ _ hj h,ht _ _ _ hi h,e]
      unfold g; rw [same]
    have opp : p j x = matrixNeg B 1 (p i x) := by
      apply Subtype.ext
      funext l
      change B j l * x.val l = -(B i l * x.val l)
      rcases (nonneg x l).eq_or_lt with h|h
      · simp [← h]
      have hh : t j l ≠ t i l := by rw [ht _ _ _ hj h,ht _ _ _ hi h]; simpa using Ne.symm e
      simp [B,negate hh]
    unfold g; rw [opp,ho]; rfl
  let W i a := Stars.star K i ∩ {x | g i x a ≠ 0}
  let U a : Opens K.Realization := ⟨⋃ i, W i a,isOpen_iUnion (fun i => (Stars.open_star _ i).inter
    (isOpen_ne_fun (cg _ _) continuous_const))⟩
  refine ⟨U,?_,fun a => ?_⟩
  · intro x
    obtain ⟨i,hi⟩ := Stars.covered K x
    by_contra! h
    have h0 : m (p i x) = 0 := by
      ext a
      by_contra he
      exact h a (mem_iUnion.mpr ⟨i,hi,he⟩)
    simpa [h0] using hm (p i x)
  choose j hj using Stars.covered K
  let f x := adjust (b (j x) x) (g (j x) x a)
  have rule i x (hi : x ∈ Stars.star K i) (hn : g i x a ≠ 0) : f x = adjust (b i x) (g i x a) := by
    unfold f
    rw [eq i (j x) x hi (hj x)]
    split_ifs with e
    · rw [e]
    exact (adjust_flip _ _ e hn).symm
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨i,hi,hn⟩ := mem_iUnion.mp hx
  rcases lt_or_gt_of_ne (show g i x a ≠ 0 from hn) with h|h
  · refine ⟨i,1,Stars.star K i ∩ {y | g i y a < 0},(Stars.open_star _ i).inter (isOpen_lt (cg _ _) continuous_const),
      ⟨hi,h⟩,inter_subset_left,fun y hy => ?_⟩
    have hh : g i y a < 0 := hy.2
    simp [rule _ _ hy.1 hh.ne,adjust,hh.not_gt]
  refine ⟨i,0,Stars.star K i ∩ {y | 0 < g i y a},(Stars.open_star _ i).inter (isOpen_lt continuous_const (cg _ _)),
    ⟨hi,h⟩,inter_subset_left,fun y hy => ?_⟩
  have hh : 0 < g i y a := hy.2
  simp [rule _ _ hy.1 hh.ne',adjust,hh]

end Height

end TopologicalFLM
