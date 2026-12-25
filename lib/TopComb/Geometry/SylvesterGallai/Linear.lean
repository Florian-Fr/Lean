module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.Configuration.SylvesterGallaiRank

/-!
# Sylvester–Gallai configurations of vectors

Let `F` be a finite set of nonzero, pairwise not proportional vectors over a field of characteristic
zero. If for every `x ∈ F` there are at least `δ (|F| - 1)` other vectors `y ∈ F` such that the
plane of `x` and `y` contains a third vector of `F`, then the span of `F` has dimension at most
`13/δ`, by a theorem of Z. Dvir, S. Saraf and A. Wigderson, *Improved rank bounds for design
matrices and a new proof of Kelly's theorem*, Forum Math. Sigma 2 (2014), e4, Theorem 1.9. This file
has consequences for vectors of two or more colors, and the passage from the points of an affine
space to vectors: the space is the hyperplane of all vectors with first coordinate `1`. The results
for points are in `TopComb.Geometry.SylvesterGallai.Points` and
`TopComb.Geometry.SylvesterGallai.Flats`.

## Main definitions and results

* `TopComb.SylvesterGallai.PairwiseIndep K F`: the vectors of `F` are nonzero and pairwise not
  proportional.
* `TopComb.SylvesterGallai.linPartners K F G x`: the vectors `y ≠ x` of `F` for which the plane of
  `x` and `y` contains a further vector of `G`.
* `TopComb.SylvesterGallai.finrank_span_union_le_of_two`: vectors of two colors.
* `TopComb.SylvesterGallai.finrank_span_biUnion_le`: vectors of several colors.
* `TopComb.SylvesterGallai.lift`: an affine space as a hyperplane in a vector space.
-/

@[expose] public section

open Finset Module Submodule

namespace TopComb.SylvesterGallai

universe u v w

/-! ### Vectors with pairwise different directions -/

section Linear

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]

variable (K) in
/-- The vectors of `F` are nonzero and pairwise not proportional. -/
def PairwiseIndep (F : Finset E) : Prop :=
  (∀ x ∈ F, x ≠ 0) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ c : K, x ≠ c • y

theorem PairwiseIndep.mono {F G : Finset E} (hG : PairwiseIndep K G) (h : F ⊆ G) :
    PairwiseIndep K F :=
  ⟨fun x hx ↦ hG.1 x (h hx), fun x hx y hy ↦ hG.2 x (h hx) y (h hy)⟩

variable (K) in
/-- `z` is a further vector in the plane of `x` and `y`. -/
def IsThird (x y z : E) : Prop := z ≠ x ∧ z ≠ y ∧ z ∈ span K ({x, y} : Set E)

theorem IsThird.exists_eq {F : Finset E} (hF : PairwiseIndep K F) {x y z : E} (hx : x ∈ F)
    (hy : y ∈ F) (hz : z ∈ F) (h : IsThird K x y z) :
    ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ z = s • x + t • y := by
  obtain ⟨s, t, hst⟩ := mem_span_pair.1 h.2.2
  refine ⟨s, t, fun hs ↦ ?_, fun ht ↦ ?_, hst.symm⟩
  · rw [hs, zero_smul, zero_add] at hst
    exact hF.2 z hz y hy h.2.1 t hst.symm
  · rw [ht, zero_smul, add_zero] at hst
    exact hF.2 z hz x hx h.1 s hst.symm

open scoped Classical in
variable (K) in
/-- The vectors `y ≠ x` of `F` such that some `z ∈ G` is a further vector in the plane of `x` and
`y`. -/
noncomputable def linPartners (F G : Finset E) (x : E) : Finset E :=
  {y ∈ F | y ≠ x ∧ ∃ z ∈ G, IsThird K x y z}

theorem mem_linPartners {F G : Finset E} {x y : E} :
    y ∈ linPartners K F G x ↔ y ∈ F ∧ y ≠ x ∧ ∃ z ∈ G, IsThird K x y z := by
  classical
  simp [linPartners]

/-- The bound of Dvir, Saraf and Wigderson. -/
theorem finrank_span_le_div [CharZero K] {F : Finset E} (hF : PairwiseIndep K F) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h : ∀ x ∈ F, δ * (#F - 1) ≤ #(linPartners K F F x)) :
    (finrank K (span K (F : Set E)) : ℝ) ≤ 13 / δ :=
  PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le hδ0 hδ1 <|
    PaperLib.Configuration.isDeltaLinearSGConfig_iff.2 ⟨hF.1, hF.2, fun x hx ↦
    ⟨linPartners K F F x, fun _ hy ↦ (mem_linPartners.1 hy).1,
      fun hy ↦ (mem_linPartners.1 hy).2.1 rfl, h x hx, fun _ hy ↦ (mem_linPartners.1 hy).2.2⟩⟩

/-- Let `x ∈ F` and let `U` consist of vectors `y ∈ F` such that no third vector of `F` lies in the
plane of `x` and `y`, while some `z ∈ G` does. Then `|U| ≤ |G|`: different `y` have different
`z`. -/
theorem card_le_card_of_forall_third {F G U : Finset E} [DecidableEq E]
    (hFG : PairwiseIndep K (F ∪ G)) {x : E} (hx : x ∈ F) (hU : U ⊆ F) (hxU : x ∉ U)
    (hno : ∀ y ∈ U, ∀ z ∈ F, ¬ IsThird K x y z) (hyes : ∀ y ∈ U, ∃ z ∈ G, IsThird K x y z) :
    #U ≤ #G := by
  choose! f hf hf' using hyes
  refine card_le_card_of_injOn f hf fun y hy y' hy' hyy' ↦ ?_
  by_contra hne
  have hyF := hU hy
  have hyF' := hU hy'
  obtain ⟨s, t, hs, ht, hst⟩ := (hf' y hy).exists_eq hFG (mem_union_left _ hx)
    (mem_union_left _ hyF) (mem_union_right _ (hf y hy))
  obtain ⟨s', t', hs', ht', hst'⟩ := (hf' y' hy').exists_eq hFG (mem_union_left _ hx)
    (mem_union_left _ hyF') (mem_union_right _ (hf y' hy'))
  refine hno y hy y' hyF' ⟨fun h ↦ hxU (h ▸ hy'), Ne.symm hne, mem_span_pair.2
    ⟨t'⁻¹ * (s - s'), t'⁻¹ * t, ?_⟩⟩
  have h1 : t' • y' = (s - s') • x + t • y := by
    rw [hst, hst'] at hyy'
    rw [sub_smul, sub_add_eq_add_sub, hyy']
    abel
  rw [mul_smul, mul_smul, ← smul_add, ← h1, inv_smul_smul₀ ht']

/-- The vectors `y` whose plane with `x ∈ F` contains a further vector of `G`, but none of `F`, are
at most `|G|` in number. -/
theorem card_linPartners_le_add [DecidableEq E] {A F G H : Finset E}
    (hFG : PairwiseIndep K (F ∪ G)) (hAF : A ⊆ F) (hH : H ⊆ F ∪ G) {x : E} (hx : x ∈ F) :
    #(linPartners K A H x) ≤ #(linPartners K A F x) + #G := by
  have h1 : #(linPartners K A H x \ linPartners K A F x) ≤ #G := by
    refine card_le_card_of_forall_third hFG hx
      (fun y hy ↦ hAF (mem_linPartners.1 (mem_sdiff.1 hy).1).1)
      (fun hy ↦ (mem_linPartners.1 (mem_sdiff.1 hy).1).2.1 rfl) (fun y hy z hz h ↦ ?_)
      fun y hy ↦ ?_
    · have h2 := mem_linPartners.1 (mem_sdiff.1 hy).1
      exact (mem_sdiff.1 hy).2 (mem_linPartners.2 ⟨h2.1, h2.2.1, z, hz, h⟩)
    · obtain ⟨h2, h3, z, hz, h4⟩ := mem_linPartners.1 (mem_sdiff.1 hy).1
      refine ⟨z, (mem_union.1 (hH hz)).resolve_left fun h5 ↦ ?_, h4⟩
      exact (mem_sdiff.1 hy).2 (mem_linPartners.2 ⟨h2, h3, z, h5, h4⟩)
  have h2 := card_le_card_sdiff_add_card (s := linPartners K A H x) (t := linPartners K A F x)
  omega

theorem finrank_add_finrank_map_mkQ {W T : Submodule K E} [FiniteDimensional K T]
    (h : W ≤ T) : finrank K T = finrank K W + finrank K (T.map W.mkQ) := by
  have h1 := (W.mkQ.domRestrict T).finrank_range_add_finrank_ker
  have h2 : (W.mkQ.domRestrict T).ker = W.comap T.subtype := by
    ext x; simp
  rw [LinearMap.range_domRestrict, h2, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1
  omega

/-- Let `W` be a subspace and `S` a finite set such that every `x ∈ S` lies in `W + K y` for at
least `δ |S|` vectors `y ∈ S`. Then `S` increases the dimension of `W` by at most `1/δ`. -/
theorem finrank_sup_span_le_of_classes (W : Submodule K E) [FiniteDimensional K W]
    {S : Finset E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∃ C ⊆ S, δ * #S ≤ #C ∧ ∀ y ∈ C, x ∈ W ⊔ K ∙ y) :
    (finrank K (W ⊔ span K (S : Set E) : Submodule K E) : ℝ) ≤ finrank K W + 1 / δ := by
  classical
  have : FiniteDimensional K (span K (S : Set E)) := .span_of_finite K S.finite_toSet
  rw [finrank_add_finrank_map_mkQ le_sup_left, Submodule.map_sup, mkQ_map_self, bot_sup_eq,
    Submodule.map_span, Nat.cast_add]
  gcongr
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (W.mkQ '' (S : Set E))
  have hbf : b.Finite := (S.finite_toSet.image _).subset hb
  lift b to Finset (E ⧸ W) using hbf
  rw [← hspan, finrank_span_finset_eq_card hli]
  have hb' : ∀ x ∈ b, ∃ y ∈ S, W.mkQ y = x := fun x hx ↦ hb hx
  choose! r hr hrb using hb'
  choose! C hCS hC hCy using h
  have hdisj : (b : Set (E ⧸ W)).PairwiseDisjoint fun x ↦ C (r x) := by
    intro x hx x' hx' hne
    refine Finset.disjoint_left.2 fun y hy hy' ↦ ?_
    have key (z) (hz : z ∈ b) (hyz : y ∈ C (r z)) : ∃ c : K, c • W.mkQ y = z := by
      obtain ⟨w, hw, v, hv, hwv⟩ := mem_sup.1 (hCy (r z) (hr z hz) y hyz)
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
      refine ⟨c, ?_⟩
      rw [← hrb z hz, ← hwv, map_add, map_smul, mkQ_apply W w,
        (Submodule.Quotient.mk_eq_zero W).2 hw, zero_add]
    obtain ⟨c, hc⟩ := key x hx hy
    obtain ⟨c', hc'⟩ := key x' hx' hy'
    have h1 : LinearIndependent K ![x, x'] := by
      convert hli.comp ![(⟨x, hx⟩ : (b : Set (E ⧸ W))), ⟨x', hx'⟩] fun i j hij ↦ ?_ using 1
      · ext i; fin_cases i <;> rfl
      · have hne' : (⟨x, hx⟩ : (b : Set (E ⧸ W))) ≠ ⟨x', hx'⟩ := fun h ↦ hne (Subtype.ext_iff.1 h)
        fin_cases i <;> fin_cases j <;> simp_all
    have h2 := (LinearIndependent.pair_iff.1 h1 c' (-c) (by
      rw [← hc, ← hc', smul_smul, smul_smul, ← add_smul]; ring_nf; simp)).1
    rw [h2, zero_smul] at hc'
    exact h1.ne_zero 1 hc'.symm
  have h1 : ∑ x ∈ b, #(C (r x)) ≤ #S := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.2 fun x hx ↦ hCS _ (hr x hx))
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : b = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by simpa using hr x hx
    rw [this]; simp; positivity
  · have h2 : (#b : ℝ) * (δ * #S) ≤ #S := by
      rw [← nsmul_eq_mul]
      refine le_trans ?_ (Nat.cast_le.2 h1)
      rw [Nat.cast_sum]
      exact card_nsmul_le_sum _ _ _ fun x hx ↦ hC _ (hr x hx)
    have h3 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
    rw [le_div_iff₀ hδ]
    nlinarith

theorem linPartners_subset {A B F G : Finset E} (hA : A ⊆ F) (hB : B ⊆ G) (x : E) :
    linPartners K A B x ⊆ linPartners K F G x := fun y hy ↦ by
  obtain ⟨h1, h2, z, hz, h3⟩ := mem_linPartners.1 hy
  exact mem_linPartners.2 ⟨hA h1, h2, z, hB hz, h3⟩

theorem finrank_span_finset_le (F : Finset E) : finrank K (span K (F : Set E)) ≤ #F :=
  finrank_span_finset_le_card F

/-- If `x ∈ A` has a partner with respect to a set `B` disjoint from `A`, then the third vector is a
partner as well. -/
theorem card_linPartners_add_one_le [DecidableEq E] {A B : Finset E}
    (hAB : PairwiseIndep K (A ∪ B)) (hd : Disjoint A B) {x : E} (hx : x ∈ A)
    (h : 0 < #(linPartners K A B x)) :
    #(linPartners K A B x) + 1 ≤ #(linPartners K (A ∪ B) (A ∪ B) x) := by
  obtain ⟨y, hy⟩ := card_pos.1 h
  obtain ⟨hyA, hyx, z, hz, h1⟩ := mem_linPartners.1 hy
  have hzA : z ∉ A := fun h ↦ Finset.disjoint_left.1 hd h hz
  rw [← card_insert_of_notMem fun h ↦ hzA (mem_linPartners.1 h).1]
  refine card_le_card (insert_subset (mem_linPartners.2 ⟨mem_union_right _ hz, h1.1, y,
    mem_union_left _ hyA, hyx, h1.2.1.symm, ?_⟩)
    (linPartners_subset subset_union_left subset_union_right x))
  obtain ⟨s, t, -, ht, hst⟩ := h1.exists_eq hAB (mem_union_left _ hx) (mem_union_left _ hyA)
    (mem_union_right _ hz)
  exact mem_span_pair.2 ⟨-(t⁻¹ * s), t⁻¹, by
    rw [hst, smul_add, inv_smul_smul₀ ht, smul_smul]; module⟩

/-- Two sets of vectors such that every `x` in one of them has many partners in the same set with
respect to the other one. -/
theorem finrank_span_union_le_of_two [CharZero K] [DecidableEq E] {A B : Finset E}
    (hAB : PairwiseIndep K (A ∪ B)) (hd : Disjoint A B) (hcard : #A ≤ #B) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hA : ∀ x ∈ A, δ * (#A - 1) ≤ #(linPartners K A B x))
    (hB : ∀ x ∈ B, δ * (#B - 1) ≤ #(linPartners K B A x)) :
    (finrank K (span K ((A ∪ B : Finset E) : Set E)) : ℝ) ≤ 39 / δ ^ 2 := by
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hinv : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) hδ2
  have hinv1 : 1 ≤ 1 / δ := (one_le_div hδ0).2 hδ1
  have hsub := card_union_of_disjoint hd
  by_cases hBB : ∀ x ∈ B, δ / 2 * (#B - 1) ≤ #(linPartners K B B x)
  · have h1 := finrank_span_le_div (hAB.mono subset_union_right) (half_pos hδ0) (by linarith) hBB
    have : FiniteDimensional K (span K (B : Set E)) := .span_of_finite K B.finite_toSet
    have h2 := finrank_sup_span_le_of_classes (span K (B : Set E)) (S := A) hδ0 fun x hx ↦ by
      refine ⟨insert x (linPartners K A B x), insert_subset hx
        fun y hy ↦ (mem_linPartners.1 hy).1, ?_, fun y hy ↦ ?_⟩
      · rw [card_insert_of_notMem fun h ↦ (mem_linPartners.1 h).2.1 rfl]
        push_cast
        linarith [hA x hx]
      · rcases mem_insert.1 hy with rfl | hy
        · exact mem_sup_right (mem_span_singleton_self _)
        · obtain ⟨hyA, -, z, hz, h3⟩ := mem_linPartners.1 hy
          obtain ⟨s, t, hs, -, hst⟩ := h3.exists_eq hAB (mem_union_left _ hx)
            (mem_union_left _ hyA) (mem_union_right _ hz)
          rw [show x = s⁻¹ • z + -(s⁻¹ * t) • y by
            rw [hst, smul_add, inv_smul_smul₀ hs, smul_smul]; module]
          exact add_mem (mem_sup_left (smul_mem _ _ (subset_span hz)))
            (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
    rw [coe_union, span_union, sup_comm]
    refine h2.trans ?_
    have h3 : 13 / (δ / 2) + 1 / δ = 27 * (1 / δ) := by field_simp; norm_num
    have h4 : 39 / δ ^ 2 = 39 * (1 / δ ^ 2) := by ring
    linarith
  · push Not at hBB
    obtain ⟨b, hb, hbB⟩ := hBB
    have h1 := card_linPartners_le_add (A := B) (F := B) (G := A) (H := A)
      (by rwa [union_comm]) subset_rfl subset_union_right hb
    have h2 : δ / 2 * (#B - 1) < #A := by
      have h3 : (#(linPartners K B A b) : ℝ) ≤ #(linPartners K B B b) + #A := by exact_mod_cast h1
      linarith [hB b hb]
    have hB1 : (1 : ℝ) < #B := by
      by_contra! h
      have := Nat.cast_nonneg (α := ℝ) #(linPartners K B B b)
      nlinarith
    have hA0 : 0 < #A := by
      have : (0 : ℝ) < #A := lt_of_le_of_lt (by nlinarith) h2
      exact_mod_cast this
    have hcard' : (#A : ℝ) ≤ #B := by exact_mod_cast hcard
    have hsub' : (#(A ∪ B) : ℝ) = #A + #B := by exact_mod_cast hsub
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA0
    have hδ3 : 0 < δ ^ 2 / 3 := by positivity
    have h4 : 13 / (δ ^ 2 / 3) = 39 / δ ^ 2 := by field_simp; norm_num
    rcases Nat.eq_or_lt_of_le hA0 with hA1' | hA2
    · have h3 := (Nat.cast_le (α := ℝ)).2 (finrank_span_finset_le (K := K) (A ∪ B))
      rw [hsub', ← hA1'] at h3
      rw [← hA1'] at h2
      push_cast at h2 h3
      refine h3.trans ((le_div_iff₀ (by positivity)).2 ?_)
      nlinarith
    · have hA2' : (2 : ℝ) ≤ #A := by exact_mod_cast hA2
      have h5 : δ * (#A + #B - 1) ≤ 3 * #A := by nlinarith
      rw [← h4]
      refine finrank_span_le_div hAB hδ3 (by nlinarith) fun x hx ↦ ?_
      rw [hsub']
      rcases mem_union.1 hx with hx | hx
      · have h6 := hA x hx
        have h7 : 0 < #(linPartners K A B x) := by
          have : (0 : ℝ) < #(linPartners K A B x) := lt_of_lt_of_le (by nlinarith) h6
          exact_mod_cast this
        have h8 : (#(linPartners K A B x) : ℝ) + 1 ≤ #(linPartners K (A ∪ B) (A ∪ B) x) := by
          exact_mod_cast card_linPartners_add_one_le hAB hd hx h7
        nlinarith
      · have h6 := hB x hx
        have h7 : 0 < #(linPartners K B A x) := by
          have : (0 : ℝ) < #(linPartners K B A x) := lt_of_lt_of_le (by nlinarith) h6
          exact_mod_cast this
        have h8 : (#(linPartners K B A x) : ℝ) + 1 ≤ #(linPartners K (A ∪ B) (A ∪ B) x) := by
          rw [union_comm A B]
          exact_mod_cast card_linPartners_add_one_le (by rwa [union_comm]) hd.symm hx h7
        have h9 : δ * (#A + #B - 1) ≤ 2 * (δ * #B) := by nlinarith
        nlinarith [mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ #A + #B - 1)]

/-- Representatives of the lines through the origin. -/
theorem exists_representatives (K : Type u) [Field K] (E : Type v) [AddCommGroup E]
    [Module K E] : ∃ r : E → E, ∀ x ≠ 0, (∃ a : K, a ≠ 0 ∧ r x = a • x) ∧
      ∀ y ≠ 0, ∀ c : K, r x = c • r y → r x = r y := by
  classical
  refine ⟨fun x ↦ if h : x = 0 then 0 else (Projectivization.mk K x h).rep, fun x hx ↦ ?_⟩
  have key (y : E) (hy : y ≠ 0) : ∃ a : K, a ≠ 0 ∧ (Projectivization.mk K y hy).rep = a • y := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K y hy
    exact ⟨a, a.ne_zero, ha.symm⟩
  simp only [hx, dite_false]
  refine ⟨key x hx, fun y hy c hc ↦ ?_⟩
  simp only [hy, dite_false] at hc ⊢
  congr 1
  obtain ⟨a, ha, h1⟩ := key x hx
  obtain ⟨b, hb, h2⟩ := key y hy
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨a⁻¹ * c * b, ?_⟩
  rw [mul_smul, mul_smul, ← h2, ← hc, h1, inv_smul_smul₀ ha]

/-- A family of positive numbers has a part `L` whose members are larger than twice the sum of the
other ones, while the total sum is bounded in terms of the smallest member of `L`. -/
theorem exists_large_part {ι : Type w} [DecidableEq ι] (n : ι → ℕ) (J : Finset ι)
    (hJ : J.Nonempty) (hn : ∀ i ∈ J, 1 ≤ n i) :
    ∃ L ⊆ J, L.Nonempty ∧ ∃ m, (∀ i ∈ L, m ≤ n i) ∧ 2 * ∑ i ∈ J \ L, n i + 1 ≤ m ∧
      6 * ∑ i ∈ J, n i + 3 ^ #L ≤ 3 ^ #L * 3 * m := by
  induction J using Finset.strongInduction with
  | H J ih =>
    obtain ⟨i, hi, hmax⟩ := exists_max_image J n hJ
    have hsum := add_sum_erase J n hi
    by_cases h : 2 * ∑ j ∈ J.erase i, n j + 1 ≤ n i
    · refine ⟨{i}, singleton_subset_iff.2 hi, singleton_nonempty i, n i, by simp, ?_, ?_⟩
      · rwa [sdiff_singleton_eq_erase]
      · rw [card_singleton]
        omega
    · have hne : (J.erase i).Nonempty := by
        by_contra h1
        rw [not_nonempty_iff_eq_empty.1 h1, sum_empty] at h
        have := hn i hi
        omega
      obtain ⟨L, hL, ⟨j, hj⟩, m, h1, h2, h3⟩ := ih _ (erase_ssubset hi) hne fun j hj ↦
        hn j (mem_of_mem_erase hj)
      have hiL : i ∉ L := fun h ↦ by simpa using hL h
      refine ⟨insert i L, insert_subset hi (hL.trans (erase_subset i J)), insert_nonempty i L, m,
        ?_, ?_, ?_⟩
      · refine forall_mem_insert _ _ _ |>.2 ⟨?_, h1⟩
        exact (h1 j hj).trans (hmax j (mem_of_mem_erase (hL hj)))
      · rwa [show J \ insert i L = J.erase i \ L by ext j; simp; tauto]
      · rw [card_insert_of_notMem hiL, pow_succ]
        have h4 : 6 * ∑ j ∈ J, n j ≤ 3 * (6 * ∑ j ∈ J.erase i, n j) := by omega
        nlinarith

/-- A finite union of sets of vectors such that the plane of any two vectors of the same set
contains a third vector of the union. -/
theorem finrank_span_biUnion_le {K : Type u} [Field K] [CharZero K] {ι : Type w}
    [DecidableEq ι] {E : Type v} [AddCommGroup E] [Module K E] [DecidableEq E]
    (I : Finset ι) (A : ι → Finset E) (hF : PairwiseIndep K (I.biUnion A))
    (h : ∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → ∃ z ∈ I.biUnion A, IsThird K x y z) :
    3 * finrank K (span K ((I.biUnion A : Finset E) : Set E)) ≤ 65 * 3 ^ #I := by
  classical
  -- remove the empty sets
  obtain ⟨J, hJ⟩ : ∃ J, J = {i ∈ I | (A i).Nonempty} := ⟨_, rfl⟩
  have hJI : J ⊆ I := hJ ▸ filter_subset _ _
  have hJA : I.biUnion A = J.biUnion A := by
    ext x
    simp only [mem_biUnion, hJ, mem_filter]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, ⟨hi, x, hx⟩, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, hi.1, hx⟩⟩
  rw [hJA] at hF h ⊢
  refine le_trans ?_ (Nat.mul_le_mul_left 65 (Nat.pow_le_pow_right (by norm_num)
    (card_le_card hJI)))
  rcases J.eq_empty_or_nonempty with hJ0 | hJ0
  · have h0 := finrank_span_finset_le (K := K) (J.biUnion A)
    rw [hJ0, biUnion_empty, card_empty] at h0
    rw [hJ0, biUnion_empty]
    omega
  obtain ⟨L, hLJ, hL, m, h1, h2, h3⟩ := exists_large_part (fun i ↦ #(A i)) J hJ0 fun i hi ↦ by
    rw [hJ, mem_filter] at hi
    exact hi.2.card_pos
  have hunion : L.biUnion A ∪ (J \ L).biUnion A = J.biUnion A := by
    rw [← union_biUnion, union_sdiff_of_subset hLJ]
  have hsubL : L.biUnion A ⊆ J.biUnion A := biUnion_subset_biUnion_of_subset_left A hLJ
  have hcardL : #(L.biUnion A) ≤ ∑ i ∈ J, #(A i) :=
    card_biUnion_le.trans (sum_le_sum_of_subset hLJ)
  have hcardR : #((J \ L).biUnion A) ≤ ∑ i ∈ J \ L, #(A i) := card_biUnion_le
  -- the large sets
  have hD : 3 * finrank K (span K ((L.biUnion A : Finset E) : Set E)) ≤ 65 * 3 ^ #L := by
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm
    · have := finrank_span_finset_le (K := K) (L.biUnion A)
      omega
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hpow : (1 : ℝ) ≤ 3 ^ #L := one_le_pow₀ (by norm_num)
      have h3' : 6 * (#(L.biUnion A) : ℝ) + 3 ^ #L ≤ 3 ^ #L * 3 * m := by
        exact_mod_cast (by omega : 6 * #(L.biUnion A) + 3 ^ #L ≤ 3 ^ #L * 3 * m)
      have hL1 : (3 : ℝ) ≤ 3 ^ #L := by
        calc (3 : ℝ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ #L := pow_le_pow_right₀ (by norm_num) hL.card_pos
      have h4 := finrank_span_le_div (hF.mono hsubL) (δ := 3 / (5 * 3 ^ #L)) (by positivity)
        ((div_le_one (by positivity)).2 (by linarith)) fun x hx ↦ by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
          have h5 : linPartners K (A i) (J.biUnion A) x = (A i).erase x := by
            ext y
            rw [mem_linPartners, mem_erase]
            exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h' ↦ ⟨h'.2, h'.1,
              h i (hJI (hLJ hi)) x hxi y h'.2 h'.1.symm⟩⟩
          have h6 := card_linPartners_le_add (A := A i) (F := L.biUnion A)
            (G := (J \ L).biUnion A) (H := J.biUnion A) (by rwa [hunion])
            (subset_biUnion_of_mem A hi) hunion.ge hx
          rw [h5, card_erase_of_mem hxi] at h6
          have h7 := card_le_card (linPartners_subset (K := K) (subset_biUnion_of_mem A hi)
            (subset_refl (L.biUnion A)) x)
          have h8 := h1 i hi
          have h9 : (m : ℝ) - 1 ≤ 2 * #(linPartners K (L.biUnion A) (L.biUnion A) x) := by
            have : m ≤ 2 * #(linPartners K (L.biUnion A) (L.biUnion A) x) + 1 := by omega
            have : (m : ℝ) ≤ 2 * #(linPartners K (L.biUnion A) (L.biUnion A) x) + 1 := by
              exact_mod_cast this
            linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      have h5 : 3 * (13 / (3 / (5 * 3 ^ #L)) : ℝ) = 65 * 3 ^ #L := by field_simp; norm_num
      have h6 : 3 * (finrank K (span K ((L.biUnion A : Finset E) : Set E)) : ℝ) ≤ 65 * 3 ^ #L := by
        linarith
      exact_mod_cast h6
  rcases (J \ L).eq_empty_or_nonempty with hR | hR
  · rwa [subset_antisymm hLJ (sdiff_eq_empty_iff_subset.1 hR)] at hD
  -- the image of the other sets in the quotient
  obtain ⟨W, hW⟩ : ∃ W, W = span K ((L.biUnion A : Finset E) : Set E) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := exists_representatives K (E ⧸ W)
  let B (i : ι) : Finset (E ⧸ W) := ((A i).filter (· ∉ W)).image fun x ↦ r (W.mkQ x)
  have hne {x : E} (hx : x ∉ W) : W.mkQ x ≠ 0 := fun h ↦
    hx ((Submodule.Quotient.mk_eq_zero W).1 h)
  have hBmem {i : ι} {b : E ⧸ W} (hb : b ∈ B i) : ∃ x ∈ A i, x ∉ W ∧ r (W.mkQ x) = b := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, rfl⟩
  have hcard := card_sdiff_add_card_eq_card hLJ
  have ih := finrank_span_biUnion_le (K := K) (E := E ⧸ W) (J \ L) B ?_ ?_
  · have hspan : span K (((J \ L).biUnion B : Finset (E ⧸ W)) : Set (E ⧸ W)) =
        (span K ((J.biUnion A : Finset E) : Set E)).map W.mkQ := by
      rw [Submodule.map_span]
      refine le_antisymm (span_le.2 fun b hb ↦ ?_) (span_le.2 ?_)
      · obtain ⟨i, hi, hb⟩ := mem_biUnion.1 hb
        obtain ⟨x, hx, hxW, rfl⟩ := hBmem hb
        obtain ⟨a, -, ha⟩ := (hr _ (hne hxW)).1
        rw [ha]
        exact smul_mem _ _ (subset_span ⟨x, mem_biUnion.2 ⟨i, (mem_sdiff.1 hi).1, hx⟩, rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxW : x ∈ W
        · rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hxW]
          exact zero_mem _
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
        have hiL : i ∉ L := fun h ↦ hxW (hW ▸ subset_span (mem_biUnion.2 ⟨i, h, hxi⟩))
        obtain ⟨a, ha0, ha⟩ := (hr _ (hne hxW)).1
        rw [← inv_smul_smul₀ ha0 (W.mkQ x), ← ha]
        exact smul_mem _ _ (subset_span (mem_biUnion.2 ⟨i, mem_sdiff.2 ⟨hi, hiL⟩,
          mem_image.2 ⟨x, mem_filter.2 ⟨hxi, hxW⟩, rfl⟩⟩))
    have : FiniteDimensional K (span K ((J.biUnion A : Finset E) : Set E)) :=
      .span_of_finite K (finite_toSet _)
    have hle : W ≤ span K ((J.biUnion A : Finset E) : Set E) :=
      hW ▸ span_mono (coe_subset.2 hsubL)
    rw [finrank_add_finrank_map_mkQ hle, ← hspan]
    rw [← hW] at hD
    have h4 : 3 ^ #L + 3 ^ #(J \ L) ≤ 3 ^ #J := by
      rw [← hcard, pow_add]
      have h5 : 3 ^ 1 ≤ 3 ^ #L := Nat.pow_le_pow_right (by norm_num) hL.card_pos
      have h6 : 3 ^ 1 ≤ 3 ^ #(J \ L) := Nat.pow_le_pow_right (by norm_num) hR.card_pos
      nlinarith
    omega
  · refine ⟨fun b hb ↦ ?_, fun b hb b' hb' hbb c hc ↦ ?_⟩
    · obtain ⟨i, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨x, -, hxW, rfl⟩ := hBmem hb
      obtain ⟨a, ha0, ha⟩ := (hr _ (hne hxW)).1
      rw [ha]
      exact smul_ne_zero ha0 (hne hxW)
    · obtain ⟨i, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨x, -, hxW, rfl⟩ := hBmem hb
      obtain ⟨i', -, hb'⟩ := mem_biUnion.1 hb'
      obtain ⟨x', -, hxW', rfl⟩ := hBmem hb'
      exact hbb ((hr _ (hne hxW)).2 _ (hne hxW') c hc)
  · intro i hi b hb b' hb' hbb
    obtain ⟨x, hx, hxW, rfl⟩ := hBmem hb
    obtain ⟨y, hy, hyW, rfl⟩ := hBmem hb'
    have hiJ := (mem_sdiff.1 hi).1
    obtain ⟨z, hz, hz1⟩ := h i (hJI hiJ) x hx y hy fun h ↦ hbb (h ▸ rfl)
    obtain ⟨s, t, hs, ht, hst⟩ := hz1.exists_eq hF (mem_biUnion.2 ⟨i, hiJ, hx⟩)
      (mem_biUnion.2 ⟨i, hiJ, hy⟩) hz
    obtain ⟨a, ha0, ha⟩ := (hr _ (hne hxW)).1
    obtain ⟨b, hb0, hb⟩ := (hr _ (hne hyW)).1
    have hprop (c : K) (hc : W.mkQ x = c • W.mkQ y) : False :=
      hbb ((hr _ (hne hxW)).2 _ (hne hyW) (a * c * b⁻¹) (by
        rw [ha, hb, hc, smul_smul, smul_smul, inv_mul_cancel_right₀ hb0]))
    have hzW : z ∉ W := fun h ↦ hprop (-(s⁻¹ * t)) (by
      have h4 : W.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero W).2 h
      rw [hst, map_add, map_smul, map_smul] at h4
      rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_right h4, smul_neg, neg_neg,
        inv_smul_smul₀ hs])
    obtain ⟨j, hj, hzj⟩ := mem_biUnion.1 hz
    have hjL : j ∉ L := fun h ↦ hzW (hW ▸ subset_span (mem_biUnion.2 ⟨j, h, hzj⟩))
    obtain ⟨c, hc0, hc⟩ := (hr _ (hne hzW)).1
    refine ⟨r (W.mkQ z), mem_biUnion.2 ⟨j, mem_sdiff.2 ⟨hj, hjL⟩,
      mem_image.2 ⟨z, mem_filter.2 ⟨hzj, hzW⟩, rfl⟩⟩, fun h4 ↦ ?_, fun h4 ↦ ?_,
      mem_span_pair.2 ⟨c * s * a⁻¹, c * t * b⁻¹, ?_⟩⟩
    · -- the images of `z` and `x` are different
      rw [hc, ha, hst, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul] at h4
      have h5 : W.mkQ y = ((c * t)⁻¹ * (a - c * s)) • W.mkQ x := by
        rw [mul_smul, sub_smul, ← h4, add_sub_cancel_left, inv_smul_smul₀ (mul_ne_zero hc0 ht)]
      have h6 : (c * t)⁻¹ * (a - c * s) ≠ 0 := fun h ↦ hne hyW (by rw [h5, h, zero_smul])
      exact hprop _ (by rw [h5, inv_smul_smul₀ h6])
    · rw [hc, hb, hst, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul] at h4
      exact hprop ((c * s)⁻¹ * (b - c * t)) (by
        rw [mul_smul, sub_smul, ← h4, add_sub_cancel_right, inv_smul_smul₀ (mul_ne_zero hc0 hs)])
    · rw [ha, hb, hc, hst, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul, inv_mul_cancel_right₀ ha0, inv_mul_cancel_right₀ hb0]
termination_by #I
decreasing_by
  have := card_le_card hJI
  have := hL.card_pos
  omega

end Linear

/-! ### Points of an affine space as vectors -/

section Affine

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E] {P : Type w}
  [AddTorsor E P]

variable (K) in
/-- An affine space as the affine hyperplane of all vectors with first coordinate `1`. -/
def lift (o p : P) : K × E := (1, p -ᵥ o)

omit [Module K E] in
theorem lift_injective (o : P) : Function.Injective (lift K o : P → K × E) :=
  fun _ _ h ↦ vsub_left_cancel (congrArg Prod.snd h)

theorem pairwiseIndep_image_lift [DecidableEq (K × E)] (o : P) (V : Finset P) :
    PairwiseIndep K (V.image (lift K o : P → K × E)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy c hc ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    obtain ⟨q, -, rfl⟩ := mem_image.1 hy
    have h1 : (1 : K) = c * 1 := congrArg Prod.fst hc
    rw [mul_one] at h1
    exact hxy (by rw [hc, ← h1, one_smul])

theorem isThird_lift {o u v w : P} (hv : w ≠ v) (hu : w ≠ u) (h : w ∈ line[K, v, u]) :
    IsThird K (lift K o v : K × E) (lift K o u) (lift K o w) := by
  refine ⟨(lift_injective o).ne hv, (lift_injective o).ne hu, mem_span_pair.2 ?_⟩
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  refine ⟨1 - t, t, Prod.ext ?_ ?_⟩
  · simp [lift]
  · simp only [lift, Prod.smul_mk, Prod.mk_add_mk, AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [← vsub_sub_vsub_cancel_right u v o]
    module

theorem finrank_vectorSpan_add_one_le_finrank_span [DecidableEq (K × E)] {o : P}
    {V : Finset P} (ho : o ∈ V) :
    finrank K (vectorSpan K (V : Set P)) + 1 ≤
      finrank K (span K ((V.image (lift K o : P → K × E) : Finset (K × E)) : Set (K × E))) := by
  have : FiniteDimensional K
      (span K ((V.image (lift K o : P → K × E) : Finset (K × E)) : Set (K × E))) :=
    .span_of_finite K (finite_toSet _)
  have h1 : (vectorSpan K (V : Set P)).map (LinearMap.inr K K E) <
      span K ((V.image (lift K o : P → K × E) : Finset (K × E)) : Set (K × E)) := by
    refine lt_of_le_of_ne ?_ fun h ↦ ?_
    · rw [vectorSpan_def, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
      have h2 : LinearMap.inr K K E (p -ᵥ q) = lift K o p - lift K o q := by
        simp [lift, LinearMap.inr_apply]
      change LinearMap.inr K K E (p -ᵥ q) ∈ _
      rw [h2]
      exact sub_mem (subset_span (mem_image_of_mem _ hp)) (subset_span (mem_image_of_mem _ hq))
    · have h2 : (lift K o o : K × E) ∈ (vectorSpan K (V : Set P)).map (LinearMap.inr K K E) :=
        h ▸ subset_span (mem_image_of_mem _ ho)
      obtain ⟨x, -, hx⟩ := h2
      exact zero_ne_one (α := K) (congrArg Prod.fst hx)
  have h2 := finrank_lt_finrank_of_lt h1
  rwa [(Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq.symm] at h2

end Affine

end TopComb.SylvesterGallai
