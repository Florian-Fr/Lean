module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Gale duality and affine dependences

Coordinate rows describe Gale transforms as bases for the space of affine relations.
Every centered spanning configuration is a Gale transform, and its linear evaluations
are precisely the affine relations of a dual configuration. These are the linear-algebraic
facts of Section 2 of arXiv:2210.15423.
-/

@[expose] public section

noncomputable section

namespace TopComb.Gale

open Finset Module Submodule Set
open scoped RealInnerProductSpace

/-- Euclidean space `ℝ^d` with coordinates indexed by `Fin d`. -/
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The coordinate rows of a family of points, indexed by the coordinates of each point. -/
def coordinateRows {n d : ℕ} (x : Fin n → Pt d) (j : Fin d) : Pt n :=
  WithLp.toLp 2 fun i => x i j

@[simp] theorem coordinateRows_apply {n d : ℕ} (x : Fin n → Pt d) (j : Fin d) (i : Fin n) :
    coordinateRows x j i = x i j := rfl

@[fun_prop] theorem continuous_coordinateRows (n d : ℕ) :
    Continuous (coordinateRows (n := n) (d := d)) := by
  unfold coordinateRows
  fun_prop

/-- The all-ones vector in the space of real samples. -/
def ones (n : ℕ) : Pt n := WithLp.toLp 2 fun _ => 1

@[simp] theorem ones_apply (n : ℕ) (i : Fin n) : ones n i = 1 := rfl

@[simp] theorem inner_ones {n : ℕ} (z : Pt n) : inner ℝ (ones n) z = ∑ i, z i := by
  simp [PiLp.inner_apply]

/-- The subspace of sample vectors whose coordinates sum to zero. -/
def sumZero (n : ℕ) : Submodule ℝ (Pt n) := (ℝ ∙ ones n)ᗮ

@[simp] theorem mem_sumZero {n : ℕ} (z : Pt n) : z ∈ sumZero n ↔ ∑ i, z i = 0 := by
  rw [sumZero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_ones]

@[simp] theorem coordinateRows_coordinateRows {n d : ℕ} (x : Fin n → Pt d) :
    coordinateRows (coordinateRows x) = x := by
  funext i
  ext j
  rfl

/-- The coefficients of an affine relation sum to zero and annihilate the points. -/
def IsAffRel {n d : ℕ} (x : Fin n → Pt d) (l : Fin n → ℝ) : Prop :=
  (∑ i, l i) = 0 ∧ (∑ i, l i • x i) = 0

/-- A labeled point configuration is a Gale dual when its coordinate rows are a basis
of the space of affine dependences of the other configuration. -/
def IsGaleDual {n p q : ℕ} (x : Fin n → Pt p) (y : Fin n → Pt q) : Prop :=
  LinearIndependent ℝ (coordinateRows y) ∧ ∀ l : Pt n,
    l ∈ span ℝ (range (coordinateRows y)) ↔ IsAffRel x l.ofLp

/-- Euclidean coordinates for the zero-sum hyperplane in `m+1` dimensions, including `m=0`. -/
def galeIsometry (m : ℕ) : sumZero (m + 1) ≃ₗᵢ[ℝ] Pt m := by
  let _ : Fact (finrank ℝ (Pt (m + 1)) = m + 1) := ⟨by simp⟩
  have ne : ones (m + 1) ≠ 0 := by
    intro he
    have h := congrArg (fun v : Pt (m + 1) => v 0) he
    simp at h
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton m ne).repr

/-- The isometric embedding of `ℝ^m` as the zero-sum hyperplane in `ℝ^(m + 1)`. -/
def galeLift (m : ℕ) : Pt m →ₗᵢ[ℝ] Pt (m + 1) :=
  (sumZero (m + 1)).subtypeₗᵢ.comp (galeIsometry m).symm.toLinearIsometry

theorem sum_galeLift (m : ℕ) (v : Pt m) : ∑ i, galeLift m v i = 0 :=
  (mem_sumZero _).mp ((galeIsometry m).symm v).2

private theorem mem_orthogonal_rows {n p : ℕ} (X : Fin p → Pt n) (v : Pt n) :
    v ∈ (span ℝ (range X))ᗮ ↔ ∀ i, inner ℝ v (X i) = 0 := by
  constructor
  · exact fun h i => (mem_orthogonal' _ _).mp h _ (subset_span (mem_range_self i))
  · intro h
    have inc : span ℝ (range X) ≤ (innerSL ℝ v).ker := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    exact (mem_orthogonal' _ _).mpr fun _ hw => inc hw

private theorem affRel_iff_orthogonal {n p : ℕ} (X : Fin p → Pt n) (l : Pt n) :
    IsAffRel (coordinateRows X) l.ofLp ↔ (∑ i, l i) = 0 ∧ ∀ j, inner ℝ l (X j) = 0 := by
  have coord (j : Fin p) : (∑ i, l i • coordinateRows X i) j = inner ℝ l (X j) := by
    change EuclideanSpace.proj j (∑ i, l i • coordinateRows X i) = _
    rw [map_sum]
    simp [PiLp.inner_apply, mul_comm]
  refine and_congr_right fun _ =>
    ⟨fun h j => (coord j).symm.trans (congrArg (fun w : Pt p => w j) h), ?_⟩
  intro h
  ext j
  exact (coord j).trans (h j)

/-- Lifting two complementary row families into the sample hyperplane and transposing gives
a Gale basis, with the dependence equation written in the original labels. -/
theorem gale_from_complement {p q m : ℕ} (X : Fin p → Pt m) (Y : Fin q → Pt m)
    (ind : LinearIndependent ℝ Y) (compl : span ℝ (range Y) = (span ℝ (range X))ᗮ) :
    IsGaleDual (coordinateRows (galeLift m ∘ X)) (coordinateRows (galeLift m ∘ Y)) := by
  let L := galeLift m
  have span_map : (span ℝ (range Y)).map L.toLinearMap = span ℝ (range (L ∘ Y)) := by
    rw [Submodule.map_span, range_comp]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · rw [coordinateRows_coordinateRows]
    exact ind.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  · rw [coordinateRows_coordinateRows, affRel_iff_orthogonal, ← span_map, compl]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨sum_galeLift _ _, fun j =>
        (L.inner_map_map v (X j)).trans ((mem_orthogonal_rows X v).mp hv j)⟩
    · rintro ⟨hs, ho⟩
      let u : sumZero (m + 1) := ⟨l, (mem_sumZero l).mpr hs⟩
      let v := galeIsometry m u
      have eq : L v = l := congrArg Subtype.val ((galeIsometry m).symm_apply_apply u)
      refine ⟨v, (mem_orthogonal_rows X v).mpr fun j => ?_, eq⟩
      exact (L.inner_map_map v (X j)).symm.trans (eq ▸ ho j)

/-- Independent orthogonal row families of complementary size span orthogonal subspaces. -/
theorem complementary_row_spans {p q : ℕ} {X : Fin p → Pt (p + q)} {Y : Fin q → Pt (p + q)}
    (orth : ∀ i j, inner ℝ (X i) (Y j) = 0)
    (indX : LinearIndependent ℝ X) (indY : LinearIndependent ℝ Y) :
    span ℝ (range Y) = (span ℝ (range X))ᗮ := by
  apply Submodule.eq_of_le_of_finrank_le (span_le.mpr ?_)
  · have dim := (span ℝ (range X)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card indX, Fintype.card_fin, finrank_euclideanSpace_fin] at dim
    rw [finrank_span_eq_card indY, Fintype.card_fin]
    omega
  · rintro _ ⟨j, rfl⟩
    exact (mem_orthogonal_rows X (Y j)).mpr fun i => (real_inner_comm _ _).trans (orth i j)

variable {n d q : ℕ}

/-- Every affine relation is the vector of evaluations of a linear separator
on the Gale points, in the original labeling (Proposition 2.1 of arXiv:2210.15423). -/
theorem IsGaleDual.affRel_iff_exists_inner {x : Fin n → Pt d} {y : Fin n → Pt q}
    (h : IsGaleDual x y) (l : Fin n → ℝ) :
    IsAffRel x l ↔ ∃ u : Pt q, ∀ i, inner ℝ (y i) u = l i := by
  let v : Pt n := WithLp.toLp 2 l
  have coord (a : Fin q → ℝ) (i : Fin n) :
      (∑ j, a j • coordinateRows y j) i = inner ℝ (y i) (WithLp.toLp 2 a) := by
    change EuclideanSpace.proj i (∑ j, a j • coordinateRows y j) = _
    rw [map_sum]
    simp [PiLp.inner_apply]
  constructor
  · intro hr
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp ((h.2 v).mpr hr)
    exact ⟨WithLp.toLp 2 a, fun i =>
      (coord a i).symm.trans (congrArg (fun p : Pt n => p i) ha)⟩
  · rintro ⟨u, hu⟩
    apply (h.2 v).mp
    apply (mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨u.ofLp, ?_⟩
    ext i
    exact (coord u.ofLp i).trans (hu i)


/-- Spanning points have independent coordinate rows (Section 2 of arXiv:2210.15423). -/
theorem linearIndependent_coordinateRows_of_span (y : Fin n → Pt q)
    (hy : span ℝ (range y) = ⊤) : LinearIndependent ℝ (coordinateRows y) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let v : Pt q := WithLp.toLp 2 c
  have hv : v ∈ (span ℝ (range y))ᗮ := (mem_orthogonal_rows y v).mpr fun i => by
    have he := congrArg (fun z : Pt n => z i) hc
    change EuclideanSpace.proj i (∑ k, c k • coordinateRows y k) = 0 at he
    rw [map_sum] at he
    simpa [v, PiLp.inner_apply, mul_comm] using he
  have hz : v = 0 := by simpa [hy] using hv
  exact congrArg (fun z : Pt q => z j) hz

/-- Every centered configuration with independent rows is a Gale transform, as in
Section 2.1 of arXiv:2210.15423. -/
theorem exists_isGaleDual (y : Fin n → Pt q) (hsum : ∑ i, y i = 0)
    (hli : LinearIndependent ℝ (coordinateRows y)) (hqn : q + 1 ≤ n) :
    ∃ x : Fin n → Pt (n - q - 1), IsGaleDual x y := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    have hm : m + 1 - q - 1 = m - q := by omega
    rw [hm]
    have hs (j : Fin q) : coordinateRows y j ∈ sumZero (m + 1) := by
      rw [mem_sumZero]
      have h := congrArg (fun z : Pt q => z j) hsum
      change EuclideanSpace.proj j (∑ i, y i) = 0 at h
      simpa [map_sum] using h
    let Y₀ (j : Fin q) : sumZero (m + 1) := ⟨coordinateRows y j, hs j⟩
    let Y : Fin q → Pt m := galeIsometry m ∘ Y₀
    have li₀ : LinearIndependent ℝ Y₀ :=
      LinearIndependent.of_comp (sumZero (m + 1)).subtype hli
    have li : LinearIndependent ℝ Y :=
      li₀.map' (galeIsometry m).toLinearMap
        (LinearMap.ker_eq_bot.mpr (galeIsometry m).injective)
    let S := span ℝ (range Y)
    have hdim : finrank ℝ Sᗮ = m - q := by
      have hd := S.finrank_add_finrank_orthogonal
      change finrank ℝ (span ℝ (range Y)) + finrank ℝ Sᗮ = finrank ℝ (Pt m) at hd
      rw [finrank_span_eq_card li, Fintype.card_fin, finrank_euclideanSpace_fin] at hd
      omega
    let B : OrthonormalBasis (Fin (m - q)) ℝ Sᗮ :=
      (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hdim)
    let X (i : Fin (m - q)) : Pt m := B i
    have hspan : span ℝ (range X) = Sᗮ := by
      change span ℝ (range (Sᗮ.subtype ∘ B)) = Sᗮ
      rw [range_comp, ← Submodule.map_span]
      have hb : span ℝ (range B) = ⊤ := B.toBasis.span_eq
      rw [hb]
      simp
    have hcompl : span ℝ (range Y) = (span ℝ (range X))ᗮ := by
      rw [hspan, Submodule.orthogonal_orthogonal]
    have hY : galeLift m ∘ Y = coordinateRows y := by
      funext j
      exact congrArg Subtype.val ((galeIsometry m).symm_apply_apply (Y₀ j))
    have hg := gale_from_complement X Y li hcompl
    rw [hY, coordinateRows_coordinateRows] at hg
    exact ⟨_, hg⟩

end TopComb.Gale
