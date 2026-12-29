module

public import TopComb.BorsukUlam
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# The Borsuk–Ulam theorem for well separated maps

Let `V` be a Euclidean vector space and `f₁, …, f_m` continuous odd functions on its unit sphere,
where `m < dim V`. By the Borsuk–Ulam theorem the map `(f₁, …, f_m)` has a zero. The functions are
*well separated* if the open set `Ω` of all points `v` with `|fᵢ v| < 1` for all `i` is the
disjoint union of two open sets that are interchanged by the antipodal map. M. C. Crabb proved
that the image of `(f₁, …, f_m)` then contains the cube `[-1, 1]^m`. The idea goes back to
I. Bárány, A. Hubard and J. Jerónimo, and to F. Frick and Z. Wellner.

For the proof let `|tᵢ| < 1` for all `i`. There is a continuous odd function `χ` with values in
`[-1, 1]` that is `1` and `-1` on the two parts of the closed set of all `v` with `|fᵢ v| ≤ |tᵢ|`.
At a common zero of the odd functions `fᵢ - tᵢ χ` the value of `χ` is `1` or `-1`, so this zero or
its antipode is mapped to `t`. The other points of the cube follow by compactness.

* `BorsukUlam.exists_forall_eq_zero_of_odd`: the Borsuk–Ulam theorem for the unit sphere of a
  Euclidean vector space.
* `BorsukUlam.WellSeparated`: the condition on the functions.
* `BorsukUlam.Icc_subset_range_of_wellSeparated`: **the theorem on the cube**.
* `BorsukUlam.wellSeparated_of_hyperplane`: the functions are well separated if there is a
  hyperplane `U` such that every unit vector of `U` satisfies `1 ≤ |fᵢ u|` for some `i`.
* `BorsukUlam.wellSeparated_of_linearIndependent`: the functions are well separated if there are
  open convex sets `K₁, …, K_m` such that all choices of points `xᵢ ∈ Kᵢ` are linearly independent
  and the hyperplane orthogonal to a point of `Ω` meets every `Kᵢ`. The two parts of `Ω` are given
  by the orientation of the basis `v, x₁, …, x_m`.
* `BorsukUlam.wellSeparated_iff_exists_one_le`: one function on a sphere of positive dimension is
  well separated if and only if it has a value `≥ 1`.

The source is M. C. Crabb, *A Borsuk–Ulam theorem for well separated maps*, arXiv:2401.02209.
-/

noncomputable section

open Metric Module Set
open scoped Pointwise RealInnerProductSpace

namespace TopComb.BorsukUlam

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} {f : ι → sphere (0 : V) 1 → ℝ}

/-- **Borsuk–Ulam** for the unit sphere of a Euclidean vector space `V`: fewer than `dim V`
continuous odd functions have a common zero. -/
theorem exists_forall_eq_zero_of_odd [Fintype ι] (hdim : Fintype.card ι < finrank ℝ V)
    (hf : ∀ i, Continuous (f i)) (hodd : ∀ i v, f i (-v) = -f i v) : ∃ v, ∀ i, f i v = 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ V = n + 1 := ⟨finrank ℝ V - 1, by omega⟩
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr
  let φ : Examples.Sphere n → sphere (0 : V) 1 := fun x => ⟨e.symm x, by simp⟩
  have hφ : Continuous φ := by fun_prop
  have hφn (x) : φ (-x) = -φ x := Subtype.ext (by simp [φ])
  obtain ⟨x, hx⟩ := exists_zero_of_odd_finrank (n := n) (E := ι → ℝ)
    (f := fun x i => f i (φ x)) (by simp; omega)
    (continuous_pi fun i => (hf i).comp hφ) (fun x => by ext i; simp [hφn, hodd])
  exact ⟨φ x, fun i => congrFun hx i⟩

/-- Functions `fᵢ` on the unit sphere are *well separated* if the set `Ω` of all `v` with
`|fᵢ v| < 1` for all `i` is the disjoint union of two open sets that are interchanged by the
antipodal map. This is the condition in Theorem 1 of arXiv:2401.02209. -/
def WellSeparated (f : ι → sphere (0 : V) 1 → ℝ) : Prop :=
  ∃ P N : Set (sphere (0 : V) 1), IsOpen P ∧ IsOpen N ∧ Disjoint P N ∧
    P ∪ N = {v | ∀ i, |f i v| < 1} ∧ N = -P

/-- The theorem on the cube for the points of the open cube. -/
theorem exists_forall_eq_of_wellSeparated [Fintype ι] (hdim : Fintype.card ι < finrank ℝ V)
    (hf : ∀ i, Continuous (f i)) (hodd : ∀ i v, f i (-v) = -f i v) (hsep : WellSeparated f)
    {t : ι → ℝ} (ht : ∀ i, |t i| < 1) : ∃ v, ∀ i, f i v = t i := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨P, N, hP, hN, hPN, hΩ, rfl⟩ := hsep
  set A : Set (sphere (0 : V) 1) := {v | ∀ i, |f i v| ≤ |t i|}
  have hA : IsClosed A := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hf i).abs continuous_const
  have hAΩ : A ⊆ P ∪ -P := hΩ ▸ fun v hv i => (hv i).trans_lt (ht i)
  have hAn {v} (hv : v ∈ A) : -v ∈ A := fun i => by simpa [hodd] using hv i
  have hAP : IsClosed (A ∩ P) := by
    have : A ∩ P = A ∩ (-P)ᶜ := by
      ext v
      refine and_congr_right fun hv => ⟨fun h h' => disjoint_left.1 hPN h h', fun h => ?_⟩
      exact (hAΩ hv).resolve_right h
    exact this ▸ hA.inter hN.isClosed_compl
  have hAN : IsClosed (A ∩ -P) := by
    have : A ∩ -P = A ∩ Pᶜ := by
      ext v
      refine and_congr_right fun hv => ⟨fun h h' => disjoint_left.1 hPN h' h, fun h => ?_⟩
      exact (hAΩ hv).resolve_left h
    exact this ▸ hA.inter hP.isClosed_compl
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed hAN hAP
    (hPN.symm.mono inter_subset_right inter_subset_right)
  -- the odd function `χ`
  let χ : sphere (0 : V) 1 → ℝ := fun v => g v - g (-v)
  have hχ : Continuous χ := by fun_prop
  have hχ1 (v) : |χ v| ≤ 1 := by
    have h1 := hg v
    have h2 := hg (-v)
    rw [abs_le]
    constructor <;> simp only [χ] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hχP {v} (hv : v ∈ A) (hvP : v ∈ P) : χ v = 1 := by
    simp [χ, hg1 ⟨hv, hvP⟩, hg0 (x := -v) ⟨hAn hv, by simpa using hvP⟩]
  obtain ⟨v, hv⟩ := exists_forall_eq_zero_of_odd (f := fun i v => f i v - t i * χ v) hdim
    (fun i => (hf i).sub (continuous_const.mul hχ)) (fun i v => by simp [χ, hodd]; ring)
  have hv' (i) : f i v = t i * χ v := sub_eq_zero.1 (hv i)
  have hvA : v ∈ A := fun i => by
    rw [hv', abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hχ1 v)
  rcases hAΩ hvA with h | h
  · exact ⟨v, fun i => by rw [hv', hχP hvA h, mul_one]⟩
  · refine ⟨-v, fun i => ?_⟩
    have h1 : χ (-v) = 1 := hχP (hAn hvA) h
    have h2 : χ v = -1 := by
      simp only [χ, neg_neg] at h1 ⊢
      linarith
    rw [hodd, hv', h2]
    ring

/-- **The Borsuk–Ulam theorem for well separated maps** (Theorem 1 of arXiv:2401.02209): if `m`
continuous odd functions on the unit sphere of a Euclidean vector space of dimension greater than
`m` are well separated, then the image of `(f₁, …, f_m)` contains the cube `[-1, 1]^m`. -/
theorem Icc_subset_range_of_wellSeparated [Fintype ι] (hdim : Fintype.card ι < finrank ℝ V)
    (hf : ∀ i, Continuous (f i)) (hodd : ∀ i v, f i (-v) = -f i v) (hsep : WellSeparated f) :
    Icc (-1 : ι → ℝ) 1 ⊆ range fun v i => f i v := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hcl : IsClosed (range fun v i => f i v) :=
    (isCompact_range (continuous_pi hf)).isClosed
  have hopen : (univ.pi fun _ : ι => Ioo (-1 : ℝ) 1) ⊆ range fun v i => f i v := by
    intro t ht
    obtain ⟨v, hv⟩ := exists_forall_eq_of_wellSeparated hdim hf hodd hsep (t := t)
      fun i => abs_lt.2 (ht i (mem_univ i))
    exact ⟨v, funext hv⟩
  have h := closure_minimal hopen hcl
  rw [closure_pi_set] at h
  intro t ht
  refine h fun i _ => ?_
  rw [closure_Ioo (by norm_num)]
  exact ⟨ht.1 i, ht.2 i⟩

/-- **A separating hyperplane** (Example 3 of arXiv:2401.02209): if there is a hyperplane `U` such
that for every unit vector `u` of `U` there is an `i` with `1 ≤ |fᵢ u|`, then the functions are
well separated. -/
theorem wellSeparated_of_hyperplane [Finite ι] [FiniteDimensional ℝ V]
    (hf : ∀ i, Continuous (f i)) (hodd : ∀ i v, f i (-v) = -f i v) {U : Submodule ℝ V}
    (hU : finrank ℝ U + 1 = finrank ℝ V)
    (h : ∀ u : sphere (0 : V) 1, (u : V) ∈ U → ∃ i, 1 ≤ |f i u|) : WellSeparated f := by
  have hUo : finrank ℝ Uᗮ = 1 := by
    have := U.finrank_add_finrank_orthogonal
    omega
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Uᗮ, w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hUo
    exact zero_ne_one hUo
  have hUw {v : V} (hv : ⟪v, w⟫ = 0) : v ∈ U := by
    have hspan : ℝ ∙ w = Uᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq (by simpa using hw) ?_
      rw [finrank_span_singleton hw0, hUo]
    rw [← U.orthogonal_orthogonal, ← hspan, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hv
  have hΩ : IsOpen {v | ∀ i, |f i v| < 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hf i).abs continuous_const
  have hw' : Continuous fun v : sphere (0 : V) 1 => ⟪(v : V), w⟫ := by fun_prop
  refine ⟨{v | ∀ i, |f i v| < 1} ∩ {v | 0 < ⟪(v : V), w⟫},
    {v | ∀ i, |f i v| < 1} ∩ {v | ⟪(v : V), w⟫ < 0},
    hΩ.inter (isOpen_lt continuous_const hw'), hΩ.inter (isOpen_lt hw' continuous_const),
    ?_, ?_, ?_⟩
  · exact disjoint_left.2 fun v hv hv' =>
      lt_asymm (show 0 < ⟪(v : V), w⟫ from hv.2) (show ⟪(v : V), w⟫ < 0 from hv'.2)
  · ext v
    simp only [← inter_union_distrib_left, mem_inter_iff, and_iff_left_iff_imp]
    intro hv
    rcases lt_trichotomy ⟪(v : V), w⟫ 0 with h0 | h0 | h0
    · exact Or.inr h0
    · obtain ⟨i, hi⟩ := h v (hUw h0)
      exact absurd (hv i) hi.not_gt
    · exact Or.inl h0
  · ext v
    simp [hodd]

/-- A continuous function on the `(m + 1)`-tuples `v, x₁, …, x_m` of vectors of a space of
dimension `m + 1` that is odd in `v` and does not vanish on bases: a determinant. -/
private theorem exists_orientation {m : ℕ} (hdim : finrank ℝ V = m + 1) :
    ∃ D : V → (Fin m → V) → ℝ, (Continuous fun p : V × (Fin m → V) => D p.1 p.2) ∧
      (∀ v x, D (-v) x = -D v x) ∧
      ∀ v x, LinearIndependent ℝ (Fin.cons v x : Fin (m + 1) → V) → D v x ≠ 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let b : Basis (Fin (m + 1)) ℝ V := finBasisOfFinrankEq ℝ V hdim
  refine ⟨fun v x => b.det (Fin.cons v x), ?_, fun v x => ?_, fun v x hlc => ?_⟩
  · simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have hb : Continuous fun y : V => b.repr y i :=
      ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
    refine hb.comp (Fin.cases ?_ (fun j => ?_) j)
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  · have h := b.det.map_update_neg (Fin.cons v x) 0 v
    simpa [Fin.update_cons_zero] using h
  · exact (b.is_basis_iff_det.1 ⟨hlc, hlc.span_eq_top_of_card_eq_finrank' (by simp [hdim])⟩).ne_zero

/-- **The orientation argument** in the proof of Corollary 4(b) of arXiv:2401.02209: let `V` have
dimension `m + 1` and let `K₁, …, K_m` be open convex sets such that points `xᵢ ∈ Kᵢ` are always
linearly independent. If for every `v` with `|fᵢ v| < 1` for all `i` the hyperplane orthogonal to
`v` meets every `Kᵢ`, then the functions are well separated, by the orientation of the basis
`v, x₁, …, x_m` with `xᵢ ∈ Kᵢ` orthogonal to `v`. -/
theorem wellSeparated_of_linearIndependent {m : ℕ} {f : Fin m → sphere (0 : V) 1 → ℝ}
    (hdim : finrank ℝ V = m + 1) (hf : ∀ i, Continuous (f i))
    (hodd : ∀ i v, f i (-v) = -f i v) {K : Fin m → Set V} (hKo : ∀ i, IsOpen (K i))
    (hKc : ∀ i, Convex ℝ (K i))
    (hli : ∀ x : Fin m → V, (∀ i, x i ∈ K i) → LinearIndependent ℝ x)
    (hK : ∀ v : sphere (0 : V) 1, (∀ i, |f i v| < 1) → ∀ i, ∃ x ∈ K i, ⟪x, v⟫ = 0) :
    WellSeparated f := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨D, hD, hDn, hDli⟩ := exists_orientation hdim
  -- the choices of the points `xᵢ`
  let C : V → Set (Fin m → V) := fun v => {x | ∀ i, x i ∈ K i ∧ ⟪x i, v⟫ = 0}
  have hCc (v) : Convex ℝ (C v) := by
    intro x hx y hy a c ha hc hac i
    refine ⟨hKc i (hx i).1 (hy i).1 ha hc hac, ?_⟩
    simp [inner_add_left, inner_smul_left, (hx i).2, (hy i).2]
  have hD0 {v : V} (hv : v ≠ 0) {x} (hx : x ∈ C v) : D v x ≠ 0 := by
    have hlc : LinearIndependent ℝ (Fin.cons v x : Fin (m + 1) → V) := by
      refine linearIndependent_finCons.2 ⟨hli x fun i => (hx i).1, fun hmem => hv ?_⟩
      have hle : Submodule.span ℝ (range x) ≤ (ℝ ∙ v)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hx i).2
      exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hmem))
    exact hDli v x hlc
  -- the orientation does not depend on the choice
  have hDs {v : V} (hv : v ≠ 0) {x y} (hx : x ∈ C v) (hy : y ∈ C v) (h0 : 0 < D v x) :
      0 < D v y := by
    by_contra hneg
    have hpc := (hCc v).isPreconnected.image (D v)
      (hD.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨z, hz, hz0⟩ := hpc.ordConnected.out (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      ⟨not_lt.1 hneg, h0.le⟩
    exact hD0 hv hz hz0
  have hCn (v : V) : C (-v) = C v := by ext x; simp [C]
  have hv0 (v : sphere (0 : V) 1) : (v : V) ≠ 0 := ne_zero_of_mem_unit_sphere v
  have hΩ : IsOpen {v | ∀ i, |f i v| < 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hf i).abs continuous_const
  let P : Set (sphere (0 : V) 1) := {v | (∀ i, |f i v| < 1) ∧ ∃ x ∈ C v, 0 < D v x}
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨hv, x, hx, h0⟩
    -- project the points of a choice for `v` to the hyperplane orthogonal to `w`
    let q : sphere (0 : V) 1 → Fin m → V := fun w i =>
      x i - ⟪x i, (w : V)⟫ • (w : V)
    have hq : Continuous q := by fun_prop
    have hqv : q v = x := by ext i; simp [q, (hx i).2]
    have h1 : ∀ᶠ w in nhds v, ∀ i, q w i ∈ K i := by
      refine Filter.eventually_all.2 fun i => ?_
      refine ((continuous_apply i).comp hq).continuousAt.eventually_mem ((hKo i).mem_nhds ?_)
      simpa [hqv] using (hx i).1
    have h2 : ∀ᶠ w : sphere (0 : V) 1 in nhds v, 0 < D w (q w) := by
      have hc : Continuous fun w : sphere (0 : V) 1 => D w (q w) :=
        hD.comp (continuous_subtype_val.prodMk hq)
      exact hc.continuousAt.eventually_const_lt (by simpa [hqv] using h0)
    filter_upwards [hΩ.mem_nhds hv, h1, h2] with w hw hw1 hw2
    refine ⟨hw, q w, fun i => ⟨hw1 i, ?_⟩, hw2⟩
    simp [q, inner_sub_left, inner_smul_left]
  refine ⟨P, -P, hP, hP.neg, ?_, ?_, rfl⟩
  · refine disjoint_left.2 ?_
    rintro v ⟨-, x, hx, hx0⟩ ⟨-, y, hy, hy0⟩
    rw [coe_neg_sphere] at hy hy0
    rw [hCn] at hy
    rw [hDn] at hy0
    linarith [hDs (hv0 v) hx hy hx0]
  · ext v
    refine ⟨?_, fun hv => ?_⟩
    · rintro (h | h)
      · exact h.1
      · intro i
        simpa [hodd] using h.1 i
    · choose x hx using hK v hv
      rcases lt_or_gt_of_ne (hD0 (hv0 v) (x := x) hx) with h | h
      · refine Or.inr ⟨fun i => by simpa [hodd] using hv i, x, ?_, ?_⟩
        · rw [coe_neg_sphere, hCn]
          exact hx
        · rw [coe_neg_sphere, hDn]
          linarith
      · exact Or.inl ⟨hv, x, hx, h⟩

/-- **One function** (Remark 2 of arXiv:2401.02209): a continuous odd function on the circle is
well separated if and only if it has a value `≥ 1`; there the condition is a value `> 1`. -/
theorem wellSeparated_iff_exists_one_le (hdim : finrank ℝ V = 2) {g : sphere (0 : V) 1 → ℝ}
    (hg : Continuous g) (hodd : ∀ v, g (-v) = -g v) :
    WellSeparated (fun _ : Fin 1 => g) ↔ ∃ v, 1 ≤ g v := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := Icc_subset_range_of_wellSeparated (by simp [hdim]) (fun _ => hg)
      (fun _ => hodd) h (show (1 : Fin 1 → ℝ) ∈ Icc (-1) 1 by simp [Pi.le_def])
    exact ⟨v, (congrFun hv 0).ge⟩
  · refine wellSeparated_of_hyperplane (U := ℝ ∙ (v : V)) (fun _ => hg) (fun _ => hodd) ?_ ?_
    · rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere v), hdim]
    · intro u hu
      refine ⟨0, ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hu
      have hc1 : |c| = 1 := by simpa [norm_smul] using congrArg norm hc
      have hgv : 1 ≤ |g v| := hv.trans (le_abs_self _)
      rcases (abs_eq zero_le_one).1 hc1 with rfl | rfl
      · rwa [show u = v from Subtype.ext (by simpa using hc.symm)]
      · rwa [show u = -v from Subtype.ext (by simpa using hc.symm), hodd, abs_neg]

end TopComb.BorsukUlam
