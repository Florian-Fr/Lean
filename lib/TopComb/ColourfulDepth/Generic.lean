module

public import TopComb.ColourfulDepth.Parity
public import TopComb.PLApprox.Generic

/-!
# Generic configurations with a positive dependence in each colour

Subtract from each colour class its weighted mean. For any choice of `d` labels, each
colour has a spare label whose value can be varied to prescribe its mean independently
of the selected values. The determinant at these labels is therefore nonzero somewhere.
An extra label carries the generic ray direction for the octahedron lemma.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

/-- A point label or the additional ray label. -/
abbrev Label (d : ℕ) := Option (Idx d × Idx d)
/-- Point values together with a ray direction. -/
abbrev Data (d : ℕ) := Label d → Point d
/-- Real coefficients on all point labels. -/
abbrev Weights (d : ℕ) := Idx d → Idx d → ℝ

variable {d : ℕ} {p : Data d} {w : Weights d}

/-- The colour classes in a configuration with a ray. -/
def rows (p : Data d) : Points d := fun i j => p (some (i, j))

/-- The weighted sum for one colour class. -/
def mean (w : Weights d) (p : Data d) (i : Idx d) :=
  ∑ j, w i j • rows p i j

/-- Subtract the weighted sum in each class, leaving the ray unchanged. -/
def centre (w : Weights d) (p : Data d) : Data d
  | none => p none
  | some (i,j) => p (some (i,j)) - mean w p i

theorem centre_cont : Continuous (fun v : Weights d × Data d => centre v.1 v.2) := by
  apply continuous_pi
  rintro (_|⟨i,j⟩)
  · simp only [centre]
    fun_prop
  simp only [centre, mean, rows]
  fun_prop

theorem centre_affine (w : Weights d) (p q : Data d) (t : ℝ) (a : Label d) :
    centre w (p + t • (q - p)) a =
      centre w p a + t • (centre w q a - centre w p a) := by
  cases a with
  | none => rfl
  | some a =>
    have he (i : Idx d) :
        mean w (p + t • (q - p)) i = mean w p i + t • (mean w q i - mean w p i) := by
      simp only [mean, rows, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_add, smul_sub,
        smul_smul, sum_add_distrib, sum_sub_distrib, smul_sum]
      simp_rw [mul_comm t]
    obtain ⟨i, j⟩ := a
    simp only [centre, he]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub]
    abel

/-- Any choice of `d` distinct labels gives linearly independent vectors. -/
def Regular (p : Data d) : Prop :=
  ∀ e : Fin d ↪ Label d, LinearIndependent ℝ (p ∘ e)

theorem spare_label (e : Fin d ↪ Label d) (i : Idx d) :
    ∃ b : Idx d, ∀ k, e k ≠ some (i,b) := by
  by_contra! h
  choose r hr using h
  have hi : Injective r := fun j j' h' => by
    simpa using ((hr j).symm.trans ((congrArg e h').trans (hr j')))
  have := Fintype.card_le_of_injective r hi
  simp [Idx] at this

theorem prescribe (hw : ∀ i j, 0 < w i j) (e : Fin d ↪ Label d) (v : Fin d → Point d) :
    ∃ q : Data d, ∀ k, centre w q (e k) = v k := by
  choose b hb using spare_label e
  let p : Data d := extend e v 0
  let q : Data d := fun a => p a - a.elim 0 (fun z =>
    if z.2 = b z.1 then (w z.1 z.2)⁻¹ • mean w p z.1 else 0)
  have hz (i : Idx d) : mean w q i = 0 := by
    have he (j : Idx d) : w i j • rows q i j =
        w i j • rows p i j - if j = b i then mean w p i else 0 := by
      by_cases hj : j = b i <;> simp [q, rows, hj, smul_sub, smul_inv_smul₀ (hw i _).ne']
    rw [mean, sum_congr rfl (fun j _ => he j), sum_sub_distrib, sum_ite_eq',
      ite_eq_left (mem_univ _)]
    exact sub_self _
  refine ⟨q, fun k => ?_⟩
  have h : p (e k) = v k := e.injective.extend_apply _ _ _
  rw [← h]
  cases he : e k with
  | none => simp [centre, q]
  | some z =>
    obtain ⟨i, j⟩ := z
    have hne : j ≠ b i := by rintro rfl; exact hb i k he
    simp [centre, q, hne, hz]

theorem dense_regular (hw : ∀ i j, 0 < w i j) :
    Dense {q : Data d | Regular (centre w q)} := by
  let M (e : Fin d ↪ Label d) (q : Data d) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun k j => centre w q (e k) j)
  let U (e : Fin d ↪ Label d) := {q | (M e q).det ≠ 0}
  have hop (e) : IsOpen (U e) := by
    have hc : Continuous (centre w) := centre_cont.comp (continuous_const.prodMk continuous_id)
    exact isOpen_ne_fun (continuous_matrix (f := M e) fun i j =>
      (continuous_apply j).comp ((continuous_apply (e i)).comp hc)).matrix_det continuous_const
  have hd (e) : Dense (U e) := by
    obtain ⟨q,hq⟩ := prescribe hw e (1 : Matrix (Fin d) (Fin d) ℝ)
    have he : M e q = 1 := by
      ext i j
      exact congrFun (hq i) j
    apply PLApprox.dense_det_ne_zero (M e) _ (y₁ := q)
      (by rw [he, Matrix.det_one]; exact one_ne_zero)
    intro p q t i j
    exact congrFun (centre_affine w p q t (e i)) j
  refine (PLApprox.dense_biInter_finset univ (U := U) (fun e _ => hop e)
    (fun e _ => hd e)).mono ?_
  intro p hp e
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := M e p)
    (Set.mem_iInter₂.mp hp e (mem_univ _))

end TopComb.ColourfulDepth
