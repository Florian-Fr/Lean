module

public import TopologicalFLM.Contacts
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Module Examples
variable {I D : Type*} [Fintype I] [Nonempty I] [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
variable (u : I → D →ₗ[ℝ] ℝ)

/-- Normalized functional witnesses realizing +,+ and +,− on selected labels. -/
def Saturated (i j : I) (t : ℝ) := ∃ y : D, (∀ a, |u a y| ≤ 1) ∧ u i y = 1 ∧ u j y = t

theorem extremal_contacts {d : ℕ} (hd : finrank ℝ D = d+1)
    (hu : ∀ y, (∀ i, u i y = 0) → y = 0) :
    ∃ C : Finset I, 0 < C.card ∧ (d : ℝ)/(4*Real.log (2*(Fintype.card I : ℝ))^2) ≤ C.card ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Saturated u i j 1 ∧ Saturated u i j (-1)) := by
  classical
  let e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let b (i : I) (x : Sphere d) := u i (e x.val)
  have cont (i : I) : Continuous (b i) :=
    ((u i).comp e.toLinearMap).continuous_of_finiteDimensional.comp continuous_subtype_val
  have neg (i : I) (x : Sphere d) : b i (-x) = -b i x := by
    change u i (e (-x.val)) = _; rw [map_neg,map_neg]
  have nz (x : Sphere d) : ∃ i, b i x ≠ 0 := by
    by_contra! h
    have he := hu _ h
    have hx : x.val = 0 := e.map_eq_zero_iff.mp he
    simpa [hx] using x.property
  let S (i : I) := {x | ∀ j, |b j x| ≤ b i x}
  have pos {i} {x : Sphere d} (h : x ∈ S i) : 0 < b i x := by
    obtain ⟨j,hj⟩ := nz x
    exact (abs_pos.mpr hj).trans_le (h j)
  have cl (i : I) : IsClosed (S i) := by
    simp only [S,ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (cont j).abs (cont i)
  have cov (x : Sphere d) : ∃ i, x ∈ S i ∨ -x ∈ S i := by
    obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => |b i x|) Finset.univ_nonempty
    rcases le_total 0 (b i x) with hh|hh
    · exact ⟨i,.inl (fun j => by simpa [abs_of_nonneg hh] using h j (Finset.mem_univ _))⟩
    · exact ⟨i,.inr (fun j => by simpa [neg,abs_of_nonpos hh] using h j (Finset.mem_univ _))⟩
  obtain ⟨C,hc,hb,h⟩ := signed_contacts d S cl cov (fun i x hx hy => by
    have := pos hy
    rw [neg] at this
    linarith [pos hx])
  have normed {i j : I} {x : Sphere d} {t : ℝ} (hx : x ∈ S i) (hj : b j x = b i x * t) :
      Saturated u i j t := by
    have hp := pos hx
    let w := (b i x)⁻¹ • e x.val
    have val (a : I) : u a w = b a x / b i x := by simp [w,b,div_eq_inv_mul]
    refine ⟨w, fun a => ?_, by rw [val,div_self hp.ne'],by rw [val,hj,mul_div_cancel_left₀ _ hp.ne']⟩
    rw [val,abs_div,abs_of_pos hp,div_le_one hp]
    exact hx a
  refine ⟨C,hc,hb,fun i hi j hj hn => ?_⟩
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h i hi j hj hn
  refine ⟨normed hx ?_, normed hy ?_⟩
  · linarith [le_abs_self (b j x), hx j, le_abs_self (b i x), hx' i]
  · have h' := hy' i
    rw [neg,neg,abs_neg] at h'
    linarith [neg_le_abs (b j y),hy j, le_abs_self (b i y)]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem hull_le {S : Set X} (f : Dual ℝ X) (r : ℝ) (h : ∀ x ∈ S, f x ≤ r) :
    ∀ x ∈ convexHull ℝ S, f x ≤ r :=
  convexHull_min (t := {x | f x ≤ r}) (s := S) h (convex_halfSpace_le f.isLinear r)
theorem hull_ge {S : Set X} (f : Dual ℝ X) (r : ℝ) (h : ∀ x ∈ S, r ≤ f x) :
    ∀ x ∈ convexHull ℝ S, r ≤ f x :=
  convexHull_min (t := {x | r ≤ f x}) (s := S) h (convex_halfSpace_ge f.isLinear r)

end TopologicalFLM
