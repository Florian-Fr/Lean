module

public import TopComb.TopologicalPach.LowerFace
import Mathlib.Tactic

/-! # The logarithmic bound from overlap on lower faces

For r = 1 the density bound gives a linear-size box. For 2 ≤ r ≤ d,
apply the projection blow-up theorem with one r-ary test (the entire
tuple). Its exponent 1/(r-1) is at least 1/(d-1). Taking the minimum
of the finitely many constants yields a uniform lower-face bound.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset TopComb Expansion SetChain Real
open scoped Classical
universe u

private theorem oneRow_box {n : ℕ} (A : Finset (Fin 1 → Fin n)) :
    ∃ v : Fin 1 → Fin #A → Fin n,
      (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A #A := by
  let e : Fin #A ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let v (i : Fin 1) (j : Fin #A) := (e j).val i
  refine ⟨v, ?_, mem_boxArrays.2 ?_⟩
  · intro i j k h
    apply e.injective
    apply Subtype.ext
    funext l
    have he : l = i := Subsingleton.elim _ _
    rw [he]
    exact h
  · intro g
    have he : (fun i => v i (g i)) = (e (g 0)).val := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [he]
    exact (e (g 0)).2

private theorem exists_fixed_lower_face_bound {d r : ℕ} (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hrd : r ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (M : Type u)
      (f : (complex d n).Realization → M) (p : M),
      1 ≤ log n →
      δ * (#(facesFin (multipartite (Fin (d+1)) (Fin n)) r):ℝ) ≤ #(lowerFaceHit f p r) →
      ∃ t : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ t ∧ HasBox (hitIn f p) t := by
  by_cases hr1 : r = 1
  · subst r
    refine ⟨δ, hδ, ?_⟩
    intro n _ M f p hlog hden
    obtain ⟨e,he⟩ := exists_dense_lowerType_of_dense_lowerFaces (by omega : 1 ≤ d+1) f p hden
    let A := lowerTypeHit e f p
    obtain ⟨v,hvinj,hvbox⟩ := oneRow_box A
    have hdpos : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
    have hpow : (log (n:ℝ)) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ log n := by
      calc
        _ ≤ (log (n:ℝ)) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog ((inv_le_one₀ hdpos).2
            (by exact_mod_cast (show 1 ≤ d-1 by omega)))
        _ = _ := Real.rpow_one _
    have hnr : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hl : log (n:ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnr).trans (sub_le_self _ zero_le_one)
    refine ⟨A.card, ?_, extend_partial_box (by omega : 0 < 1) hvinj hvbox⟩
    calc
      _ ≤ δ * n := mul_le_mul_of_nonneg_left (hpow.trans hl) hδ.le
      _ ≤ _ := by simpa [A] using he
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨c,hc,hbound⟩ := exists_injective_projection_box (h := r) (k := r) (q := 1)
      (by omega : 0 < r) hr2 hδ
    refine ⟨c,hc, ?_⟩
    intro n _ M f p hlog hden
    obtain ⟨e,he⟩ := exists_dense_lowerType_of_dense_lowerFaces (by omega : r ≤ d+1) f p hden
    let A := lowerTypeHit e f p
    obtain ⟨t,ht,v,hvinj,hvbox⟩ := hbound n A (fun _ i => i) (fun _ => A)
      (fun a => by simp) he
    have hdpos : 0 < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
    have hrpos : 0 < ((r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
    have hexp : ((d-1:ℕ):ℝ)⁻¹ ≤ ((r-1:ℕ):ℝ)⁻¹ := by
      apply (inv_le_inv₀ hdpos hrpos).2
      exact_mod_cast (show r-1 ≤ d-1 by omega)
    have hpow := Real.rpow_le_rpow_of_exponent_le hlog hexp
    refine ⟨t, (mul_le_mul_of_nonneg_left hpow hc.le).trans ht,
      extend_partial_box (by omega : 0 < r) hvinj hvbox⟩

/-- Uniform lower-face alternative. If some point belongs to the images of a
positive proportion of the faces in any dimension below the top dimension,
then it is the common point of a Pach family with the sharp logarithmic order.
The constants depend only on the dimension and the prescribed proportion. -/
theorem exists_uniform_lower_face_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (M : Type u)
      (f : (complex d n).Realization → M) (p : M) (r : ℕ),
      1 ≤ r → r ≤ d → 1 ≤ log n →
      δ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
        (multipartite (Fin (d+1)) (Fin n)) r (faceHitIndicator f p) →
      ∃ t : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ t ∧ HasBox (hitIn f p) t := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  choose c hc hbound using fun i : Fin d =>
    (exists_fixed_lower_face_bound.{u} hd (show 1 ≤ i.val+1 by omega)
      (show i.val+1 ≤ d by omega) hδ)
  obtain ⟨i₀,hmin⟩ := Finite.exists_min c
  refine ⟨c i₀,hc i₀, ?_⟩
  intro n _ M f p r hr hrd hlog hden
  let i : Fin d := ⟨r-1,by omega⟩
  have hi : i.val+1 = r := by dsimp [i]; omega
  have hden' : δ * (#(facesFin (multipartite (Fin (d+1)) (Fin n)) r):ℝ) ≤ #(lowerFaceHit f p r) := by
    rw [normalizedNorm_faceHitIndicator] at hden
    have hpos : 0 < (#(facesFin (multipartite (Fin (d+1)) (Fin n)) r):ℝ) := by
      rw [card_facesFin_multipartite]
      simp only [Fintype.card_fin]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : r ≤ d+1)) (pow_pos (NeZero.pos n) _)
    exact (le_div_iff₀ hpos).mp hden
  have hb := hbound i n M f p hlog (by simpa [hi] using hden')
  obtain ⟨t,ht,hbox⟩ := hb
  refine ⟨t, ?_, hbox⟩
  exact (mul_le_mul_of_nonneg_right (hmin i) (Real.rpow_nonneg (by linarith) _)).trans ht

end TopComb.TopologicalPach
