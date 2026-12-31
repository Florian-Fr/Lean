import RandomThresholds.PlanarEnumerationTutteRecurrence
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
namespace RandomThresholds.PlanarEnumeration
open Finset

section Ring
variable {R : Type} [CommRing R]

def cat (R : Type) [CommRing R] (n : ℕ) : R := catalan n
@[simp] theorem cat_zero : cat R 0=1 := by simp [cat]
@[simp] theorem cat_one : cat R 1=1 := by simp [cat]

theorem cat_conv (j : ℕ) :
    (∑ i : Fin (j+1), cat R i.val * cat R (j-i.val))=cat R (j+1) := by
  simp only [cat,← Nat.cast_mul,← Nat.cast_sum,← catalan_succ]

theorem cat_conv_shift_left (j : ℕ) :
    (∑ i : Fin (j+1), cat R (i.val+1)*cat R (j-i.val))=
      cat R (j+2)-cat R (j+1) := by
  have h := cat_conv (R:=R) (j+1)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero,Nat.sub_zero,cat_zero,one_mul,Fin.val_succ] at h
  have hsum : (∑ i : Fin (j+1), cat R (i.val+1)*cat R (j+1-(i.val+1))) =
      ∑ i : Fin (j+1), cat R (i.val+1)*cat R (j-i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega
  rw [hsum] at h
  rw [← h]
  ring

theorem cat_conv_shift_right (j : ℕ) :
    (∑ i : Fin (j+1), cat R i.val*cat R (j-i.val+1)) =
      cat R (j+2)-cat R (j+1) := by
  have h := cat_conv (R:=R) (j+1)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,cat_zero,mul_one] at h
  have hsum : (∑ i : Fin (j+1), cat R i.val*cat R (j+1-i.val))=
      ∑ i : Fin (j+1), cat R i.val*cat R (j-i.val+1) := by
    apply Finset.sum_congr rfl
    intro i _
    have := i.isLt
    congr 2
    omega
  rw [hsum] at h
  rw [← h]
  ring

theorem cat_conv_shift_both (j : ℕ) :
    (∑ i : Fin (j+1), cat R (i.val+1)*cat R (j-i.val+1)) =
      cat R (j+3)-2*cat R (j+2) := by
  have h := cat_conv_shift_left (R:=R) (j+1)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,cat_zero,mul_one] at h
  have hsum : (∑ i : Fin (j+1), cat R (i.val+1)*cat R (j+1-i.val))=
      ∑ i : Fin (j+1), cat R (i.val+1)*cat R (j-i.val+1) := by
    apply Finset.sum_congr rfl
    intro i _
    have := i.isLt
    congr 2
    omega
  rw [hsum] at h
  linear_combination h

/-- Brown–Tutte candidate for a rooted (j+2)-gon, written with the
inverse of 1-u as a separate ring element. -/
def brown (u v : R) (j : ℕ) : R := (cat R j-u*cat R (j+1))*v^(2*j+1)

theorem brown_zero {u v : R} (hv : (1-u)*v=1) : brown u v 0=1 := by
  simpa [brown] using hv

theorem brown_boundary_conv {u v : R} (j : ℕ) :
    (∑ i : Fin (j+1),brown u v i.val*brown u v (j-i.val)) =
      (cat R (j+1)-2*u*(cat R (j+2)-cat R (j+1))+
        u^2*(cat R (j+3)-2*cat R (j+2)))*v^(2*j+2) := by
  have h : ∀ i : Fin (j+1),
      brown u v i.val*brown u v (j-i.val)=
        ((cat R i.val-u*cat R (i.val+1))*(cat R (j-i.val)-u*cat R (j-i.val+1)))*v^(2*j+2) := by
    intro i
    unfold brown
    have he : 2*i.val+1+(2*(j-i.val)+1)=2*j+2 := by have := i.isLt; omega
    rw [← he,pow_add]
    ring
  simp_rw [h,← Finset.sum_mul]
  congr 1
  have h' : ∀ i : Fin (j+1),
      (cat R i.val-u*cat R (i.val+1))*(cat R (j-i.val)-u*cat R (j-i.val+1)) =
      cat R i.val*cat R (j-i.val) - u*(cat R (i.val+1)*cat R (j-i.val)) -
        u*(cat R i.val*cat R (j-i.val+1)) + u^2*(cat R (i.val+1)*cat R (j-i.val+1)) := by intro i; ring
  simp_rw [h',Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [cat_conv,cat_conv_shift_left,cat_conv_shift_right,cat_conv_shift_both]
  ring

/-- Catalan convolution verifies the exact ordinary disk identity. -/
theorem brown_tutte {u v : R} (hv : (1-u)*v=1) (j : ℕ) :
    brown u v (j+1) + (u*(1-u)^3)*brown u v 1*brown u v (j+1) =
      (u*(1-u)^3)*brown u v (j+2) +
      ∑ i : Fin (j+1),brown u v i.val*brown u v (j-i.val) := by
  rw [brown_boundary_conv]
  have h3 : (1-u)^3*v^3=1 := by rw [← mul_pow,hv,one_pow]
  have hv' : v-u*v=1 := by linear_combination hv
  have h2 : 2*(j+1)+1=2*j+2+1 := by omega
  have h4 : 2*(j+2)+1=2*j+2+3 := by omega
  unfold brown
  rw [h2,h4,pow_add v (2*j+2) 1,pow_add v (2*j+2) 3]
  simp only [cat_one,pow_one]
  have hA : cat R 2=(2:R) := by norm_num [cat,catalan]
  rw [hA]
  calc
    _ = ((cat R (j+1)-u*cat R (j+2))*v +
         u*(1-2*u)*(cat R (j+1)-u*cat R (j+2))*v)*v^(2*j+2) := by
      rw [show (u*(1-u)^3)*((1-u*2)*v^3)=u*(1-2*u) from by
        calc
          _ = u*(1-2*u)*((1-u)^3*v^3) := by ring
          _ = _ := by rw [h3,mul_one]]
      ring
    _ = (u*(cat R (j+2)-u*cat R (j+3)) +
       (cat R (j+1)-2*u*(cat R (j+2)-cat R (j+1))+
          u^2*(cat R (j+3)-2*cat R (j+2))))*v^(2*j+2) := by
      congr 1
      linear_combination (1+2*u)*(cat R (j+1)-u*cat R (j+2))*hv'
    _ = _ := by
      rw [show (u*(1-u)^3)*((cat R (j+2)-u*cat R (j+2+1))*(v^(2*j+2)*v^3))=
         u*(cat R (j+2)-u*cat R (j+3))*v^(2*j+2) from by
           calc
             _ = u*(cat R (j+2)-u*cat R (j+3))*v^(2*j+2)*((1-u)^3*v^3) := by ring
             _ = _ := by rw [h3,mul_one]]
      ring

end Ring
#print axioms brown_tutte
end RandomThresholds.PlanarEnumeration
