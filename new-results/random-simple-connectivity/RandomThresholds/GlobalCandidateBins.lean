import RandomThresholds.ActualCandidateAtlas
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

abbrev GlobalCandidateBin (s n H C : ℕ) (B : ℕ→ℕ→ℕ→Type) :=
  Σ j : {j : Fin (s+1) // j.val  ≤  H ∧ 1 ≤ j.val},
    AllocatedGlobalAtlas s n j.val.val H C B

theorem globalCandidateBin_count {s n H C : ℕ} {ν A0 : ℝ}
    (hν : 1 ≤ ν) (hA : 1  ≤  A0) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (hB : ∀ q W h,(Fintype.card (B q W h):ℝ) ≤ ν^q*A0^h) :
    (Nat.card (GlobalCandidateBin s n H C B):ℝ) ≤ 
      (n:ℝ)^s*ν^(s-1)*(ν*A0*((s:ℝ)^4+1)^C*((s:ℝ)+1)^3*((H:ℝ)+1))^H := by
  let J := {j : Fin (s+1) // j.val  ≤  H ∧ 1 ≤ j.val}
  let X := (n:ℝ)^s*ν^(s-1)*(ν*A0*((s:ℝ)^4+1)^C*((s:ℝ)+1)^2*((H:ℝ)+1))^H
  let F := fun j : J => AllocatedGlobalAtlas s n j.val.val H C B
  letI (j : J) : Fintype (F j) := Fintype.ofFinite _
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hj (j : J) : (Fintype.card (F j):ℝ) ≤ X := by
    rw [←Nat.card_eq_fintype_card]
    exact allocatedGlobalAtlas_count hν hA (Nat.le_of_lt_succ j.val.isLt) j.property.1 hs B hB
  have hJ : (Fintype.card J:ℝ) ≤ (s:ℝ)+1 := by
    have h : Fintype.card J ≤ s+1 := by
      simpa using (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
        Fintype.card J ≤ Fintype.card (Fin (s+1)))
    exact_mod_cast h
  change (Nat.card (Σ j : J,F j):ℝ) ≤ _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _  ≤  ∑ _j:J,X := sum_le_sum fun j _=>hj j
    _ = (Fintype.card J:ℝ)*X := by simp [nsmul_eq_mul]
    _  ≤  ((s:ℝ)+1)*X := mul_le_mul_of_nonneg_right hJ hX
    _  ≤  ((s:ℝ)+1)^H*X := by
      apply mul_le_mul_of_nonneg_right _ hX
      simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s] : 1 ≤ (s:ℝ)+1) hH
    _ = _ := by dsimp [X]; simp only [mul_pow,pow_succ]; ring
end RandomThresholds

namespace RandomThresholds

def globalCandidateDecode {s n H C : ℕ} {B : ℕ→ℕ→ℕ→Type} {ι : Type}
    [DecidableEq ι] (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    (g : GlobalCandidateBin s n H C B) : TestedCandidate (Fin n) ι :=
  ⟨allocatedGlobalAtlasLabels g.2,allocatedGlobalAtlasTests decode g.2⟩

/-- Actual decoded test systems, rather than abstract code cardinalities.
The internal-support filter discards invalid codes and identifies duplicates. -/
def globalCandidateFamily (s n H C d : ℕ) {B : ℕ→ℕ→ℕ→Type}
    [∀ q W h,Fintype (B q W h)] {ι : Type} [DecidableEq ι]
    (support : ι→Finset (Fin n))
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι) :
    Finset (TestedCandidate (Fin n) ι) :=
  (univ.image (globalCandidateDecode (s:=s) (H:=H) (C:=C) decode)).filter
    (fun t => t.tests.card=d*(s-1)+H ∧ t.Internal support)

theorem mem_globalCandidateFamily {s n H C d : ℕ} {B : ℕ→ℕ→ℕ→Type}
    [∀ q W h,Fintype (B q W h)] {ι : Type} [DecidableEq ι]
    (support : ι→Finset (Fin n))
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    (t : TestedCandidate (Fin n) ι) :
    t∈globalCandidateFamily s n H C d support decode ↔
      (∃ g : GlobalCandidateBin s n H C B, globalCandidateDecode decode g=t) ∧
      t.tests.card=d*(s-1)+H ∧ t.Internal support := by
  unfold globalCandidateFamily
  simp only [mem_filter,mem_image,mem_univ,true_and]

theorem globalCandidateFamily_properties {s n H C d : ℕ} {B : ℕ→ℕ→ℕ→Type}
    [∀ q W h,Fintype (B q W h)] {ι : Type} [DecidableEq ι]
    (support : ι→Finset (Fin n))
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    {t : TestedCandidate (Fin n) ι} (ht : t∈globalCandidateFamily s n H C d support decode) :
    t.labels.card=s ∧ t.tests.card=d*(s-1)+H ∧ t.Internal support := by
  obtain ⟨⟨g,rfl⟩,h⟩ := (mem_globalCandidateFamily support decode t).mp ht
  exact ⟨allocatedGlobalAtlasLabels_card g.2,h⟩

theorem globalCandidateFamily_count {s n H C d : ℕ} {ν A0 : ℝ}
    (hν : 1 ≤ ν) (hA : 1 ≤ A0) (hs : 1 ≤ s) (hH : 1 ≤ H)
    {B : ℕ→ℕ→ℕ→Type} [∀ q W h,Fintype (B q W h)]
    (hB : ∀ q W h,(Fintype.card (B q W h):ℝ) ≤ ν^q*A0^h)
    {ι : Type} [DecidableEq ι] (support : ι→Finset (Fin n))
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι) :
    ((globalCandidateFamily s n H C d support decode).card:ℝ) ≤
      (n:ℝ)^s*ν^(s-1)*(ν*A0*((s:ℝ)^4+1)^C*((s:ℝ)+1)^3*((H:ℝ)+1))^H := by
  apply le_trans _ (globalCandidateBin_count (C:=C) hν hA hs hH B hB)
  rw [Nat.card_eq_fintype_card]
  norm_cast
  unfold globalCandidateFamily
  exact (card_filter_le _ _).trans (card_image_le.trans (by rw [card_univ]))

end RandomThresholds
