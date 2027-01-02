module

public import TopComb.Leray.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-!
# Leray complexes over a domain and over its field of fractions

Let `R` be a domain with field of fractions `K`, for instance `ℤ` and `ℚ`. If the reduced homology
of a complex with coefficients in `R` vanishes in some degree, then so does the homology with
coefficients in `K`: a multiple of a cycle over `K` is a cycle over `R`. Hence a complex that is
`d`-Leray over `R` is `d`-Leray over `K`.

* `acyc_of_isFractionRing`: vanishing of the homology in one degree.
* `IsLeray.of_isFractionRing`, `lerayNumber_le_of_isFractionRing`: Leray numbers.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-- The boundary commutes with the extension of the coefficients. -/
theorem bd_mapRange_algebraMap (c : Finset α →₀ R) :
    bd K (c.mapRange (algebraMap R K) (map_zero _)) =
      (bd R c).mapRange (algebraMap R K) (map_zero _) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [mapRange_add (fun _ _ => map_add _ _ _), map_add, hf, hg, map_add,
      mapRange_add (fun _ _ => map_add _ _ _)]
  | single s a =>
    ext t
    rw [mapRange_single, bd_single, bd_single, mapRange_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, bdFace_apply, bdFace_apply, smul_eq_mul, smul_eq_mul, map_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [sgn]

/-- **Homology over a domain and over its field of fractions.** If every cycle of `S` with `n`
vertices and coefficients in `R` bounds, then so does every cycle with coefficients in `K`. -/
theorem acyc_of_isFractionRing [IsDomain R] [IsFractionRing R K] {S : Set (Finset α)} {n : ℕ}
    (h : Acyc R S n) : Acyc K S n := by
  classical
  intro z hz hbz
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  -- a multiple of `z` has coefficients in `R`
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) z.support z
  have hr0 : algebraMap R K r ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact nonZeroDivisors.ne_zero r.2
  have hex (s : Finset α) : ∃ a : R, algebraMap R K a = algebraMap R K r * z s := by
    by_cases hs : s ∈ z.support
    · obtain ⟨a, ha⟩ := hr s hs
      exact ⟨a, by rw [ha, Algebra.smul_def]⟩
    · exact ⟨0, by rw [notMem_support_iff.1 hs, map_zero, mul_zero]⟩
  choose a ha using hex
  let z' : Finset α →₀ R := Finsupp.onFinset z.support a fun s hs => by
    rw [mem_support_iff]
    intro h0
    exact hs (hinj (by rw [ha, h0, mul_zero, map_zero]))
  have hz' : z'.mapRange (algebraMap R K) (map_zero _) = algebraMap R K r • z := by
    ext s
    rw [mapRange_apply, Finsupp.smul_apply, smul_eq_mul, ← ha]
    rfl
  have hsupp : supp R S n z' := (supp_iff R).2 fun s hs => (supp_iff K).1 hz s fun h0 =>
    hs (hinj (by rw [show z' s = a s from rfl, ha, h0, mul_zero, map_zero]))
  have hbd : bd R z' = 0 := by
    refine mapRange_injective _ (map_zero _) hinj ?_
    rw [← bd_mapRange_algebraMap, hz', map_smul, hbz, smul_zero, mapRange_zero]
  obtain ⟨y, hy, hyz⟩ := h z' hsupp hbd
  refine ⟨(algebraMap R K r)⁻¹ • y.mapRange (algebraMap R K) (map_zero _),
    (supp_iff K).2 fun s hs => (supp_iff R).1 hy s fun h0 => hs ?_, ?_⟩
  · rw [Finsupp.smul_apply, mapRange_apply, h0, map_zero, smul_zero]
  · rw [map_smul, bd_mapRange_algebraMap, hyz, hz', smul_smul, inv_mul_cancel₀ hr0, one_smul]

variable (K) in
/-- A complex that is `d`-Leray over a domain is `d`-Leray over its field of fractions. -/
theorem IsLeray.of_isFractionRing [IsDomain R] [IsFractionRing R K] {S : Set (Finset α)} {d : ℕ}
    (h : IsLeray R d S) : IsLeray K d S :=
  isLeray_iff_acyc.2 fun W n hn => acyc_of_isFractionRing (isLeray_iff_acyc.1 h W n hn)

variable (R K) in
/-- The Leray number over the field of fractions is at most the Leray number over the domain. -/
theorem lerayNumber_le_of_isFractionRing [IsDomain R] [IsFractionRing R K] (S : Set (Finset α)) :
    lerayNumber K S ≤ lerayNumber R S := by
  by_cases htop : lerayNumber R S = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨d, hd, hS⟩ := exists_lerayNumber_eq htop
    rw [hd]
    exact (hS.of_isFractionRing K).lerayNumber_le

end TopComb.Leray
