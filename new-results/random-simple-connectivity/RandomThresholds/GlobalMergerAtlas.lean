import RandomThresholds.LMMergerNodes
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

variable {J : ℕ}
def globalRoleIndex (W : Fin J→ℕ) : (Σ i : Fin J,Fin (W i)) ≃ Fin (∑ i,W i) :=
  (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp))

def flattenBlockLabels {n : ℕ} (W : Fin J→ℕ) (l : ∀ i,Fin (W i)→Fin n) :
    Fin (∑ i,W i)→Fin n := fun v =>
  let p := (globalRoleIndex W).symm v
  l p.1 p.2

theorem flattenBlockLabels_at {n : ℕ} (W : Fin J→ℕ) (l : ∀ i,Fin (W i)→Fin n)
    (i : Fin J) (v : Fin (W i)) :
    flattenBlockLabels W l (globalRoleIndex W ⟨i,v⟩)=l i v := by
  unfold flattenBlockLabels
  rw [(globalRoleIndex W).symm_apply_apply]

theorem flattenBlockLabels_image {n : ℕ} (W : Fin J→ℕ) (l : ∀ i,Fin (W i)→Fin n) :
    univ.image (flattenBlockLabels W l)=univ.biUnion (fun i => univ.image (l i)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,_,hx⟩ := mem_image.mp hv
    let p := (globalRoleIndex W).symm x
    exact mem_biUnion.mpr ⟨p.1,mem_univ _,mem_image.mpr ⟨p.2,mem_univ _,hx⟩⟩
  · intro hv
    obtain ⟨i,_,hv⟩ := mem_biUnion.mp hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨globalRoleIndex W ⟨i,x⟩,mem_univ _,flattenBlockLabels_at W l i x⟩

/-- Global labelled certificate code consists of the ordered list of the
local unlabeled chart codes and a single exact distinct original-label
assignment across all flattened local representative slots. -/
abbrev GlobalBlockAtlas (s n : ℕ) (W : Fin J→ℕ) (B : Fin J→Type) :=
  (∀ i,B i) × ExactLabeling (∑ i,W i) s n

def globalAtlasTests {s n : ℕ} {W : Fin J→ℕ} {B : Fin J→Type} {ι : Type} [DecidableEq ι]
    (decode : ∀ i,B i→(Fin (W i)→Fin n)→Finset ι)
    (A : GlobalBlockAtlas s n W B) : Finset ι :=
  univ.biUnion (fun i => decode i (A.1 i) (fun v => A.2.val (globalRoleIndex W ⟨i,v⟩)))

/-- Exact global reconstruction from any indexed family of local codes and
their actual distinct local labels, provided the actual label union has s
distinct original labels. -/
theorem globalAtlas_reconstruction {s n : ℕ} (W : Fin J→ℕ) (B : Fin J→Type)
    {ι : Type} [DecidableEq ι]
    (decode : ∀ i,B i→(Fin (W i)→Fin n)→Finset ι)
    (b : ∀ i,B i) (l : ∀ i,Fin (W i)→Fin n)
    (hcard : (univ.biUnion (fun i => univ.image (l i))).card=s) :
    ∃ A : GlobalBlockAtlas s n W B,globalAtlasTests decode A=univ.biUnion (fun i => decode i (b i) (l i)) := by
  let labels := flattenBlockLabels W l
  have h : (univ.image labels).card=s := by rw [show labels=flattenBlockLabels W l from rfl,flattenBlockLabels_image]; exact hcard
  refine ⟨(b,⟨labels,h⟩),?_⟩
  unfold globalAtlasTests
  apply Finset.biUnion_congr rfl
  intro i _
  congr 1
  funext v
  exact flattenBlockLabels_at W l i v

/-- Sharp global hierarchy count without constructing an incidence-tree
code. If J local node arities sum to s−1+J and all original label slots
cover exactly s labels, then the excess repeated slots are polynomial
overhead. This bound uses n^s exactly once, regardless of J. -/
theorem globalBlockAtlas_count {s n H C : ℕ} {ν A : ℝ} (hν : 1≤ν) (hA : 1≤A)
    (hJs : J ≤ s) (hJH : J ≤ H) (hs : 1 ≤ s)
    (W q h : Fin J→ℕ) (B : Fin J→Type) [∀ i,Fintype (B i)]
    (hW : ∀ i,W i ≤ s) (hSlots : (∑ i,W i)-s≤C*H)
    (hqsum : (∑ i,q i)=s - 1+J) (hhsum : (∑ i,h i)=H)
    (hB : ∀ i,(Fintype.card (B i):ℝ)≤ν^(q i)*A^(h i)) :
    (Nat.card (GlobalBlockAtlas s n W B):ℝ)≤
      (n:ℝ)^s*ν^(s - 1)*(ν*A*((s:ℝ)^4+1)^C)^H := by
  let Q := ∑ i,W i
  have hQ : Q ≤ s*s := by
    calc
      _ ≤ ∑ _i : Fin J,s := sum_le_sum (fun i _ => hW i)
      _ = J*s := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hJs
  have hlocal : (Nat.card (∀ i,B i):ℝ) ≤ν^(s - 1+J)*A^H := by
    rw [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod]
    calc
      _ ≤ ∏ i : Fin J,ν^(q i)*A^(h i) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hB i)
      _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hqsum,hhsum]
  have hlabel : (Nat.card (ExactLabeling Q s n):ℝ)≤(n:ℝ)^s*((s:ℝ)^4+1)^(C*H) := by
    have H := exactLabeling_card_bound Q s n
    rw [← Nat.card_eq_fintype_card] at H
    have H' : (Nat.card (ExactLabeling Q s n):ℝ)≤(n:ℝ)^s*((Q:ℝ)^2+1)^(Q-s) := by
      rw [pow_two]; exact_mod_cast H
    refine H'.trans ?_
    have hs0 : (1:ℝ)≤(s:ℝ)^4+1 := by
      have hh : 0≤(s:ℝ)^4 := by positivity
      linarith
    have hpow : (Q:ℝ)^2≤(s:ℝ)^4 := by
      have hcast : (Q:ℝ)≤(s:ℝ)^2 := by rw [pow_two]; exact_mod_cast hQ
      calc
        _ ≤ ((s:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) hcast 2
        _ = _ := by ring
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ((s:ℝ)^4+1)^(Q-s) := pow_le_pow_left₀ (show 0≤(Q:ℝ)^2+1 by positivity) (by linarith) (Q-s)
      _ ≤ _ := pow_le_pow_right₀ hs0 hSlots
  change (Nat.card ((∀ i,B i) × ExactLabeling Q s n):ℝ)≤_
  rw [Nat.card_prod,Nat.cast_mul]
  calc
    _ ≤ (ν^(s - 1+J)*A^H)*((n:ℝ)^s*((s:ℝ)^4+1)^(C*H)) :=
      mul_le_mul hlocal hlabel (Nat.cast_nonneg _) (by positivity)
    _ = (n:ℝ)^s*ν^(s - 1)*(ν^J*A^H*((s:ℝ)^4+1)^(C*H)) := by rw [pow_add]; ring
    _ ≤ (n:ℝ)^s*ν^(s - 1)*(ν^H*A^H*((s:ℝ)^4+1)^(C*H)) := by gcongr
    _ = _ := by rw [pow_mul,mul_pow,mul_pow]

end RandomThresholds
