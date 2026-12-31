import RandomThresholds.GlobalMergerAtlas
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

/-- Finite array of all internal node arities, distinct-original label
slot counts, and strictly positive test surpluses. -/
def GlobalMergerAllocation (s J H C : ℕ) :=
  {a : (Fin J→Fin (s+1)) × (Fin J→Fin (s+1)) × (Fin J→Fin (H+1)) //
    (∑ i,(a.1 i).val)=s-1+J ∧ (∑ i,(a.2.2 i).val)=H ∧
      (∑ i,(a.2.1 i).val)-s≤C*H}

instance (s J H C : ℕ) : Fintype (GlobalMergerAllocation s J H C) := by
  unfold GlobalMergerAllocation
  infer_instance

def GlobalMergerAllocation.q {s J H C : ℕ} (a : GlobalMergerAllocation s J H C) :
    Fin J→ℕ := fun i => (a.val.1 i).val
def GlobalMergerAllocation.W {s J H C : ℕ} (a : GlobalMergerAllocation s J H C) :
    Fin J→ℕ := fun i => (a.val.2.1 i).val
def GlobalMergerAllocation.h {s J H C : ℕ} (a : GlobalMergerAllocation s J H C) :
    Fin J→ℕ := fun i => (a.val.2.2 i).val

theorem globalMergerAllocation_card (s J H C : ℕ) :
    Fintype.card (GlobalMergerAllocation s J H C)≤((s+1)^2*(H+1))^J := by
  have HC := Nat.card_le_card_of_injective Subtype.val
    (show Function.Injective (Subtype.val : GlobalMergerAllocation s J H C→_) from Subtype.val_injective)
  change Nat.card (GlobalMergerAllocation s J H C)≤Nat.card ((Fin J→Fin (s+1)) × (Fin J→Fin (s+1)) × (Fin J→Fin (H+1))) at HC
  rw [Nat.card_eq_fintype_card (α:=GlobalMergerAllocation s J H C),Nat.card_eq_fintype_card] at HC
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at HC
  simpa [mul_pow,pow_two,mul_assoc] using HC

def makeGlobalMergerAllocation {s J H C : ℕ} (q W h : Fin J→ℕ)
    (hq : ∀ i,q i ≤ s) (hW : ∀ i,W i ≤ s) (hh : (∑ i,h i)=H)
    (hqsum : (∑ i,q i)=s-1+J) (hslots : (∑ i,W i)-s≤C*H) :
    GlobalMergerAllocation s J H C := by
  have hh' (i : Fin J) : h i<H+1 := by
    have H := single_le_sum (f:=h) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨(fun i => ⟨q i,by have := hq i; omega⟩,fun i => ⟨W i,by have := hW i; omega⟩,
    fun i => ⟨h i,hh' i⟩),hqsum,hh,hslots⟩

/-- The complete finite global block atlas code, including all ordered
block parameter choices. No ordering of actual labels costs a factorial. -/
abbrev AllocatedGlobalAtlas (s n J H C : ℕ) (B : ℕ→ℕ→ℕ→Type) :=
  Σ a : GlobalMergerAllocation s J H C,GlobalBlockAtlas s n a.W (fun i => B (a.q i) (a.W i) (a.h i))

def allocatedGlobalAtlasTests {s n J H C : ℕ} {ι : Type} [DecidableEq ι] {B : ℕ→ℕ→ℕ→Type}
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    (A : AllocatedGlobalAtlas s n J H C B) : Finset ι :=
  globalAtlasTests (fun i => decode (A.1.q i) (A.1.W i) (A.1.h i)) A.2

theorem allocatedGlobalAtlas_count {s n J H C : ℕ} {ν A : ℝ} (hν : 1≤ν) (hA : 1≤A)
    (hJs : J ≤ s) (hJH : J ≤ H) (hs : 1 ≤ s)
    (B : ℕ→ℕ→ℕ→Type) [∀ q W h,Fintype (B q W h)]
    (hB : ∀ q W h,(Fintype.card (B q W h):ℝ)≤ν^q*A^h) :
    (Nat.card (AllocatedGlobalAtlas s n J H C B):ℝ)≤
      (n:ℝ)^s*ν^(s-1)*(ν*A*((s:ℝ)^4+1)^C*((s:ℝ)+1)^2*((H:ℝ)+1))^H := by
  let K := GlobalMergerAllocation s J H C
  let X := (n:ℝ)^s*ν^(s-1)*(ν*A*((s:ℝ)^4+1)^C)^H
  have hX : 0≤X := by dsimp [X]; positivity
  let F := fun a : K => GlobalBlockAtlas s n a.W (fun i => B (a.q i) (a.W i) (a.h i))
  letI (a : K) : Fintype (F a) := Fintype.ofFinite _
  have hlocal (a : K) : (Fintype.card (F a):ℝ)≤X := by
    rw [← Nat.card_eq_fintype_card]
    exact globalBlockAtlas_count hν hA hJs hJH hs a.W a.q a.h _ (fun i => Nat.le_of_lt_succ (a.val.2.1 i).isLt)
      a.property.2.2 a.property.1 a.property.2.1 (fun i => hB _ _ _)
  have hK : (Fintype.card K:ℝ)≤(((s:ℝ)+1)^2*((H:ℝ)+1))^J := by exact_mod_cast globalMergerAllocation_card s J H C
  have hb : 1≤((s:ℝ)+1)^2*((H:ℝ)+1) := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s]))
      (by linarith [Nat.cast_nonneg (α:=ℝ) H])
  change (Nat.card (Σ a : K,F a):ℝ)≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _a : K,X := sum_le_sum fun a _ => hlocal a
    _ = (Fintype.card K:ℝ)*X := by simp [nsmul_eq_mul]
    _ ≤ (((s:ℝ)+1)^2*((H:ℝ)+1))^J*X := mul_le_mul_of_nonneg_right hK hX
    _ ≤ (((s:ℝ)+1)^2*((H:ℝ)+1))^H*X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hJH) hX
    _ = _ := by dsimp [X]; simp only [mul_pow]; ring

/-- Connect actual local certificate reconstruction and label equality with
the complete finite global code. This consumes the exact node-family
outputs, not merely their scalar cardinality. -/
theorem allocatedGlobalAtlas_reconstruction {s n J H C : ℕ} {ι : Type} [DecidableEq ι]
    (q W h : Fin J→ℕ) (hq : ∀ i,q i ≤ s) (hW : ∀ i,W i ≤ s)
    (hh : (∑ i,h i)=H) (hqsum : (∑ i,q i)=s-1+J) (hslots : (∑ i,W i)-s≤C*H)
    (B : ℕ→ℕ→ℕ→Type) (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι)
    (b : ∀ i,B (q i) (W i) (h i)) (l : ∀ i,Fin (W i)→Fin n)
    (hcard : (univ.biUnion (fun i => univ.image (l i))).card=s) :
    ∃ A : AllocatedGlobalAtlas s n J H C B,
      allocatedGlobalAtlasTests decode A=univ.biUnion (fun i => decode (q i) (W i) (h i) (b i) (l i)) := by
  let a := makeGlobalMergerAllocation q W h hq hW hh hqsum hslots
  obtain ⟨A,hA⟩ := globalAtlas_reconstruction W (fun i => B (q i) (W i) (h i))
    (fun i => decode (q i) (W i) (h i)) b l hcard
  exact ⟨⟨a,A⟩,hA⟩

end RandomThresholds
